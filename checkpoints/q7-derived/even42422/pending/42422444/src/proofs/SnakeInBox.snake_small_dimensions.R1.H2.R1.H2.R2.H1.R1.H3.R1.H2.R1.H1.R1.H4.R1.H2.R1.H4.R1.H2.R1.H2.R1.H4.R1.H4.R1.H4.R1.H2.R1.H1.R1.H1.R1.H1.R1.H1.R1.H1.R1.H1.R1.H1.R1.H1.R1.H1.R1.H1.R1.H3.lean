import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27345 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 1135024766928781398) (lf 2113546) (lf 2113546)) (node (lf 8389107771) (lf 108861718052886) (lf 8389107771) (lf 8389107771)) (lf 7315742795) (lf 3244363)) (node (node (lf 114910844559501) (lf 6863008542915004121128) (lf 114910844559501) (lf 114910844559501)) (node (lf 128107132035271) (lf 137452242026566) (lf 128107132035271) (lf 128107132035271)) (lf 1675407238955171892) (lf 3375485)) (node (node (lf 122058542629006) (lf 7822338320538517733428) (lf 122058542629006) (lf 122058542629006)) (lf 6107619413) (lf 140204713140467) (lf 1080953531236483100)) (node (node (lf 3959873589) (lf 8707754990291166740488) (lf 3959873589) (lf 3959873589)) (lf 137453853434010) (lf 3326217) (lf 981883685752750132))) (node (node (node (lf 110511187435657) (lf 7379472332187444281368) (lf 110511187435657) (lf 110511187435657)) (node (lf 16980091037) (lf 1900648) (lf 16980091037) (lf 16980091037)) (lf 139104396091565) (lf 3359067)) (node (node (lf 14429659287) (lf 9371900844932887904296) (lf 14429659287) (lf 14429659287)) (node (lf 58829040082955) (lf 135255903092846) (lf 58829040082955) (lf 58829040082955)) (lf 69827109511255) (lf 774708755769425936)) (node (node (lf 128104984289417) (lf 9371864823832450269238) (lf 128104984289417) (lf 128104984289417)) (lf 7986683991) (lf 139105067245805) (lf 954855490918711336)) (node (node (lf 450583) (lf 9076437672385918910476) (lf 450583) (lf 450583)) (lf 8523604059) (lf 3490073) (lf 1144014371850010678))) (node (node (node (lf 15944059559947) (lf 7527028272577902870556) (lf 15944059559947) (lf 15944059559947)) (node (lf 17114325167) (lf 134155988795496) (lf 17114325167) (lf 17114325167)) (lf 139654084812974) (lf 3309923)) (node (node (lf 118759605084296) (lf 9371756731943835041836) (lf 118759605084296) (lf 118759605084296)) (node (lf 100344827939109294114947084) (lf 8781695125257353756746) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1117028513516011702) (lf 756694357796782104)) (node (node (lf 129754989961356) (lf 8707493781512778776584) (lf 129754989961356) (lf 129754989961356)) (lf 1777753) (lf 14093884496544365527102) (lf 918841537910636588)) (node (node (lf 8120639543) (lf 8707908114877520871436) (lf 8120639543) (lf 8120639543)) (lf 14899937488) (lf 3260711) (lf 981894680869027912))) (node (node (node (lf 11678122127) (lf 8043699236229295472668) (lf 11678122127) (lf 11678122127)) (node (lf 21743894600) (lf 9076870023447705403414) (lf 21743894600) (lf 21743894600)) (lf 132507057856689) (lf 3277173)) (node (node (lf 103914386186381) (lf 8043735273822407524396) (lf 103914386186381) (lf 103914386186381)) (lf 5436465229) (lf 136905641107641) (lf 1144003925751349272)) (node (node (lf 3288702993) (lf 7305586267904576503816) (lf 3288702993) (lf 3288702993)) (lf 16711885013) (lf 3195139) (lf 954858789453594670)) (node (node (lf 16711622809) (lf 129751902421006) (lf 16711622809) (lf 16711622809)) (lf 1621357445551554600) (lf 3522881) (lf 119857706909774)))) (node (node (node (node (lf 1335443) (lf 1135039058432458864) (lf 1335443) (lf 1335443)) (node (lf 4094009373) (lf 134150485868566) (lf 4094009373) (lf 4094009373)) (lf 1941613) (lf 3359055)) (node (node (lf 936845489248256140) (lf 9371783751342576058408) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 128107132035209) (lf 134153975529546) (lf 128107132035209) (lf 128107132035209)) (lf 139104933028053) (lf 3506557)) (node (node (lf 19596214312) (lf 9298113875234985246772) (lf 19596214312) (lf 19596214312)) (lf 22683533398) (lf 139105067229371) (lf 1144003926019784732)) (node (node (lf 1482805) (lf 8707773004689676255240) (lf 1482805) (lf 1482805)) (lf 6241869901) (lf 3408145) (lf 1144013272338382900))) (node (node (node (lf 900803498022609028) (lf 7527082313574408159256) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4228341807) (lf 2015350) (lf 4228341807) (lf 4228341807)) (lf 1135039063399366828) (lf 3318163)) (node (node (lf 1261056275853262856) (lf 783720898397323308) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 58829979607051) (lf 8560199086184591867974) (lf 58829979607051) (lf 58829979607051)) (lf 1684412239320891446) (lf 837759150552727568)) (node (node (lf 127555161366664) (lf 9371864826031473524794) (lf 127555161366664) (lf 127555161366664)) (lf 65426780905495) (lf 139105000128748) (lf 1080956280485314600)) (node (node (lf 7986405399) (lf 134149814779916) (lf 7986405399) (lf 7986405399)) (lf 14967070935) (lf 3391773) (lf 954865386523361338))) (node (node (node (lf 42334217805837) (lf 7822194192156302082076) (lf 42334217805837) (lf 42334217805837)) (node (lf 466993) (lf 134156391448686) (lf 466993) (lf 466993)) (lf 62129856946281) (lf 3309929)) (node (node (lf 1270064576834265098) (lf 7379535393577343860780) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 130306155323533) (lf 9076870052035007725642) (lf 130306155323533) (lf 130306155323533)) (lf 13872496543863466164312) (lf 819744752580083736)) (node (node (lf 131404458745999) (lf 8781289765007005958152) (lf 131404458745999) (lf 131404458745999)) (lf 5973401625) (lf 140204578889919) (lf 963864889196724268)) (node (node (lf 3825541145) (lf 9003074034455920082956) (lf 3825541145) (lf 3825541145)) (lf 1990819) (lf 3162419) (lf 1135017070347386952))) (node (node (node (lf 10035389073414974177288) (lf 9298113862040845713436) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 179225630408775) (lf 127553684439066) (lf 179225630408775) (lf 179225630408775)) (lf 1085498367919587504) (lf 3277175)) (node (node (lf 12617752716) (lf 6863008549512073887796) (lf 12617752716) (lf 12617752716)) (lf 5436448841) (lf 1121531563521802424) (lf 810737553593761820)) (node (node (lf 7583703057) (lf 84671522357256) (lf 7583703057) (lf 7583703057)) (lf 16711884953) (lf 3285391) (lf 1135002774548742190)) (node (node (lf 8254873627) (lf 8560181040999756775438) (lf 8254873627) (lf 8254873627)) (lf 136904835899561) (lf 3260741) (lf 138551552344142)))) (node (node (node (node (lf 1122313) (lf 6641602564839673528336) (lf 1122313) (lf 1122313)) (node (lf 12685107373) (lf 127553684439066) (lf 12685107373) (lf 12685107373)) (lf 59930564993069) (lf 3162451)) (node (node (lf 10335994003) (lf 9371846801737359360040) (lf 10335994003) (lf 10335994003)) (node (lf 1044949476249747592) (lf 130857453863016) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139104664330421) (lf 3408255)) (node (node (lf 19730382888) (lf 7527109351664846848054) (lf 19730382888) (lf 19730382888)) (lf 958549) (lf 1135045111048782010) (lf 810740302842593320)) (node (node (lf 134153036562613) (lf 9003056017858387312648) (lf 134153036562613) (lf 134153036562613)) (lf 8389369941) (lf 3522833) (lf 100066497511478))) (node (node (node (lf 1006739467) (lf 7527172385566955733016) (lf 1006739467) (lf 1006739467)) (node (lf 12819325111) (lf 134153707094086) (lf 12819325111) (lf 12819325111)) (lf 69826572574799) (lf 3473761)) (node (node (lf 101715094462601) (lf 7527082324569524437036) (lf 101715094462601) (lf 101715094462601)) (node (lf 119860459299010) (lf 8707908146763358076998) (lf 119860459299010) (lf 119860459299010)) (lf 136905775538359) (lf 954852740864573456)) (node (node (lf 3288702989) (lf 9298077857433082495048) (lf 3288702989) (lf 3288702989)) (lf 135804653068487) (lf 139104597409980) (lf 783720904101576748)) (node (node (lf 135252682408119) (lf 108861046964236) (lf 135252682408119) (lf 135252682408119)) (lf 1827031) (lf 3522845) (lf 1116994973108994106))) (node (node (node (lf 112711552966797) (lf 7896017197248293535772) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564849) (lf 84672461881366) (lf 1564849) (lf 1564849)) (lf 13577312605488242360368) (lf 3375473)) (node (node (lf 14698111123) (lf 7896107278036934131756) (lf 14698111123) (lf 14698111123)) (node (lf 129756332400780) (lf 9003083092232709718120) (lf 129756332400780) (lf 129756332400780)) (lf 136905775554793) (lf 918823944382414872)) (node (node (lf 1071961176731410574) (lf 1114120) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 8120901705) (lf 140204310388927) (lf 1135001675037114412)) (node (node (lf 12416639145) (lf 1163278) (lf 12416639145) (lf 12416639145)) (lf 16443580645) (lf 3326259) (lf 963882481382768716))) (node (node (node (lf 79724190736521) (lf 7822194198753371848744) (lf 79724190736521) (lf 79724190736521)) (node (lf 13423403202) (lf 7453376403172240179226) (lf 13423403202) (lf 13423403202)) (lf 16577896691) (lf 3449251)) (node (node (lf 12819062927) (lf 7896026217641687826484) (lf 12819062927) (lf 12819062927)) (lf 7583965201) (lf 69827377979451) (lf 900827138327379996)) (node (node (lf 16174686383) (lf 111059801817096) (lf 16174686383) (lf 16174686383)) (lf 6107521051) (lf 3350935) (lf 900818892459933748)) (node (node (lf 104466222637210) (lf 8707773007988211138574) (lf 104466222637210) (lf 104466222637210)) (lf 132506789159081) (lf 3211591) (lf 1080980469741125716)))) (node (node (node (node (lf 40134926082057) (lf 6346436649659320827928) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685058205) (lf 135250265948186) (lf 12685058205) (lf 12685058205)) (lf 68726792233005) (lf 3342675)) (node (node (lf 152837887819799) (lf 8043699242826365239336) (lf 152837887819799) (lf 152837887819799)) (node (lf 1663051) (lf 130857722298476) (lf 1663051) (lf 1663051)) (lf 9150688575524852891828) (lf 3539327)) (node (node (lf 335881) (lf 9371846809433940754486) (lf 335881) (lf 335881)) (lf 1999061) (lf 14020088513050675347516) (lf 900827139132686376)) (node (node (lf 466999) (lf 9076870015751124008968) (lf 466999) (lf 466999)) (lf 8389369885) (lf 3326231) (lf 981884785264377910))) (node (node (node (lf 5033287691) (lf 7822338305145354944536) (lf 5033287691) (lf 5033287691)) (node (lf 12819292335) (lf 134153975529546) (lf 12819292335) (lf 12819292335)) (lf 69826438094895) (lf 3162467)) (node (node (lf 101165338640520) (lf 8043591158634331406380) (lf 101165338640520) (lf 101165338640520)) (node (lf 5167996941) (lf 9003083073541012045894) (lf 5167996941) (lf 5167996941)) (lf 140204310421687) (lf 1116982327450206224)) (node (node (lf 130304812884109) (lf 9371900864724097204300) (lf 130304812884109) (lf 130304812884109)) (lf 1108007568621101206) (lf 69827243663455) (lf 837764099630121004)) (node (node (lf 1515577) (lf 137448349712396) (lf 1515577) (lf 1515577)) (lf 1585318752055656528) (lf 3326245) (lf 918844288233209928))) (node (node (node (lf 918828892453707908) (lf 7822239228152575868956) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 104466222612656) (lf 135249997512726) (lf 104466222612656) (lf 104466222612656)) (lf 132507192107185) (lf 3482023)) (node (node (lf 1279072873654468620) (lf 7896125292435443646508) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 61028197523471) (lf 136905775456441) (lf 981874339165716504)) (node (node (lf 3288719401) (lf 134149546344456) (lf 3288719401) (lf 3288719401)) (lf 14564384969) (lf 1148555359906676926) (lf 837765199141748782)) (node (node (lf 12416622745) (lf 82472901722126) (lf 12416622745) (lf 12416622745)) (lf 66528037642313) (lf 3408193) (lf 1135019267223158860))) (node (node (node (lf 114908697059465) (lf 7527082322370501181480) (lf 114908697059465) (lf 114908697059465)) (node (lf 4899528713) (lf 129755660517446) (lf 4899528713) (lf 4899528713)) (lf 68727597867093) (lf 3187075)) (node (node (lf 14966513807) (lf 9297996781644673400884) (lf 14966513807) (lf 14966513807)) (lf 16174948553) (lf 69827243499579) (lf 954852741669879836)) (node (node (lf 11879653521) (lf 134149546344456) (lf 11879653521) (lf 11879653521)) (lf 122610245001371) (lf 3547567) (lf 98966985883700)) (node (node (lf 1548349) (lf 9003083042754686468110) (lf 1548349) (lf 1548349)) (lf 1080992018976014504) (lf 3424585) (lf 981902377450422358))))) (node (node (node (node (node (lf 1204357) (lf 1144031964036055126) (lf 1204357) (lf 1204357)) (node (lf 4094074925) (lf 127553416003606) (lf 4094074925) (lf 4094074925)) (lf 8255299691) (lf 3342667)) (node (node (lf 114910844559497) (lf 7896026211044618059816) (lf 114910844559497) (lf 114910844559497)) (node (lf 114912455614601) (lf 127556905664586) (lf 114912455614601) (lf 114912455614601)) (lf 139104933028083) (lf 3391869)) (node (node (lf 122058542596238) (lf 7896125296833490157620) (lf 122058542596238) (lf 122058542596238)) (lf 185823505596500) (lf 140204713140443) (lf 1116982328255512604)) (node (node (lf 20535754804) (lf 8781541966586139164680) (lf 20535754804) (lf 20535754804)) (lf 1126021967331803290) (lf 3358987) (lf 1080962877555081268))) (node (node (node (lf 110512261177481) (lf 7895981166252251250712) (lf 110512261177481) (lf 110512261177481)) (node (lf 9298010295745849426076) (lf 1933420) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 132507057627309) (lf 3391835)) (node (node (lf 14429905047) (lf 8043744278822639026216) (lf 14429905047) (lf 14429905047)) (node (lf 58829979639883) (lf 137454926381166) (lf 58829979639883) (lf 58829979639883)) (lf 69827109511223) (lf 783715955024183312)) (node (node (lf 128105521160329) (lf 7896161326730020814902) (lf 128105521160329) (lf 128105521160329)) (lf 7986667591) (lf 139105067245757) (lf 954870334661230632)) (node (node (lf 974903) (lf 82472767504396) (lf 974903) (lf 974903)) (lf 6376054863) (lf 3522841) (lf 900822190994817082))) (node (node (node (lf 24740957921293) (lf 7822176177757792567324) (lf 24740957921293) (lf 24740957921293)) (node (lf 2089151) (lf 137454523727976) (lf 2089151) (lf 2089151)) (lf 16108085422) (lf 3342691)) (node (node (lf 1269787) (lf 7379517379178834346028) (lf 1269787) (lf 1269787)) (node (lf 130306155323595) (lf 9076843030437243453514) (lf 130306155323595) (lf 130306155323595)) (lf 1144050111280234678) (lf 774708756306296856)) (node (node (lf 1433647) (lf 9076428662987640897544) (lf 1433647) (lf 1433647)) (lf 5973401685) (lf 14093884494345342271550) (lf 94568939372588)) (node (node (lf 3825639465) (lf 8781695091172493295628) (lf 3825639465) (lf 3825639465)) (lf 2900074) (lf 3309863) (lf 1080973872671359048))) (node (node (node (lf 1187857) (lf 9298077833243826683932) (lf 1187857) (lf 1187857)) (node (lf 21743960136) (lf 9076897045045469675542) (lf 21743960136) (lf 21743960136)) (lf 132507057660081) (lf 3309941)) (node (node (lf 10537353356) (lf 9298113870836938735660) (lf 10537353356) (lf 10537353356)) (lf 5436465225) (lf 136904835801273) (lf 756694358065217564)) (node (node (lf 7583703085) (lf 8559964864919107715080) (lf 7583703085) (lf 7583703085)) (lf 14564368537) (lf 3219847) (lf 963865988708352046)) (node (node (lf 9150418326558640242840) (lf 130851414065166) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1621361843598065704) (lf 3547567) (lf 131952334995534)))) (node (node (node (node (lf 1597587) (lf 1144046257687216240) (lf 1597587) (lf 1597587)) (node (lf 8389107757) (lf 135249997512726) (lf 8389107757) (lf 8389107757)) (lf 62129722712109) (lf 3440975)) (node (node (lf 936845489248256136) (lf 7822320299542938452008) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 128107668906121) (lf 135253487173706) (lf 128107668906121) (lf 128107668906121)) (lf 139104933028021) (lf 3539325)) (node (node (lf 19596214316) (lf 9371900851529957670964) (lf 19596214316) (lf 19596214316)) (lf 1744981) (lf 140204578660539) (lf 774711505823563816)) (node (node (lf 499765) (lf 8781559980984648679432) (lf 499765) (lf 499765)) (lf 8389369947) (lf 3440913) (lf 837769597188259894))) (node (node (node (lf 900812294115631236) (lf 7896017195049270280216) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8523341883) (lf 2048122) (lf 8523341883) (lf 8523341883)) (lf 1080994217999302828) (lf 3375457)) (node (node (lf 1261056277933662230) (lf 6715425585324827770924) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 12175328519691929477130) (lf 9002920943954426413126) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 1684415537855774774) (lf 900809545336029200)) (node (node (lf 127555698237576) (lf 7896161328929044070458) (lf 127555698237576) (lf 127555698237576)) (lf 103367511432038939215052822) (lf 1139548161054703804) (lf 1116985077504344104)) (node (node (lf 135802102669463) (lf 135249326424076) (lf 135802102669463) (lf 135802102669463)) (lf 17114587355) (lf 3440925) (lf 963872585778118714))) (node (node (node (lf 95118293082253) (lf 7379508363183486566428) (lf 95118293082253) (lf 95118293082253)) (node (lf 1441185969646010416) (lf 135255903092846) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 13577312605488510992464) (lf 3178861)) (node (node (lf 12550643867) (lf 9371783753541599313964) (lf 12550643867) (lf 12550643867)) (node (lf 129756332400842) (lf 9224471026222716846154) (lf 129756332400842) (lf 129756332400842)) (lf 13872496543863466033208) (lf 837759151089598488)) (node (node (lf 104465417232526) (lf 9002650693891923230728) (lf 104465417232526) (lf 104465417232526)) (lf 5973385289) (lf 140204578824415) (lf 981879287706239020)) (node (node (lf 8120639529) (lf 9076861010750892507148) (lf 8120639529) (lf 8120639529)) (lf 1597603) (lf 3195187) (lf 1144024267454660680))) (node (node (node (lf 10035389090457605750796) (lf 9371900838335818137628) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 179226167279687) (lf 129752707727386) (lf 179226167279687) (lf 179226167279687)) (lf 1085498367919390896) (lf 3375481)) (node (node (lf 10403111055) (lf 7379517383576880857140) (lf 10403111055) (lf 10403111055)) (lf 5436448785) (lf 1121531562716496056) (lf 819744752848519196)) (node (node (lf 11879702701) (lf 8559982879317617229832) (lf 11879702701) (lf 11879702701)) (lf 9150562459341049888920) (lf 3293443) (lf 1144009973803499566)) (node (node (lf 11585104751533025091610) (lf 8781541969884674048014) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 128108474212521) (lf 3293509) (lf 139648916504654)))) (node (node (node (node (lf 22541666230281) (lf 6862963493724590800912) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685107357) (lf 129752707727386) (lf 12685107357) (lf 12685107357)) (lf 68727060930637) (lf 3195219)) (node (node (lf 1237015) (lf 918826688195428392) (lf 1237015) (lf 1237015)) (node (lf 1044953874296258696) (lf 134155988795496) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 9298276040563618513108) (lf 3441023)) (node (node (lf 19730448424) (lf 7822257256844736544822) (lf 19730448424) (lf 19730448424)) (lf 16376332501) (lf 1144052310303523002) (lf 819747502097350696)) (node (node (lf 16376070325) (lf 9076842994153359736840) (lf 16376070325) (lf 16376070325)) (lf 6241820701) (lf 3211543) (lf 954863187500105782))) (node (node (node (lf 1812045835) (lf 7822320290746845429784) (lf 1812045835) (lf 1812045835)) (node (lf 12819325103) (lf 135253218738246) (lf 12819325103) (lf 12819325103)) (lf 69826572574767) (lf 3490145)) (node (node (lf 119307280507017) (lf 810742496161595436) (lf 119307280507017) (lf 119307280507017)) (node (lf 14631395522) (lf 8781695123058330501190) (lf 14631395522) (lf 14631395522)) (lf 140204444672215) (lf 963859940119330832)) (node (node (lf 7315234829) (lf 1080973869248528456) (lf 7315234829) (lf 7315234829)) (lf 135804653068439) (lf 2089087) (lf 810742501865848876)) (node (node (lf 1107989974287310998) (lf 111060070252556) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 2089183) (lf 3178789) (lf 1135009371618508858))) (node (node (node (lf 774704907479523460) (lf 9371756723147742019612) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1548473) (lf 108861718052886) (lf 1548473) (lf 1548473)) (lf 13577312604388730732592) (lf 3408241)) (node (node (lf 14698373275) (lf 8043681230626878980140) (lf 14698373275) (lf 14698373275)) (node (lf 61028197556295) (lf 9076870068527682142312) (lf 61028197556295) (lf 61028197556295)) (lf 136905775554777) (lf 89620398850072)) (node (node (lf 130854635823246) (lf 108860778528776) (lf 130854635823246) (lf 130854635823246)) (lf 5973286937) (lf 1148555360443678942) (lf 1144008874291871788)) (node (node (lf 12416639129) (lf 108861181181966) (lf 12416639129) (lf 12416639129)) (lf 16443613413) (lf 3522875) (lf 981896879892283468))) (node (node (node (lf 97316511015053) (lf 7895981175048344272936) (lf 97316511015053) (lf 97316511015053)) (node (lf 14362927298) (lf 9224263834251578359834) (lf 14362927298) (lf 14362927298)) (lf 16846332147) (lf 3473785)) (node (node (lf 14966546575) (lf 9371765743541136310324) (lf 14966546575) (lf 14966546575)) (lf 14027432137) (lf 68727731871803) (lf 918823944650850332)) (node (node (lf 11879686313) (lf 127552476479496) (lf 11879686313) (lf 11879686313)) (lf 8255135771) (lf 3449251) (lf 900827139937992756)) (node (node (lf 137451705696443) (lf 8781559984283183562766) (lf 137451705696443) (lf 137451705696443)) (lf 136904835670185) (lf 3260743) (lf 1117009266760155220)))) (node (node (node (node (lf 1188989886728896521) (lf 6715371531134182948888) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16980091061) (lf 137449289236506) (lf 16980091061) (lf 16980091061)) (lf 13429788193594314408012) (lf 3359063)) (node (node (lf 152837888065559) (lf 9371864816135868874792) (lf 152837888065559) (lf 152837888065559)) (node (lf 50033081294923) (lf 135255768875116) (lf 50033081294923) (lf 50033081294923)) (lf 9298262528114529304756) (lf 734170311808974864)) (node (node (lf 860201) (lf 918834384776822838) (lf 860201) (lf 860201)) (lf 16376332501) (lf 14020088513050675216444) (lf 918826693899681832)) (node (node (lf 3825655831) (lf 78074720927756) (lf 3825655831) (lf 3825655831)) (lf 1826911) (lf 3408153) (lf 1080963977066709046))) (node (node (node (lf 5033385995) (lf 9371900836136794882072) (lf 5033385995) (lf 5033385995)) (node (lf 1564855) (lf 135253487173706) (lf 1564855) (lf 1564855)) (lf 13503521126143666798638) (lf 3195235)) (node (node (lf 118757524684936) (lf 8855247897879028072492) (lf 118757524684936) (lf 118757524684936)) (node (lf 51132458688525) (lf 9076870049835984470086) (lf 51132458688525) (lf 51132458688525)) (lf 140204310192311) (lf 1134996725959720976)) (node (node (lf 103365905588364) (lf 76974940848136) (lf 103365905588364) (lf 103365905588364)) (lf 1108004270018969750) (lf 14093884496544902529118) (lf 900814494413422636)) (node (node (lf 3825655861) (lf 8781541968785162420236) (lf 3825655861) (lf 3825655861)) (lf 1827033) (lf 3162407) (lf 109962102161480))) (node (node (node (lf 1171471) (lf 7379535384781250838556) (lf 1171471) (lf 1171471)) (node (lf 1630403) (lf 137449020801046) (lf 1630403) (lf 1630403)) (lf 132507192074449) (lf 3506545)) (node (node (lf 1279072875734867994) (lf 8043699245025388494892) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 100949364644900102929465358) (lf 136905775325369) (lf 1080953530968047640)) (node (node (lf 3288719377) (lf 135249057988616) (lf 3288719377) (lf 3288719377)) (lf 16711885015) (lf 1148553160883421374) (lf 900815593925050414)) (node (node (lf 16711622837) (lf 84671925010446) (lf 16711622837) (lf 16711622837)) (lf 66528037642281) (lf 3440961) (lf 1144026466477916236))) (node (node (node (lf 114910844559503) (lf 7896017203845363302440) (lf 114910844559503) (lf 114910844559503)) (node (lf 57729259986953) (lf 130855172161606) (lf 57729259986953) (lf 57729259986953)) (lf 68727597867061) (lf 3219847)) (node (node (lf 14966841487) (lf 7822320306140008218676) (lf 14966841487) (lf 14966841487)) (lf 14027399313) (lf 67627146502203) (lf 954870333855924252)) (node (node (lf 16174686377) (lf 135249057988616) (lf 16174686377) (lf 16174686377)) (lf 138003407790235) (lf 3178761) (lf 954862087988478004)) (node (node (lf 4094124085) (lf 9076870019049658892302) (lf 4094124085) (lf 4094124085)) (lf 1117020815994978472) (lf 3457353) (lf 1080981569252753494))))) (node (node (node (node (node (lf 1335429) (lf 1080983768276009050) (lf 1335429) (lf 1335429)) (node (lf 4094074909) (lf 129752439291926) (lf 4094074909) (lf 4094074909)) (lf 7449960523) (lf 3375437)) (node (node (lf 792713258540826760) (lf 9371765736944066543656) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 128107668906183) (lf 129755928952906) (lf 128107668906183) (lf 128107668906183)) (lf 139104664576213) (lf 3416479)) (node (node (lf 3557138473) (lf 9371864822732938641460) (lf 3557138473) (lf 3557138473)) (lf 22683500628) (lf 140204713140411) (lf 1134996726765027356)) (node (node (lf 20535787572) (lf 9224263824355973709832) (lf 20535787572) (lf 20535787572)) (lf 137453651968154) (lf 3457291) (lf 1116991674574110772))) (node (node (node (lf 110512261243017) (lf 6862999526919656341528) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564735) (lf 1949806) (lf 1564735) (lf 1564735)) (lf 139104127393965) (lf 3490139)) (node (node (lf 963870386017198226) (lf 6641611587432091074604) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 50033081278475) (lf 135256305746036) (lf 50033081278475) (lf 50033081278475)) (lf 66528440148023) (lf 810737552788455440)) (node (node (lf 101166882300040) (lf 7896107285733515526202) (lf 101166882300040) (lf 101166882300040)) (lf 5839052823) (lf 139105067180221) (lf 963862690173468712)) (node (node (lf 7986405399) (lf 1146892) (lf 7986405399) (lf 7986405399)) (lf 8523604055) (lf 3277083) (lf 918836589504331834))) (node (node (node (lf 42333143965709) (lf 9371702679952213475356) (lf 42333143965709) (lf 42333143965709)) (node (lf 516145) (lf 130857722298476) (lf 516145) (lf 516145)) (lf 17047609518) (lf 3178857)) (node (node (lf 50031738724379) (lf 7822239236948668891180) (lf 50031738724379) (lf 50031738724379)) (node (lf 114912724082829) (lf 9224434997425697816650) (lf 114912724082829) (lf 114912724082829)) (lf 2039929) (lf 783715955561054232)) (node (node (lf 7449468943) (lf 78074452492296) (lf 7449468943) (lf 7449468943)) (lf 5973401673) (lf 140204578889967) (lf 954857689941966892)) (node (node (lf 3825639449) (lf 9076842996352382992396) (lf 3825639449) (lf 3825639449)) (lf 1990885) (lf 3326247) (lf 1117002669690388552))) (node (node (node (lf 9346855575561) (lf 9371864809538799108124) (lf 9346855575561) (lf 9346855575561)) (node (lf 21743960140) (lf 108861986488346) (lf 21743960140) (lf 21743960140)) (lf 132506789224625) (lf 3211639)) (node (node (lf 12617752730) (lf 9371900847131911159852) (lf 12617752730) (lf 12617752730)) (lf 7583965263) (lf 1121531563521933528) (lf 774708756574732316)) (node (node (lf 3288670225) (lf 9002686722688942260232) (lf 3288670225) (lf 3288670225)) (lf 16711885001) (lf 3252619) (lf 1080959579020197934)) (node (node (lf 1531963) (lf 135249460641806) (lf 1531963) (lf 1531963)) (lf 136905372803301) (lf 3178821) (lf 136350381572174)))) (node (node (node (node (lf 106663500726404) (lf 1135043456478969976) (lf 106663500726404) (lf 106663500726404)) (node (lf 8389107741) (lf 137449020801046) (lf 8389107741) (lf 8389107741)) (lf 68726792478797) (lf 3457359)) (node (node (lf 936845489248239752) (lf 7896107275837910876200) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1044953874766045382) (lf 137452510462026) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 136905641074869) (lf 3359103)) (node (node (lf 3691372585) (lf 8043744285419708792884) (lf 3691372585) (lf 3691372585)) (lf 729173) (lf 1144052860663513306) (lf 783718705078321192)) (node (node (lf 958517) (lf 8707908112678497615880) (lf 958517) (lf 958517)) (lf 6241869853) (lf 3457297) (lf 900819991971561526))) (node (node (node (lf 900812294652502148) (lf 9371756720948718764056) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4228309039) (lf 127556637229126) (lf 4228309039) (lf 4228309039)) (lf 1135037413527748780) (lf 3408225)) (node (node (lf 10330573028832560988168) (lf 6862999537914772619308) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12175328519692063694858) (lf 9076707920249398837318) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 140204444672243) (lf 918823943845543952)) (node (node (lf 1044936280432255112) (lf 8043735281518988918842) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 135804250415303) (lf 139105000128700) (lf 1134999476013858856)) (node (node (lf 135802505322647) (lf 9076473701182937939980) (lf 135802505322647) (lf 135802505322647)) (lf 1827035) (lf 3473693) (lf 981886984287633466))) (node (node (node (lf 112710479126669) (lf 7527082315773431414812) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564861) (lf 135256305746036) (lf 1564861) (lf 1564861)) (lf 13577312605488510992432) (lf 3244399)) (node (node (lf 14698127515) (lf 7527172396562072010796) (lf 14698127515) (lf 14698127515)) (node (lf 114362968260748) (lf 8781713156148537688168) (lf 114362968260748) (lf 114362968260748)) (lf 13872496543862660726840) (lf 878304192119652376)) (node (node (lf 130854635831471) (lf 82472499068936) (lf 130854635831471) (lf 130854635831471)) (lf 8120901717) (lf 140204578824383) (lf 1080958479508570156)) (node (node (lf 8120639513) (lf 9076870017950147264524) (lf 8120639513) (lf 8120639513)) (lf 133056209371298) (lf 3277107) (lf 112161125417036))) (node (node (node (lf 10035389090457605750792) (lf 6641602578033813061672) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 179226167328839) (lf 130852219371546) (lf 179226167328839) (lf 179226167328839)) (lf 1085498367650955440) (lf 3408249)) (node (node (lf 12819062935) (lf 7527091336166825705524) (lf 12819062935) (lf 12819062935)) (lf 7583965257) (lf 1121530463204868280) (lf 837759151358033948)) (node (node (lf 11879702697) (lf 9224065665972369047560) (lf 11879702697) (lf 11879702697)) (lf 1794139) (lf 3318163) (lf 819754099167117364)) (node (node (lf 138001394393243) (lf 9076689875064563744782) (lf 138001394393243) (lf 138001394393243)) (lf 136905372803273) (lf 3342661) (lf 963886879429279828)))) (node (node (node (node (lf 40133852274697) (lf 8043555114444149587984) (lf 40133852274697) (lf 40133852274697)) (node (lf 16980091067) (lf 130852219371546) (lf 16980091067) (lf 16980091067)) (lf 68727060930605) (lf 3277139)) (node (node (lf 47832447000599) (lf 7822338313941447966760) (lf 47832447000599) (lf 47832447000599)) (node (lf 8560262142083443769480) (lf 135255500439656) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9298276040563618513076) (lf 3473791)) (node (node (lf 19730448430) (lf 7527172402059630149686) (lf 19730448430) (lf 19730448430)) (lf 1769685) (lf 2072701) (lf 837761900606865448)) (node (node (lf 16376103093) (lf 9003074032256896827400) (lf 16376103093) (lf 16376103093)) (lf 8389369933) (lf 3277079) (lf 963870386754863158))) (node (node (node (lf 5033271307) (lf 9371846792941266337816) (lf 5033271307) (lf 5033271307)) (node (lf 1564859) (lf 127556905664586) (lf 1564859) (lf 1564859)) (lf 62129856700463) (lf 3514795)) (node (node (lf 119309428007063) (lf 7822230229749414133804) (lf 119309428007063) (lf 119309428007063)) (node (lf 1679437) (lf 9076843028238220197958) (lf 1679437) (lf 1679437)) (lf 140204444672183) (lf 981874338628845584)) (node (node (lf 11068532865974057410572) (lf 8043735291414593568844) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 1108007568621101254) (lf 69827243729007) (lf 878300894926897196)) (node (node (lf 135252279746710) (lf 129751768203276) (lf 135252279746710) (lf 135252279746710)) (lf 778333) (lf 3260709) (lf 1144016570873266234))) (node (node (node (lf 918820095555379332) (lf 7379517370382741323804) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1548465) (lf 111060741341206) (lf 1548465) (lf 1548465)) (lf 132507192107241) (lf 3441009)) (node (node (lf 981886983818403986) (lf 9371846803936382615596) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 43435743043599) (lf 9076897092324469669996) (lf 43435743043599) (lf 43435743043599)) (lf 136905775554745) (lf 954852741401444376)) (node (node (lf 1450033) (lf 127552476479496) (lf 1450033) (lf 1450033)) (lf 8120901657) (lf 1148555360443678910) (lf 810743601377476654)) (node (node (lf 16711622839) (lf 130851414065166) (lf 16711622839) (lf 16711622839)) (lf 134156258181349) (lf 3350935) (lf 1080976071694614604))) (node (node (node (lf 114908697059469) (lf 9371720700947792756776) (lf 114908697059469) (lf 114908697059469)) (node (lf 1646665) (lf 111063962566726) (lf 1646665) (lf 1646665)) (lf 16846348531) (lf 3506553)) (node (node (lf 14966841499) (lf 7379535397975390371892) (lf 14966841499) (lf 14966841499)) (lf 16174948557) (lf 69827243630683) (lf 89620667285532)) (node (node (lf 11879686289) (lf 129751499767816) (lf 11879686289) (lf 11879686289)) (lf 67626072629275) (lf 3482023) (lf 918833290969448500)) (node (node (lf 137451571470490) (lf 8781695092272004923406) (lf 137451571470490) (lf 137451571470490)) (lf 1117024664621449416) (lf 3293511) (lf 1135023665269669972)))) (node (node (node (node (lf 1188989886728962057) (lf 7822176175558769311768) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12684992669) (lf 1622086) (lf 12684992669) (lf 12684992669)) (lf 139104396091621) (lf 3424599)) (node (node (lf 10268893331) (lf 7896161319033439420456) (lf 10268893331) (lf 10268893331)) (node (lf 58829979623499) (lf 137454792163436) (lf 58829979623499) (lf 58829979623499)) (lf 9298276040562678857908) (lf 734172510832263184)) (node (node (lf 7046766601) (lf 7822338321638029361206) (lf 7046766601) (lf 7046766601)) (lf 1761367) (lf 14020088513050138345532) (lf 918841537642201128)) (node (node (lf 516151) (lf 8707502790911056789516) (lf 516151) (lf 516151)) (lf 6376087639) (lf 3424537) (lf 1116992774085738550))) (node (node (node (lf 9814001127880497659915) (lf 9298122867041077215256) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 17114325175) (lf 129757942218856) (lf 17114325175) (lf 17114325175)) (lf 140203907735727) (lf 3228003)) (node (node (lf 118759605084310) (lf 9150395803058917769260) (lf 118759605084310) (lf 118759605084310)) (node (lf 59928551710733) (lf 9076897071433748742214) (lf 59928551710733) (lf 59928551710733)) (lf 1144050661371822294) (lf 1144003925214478352)) (node (node (lf 129754989985965) (lf 76974940848136) (lf 129754989985965) (lf 129754989985965)) (lf 9076798002144061472918) (lf 14093884496544902529086) (lf 900827139401121836)) (node (node (lf 3825655849) (lf 9076689873965052117004) (lf 3825655849) (lf 3825655849)) (lf 1827025) (lf 3211559) (lf 954873083104755784))) (node (node (node (lf 43433863553039) (lf 7822257242551085383708) (lf 43433863553039) (lf 43433863553039)) (node (lf 1663171) (lf 8560181045397803286550) (lf 1663171) (lf 1663171)) (lf 132507191877809) (lf 3539313)) (node (node (lf 10478164998020038606860) (lf 981879282807193644) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 100949364644900102929432590) (lf 136905641238745) (lf 1116982327987077144)) (node (node (lf 7583703087) (lf 137448081276936) (lf 7583703087) (lf 7583703087)) (lf 14564384921) (lf 3162371) (lf 918829992434565166)) (node (node (lf 12416524441) (lf 108861181181966) (lf 12416524441) (lf 12416524441)) (lf 62129453998121) (lf 3473729) (lf 116559171977294))) (node (node (node (lf 97316510998665) (lf 8043591156435308150824) (lf 97316510998665) (lf 97316510998665)) (node (lf 7047028745) (lf 134153707094086) (lf 7047028745) (lf 7047028745)) (lf 66528305913909) (lf 3277179)) (node (node (lf 122056126677134) (lf 7896107282434980642868) (lf 122056126677134) (lf 122056126677134)) (lf 16174948497) (lf 13946297033705294348346) (lf 963859940924637212)) (node (node (lf 16174686353) (lf 137448081276936) (lf 16174686353) (lf 16174686353)) (lf 137453853434058) (lf 3211529) (lf 954870335466537012)) (node (node (lf 4094124077) (lf 84672461881366) (lf 4094124077) (lf 4094124077)) (lf 7449976939) (lf 3539273) (lf 1117010366271782998))))) (node (node (node (node (node (lf 1597573) (lf 1117024659922944112) (lf 1597573) (lf 1597573)) (node (lf 8389107765) (lf 130851950936086) (lf 8389107765) (lf 8389107765)) (lf 8255266891) (lf 3457357)) (node (node (lf 936828446616682632) (lf 7896044225443127574568) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 128106595147913) (lf 130855440597066) (lf 128106595147913) (lf 128106595147913)) (lf 139104933028069) (lf 3473789)) (node (node (lf 19596148776) (lf 7896161325630509187124) (lf 19596148776) (lf 19596148776)) (lf 22683533396) (lf 139105067229403) (lf 1135014318951071772)) (node (node (lf 20535787574) (lf 8560199052099731406856) (lf 20535787574) (lf 20535787574)) (lf 6241869909) (lf 3375377) (lf 1135006073083625524))) (node (node (node (lf 756688309946753156) (lf 7379508360984463310872) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 4228341815) (lf 1998964) (lf 4228341815) (lf 4228341815)) (lf 1135039063399366860) (lf 3539291)) (node (node (lf 1253401) (lf 7379481350381815316524) (lf 1253401) (lf 1253401)) (node (lf 58829174300683) (lf 137455463252086) (lf 58829174300683) (lf 58829174300683)) (lf 69826975031351) (lf 819744752043212816)) (node (node (lf 127555698294953) (lf 7896125300132025040954) (lf 127555698294953) (lf 127555698294953)) (lf 7986667543) (lf 139104664527037) (lf 981877088682983464)) (node (node (lf 4228309015) (lf 130851279847436) (lf 4228309015) (lf 4228309015)) (lf 8523604047) (lf 3375389) (lf 102265520767034))) (node (node (node (lf 42334217707533) (lf 6641602571436743295004) (lf 42334217707533) (lf 42334217707533)) (node (lf 499761) (lf 134156257230956) (lf 499761) (lf 499761)) (lf 1974385) (lf 3211625)) (node (node (lf 50031738707979) (lf 9371765739143089799212) (lf 50031738707979) (lf 50031738707979)) (node (lf 130305886871693) (lf 9003083075740035301450) (lf 130305886871693) (lf 130305886871693)) (lf 66528306077785) (lf 810737553325326360)) (node (node (lf 131403519221903) (lf 7305550239107557474312) (lf 131403519221903) (lf 131403519221903)) (lf 8120901719) (lf 140204578889951) (lf 954870334929666092)) (node (node (lf 8120639541) (lf 8781713105571002810380) (lf 8120639541) (lf 8120639541)) (lf 1876131) (lf 3391789) (lf 1135017068199903304))) (node (node (node (lf 44531361882121) (lf 8043735265026314502172) (lf 44531361882121) (lf 44531361882121)) (node (lf 47834058006599) (lf 111061009776666) (lf 47834058006599) (lf 47834058006599)) (lf 1085498367919587536) (lf 3252619)) (node (node (lf 103364630364300) (lf 8043744281021662281772) (lf 103364630364300) (lf 103364630364300)) (lf 5436465169) (lf 1121531563521933496) (lf 783715955829489692)) (node (node (lf 7583703081) (lf 9076473698983914684424) (lf 7583703081) (lf 7583703081)) (lf 14564270233) (lf 3260675) (lf 1116988376039227438)) (node (node (lf 8254890043) (lf 137448483930126) (lf 8254890043) (lf 8254890043)) (lf 132506789388457) (lf 3195205) (lf 138549404860494)))) (node (node (node (node (lf 9463472261) (lf 1144050655733727352) (lf 9463472261) (lf 9463472261)) (node (lf 12685107381) (lf 1261594) (lf 12685107381) (lf 12685107381)) (lf 68726792478765) (lf 3490127)) (node (node (lf 10403111059) (lf 8043681228427855724584) (lf 10403111059) (lf 10403111059)) (node (lf 972891882211819656) (lf 129757942218856) (lf 972891882211819656) (lf 972891882211819656)) (lf 139104664461525) (lf 3383707)) (node (node (lf 161631833538600) (lf 7379535399074901999670) (lf 161631833538600) (lf 161631833538600)) (lf 761941) (lf 1144052860663513274) (lf 878297596123529256)) (node (node (lf 12617973941) (lf 8781695088973470040072) (lf 12617973941) (lf 12617973941)) (lf 6241820749) (lf 3490065) (lf 918834390481076278))) (node (node (node (lf 900812294652559497) (lf 7822257240352062128152) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8523341879) (lf 130855172161606) (lf 8523341879) (lf 8523341879)) (lf 1957999) (lf 3440993)) (node (node (lf 1261056277933662216) (lf 7379508371979579588652) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 13691871426) (lf 9224281872839343685702) (lf 13691871426) (lf 13691871426)) (lf 136905775538391) (lf 89619861979152)) (node (node (lf 1417261) (lf 8855355999663247949896) (lf 1417261) (lf 1417261)) (lf 135804250415255) (lf 139105000063164) (lf 1144006675268616232)) (node (node (lf 104465954168982) (lf 84671790792716) (lf 104465954168982) (lf 104465954168982)) (lf 17114587351) (lf 3490077) (lf 1080966176089964602))) (node (node (node (lf 112711552868493) (lf 7822230220953321111580) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564857) (lf 137455329034356) (lf 1564857) (lf 1564857)) (lf 13577312605488510795824) (lf 3285391)) (node (node (lf 120409073885339) (lf 7822320301741961707564) (lf 120409073885339) (lf 120409073885339)) (node (lf 1062963875027697804) (lf 9076861061328427384936) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 13872496542763149099064) (lf 900809545872900120)) (node (node (lf 130853696299150) (lf 84671522357256) (lf 130853696299150) (lf 130853696299150)) (lf 5973385241) (lf 140204310388959) (lf 1116987276527599660)) (node (node (lf 12416639157) (lf 9076897039547911536652) (lf 12416639157) (lf 12416639157)) (lf 15906709733) (lf 3309875) (lf 954875282128011340))) (node (node (node (lf 10035389090457605734408) (lf 6715389554328785485864) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 117661167575234) (lf 137449289236506) (lf 117661167575234) (lf 117661167575234)) (lf 1085497268139327664) (lf 3424633)) (node (node (lf 14966546583) (lf 7822239241346715402292) (lf 14966546583) (lf 14966546583)) (lf 5436416017) (lf 2056315) (lf 900809546141335580)) (node (node (lf 11879702673) (lf 108860778528776) (lf 11879702673) (lf 11879702673)) (lf 8255135819) (lf 3326211) (lf 837768497676632116)) (node (node (lf 138001528610971) (lf 8560199055398266290190) (lf 138001528610971) (lf 138001528610971)) (lf 136905372803241) (lf 3162439) (lf 981901277938794580)))) (node (node (node (node (lf 40134926016521) (lf 7526974227183351070744) (lf 40134926016521) (lf 40134926016521)) (node (lf 12685058221) (lf 134150754304026) (lf 12685058221) (lf 12685058221)) (lf 62129722466349) (lf 3293523)) (node (node (lf 152835740336151) (lf 7896125290236420390952) (lf 152835740336151) (lf 152835740336151)) (node (lf 1044953874766045320) (lf 137454523727976) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 9298276040563618382004) (lf 3506559)) (node (node (lf 1384489) (lf 7896107283534492270646) (lf 1384489) (lf 1384489)) (lf 16376332501) (lf 14020088513050675347548) (lf 900812295390167080)) (node (node (lf 1499191) (lf 9003083039456151584776) (lf 1499191) (lf 1499191)) (lf 6241755165) (lf 3293463) (lf 963877534855512118))) (node (node (node (lf 1812062219) (lf 918817892102406168) (lf 1812062219) (lf 1812062219)) (node (lf 17114325179) (lf 130855440597066) (lf 17114325179) (lf 17114325179)) (lf 61030076637231) (lf 3539297)) (node (node (lf 119309428007049) (lf 7896017206044386557996) (lf 119309428007049) (lf 119309428007049)) (node (lf 7315497035) (lf 9224434995226674561094) (lf 7315497035) (lf 7315497035)) (lf 136905775308983) (lf 1080953530431176720)) (node (node (lf 130304007577741) (lf 9298113888429124780108) (lf 130304007577741) (lf 130304007577741)) (lf 999917878962077846) (lf 69827243728991) (lf 819749701120606252)) (node (node (lf 135252682399894) (lf 130851279847436) (lf 135252682399894) (lf 135252682399894)) (lf 761937) (lf 3309861) (lf 918844286085726280))) (node (node (node (lf 918828891648401540) (lf 7527091322972686172188) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1515697) (lf 130851950936086) (lf 1515697) (lf 1515697)) (lf 132507192107217) (lf 3457393)) (node (node (lf 1279055281468424204) (lf 7822338316140471222316) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 61028197556239) (lf 136905775456473) (lf 963859940656201752)) (node (node (lf 3288719405) (lf 129751499767816) (lf 3288719405) (lf 3288719405)) (lf 14564384981) (lf 1148555360443547838) (lf 819750800632234030)) (node (node (lf 12416622761) (lf 134149948997646) (lf 12416622761) (lf 12416622761)) (lf 1908841) (lf 3375425) (lf 1117004868713644108))) (node (node (node (lf 97316511015049) (lf 7379508369780556333096) (lf 97316511015049) (lf 97316511015049)) (node (lf 7047028807) (lf 127556637229126) (lf 7047028807) (lf 7047028807)) (lf 2007157) (lf 3539321)) (node (node (lf 12819030159) (lf 7896044232040197341236) (lf 12819030159) (lf 12819030159)) (lf 14027432081) (lf 69827243630651) (lf 107212853329948)) (node (node (lf 16174686381) (lf 130851011411976) (lf 16174686381) (lf 16174686381)) (lf 104576584825608357357895706) (lf 3514795) (lf 918841538447507508)) (node (node (lf 137451705688218) (lf 8781713106670514438158) (lf 137451705688218) (lf 137451705688218)) (lf 1117024664621449384) (lf 3342663) (lf 1135023667417153620)))) (node (node (node (node (lf 92919001391241) (lf 6641602569237720039448) (lf 92919001391241) (lf 92919001391241)) (node (lf 16980091053) (lf 1654858) (lf 16980091053) (lf 16980091053)) (lf 139104396091597) (lf 3539287)) (node (node (lf 12282175639) (lf 8043735271623384268840) (lf 12282175639) (lf 12282175639)) (node (lf 50032947060747) (lf 134156391448686) (lf 50032947060747) (lf 50032947060747)) (lf 2023543) (lf 756694357259911184)) (node (node (lf 7046766601) (lf 7896125297933001785398) (lf 7046766601) (lf 7046766601)) (lf 5973401671) (lf 14020088509751603462204) (lf 92369916117032)) (node (node (lf 4228309015) (lf 8781289767206029213708) (lf 4228309015) (lf 4228309015)) (lf 6376087631) (lf 3473689) (lf 1135007172595253302))) (node (node (node (lf 1155085) (lf 7379454319987958022172) (lf 1155085) (lf 1155085)) (node (lf 1564847) (lf 130857453863016) (lf 1564847) (lf 1564847)) (lf 17047617775) (lf 3260771)) (node (node (lf 972878684850667656) (lf 9297969755648862617644) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 7315496973) (lf 9224471024023693590598) (lf 7315496973) (lf 7315496973)) (lf 1144050661371822262) (lf 734172511369134104)) (node (node (lf 129754184654988) (lf 8559919828922833928200) (lf 129754184654988) (lf 129754184654988)) (lf 1108007568553853078) (lf 14093884496544902398014) (lf 918828892922937388)) (node (node (lf 3825655833) (lf 9076707888363561631756) (lf 3825655833) (lf 3825655833)) (lf 1777873) (lf 3227943) (lf 963880282359513160))) (node (node (node (lf 11745239183) (lf 7822338307344378200092) (lf 11745239183) (lf 11745239183)) (node (lf 5704884297) (lf 9076689879462610255894) (lf 5704884297) (lf 5704884297)) (lf 132507057856721) (lf 3178869)) (node (node (lf 1279072875734867980) (lf 7896161321232462676012) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1712209) (lf 136905641238713) (lf 1134996726496591896)) (node (node (lf 3288703017) (lf 82472499068936) (lf 3288703017) (lf 3288703017)) (lf 14564368585) (lf 3187075) (lf 95668451000366)) (node (node (lf 16711622825) (lf 111060204470286) (lf 16711622825) (lf 16711622825)) (lf 66527500509225) (lf 3506497) (lf 117658683621454))) (node (node (node (lf 114908697043081) (lf 9371756729744811786280) (lf 114908697043081) (lf 114908697043081)) (node (lf 99135754527527676485877768) (lf 135253218738246) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 68727329169461) (lf 3342715)) (node (node (lf 122058542629014) (lf 9371846808334429126708) (lf 122058542629014) (lf 122058542629014)) (lf 1080978823225868432) (lf 13946306040904549089338) (lf 963877533110681628)) (node (node (lf 8855234388183685070992) (lf 8560181037701221892104) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 122060489179290) (lf 3293449) (lf 963869287243235380)) (node (node (lf 4094124061) (lf 1228822) (lf 4094124061) (lf 4094124061)) (lf 8255283307) (lf 3162443) (lf 1135024764781297750))))))
set_option maxRecDepth 524288 in
private def p27345 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x92a30bc2dd0c2e11425f9c31109012fc60d1818297df045c0884bed85ea11ba5f5c36301792fa60bb846a97970c9c5e54be7864609aa591cb230a81193e347864e97cb110c5f1c17d00c12f861828bdf84ea0c741374bdd8a22143c11e8ba697b7003c0164bd7843614c25a1cbd700a90a061408270836f09845a18106836b06dc12781b497b309dc1304bd7843a04f25eac31d04d52f4e1fc83f503be13a25e8c07300a52f3e57282608abf157c1304bcd8be209aa5bfc47316fd2ece0d28bb2979706a404d4bc983f617825e3c16f02992f160e685e0978704640834bc18b26026a5dfcaf706112ef62b98692977718343154bb995b609aa5dbc35b09d12ed61b68308976706340c146798cf215025d8c1ef170d198633083c2975f15ac2e78182975b195c22841ef83da07ba5c3c4730a2614442a6852304b12dc617b808a83df07bc12c4b6f8a020f32593c22101d12c5e33686830a352bae08f81068d1f0c741394685843e14c233dc18315d6042a254c63b0cca12a233cc5770d2d106e28a8447083519c615b82648cc32be4182465f860a2bf41324659856e0982327c3710611191e32b862a8c8b08bc593464182ce2dc2247c2ef091d18d61a78b868c530e4c5b7462583ae2c5a2f1c1d1035d174e2f185d28b63178c2d8460f8c6a18922eac6350c1d00062ea80008ba317542e845998baa16622c0c5d50b01165e31485968aff18a42bf456f8cb215ba306c6590c19181e32c86068c3b19c430e45f98ce217e2311c6850c4500f6347803c8c431a3c31046378c9e19822d2c64f0b4918c633d86468afb19ec2be462f8cf2197a316c6790c890f0e32083c2877318dc1dc462b8c620ee22efc62f0771177631683b88b0b18ac1dc424b8bbe092a2c1c5dd049500f62c1803c8adf161401e40018ade0002229c2ed08a52e7e1d88b9e971b081c5c64b95871a2e52337c2f305990abe12e82ae84e3096c13842b384ba0aca158c25d0561178612583b90cde17822ebc5d704952eae12585e30bc124c6038805682a7101c1ff8a84829f053c12881528cd3193c334467d8c9e19f2333c3fd15d91936333864c925f16f408946438c860f0a466c931119a1054497448f802a05840218b66890b121424783cc88a7059c1ee8452975308640744ba78756156a5d2c3af06690a4e17e817d01150a4614883bf05252e8e110852e97430bcc1e04b9f8142040a5cec2fb01112e6e0ae844e9733083428e4b9787da0fbc0154b9583fe031406d4b93808a2e461cb80de971f082402180de971b0e4423f851e971707341aa858d877216340554b8986ba02f22fec5c5022516462c885e30bf92e1e1c98b56970b196c2c7c6350b1d2e0e0b482f100d52e062388b7f87a20f325adc39916b62dd428f4b7d862a124a5bdc1cd06aa02ac5af84ce96f30e64106851f16ef036c5bac6890b5f18d42d74b7388e20f325b8c3db0396198c2294b6f869a07345b6c0af16d716a406d4b45841a0e6428d8b450995176e12580ad0bb61676338859c96d3176c1254b3b9676092a5b3c0af00de2d962ce86710b152d8e58980dc96c3073426580af16bf19d42d0c6350b412d760ae845296b7083406f4b4988f62d225acc3b90b1b1674338862e8aeb15d42c64b57815e2d562d480de96a712ac2e586658cf619925a8c3f5024d2b6e56d83c2969f06745844b4d8bca099231cc639078516a62d486850b35195e2ba86568bf719cc24ec6590bf5125e24e83c5092d2d2e0b482f108a52d26103851e968f08341cc84cf0a3e2d1633686838d0a1a0a5a1c5b70bd718a42f545a3885e05422bcc5790b45185613085e58786179433c86388b9b0c242b3c0010c2a193c2b3457b8cf215ea2e2c5c50b9a09aa5a0c38d073a2ce259fc17302492cf612584cd167715cc2ed427384b609ca59ccb1301bd1a361dc8543164218aa340c68d0d1e1a0259bc257166b093c0a54b3388e60f32598c35f062d2cbe17c846e8bb317641254b239646092a596c25b00192cae59085a6965311d425e466f8af218da2b9c5730cdd2c4e1dc85a90d0a18b2319cb1301ad171e34285c68aef15dc31983b8964f06ec2538b258496150c591c5d716431a3c34645938cf6164a58fc36509d52c7623a83cc9637085c0c84b19879e0f3258bc21702e6096258ac2f3052d2c4e2d7824b0aee177a588c23103e12c3e1d2854284df096c1374b0d874e150a585c6850b512c2622886638496195c32c85dc8c371a3c30d46178ca2182634786088adb185c240856d0cc5192e33c864a960f16f4088463b8c760f0a04bc0970beb17042cac64f0b2917c631485f48ae315c42e245cd8ae217da2b1c5630be209b22b4c5cd0ad22c162b38000960709b4580c3090be219ec3094aff84ca157e2f2855f0abb157400045b98ae216e257ecae50c212bee0d1832315e92be631486168c7f0f0c183863f15ef193c30a45bd878616f433d863a95eb0c240c38af38c2e18a42e74af18236044a574c3c315d2061a577c1a3030d2bb631f83c295d717242d9c6790b652ba631f8ae78c9e17322b2c07100c10ab62b282ac8c030adc15545658aca1802572c6790bc92b7656e85bc95c70f0c320856b8ada15ac0004ae184da2b7e2f88add8ac615862b0800095b718ec31ec67b0be115962b2863d07852b6633d85bc95af0bb40b383dd08a1) (q (ReplayFast.packedGroup 6 0x17ac57c826397c2098a698c01b19f60f822f2c4010bc934be0bb817d00ad34b61598d2b87520e025b8c05316e20162207c21702790c6e1ab831a881b083c0c842a185421034207430595e60c122fbc5f704d534a6144802a9a4f0b2c02c4d25858a0f02691c24f0205348610980e49a3f0efc18d4d1d847e111268dc055043a015a68cc23f020527e60c689f89a2f09042ac4139827204dc12c43078bd62be4158c26505620c1a155c371055518460c683050ada18442d98ae5021610641324d15850609c2689c5b7021130f61b084e4985f00ec0004bb5875610fa5d0c2b317420aba5a6caf90c6f2ed4159430384ca17a457b8c49060516d65a68c3d0c7d0a1e143826e853f099414f8306890306346174411834230a2207c2650bda17a42dc8637081e042a150caed0c862d3431b85b909021064085429d853a0a8466a440d882210340858bf30c6e16d2688c401056e2d32687c1e906e62bd2608c18d182134361928cfe982307a41b98c109a1705c40a54d0987760e02683c2af05660ad41b68c7299230abc64882b285630db415a82b099ff0c143088ae5188e0992648c36d056a324263ecc7d04e52d8e1cb8b6293eb089c4fa4cc985c63322247c353091d2d6e1068b5a99f705a467f49ef82ba27ba632c1c518c9318e1058c62987f003c61f4cf1891633ea673c35519e132be1788ce682570e6465741298256095c0944ca186aa3282630c1d318c131b623a8c6c97330e645cc45e38472178a665c23b199532ee1218cba993f090c64f4c5383c2314a62dc2fd18b5315e0f08c56991f08dc6474d0583ba02f2681c45507ed275e0c689d69a03094412b81ae99ff0bc40358b8519cd33f61a883d9099933ee10d852c99f305ac0a54509842a14242964cf782ba11424fac1fb0376160a4f7c43508a127a64f489f505a627ba67ac16d0472052a679c25704aa063a678c1cd099933be0fe8161175504b6008812c99db0fc409645db86aa07342ed4ceb883a0f32323c2f10c8e2d2a2b6c18d0ada0c12674c5d30d15339e0b4844e99cb2dd406e4bc586aa2f12671c535095530ee61d806e919300544644ce187a213441fa4cdf87a213441fb4b3d839a0d5459e4cdd88022b8a58bcb17099d333666684e8996332c40574cdb85660b2a615c1cd06aa30ac2664cd98aea160a66bc0010bee09a264cc27104e609d418e8c9899ab159c1834cd387520cda5dcc277177133461b180c0999f03340734ccd96fe155a665c0a3076203fa664c34507460ee25edc08917b6022a663c1750119331601b8000855b101401c82ac881f103c2404cc3842e063a611c4711845330610f816b027532fe23985210a210ab616b82ac997b04fc39f4cbb8766155a2b1c5630c2532e62a2843e996f0c5424d4cb584ea045c1fd4cb389a21252658c59d16d132be106851a995b08a412545698ad2061a1e2c3c5042e086c2164cab87520dfa654c373061105061438270827f04fc12a8140994f00b4013835905f60f02652c16905e211425b2c23f076610f42ad433f839a0d540568b6500d90cee19f83bb0675328e1ac8334994307342654c9f8766040a64ec373060d326e1af835704dd32661828afd04c506ce05181b2992f320c23682fd0055325619283049927090c1d98100981309e46044c91862231ca647c3ab0a16155a646c23d0aad322e21f8c89888a321e0b8846e974309c413983a91741300e1d88c02990b0bec14b4c8385f211b2640c4bf09860d6c2764c7f84ee098a63ec2af04e22e861ac8ba098f708ec05183b1020531e61d9844498ef05cc108825898e731cc1324c75856a0992639cafd060d2c0e1928b0298e30bd42364c6f876203f2636c545097931ae001863d0afa2b64135801d02260c740538197014931a611a83ad01a603fa21bc5e70bd618f456c83c304d210dc0884add83422b72498c071001e24c402a821d01c9317e20a8c5e98cf0d6c2754c65869202aa631c3990092106406e8b750a39318604f80bc98bf058c22744bb875e08f425d855698bb0da40f080c098b705f40464c5986b20d9c0524c5786d202f262ac5a90155314e1b484ec98a30f1c1fb4c4f88aa0fd42458428989b090421f41f788aa110a0fac05900aa05d4045419583ea09340fb4193832a094c0c94c4b801e02cc61f4c4986da0aca623c2b5055d00c6018856a981b30342284c458e5a1ca420a870a98872c842a04c4187921434069850e987f01c40144c3d853e2b8a61dc5750b5930e60e68355099a30de2288c358cae19ca619c451170a01b2618c329035217f2617c1a1030524c600789308b23164413f4c2d86e20c1a615c5730bbd30a65768ae703052d9e00a8b6687d7009c1f58028984f06942544c258cd62c8429f4b63841201245b14c1198220612611c3d3079913fe33e84fe984305140884bdf95f217ac1888c2117be098a610c3110605307e394872f08661c3260ec0d306fd306e3b584310ec9306634185dc982f2d2c5c28b82982b06845744c1380c2040a608caf3060d303e56c811295bb2b740894c0d8cae1a525e6c31d1799302e16382ae981309a4603cbcf0bdd185613b8614980b18ac2ef85750b3a01b412480ae980708fc0804c0183a606c25ffcaf90611176634185d897fb01740364bfb8346044a5fcc23503e12fde10781f097eb06940c345d58baa) (ReplayFast.packedGroup 6 0x34261b88a8c98eb100c53d4aaf86e62aba5f8cd0906292f7e290842695fb09445d34af3831e076c249464f83a206c22ccc2430ab5165e2cb8bca860b193c579830501222bf451385991a22101c515464f95e62bf401b809106e2193c2038a2b1a22289c0c68bdf0b9e2fc25d9cc7508590c161938311060a2eca698c02d005205e40934d25864e06945824669880619a2688c00b00122cca580c521160232fa64cc52109352bce64c8a2895df07a464e8af315dd193e1e18af90c9d33a60638ae299c7054c54e4cc583d22a7264cc0090122002c1e684711a7e326230dc61b065530461888c10991305d42074c879676132a604c315179d2ffe1b68bfe960b30245824c7f81862f022ccc6430b322f2a63ec30909f212aa064c0c9160930b6249821b031d303e2bc86989813165404d466995da19a46714c0788e22f3a5ecc3f3163d2f3e2688498978334b41394bbf89a212f25a6c31509312c0628682370ab516f60ed8c6685571004546429f8a2a062424d409180062874048803715fa00ec2de8afd053e100415b82aa95fb2e8450f45bd862216f256fc1a1175d2a0e02982d08ad306842b445fb899a17ec13f4a3d85920f02501c03b151110162028a848bff00ec54245a58802280a14fca2307a6289a048c0910b4a0c442ff829f147917fe2d2831115be02422d2ca83079e0f4c04885a50bfe0a7c2e182c7152516962d289fd02362b7256fcadf15fd0a7e2f58af9053d2b7e000829d0c852b1e128813c880b101454c4a838b4a288a50ac33104e517fe2d28a2307a634fa183c307147916f600082628b4b024420085bd0122285418886710bd628f2064c5a501910aae15582710bfe09d45e74a778296110a131c6190bda098a51ec5cf0901286e0f48a80942f29f41e88a768123287c0498091142e0acc1bc8c7c942f000c50e4a1594420f445134a13850a0cb4137460180760dc42008600855700ec1554a1186fe144a506c23501fd0a9619282a4940b2b1c1e88ac0854b0f0c2f88af904da0c241528ae2806f00dc4ff4437886e061a501c3fd150d0fae06183ea92af339c498cb5f0159157e2b98ce681a333a40f540039262280c00180d10006288c4ff83d3011e289c507855f15fa255a501c93114420f3c5114995950a0f3c54140d184ee0c94068899505522ee24fec9fd07a60f3c52049fd977e291a4cacadf1a75255e1888c2c8007000c50f493192ae0a8449849578006185450f49318006199c6888a2107a234fa30ac401056e1852333ca8307a22a2231bc0330001102e2bc868a8007000c205457d831a289a001c003134a00cc00085e914420f3c1e88a230542289a2afc31118fd102e20583d3006e18dc4ff440b88160f442af857d142d157e047855f0c6f34fc686455f8abe2822205c2af1442283c15a808f081627fa2f3cc0f0bcd18c61bd82b28b7b16f416345f3839e063a2f4c5ed188e2f622e5c3230346044c5a685c2858f046c16344379782172a1eac07100a50c0e13b8d3b0be62bdc1928636813b0c445204037811e283a001c2af0006027401b83d4858f0684089403786060b1c15a8437006e00042f68265062200dc0008619058e2b8c31b831d0646291c1fe83ff1a4a292221bc4370abe023c2bec2a11425157e1508a04886f28240478a1686070ad41928d3f0605102e13b8c071a75027604e827713290fae04980908133026404d81bf015d0b1630c863684d307fc31a41b7834617f204ec003013a0b1416382b504c2157c2f385eb006e18f41e18d3b04d60c8c0db83ff1426023c50241b7856606dc4fe837b141906de0478a1b1912286204ec3d1013a000a068c325160234ea04ec2b5013a09dc16382b306da034458182d9147d034651e8a3f07fa190c6628a03011e284204ec2610abe179c01b863d1a7609a416c8a07011e2852001c2af13a20fac1e880030566034413a809d0af903461e882c7056a09842f583c301a228f4130811b086e2a62068c2b507a20ff451f811b04c2179c318840b036d02762b28c3f01a208fc1d6809d01fd15f613c827712a9000e16282c7007e000c33382b504c2179c2f48af70bda16e4318857d15ca0acc1b6842f0c720c24191895712622efc08f8d30977f0f4451e4931926226561e88a2092af255c1ff897d191225ea333c27904ee0f444aa43eb855e0b1c15a83eb07aa321c1598c9106da302433382610bd60f0c52483fd148d199e13c8267132a265c5df86669813302469ec97512b20a86188818d0541321e16382b51922321c13c82610bce17ac31e826b063a0c8c1e18a4707fe34965268a4f19720f946364c8799222562001c07107a20b141638003056615941d680d1190e051c6928d3d070210fc62580b30a060d7c1b28027092e075c0934611862218426a3cbc10c2524c608f8d4687d70fac06882b288230ff420843eb93a20fac048467f8ba219fa1f5c07112620f5404e800307d5351e575840b88160f826a2c27904d1350e1888cd586e200ec66a4d059a0a00aa69ec3ad1a7935061b984030c7d32261e983d10a8a322465c426d864a09b21eac2c707a932561888a308ac70c942b18c949a7f0c445134d3d8aca08fc07f45678ace3252083c2770b662b94316810717b2105c1f04d3b864a09aa69cc175027934de05c80bd06ce00aa69ac357062934ce072805297c3))) (q (ReplayFast.packedGroup 6 0x13042ab46618a0a155a32fc505197519660ec80bc8c8b0e94278853f0d02146a2c8c351002e0f7c2c8806c8c7f18fc5578a708c7f0dc41b78a728c470a6c1c485dd0c460dda13fc26704fd0b7613382dc8c5f1b2c366800c8c4f087409d461985ee0b32309c1750275184617b804d059d165e17e85968c0708640c74601843a09640b98175004d06de19181b68bdb0eac1e045e581060484144802e86770cec19c835904e1070e0fd81c28b9f0bf423641c38386175a2e6c25501c9172607480d48b2f05f40444595847205c412c459386ca1392048c3cf012115b61ab856987520f022b3c2710669158e3ec8cbd082a1f522b0c3fb0aa30fd40bd812489fb13841b484f7814a10de11d81b08823083c2f943fd846a07ca1f5c3c703ae076c1fd43858ee21de4133877e861b179432c4309878e2f4a183c7650e6210543b441838342060c0c34305874a1912163c3d3189d0ac61e882b085470f4433e42a187a63442143c2e513dd098e1e78d02821707640c840c986f20aca063c0c7030e287c064803b0216098c2b08a9515b20b1a064c0c903d200ec0858adf185e33542b081890c060c2c1888ad90c020b1c54b8a9313fa2a3c23a8c9884db08440f841a58a421432064c371007603220c3cba11439042e08580c7864a06840c384f7018e10da0c3c1a1064a2c120c1cc4909ed042e0c1810b030e0694131c3270b2e34942e78bf51796031c2c98613061106961e88ba115160a8c01d8c2f06162b7c2b48603031207a43008aa704da2a6a0c3c1830216024c0da833b14fe0c9c0d287971a1e1e545bf8a808307060c188810b19aa287c1888a29064e33fa0c1c10b14fa2a945d08a031a49042e0c1810b0126061c26883d108ea2bec66a831d06162ca42608bcf0a92073c0d741878216098c6a18afb063a0a1c4bc803b030d098e0858c9519a9060e085803b1a86060c1e8847119aa0c2c5e7818915bd060e0c18a4e830f046456e418386e200ec0f480c88217061c150830507ae060c1e88a890622063424085cf0b9217ac2d9862f04ca042c5f984191329060e23a830704c60c2c1888a89179e06240d081830b9216cc0848119028225c2183c5d1060e120454443078ba2284c0d0818303123022182c18714ea0a865d084750186024c15084d1060a151463684bf1a020c1c1ab8cd305650c1e23a84d10a8a12fc0cb8c6d063a0f445e7867d0312086c0e7818316222e1c5ff85ce860b0a841e88475060a0c2c5e7867d0312148453d841114f10c161508093060e29ec53c81a107fa0c12183c4d107a211d4290867d056206241838197097e13042a38357066d0c1e0c1867b0b9e04bc2f58bb2854329f41888306830f061c54680c317822a020c3c18707a20e141eb8c7f03d213f464e8311142d061e150830d070a134423881e9012606846878187063a173c26084bd15f2154464e81af0616073c5e743858ace06841c2430d83d20dcc061830d178209745b981950f5a2fc41f58d4908aa2ed2186cc7f06190e163478d0e861b07a40d081870b9e2be464a8c9c85430e1418683cf07a2158c56582a11589158e1e783d101862f0455f82a1156d0e1618683d7070a158c6088a048ac72e8453d4385861a0f441eb80c30ac60e140ca856d0622199a2b6c1e906e60c64496456798222aaa2b1c3d1174232546a0430d861a2a8c1868a3703d20dcc061825d0ac60c2c1888567032a2a7c5c087ad1a5609ca2b3cab918ea0faa2b1c1e9193a13f630c85d10342061a186c30d14550fae2388bcf0cfa062428a81850cfe13f2187c25d00190c360f4840318290c1631f8ce915d10c0e1748b38856311c465940998a4210b2048c45507e900de0488099006d0a8e66a8a8a853f14842144091860a0ac4191809115f6287a048c29f0122002c00482a31666289a151c30505620c8c151861114450a8e14f80911a2234fc18282b1064602446a5865f0b720ad4513818d0ada042c28a82a285630a7c048800b00122c7451442a78c3217b418882b0854704bc216426d88e6326204cc30501320a8c192829f034209b4181831109ea0c32151c32505460a9c1548b0285472b8415185cc861b002c0048a3516fe28e2181c5630ace0a9c50f426d860a0a7c00580091a1a0c0c1888a2116fe289a04cc305064a0fac14f84ef054a198457683c3061e0c342ca8af70be20c241368d3b073e09e41bb86270af2026227bc3251a8e0c2227ac277023617f214fc29f145512ae1ab84c0853f0a7c01b84ab060a0c9427a8a23145206941ff83c30c762ba457c866518f913d6048800b00120f3423884f489570c1414f8037064a19a425580371a9e13da334c00b0012308c27ac305064a2d4c2038d4c895728a40d284ab064a02445dc8c270786131451085f108aa13d227bc325054a0f0c57c830906da0acc51b8a3b034a19a227ac3f504ea34ea255c4f50c26186433285d1095613dc0c34d4d944e353450f4d4f880628926a6c3111a192d4e69f866089eb0c9c18484fb09ea2d4c0c3429f853e28aa6a5c5ed0c320ac257dc03b06e2173214fc30506e607a457d8d4b0016002414f83ff1452308c511429f860a0dcc0f48afb1a96024431f8aed06160a7c2388a289a9730445134b2b9656150a33ec47109a2124a14fcae70cfa061414f84fc976b2ed41c04d4987fe29e2182c3051439) (q (ReplayFast.packedGroup 6 0x76c0ea81b9049e0a5c3b68779074e0e8c1cf87890efe1e042ab8c8f0a0613bc3b78787044e080428d83350d1609c45d582fb02ca1a9214bc1d503be13540ff84e107360f040f081db052e344400c801309be0e9c1cf851f05f625743e587c10302323c3d1451f8d4e1af435a8181191e1aa226fc7bb05f61aba14bc009000a1b2436386d3074e0e7c37086d9191e2f220ffcc1109aa137c27081df03aa0784129825703fe2c5436486c10d361b4c173851f0da2313c361813d02760b2414b895b18eb005c3674c4f83c22c540ef86c103b60414363451f83c2077c36081db0d8e0754364847704a6095c127851f189e0024002813d0a4207cc5e4c1810c5d147e34d81650372094c12b86df040e0e5408286c3027a04ec204803f0a3e1a1c3458575175601ac116805b166e1b1258ac1ff1822135426f84e103be076c0ea825304ae31d469587130e221c7c34f82e7179204ec3858203162a1c6c0238d4109121cb469c84190346272a6a0c72101d20d3c1c78b390dc52f260ef8d2b0e3e07fc34f82e718ea304426f84e117922c5438d4bc983be1a7c0ed871103aa1c4c60884df09c200140dc825304ae093c15a8057027a34e4244852115be1c840f98729069e0e3c38a8169179134e615a83c71a8134ae6888c7503fe304426f84e1000a0f1c0ed81d50372094c12b824f00261a9c3578d2b162a1ab402b82e1027a34e42448d41884e0be414b4d398d4a0f241e3849b0d62148456f834f071e07cc35b86a902ce2f261138bc89a571a9409d81050d4126e639f89b90fb134963cc878103021eb2688cc1109aa137c0ef81d51a06256c3894b5b878e109c396871b0e521b8c2098a8516b5343e00a869e98eb07fc60884d509be077c0ea8c751a1a1c4c34f801512b7068c4ad4d0d99fe340e08d895498eb076c0ea878d0ee231d40c087a298eb076c3b881df0e2e13841298257049e07cc6818521027a31d2681c3c9078e32da4bec1e912f933fe00980190d5533a610280d699c70d3c1a987bc84d31c443b886e90ef60064134494f83e6253c3b687110ee2006446ec11b11b9253e4a78c2d8e2630260c08714929f253c0828738929f04140c0873683ff304426a84df09c20f2400481df03b607540f081b904a6095c1278c2d05ee16941e0808d011600fc0268cb3198e09cc0528295075a0ecc07981f10a2630240ff894e8c7f099c31f494f929e257466ac1a115df068c505495d8e2600643c6494f929e18d44ad8aef12b9334e0868754998f0ec41e04cb38d8e1b04627c1050d8530b660884d509be13840ef81d503c230b413883151912313c656c6cf192b1b4412f86d499130ec419a4c4f84e200240528c4f129a32164b08c7f0032254a627cc4f129931fe38980950e4931f63a182670e9125363c687170f7e02544a64c75820a1cea52ec1050e85258652e827d12c1253608c894c989f312413387cd04be1f72624c7ed04be1f42617c6ef0dfa099c37a4c2d9822137c2708c84984f1b0408686c484d31b1c134876e982b1cdc02586ea9823137c0f0800503be00b401382fb09c20a345ffcbff0781302637286e9020a1b8a0ffc1ff041208144564bff876209ca5fbc89d071e225a5fac47d038e132a5f9cd0b087d19ee679867b02992fc60c9838497a71e54133878c979f140c2134bcb87e604a22c4c3f102510bae175839500d614743418588978304a43884bb9901a1fd423e8786976b0f241e3819303b230b25d9c3c705e60bd41fa455182520f1c1b381dd0aa12e1e394872b07b21c5a5bac00500520f241e3840f027a094c10f81250d761f1c24a87870e5a005c4c84b738fca099c3e24b53842a07ca3dac7b508721d62592c005027e08445924b419a7e1dea599c40902660af465e4b259a720152582c34f039a11e45a34b0382e62bee108813a95f3007c0924ae9884604fa570c18d14812b7e10f842115bb05dc09e4a47831a291a565c2e105360b6a562c16b02992afe012812895731cb420a8728956f1164221436f86de299a1eac00507a92abe5ba812a9557083c1fe4a9d856e26ca4dcc7a50fb613c454e8133137126be4d7813314d52a9e0128124953f1d1402487ce9527010c022873e951f0f1c09f842702ee04ea545c39f0c470b843114a89800a01546448058950b0ae454244f38fa61e942798a9c950301244da4a7d8e0a10643794a75846a2fda539c1a1141129c6094870b0e9e1d141e483c70e66126423e8991023e290246ec1a3132523260e583db099922a6045881580be22a2409c15d195917d61a083bf11ba004440985f5011a00fc40a8b38902700441a083bf073a2d041dc803f0b6202345ca88c9102523761a088dd073a0ee42d88579172a02bc0e288ac91bb0d0445c88d3038a02bc2bc8cc911b928e60b4806c902b0e8c46e45f591a6005440a409b834204542fa809a946b08840724991831a2562155c18d1321054e0a982ab19c5285e17c8cb88f731edc3dc83cc8b4b013c66344058b4a1012509c6a7021a1a8a04cc3d30131281623a84c09407046408445c58b8a04524fec14b088927be08c81108bef00042fb4995824a0fe24bcc005000e0f32496c1dd17111e5e1d9855a8d9b0d8c05d468f88f62a92340c01312e519fe080824d01c919f61ab83c08cf7093c126818e8cd30e9c0b484311649199e05280fe8ccb) (ReplayFast.packedGroup 6 0x207c009886d0022037c2d68575170633b445d424b8442087c10d8847042a22b40fc8255049a353c40f834907760d041b28359117a22dc0e685db00220234045803f01be16bc2d8805f114a22cc11488130746092c45d83b902b20b8443688b107e2107c5f645db839a2db45ab80c3007e350c046805f01fe008c452809310da08a40ac85da8693086c10f8d4f103e088410a81f904aa0f046a9808d0022008c43681c9115a211c6aa8b6d06920ec445b4d55818a0eb445c4d538436087c6a7881f0442211c0fc803f1aa20044011886d039218d418a88b49aa30f041d88273051d353e1298367004203026a6c41f08d5352624484e89a8f122418b4d43818a22e41d681009a83087c10d82df05d20bb445889359176219e20f82d090c324d4433885f070e2182433c389071e219a49ac393072e0e3449a4bf5869a2fd2687c1e106d202fa669c2350205333604f8c85876603fa63ac36903c213a25f3c4a70a7d0b761d182dc9793099c04a832a972312cc5db463f89660d6c1d7863e8cc308dc3304adb845610c427883a7164528e61788a3894f329e409989b095a307140574a13838a2d9a31fcccd18cd13fe0a289e689c7115421f44d995b62f9a15dc4ff15d907fe67f8c750d35067e15d800903aa07840cf8c8509b2138c0ff863f07820d6c0d080a509a918fe64284d9057607fc27181d503c2252c0d084d483ff138c26c819f057607fc00281df03b607540f08257004e00b41b28593078218fc12b824f0a9e0534669854f029a284c0868d390eca10c41d9876a9427046c0c68ad089c707840ea879103b613640cf82bb03fe00140ef825304ae093c2718027005a0d942c983c11722153c0a6811b1425153e2a7843e9723095c31fc46d0a9e111402f8b3689c707540ed876d190a2f2226ccc85033e07fc00281df03b607540f084e309b20f044a5863f07da00b44b389910ed9259e0d081a312cd18fe0cf863f03c207540ed82bb09c613641e0894b07ae094c12b824f1a1e2e4260ac16702be1d325c8c14d1a723354509c76d0f361d5c143865b0b5e041439b813b009e00fc60a878f040a2e423f5c75f0fc610cc3f5495f83021ed24a5c0090762029231fc1e1000a077c013819f09c60f0464283c903aa094c127894b1a220ec41d980f901e60eb41f6827303e20acc289895f03421e443c687950c7e1e624a5c2bb03aa2cdc50981d505762cdc69c81e103be00140138c8503fe076c6a0876d0eae01740c6894a9a8326446694d398f2204343af4d2b984e1b22688c257049e01840a68d0f876610fa4a6c019129932de0fd82070f65162e21e814c833f32140f081df191e0efc0ff81db179232dc3b8819f05ee1dd412f83130ef5067e0f081db03be323c5e486c7196e1dc41a9877903aa1db41df82df057607fc0dc8257049e1a946698165166e053402d842f189e01b427285870b16163c24f8b210b3a196c0568ad7033e1e0c586843d0f1132de0f081db03be323c5e486c703aa1db41df82df057607fc0048257049e0bec17c86a50f060594669814d186610fc1eb84e5096602943bf809509a930ce12b824f166e053402d842f1865323e002802705f600b2642c1190575313e1e3845b07f1304600c8cff0eb60bf421a87c2962b1b4c00c87ba92cb1b1400986a292c71b244ae801305f61a9a26dc79b182e1a9a198c45b08850c2622d843e857707fc00281df03b607540f08257049e1c444b1833109b6139438f8965077a0aec1848ca7029a156c386872f0872265a4b2c1df066207fc26d81e10d82076c38881d50e2600241e083b1014a1c9463f88dd094e0ecc39744db92c6076c0ef871103fe00140ea81e106b60d9401689648663136c0ef800503c22c54608802d05f60f041d984db162a078400281df182200b417d83c109b207541e484c306620a32608c96303b6077c3888bc983fe26424cbc18d132d2c560ef896303b61c440ff800503c2009c4c849658d8200240528c7f031a25924b1c1df03c21b040ed871103aa1c4c0ff825304ae093c58a871f12c62f2417d82f305f21c6c4fc84b30e4a0d2460481f103e6142c06184ef15161c9a4fcc7290d3e1c7c397843f08620534386806100ba27e25e4c6c10e3e1c4c38b8353002a1a7c17b871b03021c540f881f3018613bc54580d30e4d258e0ef81e10d822c5438f83bd12c6076c38881d50e2607fc1e38257049e1394184814d0ab61c34397843917920fe438b82fd1a1d2f26386871f05f61a7c030805d034627ea184c2bb07ae0ef43898253049e10bc140845b08860cf43948309166e0bec075869f03e205a465287150cae27d215dc3d70e3e0ef416f86c10e26002412780a50e4a31fc1d1834911ba129c397855b085e116c221872906122cdc17d82f300b61a7c38d8169194a194432d86090b1e15dc16d82bb00d52c560ed81df0e22078436081d50e2607fc0048b151792029463f81a311b92f264b18cc6962b07544b183c107620f041e483b30985258e00881df03c21b0400481d506b60d9427180a50e2e09bc13c8c8491bb0634531468b8d3e147e00a871689c31c6c394869f000a0f1c02b870b0856011c20b894089ab046c4b14297823223720ffc4d509c20f241e381df03b6093c0ff839b052e1c7c1d3839f0e5e1c9c2ab8503196d0a5e27081ff07360f041da84d508ee)))) (q (q (ReplayFast.packedGroup 6 0x9341f2842f0ab2156c280850311720e7445b832f065a03fc1e68a2d000603521f2c21f0436010445781b3117622f41ec824b02a2230406281eb0442211c10a88ad03f2095412683e5116e0d7440f84b90a0622e41cf86788973155c521849f19ce19b458581e901b50f9610f821b0bb5092e10f821b02a2230402088af036622ec17681eb049a19f41b084b906c622dc45e8503103e0f642ab849f0bb630aa0a8c1eb07820d04062821f0436010445781b311760bb4110884703f20954126824b117a0f642e984090a4a05441d288b706ba207c52185370a72339c61a844a82a3102412a824d0aee191c32d881108962d742178431114a20540a8424b86820d6c1b488b7103e0e942ef83b9167216742d8803f01b6030c07f80930152004400a808d1021031610f821b008222bc0d988bb05da07ac110884703f2095412683d7049603142048525079e15641e088c107ea0d041ad88b7074a15dc59c86470cb600fc408844b16ba02242188814818b092c10f821b008222bc0d988bb05da07ac10a88ad018a22f41f288c104560f041a084dd06b614a445b84ef074a15dc34b8541086222ca1f2c24d0cde156a062c24b07ae087c10d8041115e06cc45d82ed03d608844238215115a07e412683510ba623041f2855b1172127c06283c10c1e0b4401f80dd0b562c2c2b985dd19ce0e7440f835d116d183e45688b9018a09342ac84ef06a2183c45845d383d60f0410f821b042a22b41158041115e0d440d988bb05da088442381f904aa204c45b835d103e174c0e685df178a2ce42ce8169007e02bc40880110119204e1d284a10aee1a5c33a853f099213bc23b85288cf322d445688471172031445788bb05da207c2fa8b95116e16b41ad8657117a329467b86291022004445444b9843e086c02088af036622ec17681eb0442211c10a81f904aa19f4409424b843e086c02088af036622ec17681eb0e6608844238215115a1cd40fc8255049a22cc33c84b91172092c33e83c1102722dc1b185f5103d19e6126852509c62c6404884ad0aad12e621f83e58a06155c6708528849722d41a582ed0cf106ce0f5821f043601044578221108e1ccc10a88ad0e6a095412683e5117a0d440d988c111660b8c12584b908de14cc45c8679873e0ee42d88b948a6b02845c445338a06155c5c085288973087c10d88b5115e107c20ec25f1161092e10f821b008222bc0d988c103d60f9c45982e307ca22f41a887330e6a0954126867d078222dc1b1881f039a092c23783a30a4a10742ef8557079a187424f84b9179222aa1f3c255049a1564292846a8497087c10d8733042a22b439a81f9087a07dc24288a5116614a41148cc90a022eac1e6815907ce21b20d9c255043e086c29a88b1083e11ac217846f07ae07ac1e08533042a22b41158041115e0f9445e8351036622dc1d284a104961a320d9c21f043608544568253049a0d7440f8679094606cc45546798456339c3358b21161a22ca29ac21f0436174c10f821b008222bc1748215115a08ac1f288bd06a2088442381f9077216142d88b210a6a10bc2a184a1094622dc45580db0186332a29ac935043e086c0f58041115e0f9445e835105d2161459083c1042a22b4115825508da0f5c29a86790a8514d610f821b008222bc1748535102524d610f821b03d6010445783e5117a0d44174858516420854456822b0a7e19e62508b6e8c1f2a2c459453d874219e2299c1eb078214cc1f281eb0082086c30789350a7a0f4460384710cfa12f249ac60f07ae127c10f821b008222bc1f288bd04aa11ac20f88b105d224d445b83a5102730ac40f8363102524d610f821b008222bc45881eb12692dbe45b89358cfa204e12f88b48a7b0f5c24f821f042a086c456822b0a6622f421780910a5213bc594853d06ba1a4c2af881e8c1f127c10f8215043622b41158041115e0f9445e835104aa11b4237842f083e22c4174868d0ba70e9c45943e5843e086c02088af0e661cd412982550642174c23783e50a4e107c46084ed18a6139c458834106b6207c1e684b105d222dc45583a5037e02542c645d384aa0c8410f821b0e661cd41e6821f04361cd439981eb0ba623041f7886d008222bc241860f0cdf135c1e0460f843e086c110884704a607e45db84e918ea22dc1a08361103e0e9445a8019039218d4057803f0b3a35042ef45d384aa0c8412683c109ae2dbc2ab43e584aa0c84129846f0a4e0f3425684e686430f9420e846e84970b8c45941eb8436087c10a88ad0442211c6aa8041115e07e41d683b3076222e446088b3116e13e41158cc90ba607aa033c011002a030440f404183f2086c10f8215115a0884423824b1022019c1e08d55064203740208045116200fc1e0839b075a0ecc1d888b9118222dc11584f90cde183c34b8be7175d19be1bb82990cdd0c861e085a7164216c4456839b076222dc1d683b311722304459822b09f214fc17383210771019e10d821f049620441108847042a22b40fc824d07760d041b28367117a207c0e6881300b6019c5ab80af007e01142cf88b10aea28e449a48138692036c2d5859d0156024c08143498186350a033c21b043e0d9c40f8365117a0d6445b8221108e0d041dd825303f20954126805b0692019c40980db018603fc04985db1715204e58585dd0bb70e8c459434986ce) (q (ReplayFast.packedGroup 6 0x21ec47888511056141c47e4131844208540fc81310006070c295853d90a6213442583a50bc214f2295c303120a21fc41688f311fe141e02481bd003218d2181c393074a17842a186910d262c2c2ce83030cf2037c02488ec860720a412f88268387240442788ef121623ec1cb822f074a14aa098c13106062164435884310ba13941178b211092057c0e143038a822104422883f071e0e94412852a8263141c18183930a82164c09881bb038a206a2c9c88903022212098c3a5104a150c348869916162eac09880de8607041444a88a111160e5c02483a50605141e283854182362b8229ec38f0a570ba43464509918a1404472450790ea21bc439881910e20d0c280c4e5181e19e2272c22f161d120e12a852c860b0c1467583a188de09542954305890e0f320eac8b303aa139c24183cc83ab22cc12b8253037207840ed81df03aa11bc236841f084210bc1e684830b2613941a0835b06c214b428484ef0a02141c4118305074223fc482825f12150e86082889b1142097c448430590ee0e8429e8203074a15040af830510f2244412f891290f308ac62181c28a8320942a0869710f221f41c4838f113d21f644c8387112921e62bb824b05d2224a412c22b045e220229ec3a50bc2150434b853d10fa21e41c482e90aed14f60af83a50bc2150434c8bab03fa209400c853c8bc308ac11788e88a7b0e942a086930d3216745d580ad03fa025447443a18a7a057c082890d120623dc1d0838905d208ac0fe85e08a7b220c44b8bf7114608bc174853c90ef21dc47e8105111921de1d2888f11d623d443b822f03fa057c591488f820a222c180888e9047208c46388c10302232a411c823119e234418088d2904722e441188df10e6236447388b700320e3c17483a116b22b4245cc8b911ae0c0446d48b9874a0ba412f88c511c208bc25383890d1922ce243832104ae139a245c1db09160642458caaf01b922be1ac835b012122ae1de83bf066d22a617a83c0914b25bc4b981290522046c436c2770e2d211e23983d31931125e62e80a4878b149c24983c5092d069623981a48a6b058429a481f98ba130240ac2930116204e17b842a90230eb41c04735877e0b3233cc1bf012a02aa335c20516d63192255c3610955191e1268255029518fe0b68b350249174e2e981108c2f05e4042460f833e06ac26045f5851200a22f6c02d004e0bec14645eb99a603522efc25504ae06422edc5eb188e09822e9c05d003516c61218c848b470e945f3458d813e040a29cc17b03a2096229bc39318aa036a29acb8f008630ea16ec2e305b914ce1c9858c80cf11f403344b983ba0492242c2e50c2d10761d0822f094614fc5de84cc81bb0e6410680dc87d30e4c06c43e5802a06fc1a980ac877309042ab43b7884e330421543b585de0d4c5094349994a2e1451c424b874e0b8c2bb4249873230645cc41eb82f60fc464141b387da2c7a033c1c7099d010624484ec8007087c10d8003008222d4033881105f60bdc0f54151855e0dfa033c0410006086c10f87330442211c10a88ad0e6a094c0fc824d00ce054445782f305f222c445988bb008a2e4c1d383a3073e05a42d688c1116e22e42ba85030c7e2e0c25d88bd00b622ac0e08349044e18ca0a8c24d03f2094c110821b043e085445680030082019c1de82df108e1ccc39a88b3074e0e8c1cf88c1116e22e4281863f0976156445e88ab085e0704113815111760bd421e88b1055e2294022838302b6030c319415182d20f645844067908e06cc45a8393077e0544060881f077e0b7c59c83b9008a16c445880db05e60d24457805b00ce30120a8c847116a0e4c16f8011049222ec31583b90aea16c451c815101b5092645a82f905ea07ae20e88ae836722d41a78343103e14d445b415180b60d22062c4891a3d0106020821f04361cd439984848083347c001c21b043e1ccc1108847042a22b439a825304aa000c1da83b707260e5c45a88b1018a23041158041117a0d842448d4909da127c1eb88b302a222ec21885430d2a195c22584510812059c294886d07d22c720a8c41f06422c742944041843e085410d88ad018a23041158221108e000c1c688b9072622d42b688b7072e22c41da87330e6a07e412a824d09420eb41e0835f06c6207c0a888bb083e2fb402083d709de30946734151839a22bc45b84a1115a08ac1ec8cfd167a19ac0b4815d16422044452854300be168a020c41f0081031610f821b0442211c001838d11720e5c4588393116a1ccc39a8255049a0eac2f6835f06c20d8c45788bd103e031445d841f0a662fb2062c1cd049a087c10d8221108e0e3445c83ab0a0615642ab849f085e0e4c45a83b70e661cd41ec8cfd0ce6195c225840900831214294400383d60f0410f821b02a223040628041115e06cc45d82ed03d60884423821504a607e412a824d0682000c1ad8369116e207c2fa85030ab2155c21784b5115602540df80ab0b3e195c0938ad710d9000e10f821b049622d41a081511182031402088af036622ec17681eb049a22f41ec80030aee0ee433a865b0b620f9445b84b90ab2155c217849f08a2092426644b9843e086c281830111710f96110821f0436211c10a88ad03f209341ae881f172a12e428188b88007087c10d8041115e06cc45d88bd07b2054446080c503d61ccc1108735042a) (ReplayFast.packedGroup 6 0x1d4c08287888ad309b410880cf151e04e4592454d842607c22a5c395072e1c122a4cbb50931145e17782f105ce24ca24bc3ad046a034c0804473886a119e02e89d4879b14441d5850e846308c40d840c7803207241ee845312d6196c06385a101590a861d186830015083e0ff84d483b71c0461786ef0dce1bd421a83dd156506961bf83bd0599002e1a28466800f14841e984730926211c0ed8cc308e60f4c2908493108e076c204847709de026421482f5046e097412d82a1034a0ecc12180070a220b341e0837f007e0d041b284d3018603345d3845904b207e400588b10f921fdc3f4880107260e8c1718b3880171bec38386ff0de21bdc1c8851707460b8c60c4007813208dc12e81a504860ecc1e9852108520f34239849305ea096c150800b000e211c0ed820f04b2118422c817b02fa0a5c2cc802b096a125a0d2c52108e6143c0d283ad18390f362908473079a143c63481a4879b0f4c290842908e6124c42381db0b62327c1e681ef0a8705c45f143cd8b62030c23983d30a42124c04c842905ea08dc12d82a104ba11dc2778511019a0b3401f83cd100222c437f43cd88e60f4c2908493013210a417a823707660f04269825b06650a861ad8569034a12cc5d2429786ca0a320d4c32703521e5211bc237108e1484239850f041e0f4c579423781320f4c290842905ea11cc249884703b608dc1d583c109ba0da41b2835b09a6150c1508979079a153422c82730362049c27e802d06661c9414b87948667122c1928327146508de04c83d30a4210a417a81db08e632fc11b820f04b2118422c83330782134c580433387760cca2a1cafd08d915061d182e3049114f6673835508372d7c05542a38546106c670452b801e2cb2284c18d1351141e25a8c8c8a0307645f544e585a6335a258c16d04720532257c4d1177e28142a481ae8877148416741a785b230840a285bf0c9a10ea0cdc11d04f60c9469d85fd0bde069c0cd857b0b6618b400d8aeb02120f840b08b8304063362245ca010646282a243c3111411023e052808f0201120e24188bf03fa23e2241c20b040e0804456447588ea238c101890888eb082c10388b488cf0bbc2ee440b84ce2582181c30308162e32210c38f040a20f40e28b6c871f11fc5bc4295852a0e3c1c8839310c50e3e14a885f073224da14ac38f072a0e5c43441ad83da143a098c05f1805000e098842106ca000c020836104ba00bc14a81ac8843000c12e802f00820a5412d828d0262351c0d6c1ad0ee61cf40828718852b05dc210846e835b119c14a810503590a5614a874688cf1c8c12f871c8667151c2a584eb04ae11b214ac25f0e8104c60bd8130835b1df412f87768007000c020c21b091500be20f82ca8007000c0cf834b15be00bc020809d06d232ca020c041013b0ecc1e04041833e0d2c00483bb06b60d840208711052a134c27e8661036a30b2020c0a7000a0d94016835b0012067c02084e709fa06d44a68d028083029c0028365005a00241ad84b509a602942a0811909aa06843b6402f8006067c1a58005005e06b4053804106c20d94269802d052a04644c8877b0236027214acd3f0e41010601781d5014e067c1a5800509da01041e0833302e205f40138c7908ce09cc20f82951a1a0e86390871b04be1c5a199c3c9098611b41d08239088907561ad8cc6835b000c01781d506d2314c62b83c1066606b20eac003033e00bc1e4847503aa320426184d3198d11d6001802f08ea067c1e4894b1902134c1e04475805e067c25b81ad09da0d8469f86d4869705ec09341ad879200bc261819f09a607540d683a102e20d2c63086e086970d2c63086c4869731841a543a188de149c12c434b8782001463c846d04e61b4c0bd85ed0872037c36041d5833e08ec0d7402f833e00240e181d518ce13ac27381b3077613f40174321836a1f2c3c686cf0f7e02542538a0a805f0c1420f8521055e0df401787c10f7a0c043df402f860a107c0178c94860b322c233402f836a2b7c2938521060a09440be817b005e253a182c46d1a3a09620afc15f02b2229a181c34f15a10ba60ac801317f9092e12a80e883c3046c49f41df86960d4c40e41d5891230f20e1c36903c213aa098c1df024d04b608c8d0281bf046408d898e80070754001847501be09540968ceb0a6104b600181d5090e2c7206fc00303aa0c8458e400383aa127c678830508e212bc25684b118a60e8420f8421090611b4217852d03f2094c10a822109da0d041b08365026204b400180df03860604492825f124d070e48f825f122d037e0e1824b04be0e4c06f88d5106a24640248b550cf1037e1c983a505d2230c487804904562cac06f42e98726139434886931616167406f867900922082125c2e9049620c4280891485d324840c0892884970e4c1d2824b122208ac34682e31235092e1c984e50d261a5c2ce824b0cf220da0e1c1c304be219440b850110ad070e42a818110b5000e110821503f2000c0e1853d0606241412f88fe8387240c12f88fc825b10bc09681c3120d04b6096885903022172096c42f0a0e0ba4096850885d320cc41d8839105e0ba41d2839704561a32096c42f025a24e4280891c825b07141cb8049025a2d5a283c923030224aa098c1310a0e237c48381051139141e10a85070a82220c0c088868a0f08840fc80031206))) (q (q (ReplayFast.packedGroup 6 0x2946478c9f00b6091219fc4ef085e094c12b813d0b26067c0dc833f0f620d1c3de84510f361ebc3a68783094a07ec1138161190d11462c981b9033e1ec41a382df02d2209425284cb0ce619dc32b8451195e0f643d2873310161dba3d2c1690f4a1ce40fd822717551e960c084170f4a0bcc3d14825877a002400287990e26077409486670052030c17982db10372a2c3c747b18f3a1ec40c087848f7b1cf43a5c79b0f5e06043c1433f84a6095c09e81d10b7e06d404981d303a2094c12b813d033e06e42178169067e1cf43c281050e9d1cf61a383db0e7a133a19fc19f04ae0b7c39587270d820d1c1ce874b067e1dde02d8a768e9710bc16f801508861c7c38b8b3705e6016c40c871a8e7b30d4652459385be1fec3d5874902d207f42c9877f03021e540e881050e49164e0cf87fd0372073c0eb87950e4a089c1ed8b08849701a40cf83bd0b3210bc1e48009078e12540e781d903ae02946478661193e016c06882450f2a06844004245801202940b7872b0e261b04252809514b105be26a81a10f3a206c3cd40d18012029435986a70d3e1a6c04a84d480d30ef42cc842f0486002427781b102de116c414824508ee0344649866700b61fa412c877d0a46164c1eb82df078e0bcc1fc81250022092c0718219042600fc150834900d21fec3f187c30b0e182416e42a18d4e1aa40c086a484971ef4125869d0d761abc355839902560e8c1a28c1884970d2438088090fc61f0c1cc82a1025503461de859902de090c22d8829078e03441798bb308860fe40b6814b01d61dda068c3bd0b3205bc122824308b620a400283c701a2092c12c8523043a109c02a813e849705ac19840d1877a16640b782450486116c414800500ae0344066824b1761164e2c982fe8ddb1e3c3d281810ee912363a583010e8903461de859902de091423b8243104e0342123c45b078e0fdc0b68330848b116c1df83c709d20fdc39e877c81a3001402c83c708b610ac061882907ae10bc13982df09de1ef440b80d1048a1bcc34e86e514fa2092122c8b102562a4c3438bad0d6d034606183bf09de0554122824704b207bc3be82230dda13a4246829501a2146a414c65d00be110a413c0090cbe140c06a4817878e10ac40486bb0fb2205c3a8482594f2011c33147b38dd61dcc3cf46ed8f661e943768c630e71208e3c387750e66318c37442db8f221e9c0c0877882df090c0d883bf0012001416d8c9f014a05bc17e82f90696207601580c083971c9438f871b0dc61c2c1d18b6282df002412181b105b6327c0528c9301860efc27583bd0b3209cc16f84ef02de19740e5879b100e1adc0e084a5068e110c0a58cf90fc605b43a683a30e5220743e182f30faa2a2c5b18805019a1c0240ec34704ce005c1ef85fa839719741df84eb0396110c35c8005029633e40b6872b103a0bcc3e28b7300560f7400b897e903b1d3c35c8005078e1f5c02b842b102f011c20b8a790cc70c8c4e5465d8bda110a0e5c3bf09d606c40e583db07b219742528663170e049c39ec16d0885198e00283c705e6110c0a58cf902da1c2c02b842b0d3e1c6c0238417139519763898abf0f19072e0d8842f0cba1a9c65286550ae6110c1a3814b0c8e33e40b687370e26072c2678477032204143b6465d894a2a520b7c009193e029421787950ffa1fec0e0816f0e4a04a40938173004a007c0aa816d0e9233cc3df86b30ec61dfc1ec8ca5045a080c331416f83821fec21782df07b6059c22884430ca61a0c32e8c930486052c67c816f0e921acc39e87ab1017089c677473d89de141406587ff0dfa10545cc42db877e13ac3e4824303620ef42cc842f04e6016c3f4812704b207e43fb8b6500be202c16d87fd0e4a1fec40d86b285b71cf440e8807102e1ae215ec5750c1a195c03582db057a32ba40bc11b102d20860ce8cd8903b0b7c410881d10361f8a410c1cb0d4e1adc1ed8167169d207616f881d05e6208440d87c2904305941338590903b0abc40e881b0fa920761d18347077a0b7c40c837f100a206e1ed881782320d2239ec2df09de1c4c395871f0e520d1c25283a3102e0bcc38d873d0e5a2064281872690332b2c1c48bba902f1c5c5c382671569202e075880b15de1c4a405c3bf09aa02f464748018ffa1c943fd86b309aa0f6c00883488fef018417e84428fd709643f4c14700f601823e4c243036206a451447bd8ff61acc3ff8ca50dfa194c341812a8efb116c1e383f707ea0a240924777800a0f1c1fc812518ae00a23b9c12b0e8f0e645bb474182da053239ec3950826306428e440b8e2e102c38f471d833e1c72391c2fd033e001438c8b9706951c761f7834a8e33001417e82f900551c1e13385fa8dff005c0f046fb886a01744f946f783b61b8a2f6c16f0295122e1e48369098209bc2f6848a8de311e458b46978346298a337c1790249151e1e485470cde1302348c0051a61135608c84d48cf31fcc3f883db15c115f669f857d0ef519861e383fb05f231420acc15902ce1d8c2c587fa8c9b0634518461b8f1212843c245fd894212943d045ef901e129c3ce45ed864a29fa2f0c24f031d15361b0831680a31094028813e819f033c2a64585868a099c171861b0b09177620b8419101116fe394874d020a1e0a2d9c7eb183610e421a880a8b3b27dc15f899e8b270a2462e457b8e5e) (ReplayFast.packedGroup 6 0x1dde414877708270f1c213813f08261b9437a8a790bba011c4124413878e109c09f8a93082620be3a887e714f217744124413878e109c09f841300b6053c64980c318c61d0c02e873090530f1c213800500aa04fc35687d50f9a1f643798cbd082a2a4c53c882593660b4c4e34413827e2a4c10682eb0e9a104c4da42eb82c217741754777827e1adc35d869d0d42104c54047478d420054361415b879201a4260819f0716127c12183bd078e056c17b84270b56327c04780930dce1c9438d871f0e2e152e1d1854b0b091b9e0bc8af88b5709cc03d807900ea049409f857682b709cc12180690a8a0e2c3de80611926030c139824300d215141c587bd079213040cf82df000a13bc3bb80110056209412c812703f20f5c268819304461b9c3a38409027e00fc06b85ab0b5a17e42ba815b0d661abc3558345868a09fa0adc06f02d2056c3b246e78d3a1bd438086e700ba10d41a4474780c21d1c40486bb0fce11cc3b447478e8e2e62412c0050056067c13983bf078e04840b98cf309da10a402982a108ee0b6c328881711620e6409580430d061d24005c73b0746002a40bc6e5185e29e23dec005078e05340a78ac502da2f4421485768eef0f2403484c1033e090c1df83bd00c2198e64f80c1011d19463ff8751067e1f1a1c5c0690a8a090c1df83bd07920bf41c38061193e005c307838b0982023c39180c087170bf41218545070e018464983bd096a16341c5460f8792183a315c3c9078e1cec3dc86ef18c61f1a00bc2fd00c2001417a83c705f20abc13983c91a5e05dc231817b08ca1e9438c8577002e1cec3dc87bb0f7a1d6a00bc017114916461ef89728aef1c94385871f067e1c5a1c5c2fd000a0be401480c305ea0f1c1df83c904b204943308469081214942168217043a1254189812d0e421cb4371838f0e210e1e0b8814c8497090c12b81ab029a05be0308c9e80d3090c13983bd000a16640348253033e202c0b782f505f2116c5b2845715ba194c03080570e321e943d787fd0fa21efc3928749105a0f7c023893e82df090c1de859900d2095c3bb8069033e092c403882504a6095c1de8599085e05bc3a7813d027610241a6c03f19f505be034819f0496201c4128243077a1664405842f062e1f5c0b782f3176632943e2865315ae2e1a18bc047082e33ea125c069104a164432d858f070e0e2c02d834d077a16643fb82b50cae090c405824b04a6095c2178273077e0b7c00283170aee00fc02b8b83025e1f8c41483a3103115de15a83c7076e04ec2988817072a18ac1d187430fc6011c5c1434d84a6095c3fd8b83007e011c09d8748862f0d1c1a683170fd90e2e12183bd0b3201a412b8a76870f164432d882500d2090c1de85991016092c1298257077e0b7c1e3816f07161cfc3e8813d068e109c28187d3073a15dc1c383170f9d0e2e32d858f0ca218240cf842f05be0bcc5d98443166e016c1c586530c0e1c92329c0050cc50e2e129825702ca01ac036803f002e04ec39d416f8ca61a0c32d858f0ca218244128243077a1664405824b00d2067c129842f05be13bc0b0838b05e62ecc2218b3700b601ac036803f00860044094882d02de03ac07386e3002e1bba416c7bf002e1c920b7c1b5025205bc303c71f05ba1c5a28ec0cb0a210e2e0978005078e1f5402b842b0a621f6420a820b17321474379838b199e1f4a2c8c82504860ef42cc880b049601a41298257085e16443fd8ca5195e0f6420487bf027a14c417987490bba1f422c8c82504860ef42cc880b049601a41298257085e0efc1a386070b2220b409e813b081228f465787d4905b1d3439f8ca505e60f6439d459184a610bc16f81610b2232946578c5f07b2102429887d905e61f1a2c8c19f05be00143ea82f31766110c3f187c3166e099c02d85910e52198e0ee80290251181e412806904860ef42cc880b0496094c12b842f0c0e198c15a825304ae20a46578413081204f429887509053094c12b83c70e9a20145e7813c8cc70ad400283c7025e011c02b842b0a6217744da4607856a09cc16f8005078e0db41ce8389056618ac3038829025e015c215866314f120a64148409027a14c4415c74d08261d42414c38905be32bc3a6813b007e0b0414d87e2904b01a40cf8243077a1664405824b04a6095c21783bf05be0f1c27786b30d6e1ae41a388250d4204f409d8409147a109c35685030d6a0e741c488290cb62e6c22586a307b22cdc26f805b103120a60cf86b9068e0b7c2bb4825833e1ae435b8253085e0b7c1e3812f02c6209435d8531081210ac22782f30ca2110c35786ab0c122cdc02d82dc904b10541058c5f0ca61a0c28c847b03261a92405c2fd1051092e0348253077a1664139800504960bd417c8b6508ae2b74157805700c21e943d787490fa21f7c3b187bd808e017454e899c8f5f1ebc39d87430e6231f402e89dc8f5f0f1c15783c914f2198c3dc82670f99198e0238a9d0cc51e9635986a10d5e1aac19fc26714f1092e23b8069033e06e41298257077a166421782df0012092c290813d067e1acc35b86b90d420d1c0b1859307b61a7c0e881dd0d4e029434d865f812a2bba2c9cc37099d0cfe034824b0a420f24281865f033e11dc1df83c7067e0fdc228c1d716990cfe034825304ae04f4004819f077a166421782430b260cfc0e781d903ae)) (q (ReplayFast.packedGroup 6 0x1b0438d872706aa2a2a239c14f025a1a7c394870d08e61c7a06ec085011e08841218069193e183c12c800b096a0efc1de83c9000a0f1c06e808100ae28f4298818f1699037604280c5964e023a042c069001612d41c5854504e60f1c2778085018a03745d9866107ea0a240e884b1167e01842158c9309ca16be00485030a0a03522d6c129078e10ac18f89b5025a152e39484170e15104e15783c7085620a4175831f0826082c34f40dd810a01a400584b5071615141218273077e0f1c27780dd05e60a4412582af035e027c64784b1024e018412a8173192610ac061854b0bbe14c4411882905d6291a2a5c3c9078e33cc5a6431f88320c7c372451d93e20ae44ce44e5855e1dda06ec08500160efc06e8193000a31840148129025a1a7c38b87110d8200544c840dd80d2002c25a83bf07920f1c5a68069001612d41df81cf031e0f241e3852316f903160428069001612d41c58545048609cc1df83bd000a13bc0298055147a2b141798bb300c2092c649858d005204a437b80c519860f241e38b4c818b04a4061803f16361a14096872b0e5a1c4423d88b0810b01a400584b507160efc1e483c705f60bdc1fa80c50a06021424a80dd00fe04a418984af825a0e82246c25f0e3503761e38069001612d4062850307160bdc21382fb07ea04fc06e408585ee0abc1e3842705f60fd412183bd039e2a240d7809f0d220dfc0758cf3010903161c583c700d2002c25a82fb07ea001417b83c9018a109c2888b2500b2037613983bf18c2037464781d10d2103760948024818b00241c583c700d2002c25a82fb07ea090c139850501aa16c4649860f00ea01ec03c8259024e149410f8025825a15da005c06904860efc1de83c9001213040cf800b0a06141401280d51926199c06e800b0a0a0f2403484c10082031416d43cb8e6e1ce40c08732846f0f1c215800500a6002406a89af083226cc1b88d24818b090c1de80090016140c282802501aa199c64982b3079201a4260819f0a8a09cc1df83cb000a01840a68ac502da2f4406280c100560a2417984ed046e123453c84af08331394021841889cb1a7402386f2895f26cc16989b6891b12343a440258016140c15983c900d213040208505033e0e2c2a2824309de088412c84af029e324c0618d250e9600940ba80c505b60144272851b0dda2a2c14d86fb0ec60d0c3b0451b8d4e060435444e58efe1dd43bd8343151500961c5800b0a0a0f2403484c10082067c121822104b2140c1398545095e053c69284e502f20b6c06280250a361dfc180877a8a37053c28e81810f2a1a9c3c6851b0ead147635487ab0eb21e8c28dc05d04ce274a272c19f0486088412c817f010203a2257c3c900d213040cf82430016088412c8155008214142a282df000a016c03d8a3501d603a462b803f03b614c425784e505e60184014816d01a201ac2ba812d08a5142e4c18981089225fa272c07b000a015c562806088a71c4c38a89f50e21076e00282c90272015a005c0690a8a090c005808f192604ac03a80e282570184086c5cd0299023e1e480cd0a39007e55882791319002e1e480690982067c1c58545093e090c13983bf001200141e384ef003e045c047800b02562b1409f803f00aa0bec03a83f903b6327c276809308ee04343ff87d90fce152c3e34419863e1ab21cec117000a00ac1e383f904160bac46686ff0d590bae2ee882a841704644a0412b800a13bc034854507160f24260801f001601640478273055e04ac13a82fb10520e7434e86e50dea1c1453c8047041626cc16a82ea873b0abc414800500b20c7c41782af10520c7c002805909de0e7453c89b318c610642ff84e5138d0e761578829000a016427784130d410c7e54980490d4104ae00284ef00d215141c583c90982007c0058059011e045c0cf8273077e00241e382ff07f2092440b84ed041a0e6423b851b0d0e195c086831f00f2324c061862b062a2a7c12f87d502561cfa18fc38b003e045c0adc3c707f204b2095c049082a114c3db410d84860efc1de88b10186324c33380dd80f20302005c08f022e067c13983bf05be00141e382f305ee0fe401584ed08ee037460a80530f4a205c124839902561a1c34185750016010c03780c103fd002e3a4800b0e85037608b83c707f2090c562813f00c2076c01f8c93018622c43cf810d0ed1023e08b819f04860efc1de8005078e109c21482f305ee2b14047401f879201a4260819f0716151412183bf077a00141e3815b003e109c21482f305ee2b1463b808f80c200ac331401f82b6142c15983c900d213040cf838b0a8a127c1218273077e0ef400284ef003e0bcc17b87bd00c2324c64f808f018607bc049815501ba014c0b9881c81bb09cc16f813f102e1e94124839901ba1d243a1873b0746161206eca79008603744d94249827e19443f340dd808603742d685af0aea1a240358b9905aa10543f1401f84e60b7c0028b2500b2007c3ea87d10fb21bcc3e98cbd082a0e7453c831f0491007e0cf800500b2007c15986bb033e001402c801f05660bfc012871f0dc61c9c14d8a93136500960cf800907e62f2c093802502da02940b7401f848609cc1de82fb0b5615dc64f808f003e185a35dc6bb0d3a1ad4350804913660dc4631415b80d20e2c2a28273000a0f1c277815b05f60bcc157842700aa) (ReplayFast.packedGroup 6 0x1a40c8824f039e05340528c1282570f242878235025501a629083bf062615f2028c00b078e01440cf843f00d20bec17b85cd0b6609b420b83f902f2049403f85e50856149409d45e5855e291451b85ab9666269a06ec0dd0da5105e136800b00a210fc03485cd0b660bec0cf8273077e0f2427584ed09860434291823b035e027c12c869102ea02040bc80df0aed09b60058051087e01a42e685b305ee0bec0cf83c9078e143c2868427092e16ac03c8151822e0fe406f40698016014421f819f077e0f2403483d709d6130c11d812b04da002c1df8051033e01a41eb84ed079213ac261823b035e027c21f82730a4609640a880eb029e105a0a8c00b077a0f245fc81510a2512160b38a34882f00141de82ff0b6601841488101191e059c0b98053053f0c7c4db426d80160efc028819f00d20f5c276810d079213ac261823b035e027c21f827305e61a44094812b0a460964136816b00c211ca136c00507ae04a40bf814f01d634cc012412b8792143c28680d3092e2fe40308255029904361e385df04da0a7a034c00b00a210fc0cf8273077e0b7c1e483c709de04ac17984170592043413684290082148429284e909da127c26183f9047606bc04f808504b217942d9806102aa121433186bd0d6e01a435746638cc6260c4dd806513d5198e1c28c2f00861422242c4850d4109b61e484250a1e143411a80d304d9105e09582f30016014421f819f000a0f1c20b810d00a6185c3288ac507f216cc5484651879231dc0b9850f043e096230bc24d158d043600583bd02ce0434030867e821b002c0b3843f047e043220bc12b05e6002c028843f033e09cc1df83c9000a0f1c09f87a5082e185c11f808507f200ac2bb84eb09da130c31381af102e027c02181ff0ea61d343a18431131d185e139800b087e04ac1798417027e1e941de8061090a010c40b816701ce093408044858b661d4c3a4874d0e861cec39883a502d231f402e8484882f105c04284198b6626da20bc13f000a0f1c1fc802b0aee046449f412b8016014421f819f077e0f2409584c309d2177c30b813f0c4e0c7c4db8273027e0c7c20c8a790b66053c02d82af13660b4c35787e30f9a105c60b44198792130c3a987490e9a1cdc25389cd08621d0a18fc419063e1cfa313c3c902ce039c29182130a1d185e1de800500ae015410e8167027a09440b58061020118060b380e48bbf0f1c5ef412b8016014421f823b02562b140cf81b1093e0ef416f8005078e13bc15785b300c204040b38055027e109c292825902aa15ee543800500aa26dc2bd82b90fb61f54034c3a700d115ee37a86af008a1f320b3c3c9019a032c289412b80a2067c11d81af001610fc1de83c9055e04ac03080eb029a09545888a1082570abc17f83c70856001402b800b087e053c2d9812b05122b045668b33138504ae11d83bd0202002c028843f029e16cc0cf81b1093e0b7c1e484ef179605fc12c81ef0a1e0104291857b025630540b381191321059e3bf8783074a01a2095c9f90e210146005843f00160f2425e80510bde137c00283c70bbe2a842d9823f158a0214628812b05e60abc02b842b02ce27145618b33159d059e1e3842b000a015c54d84490d6e1f543a68047153904ae00583c9097a01442f784df0bbe2a842d9808518a208fc0a68257158a053c1df8005005602fc075812b0c022a545c38167101e10c44034601800a014c37a86af0f761f943f1874300860f644e245ff8f961f0c219875a8bdf08ec60044df89be17bc3fe45fd8ffa1e145b9864c8bbf17342d985df03ba1b9a2efc2fb078e0fd429d838b152114ee1e383f5079212f42ef40518792002c25e83c700a20bec1fa843f0a76323c2e685b301be177e397872b0e4a2e1c2508ad28b9b08fc5e3453b877a002415e81790252029409380791a4501461e4800b097a0ef4004800500a20af4052853b00520a2421f808500c2040c1278251024d14ee1de843f010a0184081824f04a2049226fc5fd1006128c3ca42bd8476193a042c23f0e8101a6606853a80a30f2400584bd04e60b7c2778c8f00a20bcc21f82af010a01a4397869f0e521c9438f871b074a05a425084310a762aec564869505aa0af2034cc8f18a201a435b86db02361a02034c00b191e0144042843f04ea31441e484bd07b6137c34086e100d2173436944df8d7a1acc26f84a10b9b10c45694085887e314440788070e561f9421880de80a3323c0058051010a0e2e0b3880707ba1f120b3c3db07be1f0a042c00b191e01440ff8c5112e501a636b86e109421b72028cc51079212f4397872b0d3e1c943608b870e2e128400a89928017090c034849f0a8a0e2c00584b5010a01442d88c93199a183c2ef85cd02ce04aa29ec1cd0a79142e0ff80df067e0b4c08d897e867f046c4c34167991e314413982df07920f1c17d82f700ea01ec02f82af01ce189c10c8221085616fc24a85ab01ba059c19f850b070a25c416989968bbf0f1c258806105f605e45a845cd8da6323c2ee812a80a30214034800b0a8a090c047822100a203ac2e681ae8bbb314403184df0fca1c7c00c85908b9b092c03a80e8867f006460887c507b630e206ec6d70d9e0cfc3614051810a023c110838b00d2002c25a824304e60ef40028c9f0b1a183c12c80dd02ea0144300817305fe314414844e58e56))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe41ce8666879b0f1c1e4819f03ae126400481d1014a094c00583b3193e0f041af80e907ea30fc094426d88ee01441298257027a067c00583c9001209b40e784c1014a03940b380cb07660f041a083cd07b71b043898c7f15dd0f361d9824f0792067c260855b037230541e687fd0f2a1eac3a4827f099e07f41138b3a879b00240528c9f050f016c21783c909823144002844300be009c12280d084ff1ff41ed87fa84db067c628847700a2094c12b813d079200141e38495093209b4016824b071630540cf81b9079a105c14384cf0ff61f0c3f186db0ce60064171849d04fd105e1a383510f7d0f3613987fd0f8a1b745b9801912fd0a1e1438a5d0ef10a1e0dc84cf0ce6195c24e8257049e0b941438593085e05343ad87630d8a006413f424b833e06e4360871f0e161cac3948b8705ca058c1aa824b0b2509b6005835f07820ecc242424b84ae093c2178435029a1c32082c6db0d86105436f40698a961c6a028c00500d2073c028825304ae04f40cf81b9049e002c1e483c704e6092c5fc810508ee125424c839d078203fc080835f0c1e00b41fd846f0b7e09b4281855b056610bc22182cb00be015c2d687a50aee1f5c39e87d084db095c0cf83c707f611bc1278c8b029a16cc136439d87920eb41d98512820b094c1258bf900d2073c0288257027a067c0dc800b07920f1c277853103220f342d88c930782183c1a08bdd020a11bc1eb83fb06be0e74202c7850dd21e1c241877b07261bc21cec2530a620c4e65b8d3f059f067c0dc86f90fea1fcc1cc847b162d0416002844318a2017c0138105000a014c39986e90e221e0c3c386a500861054105424b80d2073c028825304ae04f40cf824f001613bc061863106262ca42a281ab0496327c2d7814d08d631441e483c7092a0e741678071080a04165708991020a047c38544058ef21d543888783086a037a082ca47020a2ae21cecc5107920f1c24a8823148e2b8417587d70faa0f6c38d43138016067c03480cf078218c40618005039e01441298257027a093c1e483c709de06d4075814b0626156c4138443092a11bc1fd828b01162dc4165831f0a12208a189c00b033e01a406783c1000a073c028825304ae0f241e38191088a14c4235849918a216cc1af802d04db037c29d40cf87920ecc07784bd036901a60cf825304ae093c00583c9098201a41d683b30a26137c0f880f3029631e4067406980a2094c12b813d049e002c00480050782199c318806904da0d7c0168d27011909b600480a5049e040c034805f0cce002c028819f03c60f242608257078e064c249882709be1114067c46b019d01a612780090cce18c413980a50206002c1e4819f098201441298257027a0014029802700c20b3c0a6831f04da0f2426083c705220fdc5b2806884db094c12b813d001618c40028053059e0c7c139819f078e0fec2bb846f1916209c1ce4051800a094c12b813d00160144136805906260eb466d4313800a094c12b813d00160024028826d00b2074412786670c620b2a156c1a30ed909b61e4819f03a2130412b824f011a0224091805f08de110c3cb81cb88860f2426084df019f16cc5254051800a00240eb81d1014a0f240cf84c104a6095c09e800b00a60b4418f805100d3137c4d5405187920f1c27785b10186209c41184950a11002e1e48005078e0efc005805105ea0bf417c80690396033c129819f03222b7429880570c4e0c7c2288005005209cc330857703fe0782067c05105fa001417c81cb0052005c03482f5001609cc092826d019e2b7c02b80dd0c4e15dc67f831f1279033e028801705fa001417c81cb0052049403482f5001609cc1e4850f0a1a08d4067856900aa0c7c06e857719fe24f2136c051002e0bf400282f9039600a4092806905ea0abc00583bd07920ab417e800505f200a417a827315be14c45eb805703f2088406e8577063e205c0e48cff0c6a347c4c8877a8397014400b8069000a0bd417c82fd001609cc1df83bd0792072c136840515be14c402b824d04421e9418f841708b60534030858d09860c4c3d78c490f7d105e00282f505fa015c17c827307920d2c62987190aee12f42f784df138a047c4a1440584da072c02882f905fa0bd4005827307920014287850d025608d420680cf0ad231a41848055063e027c62989b10986137c1c2818d139d09b60e58051002e0bd4157800b077a0f2413682ad8a1e14340f7837e84db072c028801700d20bf417a800b000a2b7c291826d00ae189a00bc171002d09b617a82fd15ba0c7c0028057055e111c13983c904b208ec11f84c3088a0184202846904da045c1f784df154226f40d389a084db0efc38c80c0839701a402882f905fa0bd400582730792001412b8253033e074c0ee813d097a137c33080570aee06442988627063e046c4e2419184a6093c1e4850f0a1a034c0f84069800a014417a82f905fa002c13983bd05be0f2422f846308ae04ac56f85210a4a015c0348c53097a17bc26f810b0322093c0ee814d0e3201840808a950186059c18f85fd025a273c26381ca8323002c028845f05fa115c095852100d2314c1e484bd0bde137c00282f515be015c2928463055e0efc1a582590e3208d411f80bf0a26018455080ed06da039c18f89bf055a2682034c00b00a20bf422b812b0a4a148423183bd0012) (q (ReplayFast.packedGroup 6 0x16b659484d306c216460c9857c835306a4514454b84e60f2400483c7014a31641b48363016615445da83fb093204b428fc7250e221c5c38f839d84ce19320d4c1670c62002c19083c100a20f2424f839d01a6143c21b83c107d2002405284df0206094411f84450a3e16cc0d48a068a3f0f0400283650012029456f871d005e2f6c02c831f0352268a1f4c49f06d217bc26f439d893e002406a85eb046202941b484de8643014400583c9000a0eec1d683b3073a09cc159850d046a08540f880cb04b203cc0778155035e130c51484df09d2010429082ad18ae0f540d9817d15be0c8402982cb0f4a037418f83b487ab10fc05bc14f0605014600583c9033e01440e984c1016e0d9c1e083b30397137c51440b787aa01440ee81d3033e095c127800b078e0fec1f4851f016e0f041d980f30296072c63c846c8a3f067c1e381dd07f604b2210c46d0b66037a1f4c3c9033e01440e984c103ba1c4c3958725094a28a21eac05104a6093c0058bf9073a0f0405a80fe82b30dec04ec1ff0d3e147c3604051833e0f1c04e824f0012094c5fc839d0cce07440ac83fb000a00b41378051039e120c1bd812d0e221c5c326827b15c10dee1e383fb13221e1438885910ee10566028809d049e094c5fc839d04ae0f240ac81910a260dfc157841f087e0534181c5b3144909fe2638d3f07d226420acc09d04a6093c0048bf9073a199c0e7800500160f041af80e5033e014424180ff0c1e07441a081010372095c2ad826304e6056428182b305220044013807102760b34136c8611a7e1dec36a86f9040a2a7c5ab4159849e02741298bf9073a09cc02880090cce07440cf8263039e002c1e0835f01ca120c2048291002209b408d815884db1b04388872106061cb20acc35f033e133c067c7850d8e1e1c3bd8b050dd10276028800b02b2033c290800703220d7c04e40cf83260564136819f0016078c06783c106be2d04028837b001609b40ac819f03c6033c1e080c309de0f54066808f04fe1082234c7cf0fba2a2c3f744218682133c39287270e3611a438f427f800a0d7c026841f004e09fc4c883e9099e152a1f4c6d50e42004c35843d586f6002c028826d02b2067c0f180cf07820fa4002835f0682030c277805300b2108407583d5036a09cc59482910b5e34fc1eb8475059d10861af83410812067c0dc8257078e20542108011083e34fc23a87f5071e1be41cc8b6c86f7002c028826d02b2067c0f180cf07820fa41af80c304a6095c1e483c701d214ec1bd82cd085a16bc25e81b501d62e7418f850886f70d7c1bd84cf0e4a1c842a5c3010e4d14ee3c286c70e221ccc3bd86e9023208243144517825a1cac390869f0dc611f402189a887d3094c12b813b02b2002c0cf826d03c6033c1e0835f068206e427783e9036a127c59484c71a7e1c843f98517011e1fd437c847b1689145e00285af15be012c62880270259133e08c811b13220a2c57044c786be2d021f4c1590016067c13681e3019e0f041af83e9168210866288d3f0cf21c8213fcc510ffa1c943f6877f04fe11f452043e981d6024c1298257027600fc0ac800b033e09b40f180cf07820d7c1a080c300a210240028adf0846023c14a81f500220e3c1f487ed0efe108437e438f8d8e1b5435f838f0dbd0fa60cf81b9015a166c3418b0b098e1ba41f4877a898f19ac3818b490e09127636087250e2219ac371415980a2067c005800902b203bc05283c1039e12741b544698746188a0acc19f00a2002c23483b307820dac0ac81cf098d0aae1e383fb000a00b436087110e2e2e1c34f80150555131e0cf849d8632120e1e483c70a4212520acc00b08d2327c0cf83c704da0fec002802d0186014412b84ef03c6064c23b8521011e0564046803f025a1b8c458872c848b1e343ca86eb0f2215043cf41598766093c1e4819f0982156c217805b078e0fec002802d04ae01840688b65048a145c392815904fe1fec4168c3288d3067c13680510792064425e8521036a064c0f1426d80a2067c0e881d704da064426f85210632114600480a50792130466a879d0eda1e4c23e8a4c87b7002405283da84db00240e880a50792067c26081d700a2002c1d983c104e609b41af800706670ccc19483db8ffa1e543f6877f08fa29ca194c65f0f3a1db43c9847d146228241948a4c8667002405283c909821b5c36e86c70daa1b2423e84a5157a0c9434b426d8766093c1e4819f03a213042ad8009014a327c02d842f03ae01440dc8253012204a43298c3f00be184c13686d70d9e1b0c36386d30d921b1416e8203045a055c2ea426d84a6067c1d9824f07920744260855b00a202443298009014a327c0948c3f0c26017c00583c1068209cc199826c879b297c46e838484db00440eb81d103721e543bf87490ec6080c1168157196101460cf8257049e002c00484ef00a209b42358c6d07b60ecc5b283cd078207441a080a50cce327c06180cd0c6201843088cd5082f1e643c78a8b0f210f6e2428190879b002c0cf83c704ae09b423783fb08d631b402882530792002427783b316ca0f041a0835f079a030c066808f0c6214c41658499039e02941ed8d2b082e1fe43ef8a8b0fa1105e69c865f10361e621edc009014a0f6a1e6c25301c909b6028825304da14c404780e484db0144129824f001209b40e883cd02ce) (ReplayFast.packedGroup 6 0x9cc318813500b603c407581af021a0da41b280dd033609640aa82e502c6156c2a384d30d22064c09480250196023c0748003007e01cc2df82db01a22e0c285857508a500960058321078204341b48051000a04d407880dd03360964172855b06ca03ac0d785470d22058c1e386310b5e2f4401287350859066e06e83c700160c841e0810d06ca0d841b4813501e2014407581af0c62030c12a81ad0b5e066c66181ed059604fc14a8c3f024a088c1fc812d0d8231fc24e422384aa014409a800b06420f040868365033618c407880dd035a16bc0f6813f06c200fc66181f901d606bc02d80c308de2fa42a3842f078e0f2424d822301ae169c30482450f2a1ffc3f6877f08fe29ca122ccd50f220b743c6422399aa1baa0f6c005078e0d941b481390e6a109c38e802d011a162c030419b80160c841e0810d06c206b406e85af03da066c11181c1800e064a0d6c221011d066e318800500160c841e0810d06ca0b2c0f681f901ba09cc06184ef0b5e01641118249102e064c23b877281bb00140058321078204341b2836106d204d4078805101d606bc31883c902ce130c62080410336095410f8523042a149427382cb00b203741f7843f029a06a62d985e481bb09cc002805901ba00b42bb808d0392046418f899104d1066e00283c700160c841e0805104b2058c5e8873503361484215846109cd066e0b1836506d214c426e86910049058e0ba816b00c10096094800504e62f44012410d826a03c402880eb035e18c4061800b06420f041a0800509de058c086819b02ce06a412c8bd11882148421d82870dfa200c3ef874906521f420d4c3c90a4606b20cdc10d02c611dc1e4813501e2014407581af098209cc005832107820d041e384ef0ab60b9412c8bb103f2148c066849509260d8c1af819b024e04941eb82c7187e037440b8249073209140e68b168337002c190816307920f1c09a80f100a203ac0d784c10ab60b9412c852309260f041af836304e6001401683fb0f9213542058724821b058c1e4813501e2014407581af09820c841e3810d0ab60b9412c821f042e1252086c163079204d4078805101d606bc260805b04e60f1c26f865105c210fc1fb810d158a04fc03085b3007e01c455d8a6115a6066c4cc4163879204d4078805101d606bc26082730352137c0b18b1b03820b8421f8ac50b662aec1928a6085c30f2456f817703de143a0e0c3c90982137c3ca877f034223720b1c13501e2014407581af0352137c0b3800b06420f041a084ef05c21ff43ca86fd10061f7c3a481c1045e0e9c104853f0d261a642b98bab099a05540b183d706660c143fd42e1835204d40788051078e0b8419983970a8610aa1cbc1a905c204d402880f10666059c0058321078218c40028bd10e690cce1e481ef04b2149428742e18352059c09a80f100a203ac0d786310186002c19083c109de0b2c143c3c90982137c1a0800500b20ccc143831f00be0b843a7870300921f5a170c00500b20a1c1a081c107b61d0c37287310e7e1d4c1d3822d08720b841cb868c87b709cc53c83db185e0d9c32f86be87b7082402487cd0eba1f6c1d3822d0872055c59143338f221e8437587370f1e0ca61d382e116c506a60c981a8850f06844d642458792130466a879c8353014409a832101e20f2407581af0982156c17281ef048a06a43d84245826a0c8407883c900a203ac0d784c10ab60b9400583c1000a0f1c221805f048a0d9c1fa81271a6d091609a832101e20f2402880eb035e13042ad844300be0b94217805b04e6002c1e083c7048a0d7c1fa81270f920a1c40042458792130419941a980a204d40788321079203ac0d784c10ab606a404782e503de0964111827300160f041e38b65048a11bc09f8565167e0fec05c835f06650916028813501e20c841e480eb035e13042ad81a9011e0b940f7825904462d94030827300160f0400284ef081207dc09c834b0f92316c1228d2b005a0d7c19483da848b0f24260834106ce0d8c12284870d2e1dec23d87f485cb051c5f241a98b5e088412c8531028e2ada09ac00b06420f040d48c9f026a027c2a5427f825a1c4c6048710826b06a464f82430c62030c005832107820d04028800909de02940d8849f0a8a12d40a7827f05ca064c23b841307ae33cc0c78cc308d607e41f382190812026439a803f0baa132433686830b8e14643a8876902ae04d22eac80d11621c0a209c00b19e611b2172c27f032600240d48c9f014a014412181b1096a09fc2a2863104e6002c19083c9078e13bc17284930b5e08840c742e5848606c425a83c1000a0f1c1af849107ea180c6798cc30d22049c0458b71059a104a13fc1a900a2090c0048c9f014a06c425a80930c62002c19083c1079200141e3827f08ee126424184950a460d7c16585af164e096469783f50d220f1c1fa8129025a1b043958b8716f509fe0d480510486002464f80a5036215140a784b5012609cc005832107820d042ea835f04fe0b9418087dd0ec21fc421a8a2486030c043f2847d144d0c0632683010bfb0634524430185b22742172c77f0f0a1b1c3bd87790f0607341d182e50a661ba406683010f0109fe00281eb04fe009c145817d0b9d09fe0f5835f052609fa2eac0090352327c0528051048606c425a800b06420f0418c836a8353002c19083c10352))) (q (q (ReplayFast.packedGroup 6 0x4f40b18101011e2d34342433386ee1884302424581fa002c1d8835907820bcc15782f9000a091402a8057043a092430b813d02c605ac08084430642059a124c19f00160ec41e485df02722e4411a80ed142109160cf800b07620d641e082f3055e0be416f83c709de091421385df08560edc2928bb7172213b409d844300c216cc24f83d704a2055408081670af5091600580fd07620d641e082f3055e0be41e4813f048a0954124843f025614c4313831f136e16cc0a780eb17f22842124c19f00160ec41ac83c1096613ac1408ca2848b04fc0cf800b01fa02841d8835907820bcc15782f9000a0ccc09280e704862e44190825908ee110c291864701d6038c18f8b5b0416091449e40e7827e002c1d8835907820bcc17c843f03d604ac2d989b7063e059c11080e6848b067c002800b076203f40508333024a04fc1ac83c105e60abc17c824317220964291824504910cb600580fd01420ec41ac83c105e60abc17c8005078e0cb40cf8041084e330c02b8cf317520c7c1998125127a09244da8245988a0bac122433386b20f046538289024d0cb600583b106b20f0417982f9065a177c0c9432d865a002c1d8835907820bcc002833300ae185c207836b82c60402199c13f00160ec41ac83c105e60cb40718328865b03f407580ed00160ec41ac83c105e60be41e48005078e064c67985df0296103c02b8ba9063e0cb469a8492865b110c2d78418849304fc36186c10da20a7c34d40fd81fa095412b818f000a002c1d8835907820bcc07e82510206058c02b82e501fe0924190816706530c7c4d243218966156a124c00500160ec407e825102060b94030808504ae09245c48ca68493002c1d883590782001417980fd04a2040c0b1805705ca018404280ff04ae09540748248853f011c54e820a8493002c1ac80bf0782198400282f300ae030c1e483c7062a2d3453885170a7503f600583b106b203f419c424580261ab20fcc4e50e3d07b636f88b10d7d03f600583b106b20f0417982f9000a285c0f5806101fa327c08181670b66093402a813b053d07ae11f814c818f002c1d880a318f608ec68081b5018e0d641e08a1705f6053403040c78016028c0da823b035e074c00281cf0762074465384b700a209c419b4051878e0fec1e48357065a1264012c12d045e1c42005c00b00a20c841e081eb06d20d84012823b048a06c2012c0c7004a0c8400480a5038d07ae02880c718da10dc012800b06420f042a581c78b62347407f419b83261b5c36386cf073a1b4a0c4c1cd08363282063c249048600941e484ef00a20c8400583c1033607b400482870982333424f8341078e031c0fc86d70dba071c0c481eb058e0fec09686c083d71b3c008869107ae1b4c171870683131b740c483c9078e0d7c36a849908fa292419484b103d61b1436d84350da50ca61af8189078e0f2424c84cf0d8107e60c48243004a0f2427780510642002c1e0819b03da002414384c1199a324c02d849f01260d0400283c7038a07e41b5849906520ccc008828b004e02b403b85a1192e34fc33a87f10fe62324390433380a2002c19083c1004a066c04984ef03da127c649805b00120a1c12183c9098233340fc836b065207141a080ab0b4219d41998bf5099a1c841eb812c866706241e383c90932133c3954329838a0d040f58329024a04a459f825502f20f5c07280ab0a7a166c58582e0865307141a0801100460a2c05681270b36167c2d0825502e62c2c2ba867501ca0b845fa87f114721ac2170c7f30e061ae43a78393171d07e60e2824307920f040f68009050e13046668c93093e024c1a083c706be07e4163801118961a4409080ad01c60f5c1fa82590b4211ac1f386750812133419442c7878e0494094817b07e907e624f8005078e00b41fd81f9025a1c5a0fcc12d0e4a1c7c13383a30656187c2bc8c64818f09241218025079213bc028832100160f040cd81ed00120a1c2608ccd093e024c1a082c705c20d7c06387850d8e1dc40e6815f015a168433a84cd07ae0f7c3488bc082bf004400c80150e2219bc35240c780160c841e0835f048600941e484ef00a2066c0f68009050e1304666849f01260d0400283c71986063c208819319e619ec0fc8219043611dc199802d07f6104c1cb815f0f8a1d3c3958807101a1054063415f9942073433686750cee1a0c2d080ad07b63114183801902be1e8c1148baa87b714643e38809018e1cb21cbc6dd0d8a1b3c36086db0d96041417682290c810cce1e38127024a0f5c1fa801108d6102419484c9060a19b436f86830a310ca63fe87e50f8a1c0c2a0880c860b13240e6893085c304343bd42c786160144004832100160f0401284ef033607b41248287021a090c1e484c1199a0dac1e38499098d0a1e1218369096a199a124c4ef00a20c8400583c1033616b40f6424589a61642117c1291322193408c8ae1044709ec38b41ed80120f1c21b8599014a31641b4836301662ed41f4855107f604b4390872b0e261c94388872f17ea08bc5de85a28337002c1908025141a0f242d8850f033616c407f823f04a20abc6a685b30306281a0cdc0250b620f241908a0d142104d63c8875708721e82086c3c9078e064c0c785230925037637587370f1a1e4c35382ef0726005429a40d18d7e1b0c021869a804b002c19083c100a2) (ReplayFast.packedGroup 6 0xf1c04c8045008204ac1fd8cf317da0ca2022c00b076203440978099008a010c53a80e3000a00a403583c9078e143c2888243192605940d284930ada32ac17a82ae834b0d6c19083c1087a1fda0b2c3c707f204ac25985bc8087034407180c70016069402180ab01ba001c4d28133144503760028029078e03741fa8165037b04a40f140dd878e067c1ad899509d902ae69a800a8087002c69a80d1025e002c1d883c9078e010c24c89a506b622a418f40438086034409780c701c603740df8005034a00a41e480ab049a093c11a8243024a143c298841f063e142413440ab81a204bc00583b101560f0417a83288157011400583b101fe024c068812f0086031c07180dd000a00a41e3835b0156045c1fd8d0c815706fc67180ab0b362c2c09782e1000a00a40de812907ae0b020dec00500520f1c1fd85170e210696022800b0762094408081a502e201820d2c04504aa2fe400583b104ae0014068812f01c600a418e81a5135e09c453c89a50066254413c85f6834b0f1c04c842b00160f240b2835b17220f0428982c3034905960028029078e0b1c1fd812d05550346022800b07620594068825106d50596071800500521cec3a389508133002c1e38521000e026421483571151034602180e3000a00a400583b1079204fc068813b15f609341298525024a143c288816517220dec0ff868a82cb002c241800706b612cc190856d189e13aa021c04501c6001401480c700160ec427786c90d361afc02186c3027e102406886c7037608140de813b15f6094c29286cb024a1b7c11386c1173205942ec41bd82e605ac69540d1842e33cc09d40438d9e1a6c17786bf000a00a4021806b0d8207fc0de820880d7075c679812480871a6c35f804302c21b3c177800500521b1c49d81ff0d820344092824f04a604045fc805b0d9601ac2ba89f481a309545fc81810d95011607180050052031c0618045033e036c06886c90d361afc36381bb040a07b40b08043127607fc360812502da1b14116863283db0344071804501b6002c1ad86c303da04fc62085210439034600280e3008a036c005835b0052031c06881ed188207e4106821d833e001401483c709da087456f8b3f07f1087600280290e761ccc3a38990841b1484268813f0252343438541f980160d6c0cf80c3018e0ec42748d490a42338c09f83390e6e1ccc3728745012606fc102853683db002c1ad80e302bf12cc1388c8881b7002c1ad83b100823104259856681a30ec41ad83c105be067c06887710eda1ba4352815f037e0822068c19f0186001401480d101b61bbc02186aa81b70ec41ad83c1025e0c7c17a8203038a0b7c14d835301b60054021895b0dea1c040ce81a3096619a438440db8406030c34e86af0a36034c35a838d073e2c4c06d40d184060714002802903da0a6c49d8019002a1a7c34e812502aa03420f6c203038a1e3437786ab02c203460ce8632808b030c07180050052031c27781f9043a011409483d701a21f1436782c10f19034606380e309de030c0fc821d008a001401482c703ae04a41eb817b04a604ec10680d10dba1ae411b878502c20ed2068c0c701c6001401484ef018607e410e8045058e06e40eb812907ae05ec129813b041a0a6c1a882c101a21b1c0c086cb01a61b6420e86e10b5e07b423d86de858306840d1853c85371b24353848f0dd509160d081a312ad083639b874f0e661b0c0c681a116f5011639587130e2e1b0434f86e3039a005417782090e16011409f420984120584021882100dd01162048adf08461cb438d8395041a2e640228ce4843b07e4071800500520f241e3811703fe0fec0f0821d046e0f7c37786ab008a010c3dc8ae90e7508de35c8703008a010c3eb8ae90e9d0876071800500520f1c08b83fb03fe25ca0fcc0e3000a00a406383c707ea04ac20480fd81fa04de0028029078e0fd409487130e2e1b0434f8b870e522d2c32d81a10b420f92095c00500520f1c1fa8129027e04ac38b86c10e161a7c5c386e3002a010c49f412b878e0fd4002802901fb07fc073c38b12e5038e00583b1001200141e384ef06b20f0417c82f301fa0284122813701ce038c10e80c301aa04ac213842b076e141458184430b66329c33080df03f104ae071800b07620d641e082f3026e04aa10ec0e301ce04dc00583b106b20f0417c832d05e60abc06383c9043a2fe42888513192601846608237079508761d8835907820bcc17c83c7049a040403083b70255038e09b80c5818a038a073c13700160ec41ac83c105e60be41e380e70a06109c09580cd01c504ae09f832881cf04dc122832d00160ec41ac83c105e60be41e483c7087e04ac10e842b01ce09545a68530843b002c1d8835907820be421f812b026e091407e80a1000a087c09d817302c6329c3308472826f002c1d8835907820bcc17c8005078e01541bb8427090a001400583b106b20f04179805706ee04dc17c83c7084e102402a821d007e091419680fd01420b7c06384ef04861414281825903c60a6c080805b00c2021421782c1071233ec40386db0fc60b6c3ea43898d721a6c35786ad05b70d541cf881885831ad467d88048537030c69286ed05b60a6c160433382ba05a435142c18dda0b6c1c4839f06660b021bbc00500160ec41ac83c105e6015c02a821d048a0cb41e483c70c2e)) (q (ReplayFast.packedGroup 6 0xec41e48101192608d4289401f8086002c1d8805f003e0efc0388077004a140c1598073009a00bc2d784430b620cbc2cc40738016031c00f807100ee0d741ac8c3f004a14142818005078e0d6c1ab8341079213bc03983f507f604bc56f82c70932016412980e5018603ac20b81a1090e1dec0c087a880e7002c00f835d06b201dc61f835702520e84005801f06ba0d6403b8c3f02590096005801f06ae0f241ad83c709260d741ac8077187e09c40c98073058e0fec01240738016007c1ab83c906b60f1c249819301fa0d741ac8077187e01c41218341018e13bc12981b903c604a41eb807301d603940f88313080901ce005801f06b20f1c1ad835d00ee30fc1ab83c90926064c06381e302520fd41eb804300e60ec403883bf068213bc2d8833b0186023c2a2846b020a102406740fd8016007c1ab83c906b60f1c249804300ee01cc1ae8359187e0ec403882430682031c277804b013203f412c813d03c6102409483d7115e033c2cc832f0b62030c082c105040e08143824105859e121c0c681a10f6503f6005801f06ba0d6c1ab8077008602641ac8c3f077e169415783b10792094c10882c70a2201441bf80eb067501de005801f06ae0f241ad83c700ee038e2498590818b087c309407781c6002c00f835b06ae0434071804300e2140c159850500160ec400f824306b20d741ad835700be031c0628d250b5e16c4049832f0ab6110c62d869107ae01dc0d1879d0d921db43c9847d16f5038e021800b003e0ec400283c7077e01c428182b30c320d741ad835706820f2412b8253037202343098011194e075c24c80c504d901de50c8371147501c6021800b003e0d6413883c706b6017c063831d0792111425f807107ea16cc51f8a4b145e068c27a40718086038c03b80710016007c1ae805f088a0efc1ad835706820c741e4846d08d60f5c20480070326031407e861910ce0acc28780cf06da079469f86d50df21fd43f9847b168e06fc57a40fd81c6001400583b1003e0d74653804300be11141df807708da048c23583c9078e03f4287850d085a08d42b440fd8086002c00f80e300ee017c22283bf08d60d7400283b1194e11b409183c906b6031c25f852504b203dc5128cd50269038e021805f088a002c00f8359000a0f1c1df835b018e01ec0be8c5b08da0fec1638191090a2b7c6a6805880f70f2425f8445078e0fd42d9807a803f010c02f800b07620f0417e87f7003e0c0a03dc12901be1cbc389872b170e128c54a401f8086002c1d883c105ee0abc17d83c700be1fdc138807900ea01ec17e80c70792090c19083f50252007c05080eb06fe012453a851104360964309842b0a6211dc12580e701be2c544b18c11184d012609483c707922d34012401f80160ec419b4019878e0bf417b842b05f60fd4094801901c6007c371871b00921c2a00fc3c707ea0e2c00f40e385f60f1c17e83f502520bdc0828c4505d60c1c2ee80df086a1f5200cc3c707ea04a40718105188a00640f040e3878e0fd4094820b170e270206dc00904b207bc0d680d48087002c0718043014224b406d40dd831a272206dc00b06ba001401580ba81a31a9460b8782808b12cc19e404381c6002c1d883c90086011410c80dd01a2067c1ad80db00820f0453a850f04860c843f58c9281bb086407281930922023a068c045008608642f0804500860864300800501c600a4022812f0252027406880dd01ce002c1d883c101c6001401480c705ea0abc13883350a8a142c1c38d3881bb002c1d883c10252031c38b872103be03f417a848c81a300140718029008a04bc094809d01a20372097c3c707d6158206ec043008a086407180c701ba063a07ec1290d821c4c3958b87039a091206ec005005204a41a083bf04ae06e4237812d0d821c4c3958b87048903460e080448157001456f841f00ad011602180e3000a00a4063800b07620f241e38045044202ac0b3824301a2031409584990a62102406e83c1025e22bc09481e304b2116407e40dd800a00a41e381db01ba078c1fa8652825f0ec42cc8243000a00a4028832f010a304a095c35b02bd034600583b10cfa034468f40dd88c6117c0de825881a3002c02180ab0762011433e80cb0442038c0638521091203a411080050052034402b8bb3025209fa068c00500520f1c56f813d07ea05cc13f40ab808628d4022c04301c60014014800b07620f241e3808f008a0d5c1e080ab092a067c690850f0486324c19084b30fd213ac0928c4e81570c6c0054045800a00a400583c9078e126c0728d2104aa094c287812517220562021c0e3000a00a4063800b07620f241e38043007e01540298045025602ac24d80d102ee108c17a813d17da0f04129835b167e0fea068c0dd02aa05cc068412b800a010c0298055007e038c01480c700160ec41e38adf043e109430b8685027a05540b9816b07f203442448163088604042d785b301be2e1c54840d1878e0fe40028029025a1b0438987290e2e1a7c0ef81bf05da2d9a022c0050086014c02a80e3008a1454020842519e62dd2022c00b0762011406d809906ae28f4679840e81330f241e38098808b002c1d883c9078e29d42878511192601141e0856d06b602662498192808b0b240b1840e8087010c022819280d70e1c03040458086038c002802900d60344097800b0762) (ReplayFast.packedGroup 6 0xd6c1b48365050e09bc016838103b60aac192822700d611b40be82c1813a2292155c195001609bc0ed87f910061efc27c827912fa25b2035c19f001203dc07c806b07820d6c1b484d709ed01ae17e806a8547081c3fb8c7907820a1c222429f92fa25a2143c35b001600241438cba8537002c1218558852b0d8c5da427f831a062c643426d836a0f242d8823b097a067c0d74269897e0cea130c2af05ee0182125c4990af9092631787a3002a1aa211bc09d041b00bc4b940cf8c8e033a0cac195056608340ca83ad05650836005838083cb07944f9419580160654123820c840f002c0ca82071926091422282370f4e1ed412387ad15462a1c1ba8a6c848f002c1d68382848b053c11f8bf2846f324c1038237088a085a11bc00b048a07a454689e709fe08da122ca6713b6051411bc2d70ebd08ce0a78647166e165421f421d93b208745294227801629440f48a5a843b0b5452a4217801629b40f48aa2841b1eb4104c00b04120dbc537420986e6002c6844207801620441594201825a2554436895283f32f4c3c841f58ebe1d8c133875a83e3331453541ef846605320f6c0ef078107960a289de83c70bf403041e1827a346c09f41df8bf2182a0edca1b14c907560fb8455076d039664f80e4838307a451541bd8aae27f208ec11d07c102a6054899a836f0f641a88592835b0acc07580f9070100e601c82d519ad06a619182c4834b002c58e400d8e1e1c34006416583a205920c8c0390ad505d615b867104c20c2c13a82a2800f0c2c0038d3e82cf0be41f6800282cb05b4092411f823e04220b1c34f0a65057e1008ada82b30804322408186160202099c2470ef904ae1e983c4821b0b9c174410584761632080c4d108e20f44249821b180d03f626083af097d039e09f81731685039626184bf1156075206dc35b078103660eb818e81af06fc0e6879c819f2cdc0c740c78466342a062c00500ae1c34398875d053e1a8a047c18f0931019e047806701521cfc15f851c815304cc4f0408f93ee16ac4f9408b915e049a040c081177211e43c2408188fe2ee203dc73104061d5203bc00500561c64039c0790cb901c63bc84390ea9019e0a2899a809f05b4092824f0299012639886a3008e1d72021c2fd102500be1c58b86803f09c4452401984ae0302005c00b000a0f1c1d88043003e00bc2cb807305ee0064012c13f018a109a00cc043000a002c1d8801f005e01cc17b82fb04e20efc2cb802507920f1c277842b0092030c0668337066a02840768cb90bda013c2d7812b0c560fd400c404f8086007c0058025005e012400283b100e60efc17d8271066e03b42f68597066a32e417b81a8809300141d8807305ee0abc655402f803e0094021800b0762001401783c105ee012402c80cd0cfd0126021800b076200bc1e082f7055e0bec03f82fd003e031c0248c6f026204046498617049201ea024c0430096002c1d8802f07820bec1388081004a031c1e48337066a03b40248503043e12fc0cf82588093002c01783b100860f0417d827100fe0bf417b83c71882109c0958a8907ea0122017c03f004a007c02180c700160ec41e48005077e0d041ab835b06ba0d64138807701860334038809301da0cbc2f6802f00b207d40ba8011194e189402785af0ab60a54221808b081211bc1eb8067015232b2033c59b0b422c2c33a80d90dd21c0c03386f881170a541c780a90b362c2c06c86ef0de6097c37c404f822e010c00f85ed188211143288adf024616cc5258a3f145e09dc0db402f8792002c063801f06b601c401f8043009e00ba038c3b10676327c25f402f804a01dc066800b06ba0d5c31883bf0596001c0c9840901860d6c1a0801f0086024c0388293005e00441c780a90b362c2c06740718086007c03b80ed0bda002c19783c70c620efc16583b1088610a42cc807080ef002c1ac835d06b60efc00f8025092e010c1d883c9078e04c40808c93088a093c128850f06fe022c15786911a9a0fd2039c3c106ba01da012c0250186007c021800b07620f240048005078e13bc039808f188214442f58243014217b406b83c105f60bdc17e880b04e2109c1908b2507ea016431580198032329c34881d7092a208c18a8a4706020bac3e740d78086007c01280731882090c2f6800b00120ec404785eb0142024c1e485110186001427783bf06820d5c1ad8359065e02642ad84430526165c0be8011194e00fc0f78123037211bc204838f015a166c58580cf009e0a5423480d90dde097c37940cf81320f241e384931a7e11d406b86f880e70acc012804300e616bc067804d0c31033e00f8073193e010c121800b173e009406180c70762001427780cf05fa0a4c0be83c10cfa329c01180db06820d6c19781d7082e0f1c1e4849901ca11a40c6877104be1dd2072c1a31549033e01280730b5e06b4074800b076201cc1218043003e17b42218321078e327c2cc832f07820bec1fa80250b5e06b45cf80c7010201fc02580db102a04a42988d2b08ee177412580e71822037a039c00b076201cc1e08043003e0bf41ea40738086007c1e48513046a17b40058b9f076200141df807300ef02240438179194d01ce0128167000a007c00583c90a260ec4669832f06820acc06180c709de11140388059082e2b7c2d981a3149501c622283bf005e0c0a012c01f0016)))) (q (q (ReplayFast.packedGroup 6 0x8141fc863f024a110c128815503e606c42aa894b0256005204dc003029a067c04d84ea800705340b2805301d2002c297819f0036134c26883c10d22000c025820502fe03d409c420581e6006a0bfc54f0252006c0a7817f03f5012e1e3804d009610aa029c041029a1224138819f0036014c26984d107821a44094812d073603cc100871f0d821b8c39087110e2e0274171835307260814043803f1671014e0a6800502ca067c00d809b078213ac029802d024207ee07a825880a7006c0a6809b078203cc0cf84eb001200141e3800b02ca14bc0fd812502f21c7459f825100a610ac0f982cd06f203520fdc005078e0fe41498adf083e015418f81fa813700240cf835b013505960a6819f00360024110821501aa0eb41e0836506b60da4269809b89ba13f421b86910252026a0a6c041033e006c00580090a5a14a412682550442085406a83ad07820d941b4836106fa0abc605841f040e059426b8555029a16cc2fe8b40840f09c43488129011a0b020fdc09d127507c64a082b9131107a6220827d04f22acc08c8c1e83b711041e383f90e2e17fc06f41c7970a01ba0e0c73703021ce2023c6a50e66011c3ba41ad863e05c608089b4810302040b8877a832b0744163418f968205c45134189878e0fec4b9811b0e4a1cac36087110e5e06342508188816b0efc12b80b517b50566128825503e505260a4815902e302045dc847b0fe505661e483c70932289a0a4c77f0ede1dec3aa861b0f121e1c0408229072205620a3c19f17b104ce0da8c57097904c60e981ae8257001401480090256259c0c0824882571d5c3c686c90f161e84353879b05de071411481fb08662c2200ac00500521db43b886c70d4a00544b34123820225d208ac3c9193e130a087c2b7131904061e3842b05d6158a07fc75b0d8a00543514051800a00b402840f98342136a07bc95d0d9102be137818e813704b466a871280d702744b94063833e0492011c00b049e094c0f9401b840e03fc07c806b004608e40ca800b003609c40ed8005078e06bc2f1819f03a600b41fd812b01ee04641114023832a002c00d827103b601ac0a18023044e06840fc831d0135008e07f80f9040d006e07f8195040e002c13a801b0236046407b812b0282076c03181a10045018e0358143032a081c08a85c30be234ec011c0f9044d006e07f806b040e040400d80f90bc5006e080806b02da04c413a80ff02860654103805b1296089c0d0810f0d9216ec31681330372067c3ce8355003604ac05781230046167c07b86a70aea28e41f0401b82660654080806b02da04c407f894b044e06840a1810f0b8615fc13a82070022162400d80631a2104ce0ca810100d605b409880ff1296089c0d08143021e170457384810d9209d40058125024e00440a083f303b61e7461885c5068e2d82098c1dd154d040607f8195040e03e41d8822704da068438940ff832a002c0e080ff01ee046c0358143160e002c53780ff01ee046c080819509f60e04393412b832a002c14f410181fe01ac10381010292051c004812703a20774333812b078201ac1038101028e03fc09383590262194a095c06b040e04040a380ff024e07740e88129022e05240a18195001600240028d1500f2076c01481110cce09d45e685c281ff01ac10381010292050c0ca800b01fe045c09583c106120a042ab81db0222170c2f88133096a0fcc26884b303f206045f8413388b6002c1e483c702660fd40e8827517aa1992095c0ff022e01ac1038101029206540058009025609c40ed8165087a115438e81710c9e06b40fc818103420e141138295014906b6005806b0286044456c8d2d02a618ea0b8c3c9097a12fc19785e282cb002c1e3843f07ea135c2ab412b80160f241b283f105160d6421f81650cc903fe080806b032a002c1e483c701fe067c628866104c60fec21e83c104ea0a141ac84bd03b60e04159815309b228a207fc06b040e04040a48147032a002c00283c704b2017c0e3812b0782116c62782f31a360edc09f81f101fe01a2095c06b040e052400483c702560fec1ad84d706d206c4333412b879200241b28c5906b2314421b843d09790406035810102e207aa080c29b032a085c035808501f603fe0ca800b078e046c08c80f707ee0fe41b283c105120a7a07dc7290e5e10c438f40f7832a002c53481e9152d01ae0ca806b088603ec10b829b0b6501ae0ca8207001603fc11381ad00d60654005828704e6076c12382090f821fe413387e080d7081c0ca80ff044e03dc030817d01f60f2403582870016092c2228665197606ac12c819704e6018c0f183c106be0e040d68101165e0a442b28735025634fc10487ee82030d7c13a800b08aa04041458153078630a42bf89910232006a125c195050e081c030817d01fe089c0f180fb078201ac1e48009078e0a6c2e784bd05460fec62c835f086e073c12542a380120af405280b50dcd0a1e103806102fa065407f822701ee078c07d83c100d6002c1e3835906ae0cbc6658cbb088a085c2e7813507f6060403881d704b209be10d809880e301c43c440ff81f606840498195038e16c407f8217047604d207dc207032a31e41d880f90766085c113826d04dd01ae0ca8207033e0a8c10b806b01f603e41d981af044e09be0d0813480d70654151871d040e078c00580050782) (q (ReplayFast.packedGroup 6 0x26e1e483c70936026408c807c812300141b282730016026c222844319761c7426984d70121026e002836106ca067c68c805f05ca00a4092809d0132064c26e820081330f241e3849b12b1025610e879081170ea406d404d808211dc2a6804c810f285400d83c901de03d407981af01c901360c6847703262d02020c00300360f2400283c7008208ec02681af03a2073c24a808701e60f04045808106ae0d7c1fd8091805a023e096807c81170f1c1e48495144d021e0da83c918f6327c25e404d8082000c1e483c7009a06ac0438493015e063a043c00b008208ec00d80ef0792028c02684bd0ab206ac24f83c1068209cc075809300060d7c0438193019e180c23b84430116004434883d701220c1436b86d30d9e1b7c04786be81231f9438187fd0f8a2034047c3a307321612045c195025e0a4c1604087808201340d5849f003603bc1e08341014609cc075823b00060f2400283c7092a066c04586470bda165467a8029013a00bc4c8808681170104051827300060f1c1e484950336002c11d801b01de013425e855907820d040758093000a110c045802d00fa0a4c0e481ff015a26442cf87790eaa1a942ba810c81170104051827300060f1c1e48495033601340d5849f003603bc1e0834101d6024c11d80c3000a065429c817b0696004401483d7011200fc07080870c9a071461780ad0b5233a2043c3850ef21e143b881cd05c617ea026c01b01de0f0402080a301d6000c00583c9000a0f1c65d82bd086e091412b8023039e111424a814906be0fec016842100f90106001801b0012010407780a507820d5c1e383c901c5010600183c9078e01041d683c101161254047808b00820eb41e08c690006002c65d804d0ada021a026c3c70792125413984df08a20d7c0cd804d028e02543fe87ff011b1a3c3bf408b80820eb4001800b01320c2c683837c8083000c00d800b079200241e3808b0326124c02083c106ae0d7c2558cbb09be29640468aab01a9023626f80050c0606840eb83eb0f3a1e3401680f70e260f7c4c9404187920102045c003078e0f2424a808b07820234047c4ab0af902361e383c9092a002c65d833b09be1144598816481170f241d983b101fa072a020c3b301fa0102043c3c9097e0f1c2498193001633543ce879f0f161e843b6847b09e2293a03ec19304e6147a028ccd503f1013613983cc808306d41d881ca8007000c03e808f07660f040058557009a1564217849f06820f240028051095619f41af8041020606bc02d825303720744297852d04c600b423b812d0135010603e808f07660f04028835f193619f41e4800b0aae12ac00180090192006c020804d01aa156430780eb06fa022c297809118161a4404381950581022e005807d011e0ecc00480c90036010406a80030782155c2ac805106be03ac18c837d055e0ad41e484ab032e0c2c1e382550c8e149c221846f07f6045c2f3826480a3000c03e808f07660f0400585570012032400d804101aa15641e483c700a20cbc30780eb06fa0abc05784990a5a14a4323841f08850146001807d011e0ecc1e0800b0aae0024064801b0082013406a8559079200141e3810305ca0144129812b0a5e14b433288af09320d641be80d9055e302c653841f011a08da028c00b076615642ab83c9078e09640d7821b0cca12641ac8050809b0f241ae84c103a6012e04f81ae8083023c1d983c10006002c1e483c7044214b4020800300fa023c1d983c10016155c110852d08ee2e8c2ac842f06820f2402684ab0cfa0d7c0488b27011609643488459032a012c11b408b893e06e430781d10206016c045809b8e3e1cac38b872509960b74306867281170014016812c809b000c03e808f07660f040058557044214b45d18559079200141e3849901160cbc25d8359115e33cc12c81d71752329c081805b01360134257409b807e10240558137005e03e4107408b879217cc260405180a2022c294408f8792000c05a84bf011e0ec40a683c106b2006c1ae816701d609140498a290136068c00587910d921e743d087930f1a04d417180d7074e058c12f86eb0f1e08845d18425083e14b439b879b08ee055c0db416787620f2413440d984de0362047c0b50006023a0a6c0b500060534047416599aa051a0aac1a114bd051e13981f9146502d603e800300360f24002814703a2074c0e7812b029a12f40da809301de03ac1e0834106be00b405a809d031105361d8867c828f0f240d881af014612f2095c00b07920f1c12981cf093214b2064c00b16a5026e3b5876709461d5a03ec23b0006090c03e808f89be0f2425f8a2880fb006c07a800b049a14b4127800307920f1c33e808e80830d8c2a4402181de006a001c02100060d946a840218006067c064804102ca002c297809b06ca0f040b380050042009c00d800b00120eb407a81f304b2035403e80e88043067c58f801107ae026c1b283c10812006c0058021040a0ecc21b80f5087e07cc12c814f0e9605542d9844d1452196c32b82ad0b1e146c178806d08a6068c69c805d0ead03260a6800306ca0f0450a84d10519026e1b283c1028e0fcc029ca15052d000e00183690782006c0778c56802b032400d400380160594297814d0082067c00d805301d2000c04d84dd07820054025817d03f500561eb800b0a5e00141e380290156) (ReplayFast.packedGroup 6 0x4fc03b845f01be1a7a043c01b0006012c17e80eb029e005400282f9005209c417a82af13c603b40bb813d04b2117c32980df010b01dc34f408181be01a638d8069150a26da03ec00305f60f1c1fc83f502f2067c0928079016d009600182f7078e009203bc0130ebe1c344b2898305aa262a009c05d0da61c7c009897680a3053c004800500a200a409480df013a1a7c38f800d00ba2522028c14f00120014028812901be1a7c38f84670019014600182f305be00140088c8f00b218940b980e7024e1024129802303a204ec3a582a1007e05a40e3844e8097012c029805080bf040454c4059800600141278251024a17d4093405380060ef414d40518096006c07580b68097000c1de801b00160024002843f0886090402580eb10160abc3238cf903e6015c1be85c8809b1b0c35080130e15012e0058003077a10fc22180150036002400283c705e60bdc07580290c7e0fe404e804b014a141c106404b80060bdc00a82f3003603ac2218005005218fc04e83c707f210fc00583bd077212cc1064041829e0f1c1fc82710ebe1d943ad870d07ba00664f4801915820b54559401985b20b5c554401784e207944ee894505a609e43dd401580060efc00a8019002a028404f83c9103e006c075809f0142005425c80ed0296002c65d8051002e010455081a312ee0464389404184e6000c2d98135028a0be417a876b0ebe1d8c0fa82af05ae129c5564017802e04d40d189e4802f25244fd811903461c4a00ac0a1003603b404f80eb00060f2405880150986005c0a5805104b2010426f81c30e460a242d98273145e068c0fc404184e6000c0058005154216cc22382f90e320bf417a811706960abc68d845f02a600b409f82af04e627b403381f4805b04fc0a281a714f21cc200bc3c90986000c00b843f029e16cc01081c309be2a82010c003010600140908d28802b000c1de800b079200141e386650ab21c8c40584430c8e052c67c816d00ee0bcc02b842b01d214bc0d64003803600540018021016607b2010c041193e01341e48021002a315c26081ca8043013400a83c9004204cc04f8014804300540e9823d0095000e0268015079200840018d0f097a130411e81308007008402680150c1e030402683c9005a005400183c706d20d9c029402d809a00843078cd10029008600a801b00420d8c1e080ef0d99008600a802101720f1c1e48003002a00846878493036a01340ec802d0102137c5524021802a006c010836703d9008602683c9002a000c1e3802107820da4029c55107f6124c04740518036002c07780ed03790136026801480830054020804d86ba331a020c015003601041b3804c8083005400d804106d20132020c01500360f2402084c1097a074c11e80eb035d010600a802d0bde137c001801b01d6010400a83c9078e01443fe80530a02124c3f684791549014e3fe83c9078e12540464051803603ac00a848b009b03cc1e0404184e61f9c3ff87c70f3e203413384a502a9009e01381ee805b002c65d401580060f1c020819f009a014400a871d004e049409383f3005a30fc1028afb078210a426e84d7081a0b441188101148e0ab456a402d802a01040cf8051004e049c1f9802d046a0142016c051004e0014020819f002a049401480890e3a000c00d800b078e07cc63b8213085201640698cda804f002c0ac401580a201340208003002a009c1e0835b06c20014016800b1556026a013c005002a00b40288041033e0f1c1dd8027046213ac4a583f9040a031c149809d12ce1e44353875700ba2512013c041033e021a00ac02700820d9400a828e804f01041b28bfe802b01041b283c1033e0014013801500a613aa00ac04106ca0f0400d80f300820fb41b283c1002a014400583fd000600141e38255042608445ce84291a4d01460268041033e000c00d800500a2021404583c101ea03cc1d98087035e13ac02f802d07da01f202fc041009a017c028808b033e002400d83c1010e13ac07980f501aa00141f981210052096407080888117067c1b2808b0d210216028801b0082067c00280ef07820d941ad80290d2200b426b82a280a3006c02f804d0082067c0288bcb024a04a40b6817900c2021407783c1011713745134085856609c41288d0102060ec40438a2903461e54193809480a3006c02f8041033e000c0058051078203bc07a80f307660ec404381af04e601f40d98293013a259c3d087990f1607e427c898480fb10fc0a78a2903461e44364879f0f421e2c389879b0eae07240ae815e80a3002400d805f01aa01040018085033e180c1b283c706c209c41ad83c9093601f404581b5012201443264091836a09c415683851465022e26b812c810b00241ad836504e20eec00d819f001603ac0528507086e08cc26984d7088a064c03e822f00e2037a02fc04d0082067c001808b075a0f041b2836100be152c21b84d309ae064c34881290135017e0028041075a0f041b083650116013400180910146346402f867b010a00a404e80988147000c020804d01160eb41e08091000a0d940cf800b01461a4401684dd09ae1c7465d85b31491028e0018041009a022c00d80cd075a0f04048800b06fa0abc00283c7033e028c38e8125167e05e42148a8281470d841b2800b0136064c67984d309ba31c465d81b50b6634ac06f8c7f14ad))) (q (q (ReplayFast.packedGroup 6 0x10ac01182af1509009e0a78c4d0295008e01f8009002a000c1de800b081204fc080852f1746093418f807902050026013802d057e000c01182f50012116c094812d0e3500b6002800300460bf417a800908ba115c00b805708b604a417c83c9078e00b4356871b0dfe1ee2016c027000a000c01182fd05ea002422e8457002e015c1578a9c804f0014001802305fa0bd4004845d08ae005c02b82af08b604a417c82710059008e004842f002a000c1de82df0036002c00283c7088610fc1dc849f004e04a431f85e302da0f5c029805b024a094c0cf802303ae2ecc1fa82fb005e00fc02b805501ce03342048041008e112c67d86550d36157c35c404780060b7c36d87e3100e0b6c40240418faa33ec356402f80060f1c1fa82fb17660abc1eb849f05be002c09d83b70a5e0404158802f008e2a140e086d10faa1ab43eb8161187100be06e80d0804f002421f84430482000c4058026805b04b438b871b0e1607c413c8a78804f000c00a83bf01760024221801500060ef468c8003004e00b415782f302b500b6013800300121fa400583bd088610fc1dc8241000a0f1c016809d05e604b466f83f7033e096468d81d5027e14a4080820b063e2a1410c8a470ee900b6013800302b60bcc096800300121fa400583bd088610fc1dc8241000a0f1c66f83f7033e096468d81d5027e14a40914027800600243f4805b087e110c2178015077e0ef416f87290d3e05a4013834900da161c2c786090cb6113c204802d05e609c40178607008a1c92016c01709c1009e34f872900060f1c04e82f30e360c5c026801708120d341db400980060ef400d800b000a0f1c004802d00820fe417d82f3055e012c0a780271a2e03c40f58ac504aa015c215852f020226e454289c7041603ea025c00300120f1c016804107f20bec02980130e1a259400f8976808300240298003009e010417d80628083005400183bd00b2304a016c00900a6017400980030016001422382f905fa0bd422f8465001a0abc0a9806101fe25dc00b80c500ae1cc408b802d0151005e00281e08013004c001812900120be417e82f504e20abc006875f0e1a018408d8018801b006c0a780f1070d00260948013002a000c1df83bd0036002c0048005002e010406f800d0d3e1c7c394814f004e345c07887150e5e07ac562822b04ae340438580bf0e2607f436081bf034619a2020c1290026000c1de800b00120014096800d1a2e03ea00fc01502de16ca00bc003077a0a6c00b85cd0b65005e1e380030252004c17d82f7055e010403a802500860202009c003077a0f1c0a180130fee078c14d806100ea09842d982f700f200940218017003e04a4034401f8026000c0a180610fee0ef414d81e300f9005e00980030286018403c82fb03c61fdc1de829b0b660f1c0a840138286000c00983310096014c00b897700ba007c032811900bd0196029801500060ef4032806300b2040a031c003078e0bf40bc806307e9019600183c707f20bf404e405f802a000c1de82fb05e60abc08180590109007e00b801e80bb0a0400140178286005400b8c9f0b65005e0a2804b0286000c009833105f20bd4157801680a7005400183bf017e343c0ee86608097050c001801306620014144805305fa0bd438c845f00520abc08b80e7014e015c025814500cd014e009814100060a240a18331002a0efc1de800b078e0fd4029807d0aa60114283811480a7004c1e3800305120fe408b83f50282050c1988015077e0ef400580050052029c02585b3028a27742a98559008a1344126810b13ae0e12025c1430006004c198801514ae068404b8112803f050c00180130662278a009c143002600e4221801e8073000c00282f905fa1c6401481dd0695007e009801500060efc002801f05e60bdc6828028803f0abc0098143002a000c64f85b3003e0bfc13a828313c629ec01c8a86803f050c00a8c9f0b66000c1de8103049a002c1e3807f004a010c297805e8027000c02e82f305f6050c00f8053009604a400a83bf077a00141e38103193e093c2d980bf01be014434f805708561c2c00980a880bb09c40a1801f00a604a400a8c9f03d2076a029c129002a000c1df83bd05f20bf404e8d23017d012e094801500060efc22182f905fa02ec04e401f8286000c038897708860be400f40158006006c002801500960be417e8271005203ac029845b0252027403b806500d6021c38b869f0e3e017413b8946810f046c035c00300960bf400a82f9000a00a4029845b025201aa03bc0530036012c075843d04890196001804b05fa005417c80050052014c22d8129013a115c17a82af0e1a1d7419f811b021d014e001804b05ea0abc00d82fd01d6005400282f9005209c40a7806500a60274038875f0e1a142c22f846503c20312038c1451289014e032801b0006012c17e80eb05f2053c0298015000a00a40bd812503a2075c011813500e206044af87a680cb006c001804b05fa03ac17a82f900a600540028029078e002c1e4808700ae01dc38e817b025204940e881d708be094c01189b70a5e26e402384950b3a146c032899680ef006c001804b05fa03ac0a782f5055e005400282f9005209c404e89491306262c03b82d50d5d021e00d800300960bf4075814f05ea0abc00a800505f200a4138817713c6021c1298d1b024a) (ReplayFast.packedGroup 5 0x5e5d08a648003061c0008017001e0094096895104f2176c2db85c30c9204440898a21003a16042f44017801e009412e8017023209e4010401792f6069400b83cf1a7900962e5811912a100862ed85b702120634010400f801e006e01b801a803b08b4510895103320072000c9a5030e00cc00081a904ba0a9c010803300021574510811b020e352c011c007144500865148017144d007e08c8d4504f2174a00ec11b04f6047c00e811d07c60d540ae827e8007000c295401b80060c3a00cc0031631005e0018b80802b09e418640138b6a0a7457f82a918e50046001825b16fd003608c892e80170c440c68be11a250026262863d15b209ac65a8112800b308c001c0090006002c179800505ee00a400a83bf1a09002e00480150006002c002800d0022006417f80130512102400d82e5002e015c080852f04a6049c69b8c8e803700640098409001a0044221843f0482002c002864719f214bc02b8100803300340088443087e090400480730005004e0068011088610fc1208009002a000c1de800b07920f1c17f8283002605ac00b83b70272067c00c88ab0cc9006600480150006074c2f18c8e8027003400d8005078e015c21589b48023003400d80090006002c00283c70022053c03c823f03d62b1412a8057085614bc0b840118046003400d80090022004c00a8003077e0b7c3b280190d460184199806f0b1e196c010801f00a2113c05e840904ae005a010c00d00261d74157801b000a0f1c02b842b00410066009875f001a1d9401182af0036002400183c705f601fc03c8025008609c44db89b508920062011c00d055e006c004801300060f1c14482ff00fe01e40128043136a053c54e875c801b0abc00d80090026000c00282fd0e3200e422d845f001a039c3ae805700432a744da401b8026000c01f80230042006c17e845b08be003409f80488043002400180230512008402e83d7002200541df83bd05be0bd417b8bb3004e016c03081eb085e10fc022802d06921aac357802b0d6500b6004800305120f5c00882df0f861f8c3fd802b85ba077c1a2402780060bd400480230042009c004800300460a2400282f700520bd401083d7007e004c00a83bf0eca00ac112824d027619643aa807b003e004c1998003077a0b7c58481bb020a1d5a015c003002a0ef408140238012005400183bd000a00e400d82f305ee00a401581dd024e09440b68c12803700b401f80090026000c1e380230eba0edc00d808300f2009a00dc03f027e006c005831f17461f6406580cd09e500b601f801500060ef41e382b5005a009409f8427076e087c030813b04a2040a016c3c7056a)) (q (ReplayFast.packedGroup 4 0x25440d08004802b00544d24017941e005c01186371349005e00b8019000228aa00bc03f002218f401185710b72160414c800f12d22f0c00289ef1406055c101822d0376175c00b803d0011005e00f80168033003c006c02515ee3274654834306e6008c2b885b90022254408c8bc3000a27bc5018157040608b40dd818317f606040098b690052006c30e83a500320caa001c03700050016002800c8053001415d4027800a0a92012c00515d9008e00286428023001431d400b800a0f0a004cae3000b000400880250012289c011825d000a2e8450e8a290352068c2b88af100162882012cc910021008e5128403145500860758a0e803b079c0c581848033046413c8c6a802b00c44e8400b84ba006415981f709c6050c1d583b9095a002a009c18313fd00465158407143d002e5f782628013288c1ff8a2a800f287c01a89a4800300dc004800100161854003400b80120004008800b04fa0c340034011803a0002004c0091441002e0108950801300240058001000e00544a8400b801228744a881190016004451340098046000400980071a7e10041e8863900122b9432581751451008e0a08a1c803b00d415c801d15fd008650e80031349007666e802280130c8c0d1863b001212a2000c001143d001e5118007002500063188001141d) (ReplayFast.packedGroup 2 0x10012001c001801301d6005a001c001002a002a000c003007e000401180110b0216e42b885d10c7a28ac4ff801d00320a640078009001a25440028bc313de06640ce81570b0615bc00f81868033002c50f819113a2002401d80208007000c0498013143d000e0138a1d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27345 : (runProg 6 (evenMask 217) (s27345,get4 s27345 0) p27345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h50 h51 h57 h67 h69 h74 h79 h82 h83 h85 h89 h98 h103 h105 h110 h115 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6185 u10 10) u21 21) u74 74) u85 85)
  have u80 := (R (R (R (R Z6186 u10 10) u21 21) u74 74) u85 85)
  have u64 := (R (R (R (R Z6187 u10 10) u21 21) u74 74) u85 85)
  have u128 := (R (R (R (R Z6188 u10 10) u21 21) u74 74) u85 85)
  have u18 := (R (R (R (R (R Z7203 u10 10) u21 21) u74 74) u82 82) u85 85)
  have u19 := (R (R (R (R (R Z7215 u10 10) u21 21) u74 74) u83 83) u85 85)
  have u25 := (R (R (R (R (R Z7227 u10 10) u21 21) u74 74) u85 85) u89 89)
  have u34 := (R (R (R (R (R Z7228 u10 10) u21 21) u74 74) u85 85) u98 98)
  have u41 := (R (R (R (R (R Z7231 u10 10) u21 21) u74 74) u85 85) u105 105)
  have u17 := (R u49 (R u18 (R u1 Z840 1) 18) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s27345 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z4688,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1523 32),(R (R Z7179 u10 10) u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u49 Z2687 49),Z3665⟩,⟨⟨Z395,Z5352,Z395,Z395⟩,⟨Z1850,(R (R Z7659 u21 21) u85 85),Z1850,Z1850⟩,(R (R Z2971 u50 50) u57 57),Z3873⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z5618,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,(R u41 Z2084 41),Z3132,Z4174⟩,⟨⟨(R u25 Z1255 25),Z6851,(R u25 Z1255 25),(R u25 Z1255 25)⟩,(R (R Z2344 u105 105) u110 110),Z3359,Z4450⟩⟩,⟨⟨⟨Z185,Z4956,Z185,Z185⟩,⟨(R u96 Z1561 96),(R (R (R (R Z7232 u10 10) u21 21) u74 74) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2775,Z3733⟩,⟨⟨(R u79 Z545 79),Z5402,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1881,(R (R Z7683 u21 21) u85 85),Z1881,Z1881⟩,Z3005,Z3990⟩,⟨⟨Z1034,Z5679,Z1034,Z1034⟩,(R u41 Z2192 41),Z3189,Z4286⟩,⟨⟨(R u25 (R u19 Z1374 19) 25),Z6899,(R u25 (R u19 Z1374 19) 25),(R u25 (R u19 Z1374 19) 25)⟩,(R u48 Z2404 48),Z3437,Z4510⟩⟩,⟨⟨⟨Z249,Z5079,Z249,Z249⟩,⟨(R u96 Z1607 96),(R (R Z7280 u10 10) u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2835 u115 115) u117 117),Z3773⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z5442,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨Z1948,Z7804,Z1948,Z1948⟩,(R Z3049 u115 115),Z4058⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z6726,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,Z2242,(R Z3235 u64 64),Z4336⟩,⟨⟨(R u32 Z1420 32),Z7022,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R (R u112 (R (R Z2487 u80 80) u110 110) 112) u128 128),Z3503,Z4570⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z5160,(R (R (R Z349 u67 67) u69 69) u103 103),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z7393,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,Z2879,Z3847⟩,⟨⟨Z705,Z5489,Z705,Z705⟩,(R u48 Z2032 48),Z3094,Z4118⟩,⟨⟨(R u32 Z1215 32),Z6770,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2280 112),Z3319,Z4394⟩,⟨⟨(R u96 Z1458 96),(R (R Z7113 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R (R Z2651 u50 50) u51 51),Z3619,(R Z4630 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4714,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1533 32),(R (R Z7185 u10 10) u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2734,Z3680⟩,⟨⟨(R Z403 u80 80),Z5372,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1863,(R (R Z7664 u21 21) u85 85),Z1863,Z1863⟩,Z2984,Z3878⟩,⟨⟨(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),Z5636,(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50)⟩,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z3138,Z4186⟩,⟨⟨Z1307,Z6858,Z1307,Z1307⟩,(R u48 Z2350 48),Z3393,Z4466⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4982,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1574 32),(R (R (R (R Z7236 u10 10) u21 21) u74 74) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R Z2782 u117 117),Z3756⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R Z5423 u103 103),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨Z1891,Z7770,Z1891,Z1891⟩,(R (R Z3023 u51 51) u57 57),Z4006⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z5724,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,Z2209,(R (R Z3205 u110 110) u128 128),Z4298⟩,⟨⟨(R u19 Z1380 19),(R (R Z6914 u10 10) u74 74),(R u19 Z1380 19),(R u19 Z1380 19)⟩,(R u112 Z2428 112),Z3452,Z4526⟩⟩,⟨⟨⟨Z267,Z5095,Z267,Z267⟩,⟨(R u32 Z1636 32),(R (R Z7287 u10 10) u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2841,Z3799⟩,⟨⟨(R (R Z644 u9 9) u15 15),Z5454,(R (R Z644 u9 9) u15 15),(R (R Z644 u9 9) u15 15)⟩,⟨Z1966,Z7813,Z1966,Z1966⟩,(R Z3073 u64 64),Z4074⟩,⟨⟨Z1194,Z6744,Z1194,Z1194⟩,(R u48 Z2249 48),Z3250,Z4346⟩,⟨⟨(R u32 Z1430 32),Z7028,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u113 Z2519 113),Z3553,Z4584⟩⟩,⟨⟨⟨(R Z375 u16 16),Z5176,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7428 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R Z2888 u128 128),Z3855⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z5587,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,(R u48 Z2041 48),(R Z3101 u128 128),Z4138⟩,⟨⟨(R u32 Z1221 32),(R (R Z6781 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2287 112),Z3324,Z4414⟩,⟨⟨(R u25 Z1485 25),Z7139,(R u25 Z1485 25),(R u25 Z1485 25)⟩,Z2669,Z3637,(R Z4644 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4800,Z141,Z141⟩,⟨(R u96 Z1547 96),(R (R Z7196 u10 10) u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2744,Z3697⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z5381,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R Z1867 u98 98),(R (R Z7674 u21 21) u85 85),(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2991,Z3882⟩,⟨⟨(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),Z5654,(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z959 u3 3) u17 17) 19) u51 51)⟩,(R u41 (R u34 Z2144 34) 41),(R Z3156 u117 117),Z4262⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z6871,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u48 Z2360 48),Z3399,(R Z4482 u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5012,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1599 96),(R (R Z7262 u10 10) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2795,Z3761⟩,⟨⟨Z599,Z5434,Z599,Z599⟩,⟨(R (R Z1922 u69 69) u117 117),Z7782,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3029,Z4022⟩,⟨⟨(R u18 Z1107 18),Z5759,(R u18 Z1107 18),(R u18 Z1107 18)⟩,Z2232,(R (R Z3210 u110 110) u128 128),Z4314⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z6973 u21 21) u85 85),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u112 (R u79 Z2434 79) 112),Z3458,Z4542⟩⟩,⟨⟨⟨Z293,Z5121,Z293,Z293⟩,⟨(R u96 Z1645 96),(R (R Z7295 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2865 u64 64),Z3826⟩,⟨⟨(R u79 Z657 79),Z5467,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1976 u98 98) u110 110),Z7837,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,Z3080,Z4086⟩,⟨⟨(R Z1198 u85 85),(R (R (R (R Z6752 u10 10) u21 21) u74 74) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u48 Z2259 48),Z3255,Z4362⟩,⟨⟨(R u96 Z1444 96),(R (R (R (R Z7041 u10 10) u21 21) u74 74) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2550 113),Z3561,Z4598⟩⟩,⟨⟨⟨Z380,Z5320,Z380,Z380⟩,⟨(R (R (R Z1814 u67 67) u103 103) u115 115),Z7453,(R (R (R Z1814 u67 67) u103 103) u115 115),(R (R (R Z1814 u67 67) u103 103) u115 115)⟩,(R u113 Z2921 113),Z3861⟩,⟨⟨(R u79 Z764 79),Z5592,(R u79 Z764 79),(R u79 Z764 79)⟩,(R u48 Z2050 48),Z3109,Z4152⟩,⟨⟨(R u96 Z1236 96),(R (R Z6821 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u41 Z2313 41),Z3328,Z4430⟩,⟨⟨(R (R Z1513 u85 85) u89 89),Z7147,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2673,Z3644,Z4658⟩⟩⟩,⟨⟨⟨⟨Z161,Z4937,Z161,Z161⟩,⟨(R u96 Z1557 96),(R (R Z7200 u10 10) u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2754,Z3706⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u15 15),Z5385,(R (R (R Z534 u3 3) u9 9) u15 15),(R (R (R Z534 u3 3) u9 9) u15 15)⟩,⟨Z1871,(R (R Z7678 u21 21) u85 85),Z1871,Z1871⟩,Z2996,Z3886⟩,⟨⟨(R u19 (R u18 Z992 18) 19),Z5671,(R u19 (R u18 Z992 18) 19),(R u19 (R u18 Z992 18) 19)⟩,(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110),(R Z3180 u64 64),Z4276⟩,⟨⟨(R u25 (R u19 Z1362 19) 25),Z6879,(R u25 (R u19 Z1362 19) 25),(R u25 (R u19 Z1362 19) 25)⟩,(R u48 Z2364 48),Z3430,Z4494⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5022,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1603 96),(R (R Z7269 u10 10) u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2807,Z3765⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5438,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u34 Z1931 34),Z7791,(R u34 Z1931 34),(R u34 Z1931 34)⟩,Z3038,Z4038⟩,⟨⟨Z1141,Z5801,Z1141,Z1141⟩,(R Z2238 u105 105),Z3225,Z4326⟩,⟨⟨Z1413,(R (R Z6981 u21 21) u85 85),Z1413,Z1413⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3496,Z4556⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5131,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7341 u21 21) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2870,Z3830⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z5475,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,Z1996,Z3087,Z4102⟩,⟨⟨(R u32 Z1206 32),(R (R Z6761 u10 10) u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2273 112),(R Z3261 u128 128),Z4378⟩,⟨⟨(R u96 Z1451 96),(R (R Z7056 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2645,Z3615,Z4614⟩⟩,⟨⟨⟨Z386,Z5343,Z386,Z386⟩,⟨(R u34 Z1822 34),(R (R Z7655 u21 21) u85 85),(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2958,Z3866⟩,⟨⟨(R u79 Z768 79),Z5606,(R u79 Z768 79),(R u79 Z768 79)⟩,(R u112 Z2073 112),Z3121,Z4162⟩,⟨⟨(R u96 Z1244 96),(R (R Z6826 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2336,Z3339,(R Z4438 u103 103)⟩,⟨⟨Z1519,Z7167,Z1519,Z1519⟩,(R Z2677 u115 115),Z3654,Z4674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1530 32),(R (R Z7182 u10 10) u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u49 Z2692 49),Z3670⟩,⟨⟨Z398,Z5357,Z398,Z398⟩,⟨Z1851,(R (R Z7661 u21 21) u85 85),Z1851,Z1851⟩,Z2973,Z3874⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z5619,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,(R u41 (R (R Z2105 u9 9) u33 33) 41),Z3134,Z4178⟩,⟨⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z6852,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,(R Z2345 u110 110),Z3361,Z4454⟩⟩,⟨⟨⟨Z186,Z4960,Z186,Z186⟩,⟨Z1570,(R (R (R (R Z7233 u10 10) u21 21) u74 74) u85 85),Z1570,Z1570⟩,Z2776,Z3735⟩,⟨⟨(R u79 Z557 79),Z5403,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1885,(R (R Z7684 u21 21) u85 85),Z1885,Z1885⟩,Z3006,Z3994⟩,⟨⟨Z1035,Z5687,Z1035,Z1035⟩,(R u41 Z2203 41),Z3191,Z4288⟩,⟨⟨(R u25 (R u19 Z1375 19) 25),(R (R Z6901 u10 10) u74 74),(R u25 (R u19 Z1375 19) 25),(R u25 (R u19 Z1375 19) 25)⟩,(R u48 Z2406 48),Z3439,Z4514⟩⟩,⟨⟨⟨Z261,Z5081,Z261,Z261⟩,⟨(R u96 (R u79 Z1608 79) 96),(R (R Z7282 u10 10) u74 74),(R u96 (R u79 Z1608 79) 96),(R u96 (R u79 Z1608 79) 96)⟩,(R (R (R Z2836 u103 103) u115 115) u117 117),Z3774⟩,⟨⟨Z618,Z5444,Z618,Z618⟩,⟨Z1953,Z7806,Z1953,Z1953⟩,(R Z3051 u115 115),Z4062⟩,⟨⟨Z1148,Z6729,Z1148,Z1148⟩,(R u48 Z2243 48),(R Z3236 u64 64),(R Z4338 u103 103)⟩,⟨⟨(R u32 Z1424 32),Z7023,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3505,Z4574⟩⟩,⟨⟨⟨Z353,Z5163,Z353,Z353⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z7395,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,Z2882,Z3848⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z5492,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,(R u48 Z2035 48),Z3098,Z4126⟩,⟨⟨(R u32 Z1216 32),Z6773,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2281 112),Z3320,Z4398⟩,⟨⟨Z1463,(R (R Z7114 u21 21) u85 85),Z1463,Z1463⟩,(R (R Z2652 u50 50) u51 51),Z3620,(R Z4634 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4718,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1534 32),(R (R Z7186 u10 10) u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2738,Z3683⟩,⟨⟨(R Z404 u80 80),Z5375,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1864,(R (R Z7665 u21 21) u85 85),Z1864,Z1864⟩,Z2985,Z3879⟩,⟨⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50),Z5637,(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50)⟩,Z2136,Z3147,Z4254⟩,⟨⟨(R u25 (R u18 Z1312 18) 25),Z6859,(R u25 (R u18 Z1312 18) 25),(R u25 (R u18 Z1312 18) 25)⟩,(R u48 Z2351 48),Z3394,Z4470⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4985,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1576 32),(R (R (R (R Z7237 u10 10) u21 21) u74 74) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2783 u117 117),Z3758⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z5431,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R Z1896 u33 33),Z7773,(R Z1896 u33 33),(R Z1896 u33 33)⟩,(R (R Z3025 u51 51) u57 57),Z4010⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z5732,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,Z2214,(R Z3206 u128 128),Z4302⟩,⟨⟨Z1396,(R (R Z6915 u10 10) u74 74),Z1396,Z1396⟩,(R u112 Z2430 112),Z3454,Z4530⟩⟩,⟨⟨⟨Z287,Z5117,Z287,Z287⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7288 u10 10) u74 74),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R Z2861 u64 64),Z3810⟩,⟨⟨(R u79 Z647 79),Z5463,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1971 u98 98) u110 110),Z7816,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,(R Z3075 u64 64),Z4078⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6745,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u48 Z2253 48),Z3251,Z4350⟩,⟨⟨(R u32 Z1431 32),Z7029,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u113 Z2520 113),Z3555,Z4586⟩⟩,⟨⟨⟨(R Z377 u16 16),Z5177,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7429 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R Z2890 u128 128),Z3858⟩,⟨⟨(R u79 Z761 79),Z5588,(R u79 Z761 79),(R u79 Z761 79)⟩,(R u48 Z2045 48),(R Z3103 u128 128),Z4142⟩,⟨⟨(R u96 Z1229 96),Z6787,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2292,Z3325,Z4418⟩,⟨⟨(R Z1490 u21 21),Z7141,(R Z1490 u21 21),(R Z1490 u21 21)⟩,Z2670,Z3639,(R Z4646 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z158,Z4802,Z158,Z158⟩,⟨(R u96 Z1548 96),(R (R Z7197 u10 10) u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2748,Z3699⟩,⟨⟨Z512,(R Z5382 u103 103),Z512,Z512⟩,⟨(R Z1868 u98 98),(R (R Z7675 u21 21) u85 85),(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z2993,Z3883⟩,⟨⟨(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),Z5656,(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z960 u3 3) u17 17) 19) u51 51)⟩,(R (R (R Z2183 u98 98) u105 105) u110 110),(R Z3157 u117 117),Z4266⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z6872,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,(R u48 Z2361 48),Z3424,Z4486⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5014,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1600 96),(R (R Z7263 u10 10) u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2796,Z3762⟩,⟨⟨Z600,(R Z5435 u103 103),Z600,Z600⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z7783,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3031,Z4026⟩,⟨⟨(R u18 Z1114 18),(R Z5764 u103 103),(R u18 Z1114 18),(R u18 Z1114 18)⟩,Z2234,Z3211,Z4318⟩,⟨⟨(R Z1409 u89 89),(R (R Z6974 u21 21) u85 85),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u112 (R u79 Z2437 79) 112),Z3488,Z4546⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5126,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1648 96),(R (R Z7334 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z2866 u64 64),Z3827⟩,⟨⟨(R u79 Z660 79),Z5468,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1989,Z7838,Z1989,Z1989⟩,Z3081,(R Z4090 u103 103)⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z6755 u10 10) u74 74),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R u48 Z2260 48),(R Z3258 u128 128),Z4366⟩,⟨⟨(R u96 Z1445 96),(R (R Z7044 u10 10) u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2553 113),Z3596,Z4602⟩⟩,⟨⟨⟨Z382,Z5321,Z382,Z382⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),Z7460,(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,(R u113 Z2924 113),Z3862⟩,⟨⟨(R u79 Z765 79),Z5597,(R u79 Z765 79),(R u79 Z765 79)⟩,(R u112 Z2067 112),Z3115,Z4154⟩,⟨⟨(R u96 Z1238 96),(R (R Z6823 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u41 Z2314 41),Z3333,Z4432⟩,⟨⟨(R (R Z1514 u85 85) u89 89),Z7148,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2674,Z3647,Z4662⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4940,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1558 96),(R (R Z7201 u10 10) u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2755 u50 50),Z3716⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u15 15),Z5389,(R (R (R Z538 u3 3) u9 9) u15 15),(R (R (R Z538 u3 3) u9 9) u15 15)⟩,⟨Z1873,(R (R Z7680 u21 21) u85 85),Z1873,Z1873⟩,Z2997,Z3974⟩,⟨⟨(R u19 (R u18 Z993 18) 19),(R Z5672 u103 103),(R u19 (R u18 Z993 18) 19),(R u19 (R u18 Z993 18) 19)⟩,(R (R (R Z2188 u74 74) u98 98) u110 110),(R Z3181 u64 64),Z4278⟩,⟨⟨(R u19 Z1368 19),(R (R Z6889 u21 21) u85 85),(R u19 Z1368 19),(R u19 Z1368 19)⟩,Z2401,Z3433,Z4498⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5041,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 (R u79 Z1604 79) 96),(R (R Z7270 u10 10) u74 74),(R u96 (R u79 Z1604 79) 96),(R u96 (R u79 Z1604 79) 96)⟩,(R Z2810 u51 51),Z3767⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z5439,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨Z1933,Z7792,Z1933,Z1933⟩,Z3044,Z4042⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z6714 u10 10) u74 74),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R Z2239 u105 105),(R Z3232 u64 64),Z4330⟩,⟨⟨(R u32 Z1414 32),Z7005,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2473 112),Z3498,(R Z4558 u103 103)⟩⟩,⟨⟨⟨Z300,Z5138,Z300,Z300⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7342 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2872,Z3831⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z5476,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,Z2001,Z3088,Z4106⟩,⟨⟨(R u32 Z1209 32),(R (R Z6762 u10 10) u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2274 112),(R Z3262 u128 128),Z4382⟩,⟨⟨(R u96 Z1452 96),(R (R Z7070 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2646,Z3616,Z4618⟩⟩,⟨⟨⟨Z389,Z5346,Z389,Z389⟩,⟨Z1828,(R (R Z7656 u21 21) u85 85),Z1828,Z1828⟩,Z2959,Z3868⟩,⟨⟨(R u79 Z770 79),Z5610,(R u79 Z770 79),(R u79 Z770 79)⟩,(R u112 Z2074 112),Z3125,Z4164⟩,⟨⟨(R u96 Z1245 96),(R (R Z6827 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2341,Z3351,Z4442⟩,⟨⟨(R u32 Z1520 32),Z7168,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R Z2678 u115 115),Z3656,Z4678⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1531 32),(R (R Z7183 u10 10) u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u49 Z2693 49),Z3671⟩,⟨⟨(R Z400 u80 80),Z5362,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1852,(R (R Z7662 u21 21) u85 85),Z1852,Z1852⟩,Z2978,Z3875⟩,⟨⟨(R u18 Z894 18),Z5624,(R u18 Z894 18),(R u18 Z894 18)⟩,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z3135,Z4182⟩,⟨⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z6855,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,(R (R Z2346 u105 105) u110 110),Z3366,Z4458⟩⟩,⟨⟨⟨Z187,Z4980,Z187,Z187⟩,⟨Z1572,(R (R (R (R Z7234 u10 10) u21 21) u74 74) u85 85),Z1572,Z1572⟩,Z2780,Z3739⟩,⟨⟨(R Z562 u67 67),Z5418,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1886,(R (R Z7685 u21 21) u85 85),Z1886,Z1886⟩,Z3009,Z3998⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5711,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,(R u41 Z2204 41),Z3193,Z4290⟩,⟨⟨(R u25 Z1376 25),(R (R (R (R Z6905 u10 10) u21 21) u74 74) u85 85),(R u25 Z1376 25),(R u25 Z1376 25)⟩,(R u48 Z2407 48),Z3446,Z4518⟩⟩,⟨⟨⟨Z262,Z5087,Z262,Z262⟩,⟨(R u32 Z1629 32),(R (R Z7283 u10 10) u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R (R Z2839 u103 103) u115 115) u117 117),Z3793⟩,⟨⟨Z628,Z5447,Z628,Z628⟩,⟨Z1954,Z7811,Z1954,Z1954⟩,Z3052,Z4066⟩,⟨⟨(R u19 Z1167 19),(R (R Z6736 u21 21) u85 85),(R u19 Z1167 19),(R u19 Z1167 19)⟩,(R u48 Z2247 48),Z3248,Z4342⟩,⟨⟨(R u32 Z1425 32),Z7025,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u113 Z2508 113),Z3506,Z4578⟩⟩,⟨⟨⟨Z354,Z5164,Z354,Z354⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R Z7425 u21 21) u85 85),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,Z2885,Z3852⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z5493,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,(R u48 Z2038 48),(R Z3099 u128 128),Z4130⟩,⟨⟨(R u32 Z1218 32),Z6776,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2285 112),Z3322,Z4406⟩,⟨⟨Z1466,(R (R Z7116 u21 21) u85 85),Z1466,Z1466⟩,Z2665,Z3632,(R Z4638 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4722,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u32 Z1535 32),(R (R Z7187 u10 10) u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2742,Z3684⟩,⟨⟨(R Z405 u80 80),Z5376,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1865 u98 98),(R (R Z7666 u21 21) u85 85),(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2988,Z3880⟩,⟨⟨(R u19 Z941 19),Z5638,(R u19 Z941 19),(R u19 Z941 19)⟩,(R u41 (R u34 Z2138 34) 41),(R Z3152 u117 117),Z4258⟩,⟨⟨(R u25 (R u18 Z1316 18) 25),Z6869,(R u25 (R u18 Z1316 18) 25),(R u25 (R u18 Z1316 18) 25)⟩,(R u48 Z2352 48),Z3395,Z4474⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4990,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1577 32),(R (R Z7259 u10 10) u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R Z2785 u117 117),Z3759⟩,⟨⟨(R Z590 u16 16),Z5432,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1897 u33 33),Z7774,(R Z1897 u33 33),(R Z1897 u33 33)⟩,Z3026,Z4014⟩,⟨⟨(R Z1041 u82 82),Z5733,(R Z1041 u82 82),(R Z1041 u82 82)⟩,Z2223,(R (R Z3207 u110 110) u128 128),Z4306⟩,⟨⟨Z1405,Z6930,Z1405,Z1405⟩,(R u112 (R u79 Z2431 79) 112),Z3455,Z4534⟩⟩,⟨⟨⟨Z288,Z5118,Z288,Z288⟩,⟨(R u96 Z1643 96),(R (R Z7290 u10 10) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2862 u64 64),Z3821⟩,⟨⟨(R u79 Z648 79),Z5464,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1972 u98 98) u110 110),Z7833,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,(R Z3077 u64 64),Z4080⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z6748 u10 10) u74 74),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R u48 Z2254 48),Z3252,Z4354⟩,⟨⟨(R u32 Z1432 32),Z7032,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R (R (R u113 Z2521 113) u115 115) u117 117),Z3559,(R Z4590 u103 103)⟩⟩,⟨⟨⟨(R Z378 u16 16),Z5314,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7430 u21 21) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2891 u128 128),Z3859⟩,⟨⟨(R u79 Z762 79),Z5589,(R u79 Z762 79),(R u79 Z762 79)⟩,(R u48 Z2047 48),(R Z3104 u128 128),Z4146⟩,⟨⟨(R u96 Z1232 96),Z6792,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2295,Z3326,Z4422⟩,⟨⟨Z1502,Z7143,Z1502,Z1502⟩,Z2671,Z3641,Z4650⟩⟩⟩,⟨⟨⟨⟨Z159,Z4808,Z159,Z159⟩,⟨(R u96 Z1549 96),(R (R Z7198 u10 10) u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2749,Z3703⟩,⟨⟨Z522,Z5383,Z522,Z522⟩,⟨Z1869,(R (R Z7676 u21 21) u85 85),Z1869,Z1869⟩,Z2994,Z3884⟩,⟨⟨(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),Z5663,(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51),(R (R u19 (R (R Z962 u3 3) u17 17) 19) u51 51)⟩,(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110),Z3158,Z4270⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z6875,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,(R u48 Z2362 48),Z3427,Z4490⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5020,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 (R u79 Z1601 79) 96),(R (R Z7266 u10 10) u74 74),(R u96 (R u79 Z1601 79) 96),(R u96 (R u79 Z1601 79) 96)⟩,Z2797,Z3763⟩,⟨⟨Z601,Z5436,Z601,Z601⟩,⟨Z1924,Z7785,Z1924,Z1924⟩,Z3032,Z4030⟩,⟨⟨(R Z1119 u21 21),Z5797,(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R Z2236 u105 105),Z3222,Z4320⟩,⟨⟨(R (R Z1410 u83 83) u89 89),(R (R Z6977 u21 21) u85 85),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u48 Z2456 48),Z3493,Z4550⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5128,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1649 96),(R (R Z7335 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2867,Z3828⟩,⟨⟨(R Z669 u69 69),Z5472,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1990,Z7846,Z1990,Z1990⟩,Z3082,Z4094⟩,⟨⟨Z1201,(R (R Z6758 u10 10) u74 74),Z1201,Z1201⟩,(R u48 Z2261 48),(R Z3259 u128 128),Z4370⟩,⟨⟨(R u96 Z1446 96),(R (R Z7049 u10 10) u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2574 u82 82) u98 98),Z3613,Z4606⟩⟩,⟨⟨⟨Z383,Z5326,Z383,Z383⟩,⟨Z1818,(R (R Z7652 u21 21) u85 85),Z1818,Z1818⟩,(R u113 Z2930 113),Z3863⟩,⟨⟨(R u79 Z766 79),Z5598,(R u79 Z766 79),(R u79 Z766 79)⟩,(R u112 Z2070 112),Z3119,(R Z4158 u103 103)⟩,⟨⟨(R u96 Z1241 96),(R (R Z6824 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2315,Z3335,Z4434⟩,⟨⟨(R (R Z1517 u85 85) u89 89),Z7159,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R Z2675 u115 115),Z3649,Z4666⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4945,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1559 96),(R (R (R (R Z7229 u10 10) u21 21) u74 74) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2771,Z3719⟩,⟨⟨(R u79 Z539 79),Z5397,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1879,(R (R Z7681 u21 21) u85 85),Z1879,Z1879⟩,Z2998,Z3978⟩,⟨⟨(R u19 Z999 19),Z5673,(R u19 Z999 19),(R u19 Z999 19)⟩,Z2189,(R Z3182 u64 64),Z4280⟩,⟨⟨(R u25 (R u19 Z1371 19) 25),Z6896,(R u25 (R u19 Z1371 19) 25),(R u25 (R u19 Z1371 19) 25)⟩,(R u48 Z2402 48),Z3434,Z4502⟩⟩,⟨⟨⟨(R Z218 u21 21),Z5045,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R u96 Z1605 96),(R (R Z7278 u10 10) u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2822,Z3769⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z5440,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨Z1934,Z7794,Z1934,Z1934⟩,(R Z3046 u115 115),Z4046⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z6719 u21 21) u85 85),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,Z2240,(R Z3233 u64 64),Z4332⟩,⟨⟨(R u32 Z1418 32),Z7007,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2474 112),Z3500,Z4562⟩⟩,⟨⟨⟨Z310,Z5141,Z310,Z310⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7364,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2876,Z3832⟩,⟨⟨(R Z695 u16 16),(R Z5483 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,Z2002,Z3092,Z4110⟩,⟨⟨(R u32 Z1210 32),(R (R Z6763 u10 10) u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2275 112),Z3317,Z4386⟩,⟨⟨(R u96 Z1456 96),(R (R Z7109 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2647,Z3617,(R Z4622 u103 103)⟩⟩,⟨⟨⟨Z391,Z5347,Z391,Z391⟩,⟨(R u34 Z1834 34),(R (R Z7657 u21 21) u85 85),(R u34 Z1834 34),(R u34 Z1834 34)⟩,Z2962,Z3870⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z5611,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,(R u112 Z2076 112),(R Z3130 u57 57),Z4166⟩,⟨⟨(R u96 Z1247 96),(R (R Z6828 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R (R Z2342 u105 105) u110 110),Z3352,Z4444⟩,⟨⟨(R u32 Z1521 32),(R (R Z7173 u10 10) u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u49 Z2682 49),Z3660,Z4682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1532 32),(R (R Z7184 u10 10) u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u49 Z2698 49),Z3675⟩,⟨⟨(R Z401 u80 80),Z5367,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1854,(R (R Z7663 u21 21) u85 85),Z1854,Z1854⟩,Z2983,Z3877⟩,⟨⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),Z5632,(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50)⟩,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z3137,Z4184⟩,⟨⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z6857,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,(R u48 Z2349 48),Z3392,Z4462⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4981,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1573 32),(R (R (R (R Z7235 u10 10) u21 21) u74 74) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z2781 u117 117),Z3741⟩,⟨⟨Z565,Z5421,Z565,Z565⟩,⟨Z1887,(R (R Z7687 u21 21) u85 85),Z1887,Z1887⟩,Z3018,Z4002⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5719,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,(R u41 Z2205 41),Z3202,Z4294⟩,⟨⟨(R u19 Z1377 19),(R (R Z6913 u10 10) u74 74),(R u19 Z1377 19),(R u19 Z1377 19)⟩,(R u48 Z2409 48),Z3451,(R Z4522 u103 103)⟩⟩,⟨⟨⟨Z263,Z5089,Z263,Z263⟩,⟨(R u32 Z1633 32),(R (R Z7284 u10 10) u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2840,Z3794⟩,⟨⟨Z638,Z5453,Z638,Z638⟩,⟨Z1960,Z7812,Z1960,Z1960⟩,Z3066,Z4070⟩,⟨⟨Z1184,Z6739,Z1184,Z1184⟩,(R u48 Z2248 48),Z3249,Z4344⟩,⟨⟨(R u32 Z1426 32),Z7027,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2510 113),Z3528,Z4582⟩⟩,⟨⟨⟨Z366,Z5173,Z366,Z366⟩,⟨Z1770,(R (R Z7426 u21 21) u85 85),Z1770,Z1770⟩,(R Z2887 u128 128),Z3854⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5494,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,(R u48 Z2039 48),(R Z3100 u128 128),Z4134⟩,⟨⟨(R u32 Z1219 32),Z6777,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2286 112),Z3323,Z4410⟩,⟨⟨(R u25 Z1473 25),(R (R Z7117 u21 21) u85 85),(R u25 Z1473 25),(R u25 Z1473 25)⟩,Z2667,Z3633,(R Z4642 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4726,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1546 96),(R (R (R (R Z7190 u10 10) u21 21) u74 74) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2743,Z3686⟩,⟨⟨(R u65 Z443 65),Z5377,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1866 u98 98),(R (R Z7673 u21 21) u85 85),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2989,Z3881⟩,⟨⟨(R (R u19 (R Z958 u17 17) 19) u51 51),Z5653,(R (R u19 (R Z958 u17 17) 19) u51 51),(R (R u19 (R Z958 u17 17) 19) u51 51)⟩,(R u41 (R u34 Z2141 34) 41),(R Z3153 u117 117),Z4260⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z6870,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R u48 Z2359 48),Z3397,Z4478⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5005,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1579 32),(R (R Z7261 u10 10) u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2787,Z3760⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z5433,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z7775,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,Z3028,(R Z4018 u103 103)⟩,⟨⟨Z1095,Z5757,Z1095,Z1095⟩,Z2225,(R (R Z3208 u110 110) u128 128),Z4310⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R (R Z6934 u21 21) u85 85),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u112 Z2433 112),Z3456,Z4538⟩⟩,⟨⟨⟨Z289,Z5120,Z289,Z289⟩,⟨(R u96 Z1644 96),(R (R Z7291 u10 10) u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2864 u64 64),Z3823⟩,⟨⟨Z654,Z5466,Z654,Z654⟩,⟨(R Z1974 u110 110),Z7835,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R Z3078 u64 64),Z4082⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R Z6749 u10 10) u74 74),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,(R u48 Z2255 48),Z3254,Z4358⟩,⟨⟨(R u96 Z1440 96),Z7034,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2549 113),Z3560,Z4594⟩⟩,⟨⟨⟨(R Z379 u16 16),Z5315,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1812 u103 103) u115 115),(R (R Z7433 u21 21) u85 85),(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,(R Z2892 u128 128),Z3860⟩,⟨⟨(R u79 Z763 79),Z5591,(R u79 Z763 79),(R u79 Z763 79)⟩,(R u48 Z2048 48),Z3105,Z4150⟩,⟨⟨(R u96 Z1235 96),(R (R Z6820 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u41 Z2312 41),Z3327,Z4426⟩,⟨⟨Z1508,Z7146,Z1508,Z1508⟩,Z2672,Z3642,Z4654⟩⟩⟩,⟨⟨⟨⟨Z160,Z4912,Z160,Z160⟩,⟨(R u96 Z1556 96),(R (R Z7199 u10 10) u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2750,Z3704⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u15 15),Z5384,(R (R (R Z533 u3 3) u9 9) u15 15),(R (R (R Z533 u3 3) u9 9) u15 15)⟩,⟨(R Z1870 u98 98),(R (R Z7677 u21 21) u85 85),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2995,Z3885⟩,⟨⟨Z989,Z5666,Z989,Z989⟩,(R (R (R Z2185 u74 74) u105 105) u110 110),(R Z3179 u64 64),Z4274⟩,⟨⟨Z1360,Z6878,Z1360,Z1360⟩,(R u48 Z2363 48),Z3428,Z4492⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z5021 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1602 96),(R (R Z7268 u10 10) u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2803,Z3764⟩,⟨⟨Z611,Z5437,Z611,Z611⟩,⟨(R u34 Z1930 34),Z7790,(R u34 Z1930 34),(R u34 Z1930 34)⟩,Z3035,Z4034⟩,⟨⟨Z1137,Z5800,Z1137,Z1137⟩,(R Z2237 u105 105),Z3223,Z4322⟩,⟨⟨(R (R Z1412 u83 83) u89 89),(R (R Z6978 u21 21) u85 85),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u48 Z2462 48),Z3495,Z4554⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5129,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1652 96),(R (R Z7339 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2869,Z3829⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z5474,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,Z1993,Z3086,Z4098⟩,⟨⟨(R u32 Z1203 32),(R (R Z6759 u10 10) u74 74),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2269 112),(R Z3260 u128 128),Z4374⟩,⟨⟨(R u96 Z1450 96),(R (R Z7050 u10 10) u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2628,Z3614,Z4610⟩⟩,⟨⟨⟨Z385,Z5342,Z385,Z385⟩,⟨(R u34 Z1821 34),(R (R Z7654 u21 21) u85 85),(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z2946,Z3864⟩,⟨⟨(R u79 Z767 79),Z5602,(R u79 Z767 79),(R u79 Z767 79)⟩,(R u112 Z2071 112),Z3120,(R Z4160 u103 103)⟩,⟨⟨(R u96 Z1242 96),(R (R Z6825 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2319,Z3337,Z4436⟩,⟨⟨(R (R Z1518 u85 85) u89 89),Z7163,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R Z2676 u115 115),Z3651,Z4668⟩⟩⟩,⟨⟨⟨⟨Z184,Z4953,Z184,Z184⟩,⟨(R u96 Z1560 96),(R (R (R (R Z7230 u10 10) u21 21) u74 74) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2774,Z3724⟩,⟨⟨(R u79 Z544 79),Z5398,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1880,(R (R Z7682 u21 21) u85 85),Z1880,Z1880⟩,Z2999,Z3986⟩,⟨⟨(R u18 Z1005 18),Z5674,(R u18 Z1005 18),(R u18 Z1005 18)⟩,(R u41 Z2191 41),(R Z3184 u64 64),(R Z4282 u103 103)⟩,⟨⟨(R u25 Z1372 25),Z6897,(R u25 Z1372 25),(R u25 Z1372 25)⟩,(R u48 Z2403 48),Z3436,Z4506⟩⟩,⟨⟨⟨Z247,Z5078,Z247,Z247⟩,⟨(R u96 (R u79 Z1606 79) 96),(R (R Z7279 u10 10) u74 74),(R u96 (R u79 Z1606 79) 96),(R u96 (R u79 Z1606 79) 96)⟩,(R (R (R Z2834 u103 103) u115 115) u117 117),Z3771⟩,⟨⟨(R Z616 u80 80),Z5441,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u34 Z1943 34),Z7795,(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R Z3047 u115 115),Z4050⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z6725,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R Z2241 u105 105),(R Z3234 u64 64),Z4334⟩,⟨⟨(R u32 Z1419 32),Z7014,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2481 112),Z3501,Z4566⟩⟩,⟨⟨⟨(R u79 Z334 79),Z5158,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u34 Z1723 34),Z7368,(R u34 Z1723 34),(R u34 Z1723 34)⟩,Z2878,Z3842⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z5488,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,Z2030,Z3093,Z4114⟩,⟨⟨(R u32 Z1212 32),(R (R Z6767 u21 21) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2279 112),Z3318,(R Z4390 u103 103)⟩,⟨⟨(R u96 Z1457 96),(R (R Z7110 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2648,Z3618,(R Z4626 u103 103)⟩⟩,⟨⟨⟨Z392,Z5351,Z392,Z392⟩,⟨Z1843,(R (R Z7658 u21 21) u85 85),Z1843,Z1843⟩,Z2965,Z3872⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z5616,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,(R Z2079 u103 103),(R Z3131 u57 57),Z4168⟩,⟨⟨Z1250,Z6850,Z1250,Z1250⟩,(R (R Z2343 u105 105) u110 110),Z3357,Z4446⟩,⟨⟨(R u32 Z1522 32),(R (R (R (R Z7176 u10 10) u21 21) u74 74) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u49 Z2686 49),Z3661,Z4686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27345 ok27345)
