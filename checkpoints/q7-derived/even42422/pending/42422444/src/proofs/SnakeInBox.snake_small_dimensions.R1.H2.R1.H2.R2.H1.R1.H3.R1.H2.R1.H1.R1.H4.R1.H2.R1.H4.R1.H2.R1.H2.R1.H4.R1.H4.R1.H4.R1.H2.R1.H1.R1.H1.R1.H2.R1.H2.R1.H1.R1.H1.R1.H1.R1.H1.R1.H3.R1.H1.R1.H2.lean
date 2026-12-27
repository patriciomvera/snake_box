import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s33685 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 927848735823216664) (lf 108856349179930) (lf 1204363)) (node (lf 3288703017) (lf 7822239225953552613400) (lf 3288703017) (lf 3288703017)) (node (lf 8929206032956583854226) (lf 1117005965339246664) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867061) (lf 8559919828922833928200) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 783713206245908618) (lf 981877088682983464) (lf 1062957271447273508) (lf 783713206245908618)) (node (lf 12416639129) (lf 7527046288075924013086) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 74775448043528) (lf 8120901717) (lf 8120901717)) (node (lf 8523833435) (lf 8560181037701221892104) (lf 8523833435) (lf 8523833435))) (node (node (lf 963857191877664914) (lf 1116992774085738550) (lf 1107994367903711282) (lf 963857191877664914)) (node (lf 1564857) (lf 92367433039912) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 882787994900373526) (lf 8523603999) (lf 8523603999)) (node (lf 3473689) (lf 8707908114877520871436) (lf 3473689) (lf 3473689))) (node (node (lf 29689901285415) (lf 6346364587667236257808) (lf 29689901285415) (lf 29689901285415)) (node (lf 130306155323589) (lf 9298140892434703007788) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 130849265991713) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408241) (lf 82466727739414) (lf 3408241) (lf 3408241)))) (node (node (node (lf 40134926016521) (lf 89620667236380) (lf 945864778902454298) (lf 40134926016521)) (node (lf 8855234388183685070992) (lf 711654507863588892) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443416787) (lf 954875279644983372) (lf 16443416787) (lf 16443416787)) (node (lf 1117027414004367540) (lf 675614713446580232) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 97316511015053) (lf 954870334929666092) (lf 1071984262045827108) (lf 97316511015053)) (node (lf 1007667) (lf 7896017198347805163550) (lf 1007667) (lf 1007667)) (node (lf 6376087635) (lf 141296639623180) (lf 6376087635) (lf 6376087635)) (node (lf 114852675792889672121417788) (lf 76968230076428) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7969822190145161576584) (lf 13087260744) (lf 7748524331441874059332) (lf 7969822190145161576584)) (node (lf 1630403) (lf 1080956278002286632) (lf 1630403) (lf 1630403)) (node (lf 729169) (lf 107762944606234) (lf 729169) (lf 729169)) (node (lf 3424553) (lf 1071934784021938190) (lf 3424553) (lf 3424553))) (node (node (lf 128104984289417) (lf 711647914417700880) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302181903) (lf 918829989951537198) (lf 5302181903) (lf 5302181903)) (node (lf 1135039063399415980) (lf 891820483057057825) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3441021) (lf 82466727837718) (lf 3441021) (lf 3441021)))) (node (node (node (lf 95117487743115) (lf 810737553727979550) (lf 1108013059601661978) (lf 95117487743115)) (node (lf 65424767508531) (lf 8043555121041219354652) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426781003799) (lf 8043744303011894837332) (lf 65426781003799) (lf 65426781003799)) (node (lf 1117028513516011702) (lf 1125974681820807176) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 12147957907) (lf 963865988708352046) (lf 945863679390810150) (lf 12147957907)) (node (lf 12685058205) (lf 8043744273325080887326) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 1157560353560641548) (lf 1810525) (lf 1810525)) (node (lf 69827243729007) (lf 1098955282677268492) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 52228882915343) (lf 1135020366734786638) (lf 8781596043866528170054) (lf 52228882915343)) (node (lf 5772001351) (lf 810742499382820908) (lf 5772001351) (lf 5772001351)) (node (lf 2105561) (lf 2550431777) (lf 2105561) (lf 2105561)) (node (lf 3473729) (lf 945833992576614414) (lf 3473729) (lf 3473729))) (node (node (lf 7315234829) (lf 9150666003643397701648) (lf 7315234829) (lf 7315234829)) (node (lf 8781650092566125265038) (lf 7600977391653600460852) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080995317913600174) (lf 1157555959406379078) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 756694357259911184) (lf 7305793441184017317910) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 43432789811215) (lf 1134996726899245086) (lf 129749620146212) (lf 43432789811215)) (node (lf 135252279746710) (lf 918820094346887196) (lf 135252279746710) (lf 135252279746710)) (node (lf 135804653068487) (lf 1117024657439916144) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775456473) (lf 1107960283042988040) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 47830836387863) (lf 981883685752750132) (lf 1071986461069115430) (lf 47830836387863)) (node (lf 12819292335) (lf 7527055300772736909352) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 1157540562485264398) (lf 16980353237) (lf 16980353237)) (node (lf 3375365) (lf 1098955282677383180) (lf 3375365) (lf 3375365))) (node (node (lf 8191210140627843072142) (lf 1080983768276009050) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 6107553869) (lf 8043699245025388494892) (lf 6107553869) (lf 6107553869)) (node (lf 66527500509225) (lf 141303216980004) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457359) (lf 8707745986390446866446) (lf 3457359) (lf 3457359))) (node (node (lf 7449468943) (lf 711652312464211992) (lf 7449468943) (lf 7449468943)) (node (lf 16174948557) (lf 981884780365283382) (lf 16174948557) (lf 16174948557)) (node (lf 132507057856721) (lf 1157560360003092588) (lf 132507057856721) (lf 132507057856721)) (node (lf 734172511369134104) (lf 129749620129818) (lf 734172511369134104) (lf 734172511369134104))))) (node (node (node (node (lf 1597587) (lf 981891931351760920) (lf 130849266090010) (lf 1597587)) (node (lf 7583703081) (lf 954846689523990552) (lf 7583703081) (lf 7583703081)) (node (lf 51132995625029) (lf 119855223881800) (lf 51132995625029) (lf 51132995625029)) (node (lf 65978550091828) (lf 5534662808028219293704) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 927837191354310794) (lf 1134999476013858856) (lf 945864778902454308) (lf 927837191354310794)) (node (lf 16711622837) (lf 8855211861385427648542) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 1157552656710696968) (lf 8120901657) (lf 8120901657)) (node (lf 138555311407338) (lf 8781695088973470040072) (lf 138555311407338) (lf 138555311407338))) (node (node (lf 10330428900450345598984) (lf 112161125400648) (lf 1071972167417741362) (lf 10330428900450345598984)) (node (lf 1548473) (lf 8043699242826365239336) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 1157555956185153558) (lf 14967038159) (lf 14967038159)) (node (lf 3391773) (lf 9003074034455920082956) (lf 3391773) (lf 3391773))) (node (node (lf 1384489) (lf 6346382602065745772560) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 9298276000423524368428) (lf 130305886822541) (lf 130305886822541)) (node (lf 61579966644268) (lf 107762944606258) (lf 61579966644268) (lf 61579966644268)) (node (lf 3506545) (lf 1062931982679490582) (lf 3506545) (lf 3506545)))) (node (node (node (lf 10201727113) (lf 963859940924637212) (lf 1098987168514752538) (lf 10201727113)) (node (lf 31339638579237) (lf 7895918118056491204636) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 981896877409255500) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827109511255) (lf 8559964864919107715080) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114910844559503) (lf 1080958479508570156) (lf 1099008059235991588) (lf 114910844559503)) (node (lf 1548349) (lf 819742002056183838) (lf 1548349) (lf 1548349)) (node (lf 6107586587) (lf 882794047046451212) (lf 6107586587) (lf 6107586587)) (node (lf 139105067245757) (lf 1062926485121351692) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107160603) (lf 981896879892283468) (lf 8560235113882099269700) (lf 6107160603)) (node (lf 5167980613) (lf 8855220876281263800364) (lf 5167980613) (lf 5167980613)) (node (lf 663585) (lf 141301337702426) (lf 663585) (lf 663585)) (node (lf 3359023) (lf 78068681310222) (lf 3359023) (lf 3359023))) (node (node (lf 127555161366664) (lf 8043555114444149587984) (lf 127555161366664) (lf 127555161366664)) (node (lf 100949364644900102929432590) (lf 9298086850338686091310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 945863682545041476) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 1044917583901671446) (lf 3359103) (lf 3359103)))) (node (node (node (lf 112711552835723) (lf 107212987498526) (lf 1108015258624950298) (lf 112711552835723)) (node (lf 34638307680279) (lf 7527082315773431414812) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441748167) (lf 981902374967394390) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393817) (lf 891787497707962376) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14295670931) (lf 1116988376039227438) (lf 1098986069003108390) (lf 14295670931)) (node (lf 16980091037) (lf 981871588641816606) (lf 16980091037) (lf 16980091037)) (node (lf 6241869853) (lf 88520215707662) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186634747966) (lf 882782497342275596) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52231030431759) (lf 981901280086278228) (lf 8707908146763358076998) (lf 52231030431759)) (node (lf 117661570228418) (lf 7822239236948668891180) (lf 117661570228418) (lf 117661570228418)) (node (lf 9445732885817342951584) (lf 8657453092) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375433) (lf 1098956382188912654) (lf 3375433) (lf 3375433))) (node (node (lf 103365905588364) (lf 5829873772398985314328) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465225) (lf 8043708256622689763380) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 1157552661676752978) (lf 62129856946281) (lf 62129856946281)) (node (lf 819744752043212816) (lf 7748524306153106620438) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 42882966880271) (lf 810740302842593320) (lf 107756703334436) (lf 42882966880271)) (node (lf 3825655861) (lf 8043735265026314502172) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 10805583898) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238713) (lf 945830694041829384) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 47281013456919) (lf 1135006073083625524) (lf 891820483057057842) (lf 47281013456919)) (node (lf 516153) (lf 810740296735686696) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 1157554856136638478) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 7748515293456293724172) (lf 3514795) (lf 3514795))) (node (node (lf 270361) (lf 119859854688346) (lf 270361) (lf 270361)) (node (lf 737358) (lf 918828890439909420) (lf 737358) (lf 737358)) (node (lf 136905372803241) (lf 141304022384676) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424599) (lf 8781541969884674048014) (lf 3424599) (lf 3424599))) (node (node (lf 131404458745999) (lf 756688308737998872) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 8043744286519220420662) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014896) (lf 1126030756914511905) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 756694357796782104) (lf 137447141048346) (lf 756694357796782104) (lf 756694357796782104))))) (node (node (node (node (lf 303117) (lf 89620399243288) (lf 891820483057057818) (lf 303117)) (node (lf 11879702673) (lf 7896161310237346398232) (lf 11879702673) (lf 11879702673)) (node (lf 12544308436063486623812) (lf 1135043453861691464) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 139104664576181) (lf 7231763262812585050120) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 44531361898505) (lf 878300894926897196) (lf 1107994367903711268) (lf 44531361898505)) (node (lf 9150418326558640242840) (lf 7600842271570151194654) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885013) (lf 1107974028146950152) (lf 16711885013) (lf 16711885013)) (node (lf 138004951548122) (lf 639588115316588556) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 10330573028833030774792) (lf 116561319460936) (lf 1062977062656868402) (lf 10330573028833030774792)) (node (lf 1515697) (lf 9150512894450206359592) (lf 1515697) (lf 1515697)) (node (lf 778333) (lf 10804822042) (lf 778333) (lf 778333)) (node (lf 3522845) (lf 675618011847245838) (lf 3522845) (lf 3522845))) (node (node (lf 57727112241189) (lf 6346391609265000529936) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062963875027648652) (lf 8855256906177794457646) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057873069) (lf 141303082745906) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424633) (lf 82465922514966) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9597722763) (lf 1116982328255512604) (lf 1062964968028782618) (lf 9597722763)) (node (lf 11363464596172608782372) (lf 9297870667660967264284) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9003002018649834406084) (lf 9298276018015710412876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69277286588502) (lf 74769206820872) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 7674566190327676371080) (lf 810743601377476654) (lf 107756703334438) (lf 7674566190327676371080)) (node (lf 1024061) (lf 8043699237328807100446) (lf 1024061) (lf 1024061)) (node (lf 138003542139091) (lf 945844441829752844) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527037) (lf 76968364376076) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280076) (lf 1135019267223158860) (lf 9224416979728653418564) (lf 85837127663781805736280076)) (node (lf 13691822274) (lf 810742495758942252) (lf 13691822274) (lf 13691822274)) (node (lf 1827025) (lf 134151224066074) (lf 1827025) (lf 1827025)) (node (lf 3424567) (lf 1044913185855143950) (lf 3424567) (lf 3424567))) (node (node (lf 376876) (lf 819734305474789392) (lf 376876) (lf 376876)) (node (lf 131406606491847) (lf 1080959576537169966) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826438094895) (lf 1157555959272161348) (lf 69826438094895) (lf 69826438094895)) (node (lf 3473791) (lf 882787994900512790) (lf 3473791) (lf 3473791)))) (node (node (node (lf 112711552966797) (lf 954852741804097566) (lf 1126030756914511898) (lf 112711552966797)) (node (lf 65424633258007) (lf 819740902544556060) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 9298276023513268551766) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305946681) (lf 1107960283042971656) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14295670941) (lf 98966985834548) (lf 1062958370958917670) (lf 14295670941)) (node (lf 516127) (lf 9298275992726942973982) (lf 516127) (lf 516127)) (node (lf 8389369933) (lf 88520215789582) (lf 8389369933) (lf 8389369933)) (node (lf 2105473) (lf 1071933684510408716) (lf 2105473) (lf 2105473))) (node (node (lf 105014031999119) (lf 116559172321364) (lf 9224480031222948347974) (lf 105014031999119)) (node (lf 40136939708425) (lf 954857684640268332) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 108860308766756) (lf 1990851) (lf 1990851)) (node (lf 3490121) (lf 945833992576712718) (lf 3490121) (lf 3490121))) (node (node (lf 129754989961356) (lf 8043483061248158040088) (lf 129754989961356) (lf 129754989961356)) (node (lf 7583965261) (lf 963869284760207412) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991998988336) (lf 1157562557281550418) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 954852740864573456) (lf 9076897045045469675542) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 113809185431691) (lf 92369916067880) (lf 129749620244516) (lf 113809185431691)) (node (lf 3825639465) (lf 981870489130188828) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061472918) (lf 141303619682337) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812360888) (lf 1107960283043086344) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 100615582834835) (lf 918834390481076278) (lf 1071964470836232242) (lf 100615582834835)) (node (lf 499761) (lf 819747495990444072) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 1157559254183215118) (lf 6376087631) (lf 6376087631)) (node (lf 3408145) (lf 9002893890470824935436) (lf 3408145) (lf 3408145))) (node (node (lf 1319065) (lf 131954482593904) (lf 1319065) (lf 1319065)) (node (lf 6241755205) (lf 8855364991469339918380) (lf 6241755205) (lf 6241755205)) (node (lf 16644907176) (lf 108856349081633) (lf 16644907176) (lf 16644907176)) (node (lf 3375457) (lf 8781695092272004923406) (lf 3375457) (lf 3375457))) (node (node (lf 1071961176731410574) (lf 7895981166252251250712) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6040485971) (lf 1080963974583681078) (lf 6040485971) (lf 6040485971)) (node (lf 16577896691) (lf 1157562559563251828) (lf 16577896691) (lf 16577896691)) (node (lf 783715955561054232) (lf 115454224154650) (lf 783715955561054232) (lf 783715955561054232))))) (node (node (node (node (lf 1122313) (lf 774708756574732316) (lf 1071964470836232218) (lf 1122313)) (node (lf 16174686381) (lf 6346391615862070296604) (lf 16174686381) (lf 16174686381)) (node (lf 121510330785989) (lf 9298086866831360507980) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641074869) (lf 9002650693891923230728) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907429036952849072140) (lf 918828892922937388) (lf 1071972167417741348) (lf 82209907429036952849072140)) (node (lf 516147) (lf 9297942726354516951070) (lf 516147) (lf 516147)) (node (lf 1794139) (lf 675616912134291468) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 9076437672385918910476) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 119307280507017) (lf 131952334995528) (lf 1108016358136594482) (lf 119307280507017)) (node (lf 2105521) (lf 954855488435683368) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 10804936730) (lf 761945) (lf 761945)) (node (lf 3473695) (lf 78068681228302) (lf 3473695) (lf 3473695))) (node (node (lf 57727112224777) (lf 7526983229984559317008) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 1116988373153153070) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 135247849472033) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539321) (lf 945838390623109142) (lf 3539321) (lf 3539321)))) (node (node (node (lf 42333143965709) (lf 878294296917508126) (lf 1126015363751493658) (lf 42333143965709)) (node (lf 16443187381) (lf 7600815248872875294748) (lf 16443187381) (lf 16443187381)) (node (lf 65426915254343) (lf 9150666037728258162766) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775538359) (lf 945830694041632776) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237139) (lf 918829992434565166) (lf 130849266090022) (lf 1237139)) (node (lf 4094009373) (lf 8855364983772758523934) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967399051474) (lf 1062926486531309580) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445872513900345131196) (lf 945832893064970252) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990895282853224588) (lf 963883583041880142) (lf 9224434994127162933316) (lf 990895282853224588)) (node (lf 47834058006599) (lf 7896017206044386557996) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810641) (lf 137447141023770) (lf 1810641) (lf 1810641)) (node (lf 3522875) (lf 1125977980355772430) (lf 3522875) (lf 3522875))) (node (node (lf 4094009381) (lf 918813497277120528) (lf 4094009381) (lf 4094009381)) (node (lf 1071978771065200838) (lf 7896026217641687826484) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 132507191861423) (lf 1157562556342026308) (lf 132507191861423) (lf 132507191861423)) (node (lf 878285499884830736) (lf 1062931982679687190) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 918828892453707914) (lf 981874339568369694) (lf 107756703236132) (lf 918828892453707914)) (node (lf 135802505322647) (lf 7822338307344378200092) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631447) (lf 1080983765792981082) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955257345633878072) (lf 891787497707978760) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 116560313417874) (lf 927840490224205876) (lf 1108000964973576230) (lf 116560313417874)) (node (lf 8523341879) (lf 7600833269868454576168) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 882794047180668942) (lf 14832853197) (lf 14832853197)) (node (lf 1056881) (lf 945832893065084940) (lf 1056881) (lf 1056881))) (node (node (lf 855771900802154638) (lf 1117010366271782998) (lf 9224471044914414518380) (lf 855771900802154638)) (node (lf 99135754527527676485877828) (lf 94566456295468) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 127550328438817) (lf 1908841) (lf 1908841)) (node (lf 3457357) (lf 1107963581577969678) (lf 3457357) (lf 3457357))) (node (node (lf 3288719375) (lf 6346391613663047041048) (lf 3288719375) (lf 3288719375)) (node (lf 7583965201) (lf 1080962875072053300) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107217) (lf 1157560359734657128) (lf 132507192107217) (lf 132507192107217)) (node (lf 1080953530431176720) (lf 107756703219738) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 96217938911371) (lf 927833893154439208) (lf 137447141163044) (lf 96217938911371)) (node (lf 8120639529) (lf 8043537107742221467678) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 630578723279699976) (lf 5973401673) (lf 5973401673)) (node (lf 2056315) (lf 8560172030501967134728) (lf 2056315) (lf 2056315))) (node (node (lf 118209782161559) (lf 963877534855512118) (lf 945864778902454322) (lf 118209782161559)) (node (lf 401441) (lf 963862685005971496) (lf 401441) (lf 401441)) (node (lf 8523604055) (lf 82465788272662) (lf 8523604055) (lf 8523604055)) (node (lf 3522833) (lf 8781541968785162420236) (lf 3522833) (lf 3522833))) (node (node (lf 3557105701) (lf 138549404876924) (lf 3557105701) (lf 3557105701)) (node (lf 7315496973) (lf 954857687458938924) (lf 7315496973) (lf 7315496973)) (node (lf 137454927315179) (lf 127552006717478) (lf 137454927315179) (lf 137454927315179)) (node (lf 3490145) (lf 9076870019049658892302) (lf 3490145) (lf 3490145))) (node (node (lf 3288719405) (lf 7527082313574408159256) (lf 3288719405) (lf 3288719405)) (node (lf 120410819158163) (lf 1080976068271767624) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 630578717172793352) (lf 16577880275) (lf 16577880275)) (node (lf 89620398800920) (lf 134148203528218) (lf 89620398800920) (lf 89620398800920)))))) (node (node (node (node (node (lf 1335435) (lf 954852741401444376) (lf 115454224252954) (lf 1335435)) (node (lf 3288702993) (lf 7896026202248525037592) (lf 3288702993) (lf 3288702993)) (node (lf 8929206034056095482002) (lf 113258154016840) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 8707493781512778776584) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927828394321764490) (lf 981891932425502760) (lf 1071964470836232228) (lf 927828394321764490)) (node (lf 16711622839) (lf 7600833264370896437278) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 1157532865501102088) (lf 5973385241) (lf 5973385241)) (node (lf 139105067229403) (lf 8781596009781667708936) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 963870386017198226) (lf 1135007172595253302) (lf 1126008766681628722) (lf 963870386017198226)) (node (lf 1564849) (lf 7600977385056530694184) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 1157532866440626198) (lf 14967070935) (lf 14967070935)) (node (lf 3490073) (lf 8781695091172493295628) (lf 3490073) (lf 3490073))) (node (node (lf 3087335463) (lf 6420151563962208682000) (lf 3087335463) (lf 3087335463)) (node (lf 130306155323533) (lf 981879285223211052) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 134148203528225) (lf 68726792233005) (lf 68726792233005)) (node (lf 3441009) (lf 882787994900316182) (lf 3441009) (lf 3441009)))) (node (node (node (lf 40134926082057) (lf 918823944650850332) (lf 1044943972181000218) (lf 40134926082057)) (node (lf 3691421747) (lf 7526983236581629083676) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771141) (lf 8855419052257054507084) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513849524) (lf 675614714251886600) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 114908697059469) (lf 963864889196724268) (lf 1108013059601661988) (lf 114908697059469)) (node (lf 8254808091) (lf 8043591150937750011934) (lf 8254808091) (lf 8254808091)) (node (lf 8255168603) (lf 76968230133772) (lf 8255168603) (lf 8255168603)) (node (lf 114852675792886373586534460) (lf 76969169600524) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2080612379) (lf 927853684363739212) (lf 8781541999571487998020) (lf 2080612379)) (node (lf 1728707) (lf 6641611587432091074604) (lf 1728707) (lf 1728707)) (node (lf 1056857) (lf 107760797122586) (lf 1056857) (lf 1056857)) (node (lf 3457321) (lf 1107963581577773070) (lf 3457321) (lf 3457321))) (node (node (lf 128105521160329) (lf 8043537100045640073232) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989263) (lf 8043708253324154880046) (lf 6375989263) (lf 6375989263)) (node (lf 1080994218401956012) (lf 891820487016497220) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3473789) (lf 882787994900414486) (lf 3473789) (lf 3473789)))) (node (node (node (lf 112709673787531) (lf 878300893987373086) (lf 1126027458379579418) (lf 112709673787531)) (node (lf 31339772698647) (lf 9297933718055750565916) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 9150548947436481200212) (lf 65426780905495) (lf 65426780905495)) (node (lf 136356019486902) (lf 74769341120520) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 14295441555) (lf 981880387217866798) (lf 1044942872669356070) (lf 14295441555)) (node (lf 16980091061) (lf 8855419026968287068190) (lf 16980091061) (lf 16980091061)) (node (lf 6241869909) (lf 1157562552583929868) (lf 6241869909) (lf 6241869909)) (node (lf 69827243728991) (lf 1107962482066227212) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 34636696838159) (lf 113260637438030) (lf 9002956972751445442630) (lf 34636696838159)) (node (lf 117661570228418) (lf 819749695013699628) (lf 117661570228418) (lf 117661570228418)) (node (lf 1777825) (lf 10804838436) (lf 1777825) (lf 1777825)) (node (lf 3506497) (lf 1044913185855160334) (lf 3506497) (lf 3506497))) (node (node (lf 59926403915789) (lf 9298239956233342550032) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770998018190) (lf 7896125296833490157620) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 131957436039342) (lf 1157559257941311558) (lf 131957436039342) (lf 131957436039342)) (node (lf 774708755769425936) (lf 7748515298953851863062) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 43433863553039) (lf 89620801896478) (lf 130849265991716) (lf 43433863553039)) (node (lf 1107989974287310998) (lf 8043708243428550230044) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122609976533143) (lf 1135039055949430896) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775456441) (lf 1125974681820905480) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 47832447000599) (lf 981891933230809140) (lf 1108016358136594470) (lf 47832447000599)) (node (lf 12819292319) (lf 8043564134837543878696) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1044913185855119374) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 1107962482066341900) (lf 3416479) (lf 3416479))) (node (node (lf 1318945) (lf 1117012565295038554) (lf 1318945) (lf 1318945)) (node (lf 6040436812) (lf 8855355984270085161004) (lf 6040436812) (lf 6040436812)) (node (lf 65978214719528) (lf 141303619682340) (lf 65978214719528) (lf 65978214719528)) (node (lf 3375445) (lf 8781532962685419290638) (lf 3375445) (lf 3375445))) (node (node (lf 61026049777679) (lf 6715371531134182948888) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432081) (lf 100064014434358) (lf 14027432081) (lf 14027432081)) (node (lf 132507057660081) (lf 1157562559026380908) (lf 132507057660081) (lf 132507057660081)) (node (lf 878287699444989976) (lf 130849265975322) (lf 878287699444989976) (lf 878287699444989976))))) (node (node (node (node (lf 106663500726410) (lf 1080953530968047640) (lf 134148203626522) (lf 106663500726410)) (node (lf 7583703057) (lf 963853888912949272) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158341) (lf 1117024657037197384) (lf 64327135158341) (lf 64327135158341)) (node (lf 68177573347380) (lf 639585916293333000) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 1187857) (lf 92369916510248) (lf 1044943972181000228) (lf 1187857)) (node (lf 12416524441) (lf 9297933719155262193694) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 1157554855733985288) (lf 14564384981) (lf 14564384981)) (node (lf 138555311407322) (lf 9003056017858387312648) (lf 138555311407322) (lf 138555311407322))) (node (node (lf 10330573015638421454856) (lf 112163272884296) (lf 1098993765584617522) (lf 10330573015638421454856)) (node (lf 1548465) (lf 918826691416653864) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 1157559254720086038) (lf 14967038111) (lf 14967038111)) (node (lf 3440925) (lf 9076861010750892507148) (lf 3440925) (lf 3440925))) (node (node (lf 26940786663461) (lf 8043483056850111528976) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306960629901) (lf 1135001672554086444) (lf 130306960629901) (lf 130306960629901)) (node (lf 68177036410924) (lf 141300398063666) (lf 68177036410924) (lf 68177036410924)) (node (lf 3539313) (lf 1071939182068449302) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11275468937) (lf 981874339434151964) (lf 1107994367903711258) (lf 11275468937)) (node (lf 33538661834789) (lf 8043492070646436053020) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832804037) (lf 9150666036628746534988) (lf 14832804037) (lf 14832804037)) (node (lf 69827109511223) (lf 9002686722688942260232) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 97316510998665) (lf 1116987276527599660) (lf 1126029657402867748) (lf 97316510998665)) (node (lf 499765) (lf 963857187447832606) (lf 499765) (lf 499765)) (node (lf 67626072694811) (lf 882782501436162060) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067180253) (lf 1071933684510310412) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1286173) (lf 981896882039767116) (lf 8781596042767016542276) (lf 1286173)) (node (lf 5704851525) (lf 9297942734051098345516) (lf 5704851525) (lf 5704851525)) (node (lf 106390194915959185433296928) (lf 129753177489434) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375413) (lf 882783596853886990) (lf 3375413) (lf 3375413))) (node (node (lf 127555698237576) (lf 9297933711458680799248) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405666967751) (lf 927837189206294574) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 1157540566109143108) (lf 69826572574799) (lf 69826572574799)) (node (lf 3383707) (lf 1062931982679588886) (lf 3383707) (lf 3383707)))) (node (node (node (lf 95118293082253) (lf 918823944785068062) (lf 1126029657402867738) (lf 95118293082253)) (node (lf 65425170161715) (lf 7600869292068403839004) (lf 65425170161715) (lf 65425170161715)) (node (lf 135804250415315) (lf 9150666042126304673878) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393785) (lf 1044909887320260616) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12147990681) (lf 1135002774548742190) (lf 1107993268392067110) (lf 12147990681)) (node (lf 1564735) (lf 9150666011339979096094) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 78073982828558) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634616894) (lf 891789696731234316) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550798358) (lf 1080980469741125716) (lf 8781695123058330501190) (lf 86441664369572614550798358)) (node (lf 44535120453701) (lf 8043600165833586163756) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990891) (lf 17247387684) (lf 1990891) (lf 1990891)) (node (lf 3408201) (lf 1125977980355788814) (lf 3408201) (lf 3408201))) (node (node (lf 129754989985965) (lf 6346382606463792283672) (lf 129754989985965) (lf 129754989985965)) (node (lf 7583965263) (lf 8855364995867386429492) (lf 7583965263) (lf 7583965263)) (node (lf 62129722499121) (lf 1157554860700041298) (lf 62129722499121) (lf 62129722499121)) (node (lf 89619861930000) (lf 8560181045397803286550) (lf 89619861930000) (lf 89619861930000)))) (node (node (node (lf 42884040736783) (lf 878300894658461736) (lf 108856349179940) (lf 42884040736783)) (node (lf 3825655849) (lf 8855419025868775440412) (lf 3825655849) (lf 3825655849)) (node (lf 8191327264458147414166) (lf 141300398063649) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641107641) (lf 1044909887320375304) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 387339256781275159) (lf 98966986276916) (lf 945863679390810162) (lf 387339256781275159)) (node (lf 516145) (lf 7527082322370501181480) (lf 516145) (lf 516145)) (node (lf 9298154428528259072156) (lf 1071934784021995534) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3547567) (lf 8560172032700990390284) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 1117024659922944112) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 7822347323339725979692) (lf 1679437) (lf 1679437)) (node (lf 16644964585) (lf 3355754529) (lf 16644964585) (lf 16644964585)) (node (lf 3359067) (lf 9076689875064563744782) (lf 3359067) (lf 3359067))) (node (node (lf 104465417232526) (lf 6641602569237720039448) (lf 104465417232526) (lf 104465417232526)) (node (lf 50033618231379) (lf 963870384271835190) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445818464107209818288) (lf 1157562559160598638) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 878294296514854936) (lf 3355754522) (lf 878294296514854936) (lf 878294296514854936))))) (node (node (node (node (lf 565261) (lf 734173611149213724) (lf 945863679390810138) (lf 565261)) (node (lf 16174686383) (lf 1080947481909264408) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711230532) (lf 136347898544200) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 134706483601589) (lf 7305550239107557474312) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 44533509398537) (lf 819749701120606252) (lf 1126008766681628708) (lf 44533509398537)) (node (lf 499763) (lf 7822203200455068467230) (lf 499763) (lf 499763)) (node (lf 14564368537) (lf 1125988426656464904) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 639588115450806284) (lf 2072701) (lf 2072701))) (node (node (lf 10268893321) (lf 117658683621448) (lf 1071984262045827122) (lf 10268893321)) (node (lf 1515681) (lf 927833890671411240) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 10804838426) (lf 778329) (lf 778329)) (node (lf 3359007) (lf 675618012786769934) (lf 3359007) (lf 3359007))) (node (node (lf 57727649128487) (lf 6420178585559972954128) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062970472298815628) (lf 819750798149206062) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104127639757) (lf 130849266090017) (lf 139104127639757) (lf 139104127639757)) (node (lf 3449251) (lf 82466727821334) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9530605707) (lf 1134996726765027356) (lf 1071972167417741338) (lf 9530605707)) (node (lf 93091568025198314593337380) (lf 711654511487467548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1117004866230616140) (lf 1761367) (lf 1761367)) (node (lf 65978684325942) (lf 74770146344968) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 7674638256168252850316) (lf 819750800632234030) (lf 108856349179942) (lf 7674638256168252850316)) (node (lf 4094074925) (lf 8855355976573503766558) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 1157540562351046668) (lf 138003676356819) (lf 138003676356819)) (node (lf 139104664395965) (lf 76969169682444) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10478164998020239958028) (lf 112161125810252) (lf 8781713136357328388164) (lf 10478164998020239958028)) (node (lf 14228693186) (lf 7527082324569524437036) (lf 14228693186) (lf 14228693186)) (node (lf 2105567) (lf 141303619682330) (lf 2105567) (lf 2105567)) (node (lf 3359035) (lf 1062927584633061390) (lf 3359035) (lf 3359035))) (node (node (lf 1417261) (lf 981863889644355600) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 9298276001523035996206) (lf 122609439662223) (lf 122609439662223)) (node (lf 61580100878382) (lf 1157559257807093828) (lf 61580100878382) (lf 61580100878382)) (node (lf 3506559) (lf 891795194289471510) (lf 3506559) (lf 3506559)))) (node (node (node (lf 774704907479523466) (lf 954870333990141982) (lf 1126034055449444378) (lf 774704907479523466)) (node (lf 65425170161703) (lf 981870486714122268) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804250415255) (lf 1135024762298269782) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445950943320) (lf 1125974681820889096) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 98966516727954) (lf 107214463893556) (lf 1071965570347876390) (lf 98966516727954)) (node (lf 1040447) (lf 1134993975972691998) (lf 1040447) (lf 1040447)) (node (lf 6241755165) (lf 78073982910478) (lf 6241755165) (lf 6241755165)) (node (lf 1056895) (lf 1107962482066243596) (lf 1056895) (lf 1056895))) (node (node (lf 122606218043535) (lf 981902377450422358) (lf 8781713144053909782610) (lf 122606218043535)) (node (lf 57729259986953) (lf 963864884029227052) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 141300532297764) (lf 1990819) (lf 1990819)) (node (lf 3539273) (lf 1044913185855258638) (lf 3539273) (lf 3539273))) (node (node (lf 1062952877965025420) (lf 9297861658262689251352) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436448785) (lf 8855419039062914973748) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991730552880) (lf 1157554862176436328) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 963859940119330832) (lf 9224480004834669281302) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 96217938927759) (lf 107213658587176) (lf 130849266090020) (lf 96217938927759)) (node (lf 3825639449) (lf 1080949680932519964) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 141303753916449) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812229816) (lf 1125974681821003784) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118207768879251) (lf 927841589735833654) (lf 1098986069003108402) (lf 118207768879251)) (node (lf 499745) (lf 7896026211044618059816) (lf 499745) (lf 499745)) (node (lf 8523604059) (lf 1157560353694859278) (lf 8523604059) (lf 8523604059)) (node (lf 3440913) (lf 9076680866765797359628) (lf 3440913) (lf 3440913))) (node (node (lf 1319057) (lf 1135043456478969976) (lf 1319057) (lf 1319057)) (node (lf 7315497029) (lf 927836089694666796) (lf 7315497029) (lf 7315497029)) (node (lf 16040960235) (lf 141300532297766) (lf 16040960235) (lf 16040960235)) (node (lf 3408225) (lf 9003056021156922195982) (lf 3408225) (lf 3408225))) (node (node (lf 1071961176731410574) (lf 774702707247513624) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6040502355) (lf 9298276005921082507318) (lf 6040502355) (lf 6040502355)) (node (lf 16846332147) (lf 1126035157578367094) (lf 16846332147) (lf 16846332147)) (node (lf 878297595049787416) (lf 127550328455194) (lf 878297595049787416) (lf 878297595049787416))))) (node (node (node (node (lf 1677860873) (lf 783715955829489692) (lf 1098986069003108378) (lf 1677860873)) (node (lf 11879653521) (lf 6420178592157042720796) (lf 11879653521) (lf 11879653521)) (node (lf 14832804051) (lf 927853681880711244) (lf 14832804051) (lf 14832804051)) (node (lf 139104664330421) (lf 9076437670186895654920) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849072136) (lf 918841537910636588) (lf 1098993765584617508) (lf 82209907429036952849072136)) (node (lf 516123) (lf 783713205037154334) (lf 516123) (lf 516123)) (node (lf 6241869907) (lf 1157507577001721868) (lf 6241869907) (lf 6241869907)) (node (lf 114852675792889672658419804) (lf 675616913275142156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 119309428007063) (lf 136350381572168) (lf 1126030756914511922) (lf 119309428007063)) (node (lf 2105505) (lf 8043744278822639026216) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 8657453082) (lf 761937) (lf 761937)) (node (lf 3490079) (lf 882783596853805070) (lf 3490079) (lf 3490079))) (node (node (lf 89464347826477860678582308) (lf 7822131135164449013776) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436465223) (lf 95665967923246) (lf 5436465223) (lf 5436465223)) (node (lf 132507057627309) (lf 141303753916466) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375485) (lf 1044917583901655062) (lf 3375485) (lf 3375485)))) (node (node (node (lf 42334217707533) (lf 774708756708950046) (lf 1062977062656868378) (lf 42334217707533)) (node (lf 134153036562613) (lf 8043537106642709839900) (lf 134153036562613) (lf 134153036562613)) (node (lf 65427317907539) (lf 9298239990318203011150) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775308983) (lf 1044909887320178696) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1728659) (lf 927837191689322542) (lf 134148203626534) (lf 1728659)) (node (lf 8389107757) (lf 9298086841542593069086) (lf 8389107757) (lf 8389107757)) (node (lf 137453853442267) (lf 1157554856002420748) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445872513900345000124) (lf 1044912086343516172) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302559) (lf 981897979403911246) (lf 9003083072441500418116) (lf 1302559)) (node (lf 47284235075655) (lf 8043591158634331406380) (lf 47284235075655) (lf 47284235075655)) (node (lf 2105565) (lf 137449758998554) (lf 2105565) (lf 2105565)) (node (lf 3375425) (lf 78068681326606) (lf 3375425) (lf 3375425))) (node (node (lf 3020201997) (lf 8043708236831480463376) (lf 3020201997) (lf 3020201997)) (node (lf 999913480378695822) (lf 819754096684089396) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 131407411798191) (lf 1157540566243360838) (lf 131407411798191) (lf 131407411798191)) (node (lf 734172510832263184) (lf 1071939182068645910) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 918828892453732493) (lf 981891931754414110) (lf 108856349081636) (lf 918828892453732493)) (node (lf 104465954168982) (lf 8043699236229295472668) (lf 104465954168982) (lf 104465954168982)) (node (lf 135804116164807) (lf 9298276025712291807322) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 1044909887320277000) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 116560313417880) (lf 954862087988478004) (lf 1126015363751493670) (lf 116560313417880)) (node (lf 4228243487) (lf 7895981175048344272936) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 1157532865903755278) (lf 16980353243) (lf 16980353243)) (node (lf 2105597) (lf 1044912086343630860) (lf 2105597) (lf 2105597))) (node (node (lf 999887088878010510) (lf 1135024764781297750) (lf 9224480053213180903534) (lf 999887088878010510)) (node (lf 99135164195684672269221896) (lf 7600977387255553949740) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 141302814277668) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490125) (lf 1125977980355887118) (lf 3490125) (lf 3490125))) (node (node (lf 4228243495) (lf 6420178589958019465240) (lf 4228243495) (lf 4228243495)) (node (lf 14027448525) (lf 1135006070600597556) (lf 14027448525) (lf 14027448525)) (node (lf 132507192107185) (lf 1157562558757945448) (lf 132507192107185) (lf 132507192107185)) (node (lf 1116982327450206224) (lf 108856349065242) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 113810124955787) (lf 954855490918711336) (lf 891820483057057828) (lf 113810124955787)) (node (lf 8120639513) (lf 6420241643651337650206) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 1157502079175065608) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979483) (lf 8707745983091911983112) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 100615985488019) (lf 981884785264377910) (lf 1044943972181000242) (lf 100615985488019)) (node (lf 1056817) (lf 981877083783888936) (lf 1056817) (lf 1056817)) (node (lf 6376054815) (lf 141297310793750) (lf 6376054815) (lf 6376054815)) (node (lf 3375385) (lf 8560235083095773691916) (lf 3375385) (lf 3375385))) (node (node (lf 3557138469) (lf 138551552360572) (lf 3557138469) (lf 3557138469)) (node (lf 44535388872717) (lf 8043744281021662281772) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 141302814277670) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 9224480000436622770190) (lf 3514795) (lf 3514795))) (node (node (lf 3288719401) (lf 7822230218754297856024) (lf 3288719401) (lf 3288719401)) (node (lf 120410953375891) (lf 1135019264605519944) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 630578717978099720) (lf 16846315731) (lf 16846315731)) (node (lf 918823944382414872) (lf 135247849373722) (lf 918823944382414872) (lf 918823944382414872)))))) (node (node (node (node (node (lf 1597579) (lf 963859940656201752) (lf 127550328553498) (lf 1597579)) (node (lf 7583703085) (lf 8043600154838469885976) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 1135023662652096584) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 8781280757807751200776) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927837190414786698) (lf 1080956280485314600) (lf 1107993268392067108) (lf 927837190414786698)) (node (lf 12416622761) (lf 7822194193255813709854) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 1157533965012746248) (lf 8120901705) (lf 8120901705)) (node (lf 139105067163867) (lf 9224317867551502254088) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 963870386419851410) (lf 100066497904694) (lf 1044950569250865202) (lf 963870386419851410)) (node (lf 1564833) (lf 7822338313941447966760) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 1157552657650221078) (lf 14967070927) (lf 14967070927)) (node (lf 3522841) (lf 9076842996352382992396) (lf 3522841) (lf 3522841))) (node (node (lf 3624206375) (lf 684626316653428752) (lf 3624206375) (lf 3624206375)) (node (lf 130306960629957) (lf 9150666019036560490540) (lf 130306960629957) (lf 130306960629957)) (node (lf 68177238007884) (lf 141303753916454) (lf 68177238007884) (lf 68177238007884)) (node (lf 3457393) (lf 945838390623027222) (lf 3457393) (lf 3457393)))) (node (node (node (lf 92919001391241) (lf 927831143905607708) (lf 1062958370958917658) (lf 92919001391241)) (node (lf 3624304691) (lf 7600770212876601507868) (lf 3624304691) (lf 3624304691)) (node (lf 14564368581) (lf 9150566957436944203852) (lf 14564368581) (lf 14564368581)) (node (lf 1135043461982617780) (lf 7305586267904576503816) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 97316511015049) (lf 981879287706239020) (lf 1126027458379579428) (lf 97316511015049)) (node (lf 1007643) (lf 819741998432305182) (lf 1007643) (lf 1007643)) (node (lf 6376087579) (lf 88520081571852) (lf 6376087579) (lf 6376087579)) (node (lf 139105067245805) (lf 882782497342177292) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 50029859676187) (lf 954875282128011340) (lf 9076689904751377694788) (lf 50029859676187)) (node (lf 1613893) (lf 7527055302971760164908) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 141300398063642) (lf 729121) (lf 729121)) (node (lf 3506473) (lf 1125977980355690510) (lf 3506473) (lf 3506473))) (node (node (lf 101166882300040) (lf 6641602564839673528336) (lf 101166882300040) (lf 101166882300040)) (node (lf 7449731087) (lf 8855364992568851546158) (lf 7449731087) (lf 7449731087)) (node (lf 1135037413930401964) (lf 1157533969039278148) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3506557) (lf 891795194289373206) (lf 3506557) (lf 3506557)))) (node (node (node (lf 95118293049483) (lf 819744752982736926) (lf 1071986461069115418) (lf 95118293049483)) (node (lf 65424767508519) (lf 774704906270769180) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 1080980467258097748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928128694) (lf 74770146426888) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12147990675) (lf 981891932828155950) (lf 1062957271447273510) (lf 12147990675)) (node (lf 12684992669) (lf 9150566932148176764958) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 675618011645919246) (lf 6241869901) (lf 6241869901)) (node (lf 69826975227999) (lf 1125976880844144652) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 52228882882575) (lf 963886879429279828) (lf 9076743949046417866822) (lf 52228882882575)) (node (lf 13826056386) (lf 7527091331768779194412) (lf 13826056386) (lf 13826056386)) (node (lf 2105553) (lf 17247289380) (lf 2105553) (lf 2105553)) (node (lf 3522881) (lf 1062927584633077774) (lf 3522881) (lf 3522881))) (node (node (lf 130304007577741) (lf 1080943083862753296) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 8043699249423435006004) (lf 1712209) (lf 1712209)) (node (lf 131407344681134) (lf 1157560357452955718) (lf 131407344681134) (lf 131407344681134)) (node (lf 783715955024183312) (lf 8781532967083465801750) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 43433863667727) (lf 774711505823563816) (lf 135247849373732) (lf 43433863667727)) (node (lf 135252682399894) (lf 927827293601644572) (lf 135252682399894) (lf 135252682399894)) (node (lf 135804653068439) (lf 1135043453995942008) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775325369) (lf 882780298319118344) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 47832447049751) (lf 1080962877555081268) (lf 1108019656671526950) (lf 47832447049751)) (node (lf 12819226783) (lf 8855220874082240544808) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 1157552657113350158) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 1125976880844259340) (lf 3449251) (lf 3449251))) (node (node (lf 270367) (lf 1135026963804553306) (lf 270367) (lf 270367)) (node (lf 639052) (lf 9150503889449974857772) (lf 639052) (lf 639052)) (node (lf 61579698176040) (lf 135247849357345) (lf 61579698176040) (lf 61579698176040)) (node (lf 3391829) (lf 7748524301755060109326) (lf 3391829) (lf 3391829))) (node (node (lf 91277957943850287122137102) (lf 7822176175558769311768) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948497) (lf 918834387998048310) (lf 16174948497) (lf 16174948497)) (node (lf 132506789224625) (lf 1157559260625666158) (lf 132506789224625) (lf 132506789224625)) (node (lf 734173610880778264) (lf 134148203511834) (lf 734173610880778264) (lf 734173610880778264))))) (node (node (node (node (lf 303113) (lf 1116982327987077144) (lf 135247849472026) (lf 303113)) (node (lf 11879702701) (lf 981868287690866712) (lf 11879702701) (lf 11879702701)) (node (lf 12544200349672429731908) (lf 1135039055815114824) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139104933028083) (lf 639585916427550728) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9346855575561) (lf 783720904101576748) (lf 1062958370958917668) (lf 9346855575561)) (node (lf 16711622825) (lf 774706005782396958) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 1071945231127920648) (lf 16711885015) (lf 16711885015)) (node (lf 138555311341786) (lf 9076842994153359736840) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 10330573028833030774806) (lf 113260637044808) (lf 1108000964973576242) (lf 10330573028833030774806)) (node (lf 1548449) (lf 8043708250025619996712) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 1157560354231730198) (lf 14966972575) (lf 14966972575)) (node (lf 3473693) (lf 9224434963340837355532) (lf 3473693) (lf 3473693))) (node (node (lf 31338833174565) (lf 702640715162943504) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472298815684) (lf 8043591159733843034158) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104396091627) (lf 115454224252961) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375481) (lf 1107967979624284182) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11275534473) (lf 981891931620196380) (lf 1126008766681628698) (lf 11275534473)) (node (lf 64325524299827) (lf 8855148809891132719132) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443482325) (lf 9298239989218691383372) (lf 16443482325) (lf 16443482325)) (node (lf 66528440148023) (lf 9076473698983914684424) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697043081) (lf 1135001675037114412) (lf 1108016358136594468) (lf 114908697043081)) (node (lf 499757) (lf 981871586225750046) (lf 499757) (lf 499757)) (node (lf 8255135771) (lf 1157532865769537548) (lf 8255135771) (lf 8255135771)) (node (lf 139105067180221) (lf 1107962482066145292) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10478020867438799962124) (lf 1080976071694614604) (lf 9224317900536851087428) (lf 10478020867438799962124)) (node (lf 5704884293) (lf 783720901618548780) (lf 5704884293) (lf 5704884293)) (node (lf 1827037) (lf 130852689133594) (lf 1827037) (lf 1827037)) (node (lf 3391797) (lf 891790796242845710) (lf 3391797) (lf 3391797))) (node (node (lf 1044936280432255112) (lf 774698309201002512) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 114912858267791) (lf 9150666020136072118318) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574767) (lf 1157552660737228868) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408255) (lf 1098960780235423766) (lf 3408255) (lf 3408255)))) (node (node (node (lf 112710479126669) (lf 918841536971112478) (lf 1099009158747635738) (lf 112710479126669)) (node (lf 30239992635415) (lf 8043591149838238384156) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 9298239994716249522262) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440295513) (lf 1071931485487136776) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14295474329) (lf 95668451393582) (lf 945864778902454310) (lf 14295474329)) (node (lf 516151) (lf 9298239963929923944478) (lf 516151) (lf 516151)) (node (lf 8389369941) (lf 141296773840910) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186097745982) (lf 1044912086343532556) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 86441664369572614550798350) (lf 1117009266760155220) (lf 8781713137456840015942) (lf 86441664369572614550798350)) (node (lf 48933166964805) (lf 819749698637578284) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925315) (lf 107756703219745) (lf 1925315) (lf 1925315)) (node (lf 3424585) (lf 882783596854001678) (lf 3424585) (lf 3424585))) (node (node (lf 129754184654988) (lf 6420169582758764707864) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436465169) (lf 954862085505450036) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184976) (lf 1157555960211685458) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 918823943845543952) (lf 9076689879462610255894) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 87420906365067) (lf 819747502097350696) (lf 115454224252964) (lf 87420906365067)) (node (lf 3825655833) (lf 9150566931048665137180) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 141303082745889) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136904835801273) (lf 1062924286098292744) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 47282624118807) (lf 100066497462326) (lf 1044942872669356082) (lf 47282624118807)) (node (lf 516129) (lf 8043591156435308150824) (lf 516129) (lf 516129)) (node (lf 1826911) (lf 1071934785297694734) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 8707745985290935238668) (lf 3383707) (lf 3383707))) (node (node (lf 1319071) (lf 1135039058432458864) (lf 1319071) (lf 1319071)) (node (lf 5436448837) (lf 7896134299634698403884) (lf 5436448837) (lf 5436448837)) (node (lf 136355549880488) (lf 17247387686) (lf 136355549880488) (lf 136355549880488)) (node (lf 3391835) (lf 8781596013080202592270) (lf 3391835) (lf 3391835))) (node (node (lf 130854635831471) (lf 6715389545532692463640) (lf 130854635831471) (lf 130854635831471)) (node (lf 49483795300435) (lf 981884782781349942) (lf 49483795300435) (lf 49483795300435)) (node (lf 9445818464106941382832) (lf 1108019656671526945) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 774708756306296856) (lf 107756703236122) (lf 774708756306296856) (lf 774708756306296856))))) (node (node (node (node (lf 565285) (lf 878288799225069596) (lf 1044942872669356058) (lf 565285)) (node (lf 11879686313) (lf 1116976278928293912) (lf 11879686313) (lf 11879686313)) (node (lf 119311307530437) (lf 138546921832520) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028053) (lf 8559928836122088685576) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82208726765350394861289480) (lf 94568939323436) (lf 1044950569250865188) (lf 82208726765350394861289480)) (node (lf 499739) (lf 8043564129339985739806) (lf 499739) (lf 499739)) (node (lf 16711884953) (lf 1157562552315494408) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084845) (lf 8707502790911056789516) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416393367) (lf 117660831105096) (lf 1108013059601662002) (lf 12416393367)) (node (lf 2105529) (lf 7896161319033439420456) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 17247289370) (lf 778321) (lf 778321)) (node (lf 3408159) (lf 78067741704206) (lf 3408159) (lf 3408159))) (node (node (lf 31338833174537) (lf 6641539514444890226704) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472097415308) (lf 927837185985019950) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307900154029) (lf 141303216980018) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473785) (lf 882787994900398102) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1155085) (lf 89620667678748) (lf 1098993765584617498) (lf 1155085)) (node (lf 11363716799950966136882) (lf 6346436651858344083484) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 65426915254355) (lf 1135019264740130892) (lf 65426915254355) (lf 65426915254355)) (node (lf 69277219209270) (lf 882780298318921736) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 7674638256168252850312) (lf 95668450951214) (lf 115454224252966) (lf 7674638256168252850312)) (node (lf 4094074909) (lf 9298077834343338311710) (lf 4094074909) (lf 4094074909)) (node (lf 1126021967399051474) (lf 1157552656979132428) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 139104127525053) (lf 882782497342259212) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14832345229) (lf 112163273293900) (lf 9003074065242245660740) (lf 14832345229)) (node (lf 116561924366530) (lf 7600869300864496861228) (lf 116561924366530) (lf 116561924366530)) (node (lf 1826977) (lf 135250735710234) (lf 1826977) (lf 1826977)) (node (lf 3391803) (lf 1071934784022020110) (lf 3391803) (lf 3391803))) (node (node (lf 3288703013) (lf 1116971880478736400) (lf 3288703013) (lf 3288703013)) (node (lf 131405532684431) (lf 1116988373556199470) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090831) (lf 1107993268392067105) (lf 132507192090831) (lf 132507192090831)) (node (lf 3539327) (lf 945838390623223830) (lf 3539327) (lf 3539327)))) (node (node (node (lf 918820095555379338) (lf 963859941058854942) (lf 1126035154961088538) (lf 918820095555379338)) (node (lf 65424633159703) (lf 1116978477548503068) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631495) (lf 9150666044325327929434) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950812216) (lf 74770146443272) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 116558702772370) (lf 918833290969448500) (lf 1107994367903711270) (lf 116558702772370)) (node (lf 4228309039) (lf 6641602578033813061672) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 78073982926862) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 882782497342373900) (lf 1056893) (lf 1056893))) (node (node (lf 122608365592727) (lf 981902379597906006) (lf 9003074072938827055186) (lf 122608365592727)) (node (lf 57730333745221) (lf 981879282807144492) (lf 57730333745221) (lf 57730333745221)) (node (lf 1597603) (lf 115454224138273) (lf 1597603) (lf 1597603)) (node (lf 3391821) (lf 1062927584633176078) (lf 3391821) (lf 3391821))) (node (node (lf 1433647) (lf 702645113209454616) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 9298140896832749518900) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279994892218925104) (lf 1157555961688080488) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 963877532305375248) (lf 2550431770) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 113810124972175) (lf 918826693899681832) (lf 134148203626532) (lf 113810124972175)) (node (lf 8120639541) (lf 6641584558137745408030) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 141304022384673) (lf 1777753) (lf 1777753)) (node (lf 9445854497302006923448) (lf 7305793433487435923464) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 100615985504407) (lf 954863187500105782) (lf 1107993268392067122) (lf 100615985504407)) (node (lf 466993) (lf 927833887450136616) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 1157562552718147598) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 9224254819355742208012) (lf 3457297) (lf 3457297))) (node (node (lf 29140078370853) (lf 1135043458626453624) (lf 29140078370853) (lf 29140078370853)) (node (lf 5167947789) (lf 7896161321232462676012) (lf 5167947789) (lf 5167947789)) (node (lf 16846266603) (lf 141301337702438) (lf 16846266603) (lf 16846266603)) (node (lf 3440993) (lf 8781713106670514438158) (lf 3440993) (lf 3440993))) (node (node (lf 130854635823246) (lf 6715425574329711493144) (lf 130854635823246) (lf 130854635823246)) (node (lf 120410953392339) (lf 1116992771602710582) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 1157562559697469558) (lf 16443662547) (lf 16443662547)) (node (lf 810737553325326360) (lf 129749620146202) (lf 810737553325326360) (lf 810737553325326360))))) (node (node (node (node (lf 22541666230281) (lf 810737553593761820) (lf 1107993268392067098) (lf 22541666230281)) (node (lf 16174686377) (lf 6641539521041959993372) (lf 16174686377) (lf 16174686377)) (node (lf 134704470319301) (lf 7896161338824648720460) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982863572) (lf 675614712641273864) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 82209907429036952849055752) (lf 927836092177694764) (lf 1126015363751493668) (lf 82209907429036952849055752)) (node (lf 1007679) (lf 6715425577628246376478) (lf 1007679) (lf 1007679)) (node (lf 8255152219) (lf 76968028749836) (lf 8255152219) (lf 8255152219)) (node (lf 114852675792889672658419772) (lf 7305586270103599759372) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12416393353) (lf 138549404860488) (lf 1126034055449444402) (lf 12416393353)) (node (lf 9445588753034933305504) (lf 963862687690440744) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056861) (lf 17247387674) (lf 1056861) (lf 1056861)) (node (lf 3522847) (lf 945833992576516110) (lf 3522847) (lf 3522847))) (node (node (lf 89464347826477860678582280) (lf 8043492064049366286352) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6375989319) (lf 7600977388355065577518) (lf 6375989319) (lf 6375989319)) (node (lf 139104127393965) (lf 137447141163041) (lf 139104127393965) (lf 139104127393965)) (node (lf 3391869) (lf 1071939182068531222) (lf 3391869) (lf 3391869)))) (node (node (node (lf 42334217805837) (lf 878296495940796446) (lf 1071984262045827098) (lf 42334217805837)) (node (lf 1499191) (lf 6641602571436743295004) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 1117005965742243918) (lf 65426781003847) (lf 65426781003847)) (node (lf 136356019716310) (lf 1071931485487054856) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 14161207443) (lf 927848737299611694) (lf 135247849472038) (lf 14161207443)) (node (lf 8389107741) (lf 927828393113272350) (lf 8389107741) (lf 8389107741)) (node (lf 137453719216338) (lf 1157555955514064908) (lf 137453719216338) (lf 137453719216338)) (node (lf 9445872513899808129212) (lf 1062926485121433612) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 17044242358287) (lf 1080977171206242382) (lf 9076870048736472842308) (lf 17044242358287)) (node (lf 5235081287) (lf 8855247897879028072492) (lf 5235081287) (lf 5235081287)) (node (lf 1810593) (lf 137447611514906) (lf 1810593) (lf 1810593)) (node (lf 3408193) (lf 882783596853903374) (lf 3408193) (lf 3408193))) (node (node (lf 7315234853) (lf 8855364976076177129488) (lf 7315234853) (lf 7315234853)) (node (lf 1071971074416623758) (lf 963869282075738164) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 131957436268750) (lf 1157552660871446598) (lf 131957436268750) (lf 131957436268750)) (node (lf 734173610343907344) (lf 1107967979624480790) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 1171471) (lf 1080953531370700830) (lf 115454224154660) (lf 1171471)) (node (lf 135252682408119) (lf 8855355975473992138780) (lf 135252682408119) (lf 135252682408119)) (node (lf 118211661586583) (lf 1117012562812010586) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554777) (lf 1071931485487153160) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1237015) (lf 954870335466537012) (lf 1071984262045827110) (lf 1237015)) (node (lf 8523341871) (lf 8043555127638289121320) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 891790796242821134) (lf 14832853149) (lf 14832853149)) (node (lf 2105593) (lf 1062926485121548300) (lf 2105593) (lf 2105593))) (node (node (lf 999903581619609750) (lf 117658683949142) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 99135754527527676485877768) (lf 7822338316140471222316) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 129749620129825) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359055) (lf 7305793436785970806798) (lf 3359055) (lf 3359055))) (node (node (lf 3154436111) (lf 6641539518842936737816) (lf 3154436111) (lf 3154436111)) (node (lf 16174948559) (lf 954863182198407222) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 1157555961956515948) (lf 132507192074449) (lf 132507192074449)) (node (lf 1134996725959720976) (lf 115454224138266) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 113811198697611) (lf 954870334661230632) (lf 945863679390810148) (lf 113811198697611)) (node (lf 12416639157) (lf 6641602572536254922782) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 74769206878216) (lf 5973401625) (lf 5973401625)) (node (lf 8523849851) (lf 8781532959386884407304) (lf 8523849851) (lf 8523849851))) (node (node (lf 118209782210711) (lf 981891933365026870) (lf 1062958370958917682) (lf 118209782210711)) (node (lf 96718788214909369626001440) (lf 1116985074618269736) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 141297310810134) (lf 8523604047) (lf 8523604047)) (node (lf 3408153) (lf 8707809035685718540300) (lf 3408153) (lf 3408153))) (node (node (lf 28590255439909) (lf 5756068777307456864272) (lf 28590255439909) (lf 28590255439909)) (node (lf 59928551661581) (lf 963864886713696300) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 129749620146209) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539297) (lf 82465788215318) (lf 3539297) (lf 3539297))) (node (node (lf 3288719377) (lf 7896017195049270280216) (lf 3288719377) (lf 3288719377)) (node (lf 8043744303020015894674) (lf 112158642372680) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 7231754255613330292744) (lf 2007157) (lf 2007157)) (node (lf 918841536568459288) (lf 137447141064730) (lf 918841536568459288) (lf 918841536568459288)))))) (node (node (node (node (node (lf 1335443) (lf 981874339165716504) (lf 129749620244506) (lf 1335443)) (node (lf 3288670225) (lf 819738703521300504) (lf 3288670225) (lf 3288670225)) (node (lf 48933972369477) (lf 116556688949320) (lf 48933972369477) (lf 48933972369477)) (node (lf 68177774944340) (lf 9076428662987640897544) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 927837191354318991) (lf 1116985077504344104) (lf 1126007667169984548) (lf 927837191354318991)) (node (lf 12416622745) (lf 8043555122140730982430) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 1044909887320236040) (lf 5973286937) (lf 5973286937)) (node (lf 1135045111048913114) (lf 8707908112678497615880) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 1253401) (lf 107214598553654) (lf 1062964968028782642) (lf 1253401)) (node (lf 2105535) (lf 7896125290236420390952) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 1157554856673509398) (lf 14967070879) (lf 14967070879)) (node (lf 3375389) (lf 8781713105571002810380) (lf 3375389) (lf 3375389))) (node (node (lf 3624255527) (lf 5829873768000938803216) (lf 3624255527) (lf 3624255527)) (node (lf 121509793800333) (lf 1080958477025542188) (lf 121509793800333) (lf 121509793800333)) (node (lf 68177238007852) (lf 141304022384678) (lf 68177238007852) (lf 68177238007852)) (node (lf 3482023) (lf 1044917583901573142) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92369178460297) (lf 954852741669879836) (lf 1071965570347876378) (lf 92369178460297)) (node (lf 1482805) (lf 7822131141761518780444) (lf 1482805) (lf 1482805)) (node (lf 16443449557) (lf 9298140910026889052236) (lf 16443449557) (lf 16443449557)) (node (lf 2023543) (lf 7748308125674411048968) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059465) (lf 981891932693938220) (lf 1071986461069115428) (lf 114908697059465)) (node (lf 11585104751533025017882) (lf 8043600158137004769310) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 8255135827) (lf 882782497342234636) (lf 8255135827) (lf 8255135827)) (node (lf 139105067245789) (lf 945832893064888332) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107144219) (lf 963882481382768716) (lf 9224263857341322543172) (lf 6107144219)) (node (lf 46734412161093) (lf 7600842279266732589100) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056849) (lf 115459526115354) (lf 1056849) (lf 1056849)) (node (lf 3522857) (lf 78067876003854) (lf 3522857) (lf 3522857))) (node (node (lf 127555698294953) (lf 7527046280379342618640) (lf 127555698294953) (lf 127555698294953)) (node (lf 61028197523471) (lf 9150512897748741242926) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135039063399170220) (lf 945863679390810145) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3539325) (lf 945838390623125526) (lf 3539325) (lf 3539325)))) (node (node (node (lf 112710479093899) (lf 89620801454110) (lf 1099008059235991578) (lf 112710479093899)) (node (lf 34638307680295) (lf 8043564128240474112028) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215052822) (lf 9298140915524447191126) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393833) (lf 882780298319003656) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14295474323) (lf 1080959579020197934) (lf 1071964470836232230) (lf 14295474323)) (node (lf 16980091053) (lf 9298140884738121613342) (lf 16980091053) (lf 16980091053)) (node (lf 8389369947) (lf 1157507577135939598) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186634747998) (lf 76969169698828) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 52231030431767) (lf 981901277938794580) (lf 9224317901636362715206) (lf 52231030431767)) (node (lf 14362927298) (lf 7600878308063751618604) (lf 14362927298) (lf 14362927298)) (node (lf 1712289) (lf 3355738145) (lf 1712289) (lf 1712289)) (node (lf 3547567) (lf 1071934784022036494) (lf 3547567) (lf 3547567))) (node (node (lf 130304812884109) (lf 9298275985030361579536) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465229) (lf 918833288486420532) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 1157562556476244038) (lf 1974385) (lf 1974385)) (node (lf 810737552788455440) (lf 9224254824853300346902) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 25290780835855) (lf 783718705078321192) (lf 137447141064740) (lf 25290780835855)) (node (lf 1515577) (lf 7896161312436369653788) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 88520082333708) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238745) (lf 891787497708077064) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 29688827412503) (lf 1116991674574110772) (lf 1126035154961088550) (lf 29688827412503)) (node (lf 105015575691422) (lf 9150368779262130241576) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832738461) (lf 1062927584633036814) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 7305793435686459179020) (lf 3482023) (lf 3482023))) (node (node (lf 270365) (lf 119857707204698) (lf 270365) (lf 270365)) (node (lf 737356) (lf 9298077842039919706156) (lf 737356) (lf 737356)) (node (lf 65977744687144) (lf 137449758998564) (lf 65977744687144) (lf 65977744687144)) (node (lf 3424597) (lf 8707754993589701623822) (lf 3424597) (lf 3424597))) (node (node (lf 131403519221903) (lf 7895963151853741735960) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080978823360118928) (lf 954863185017077814) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9445818464107210014928) (lf 1157560360137310318) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 878288798956634136) (lf 135247849357338) (lf 878288798956634136) (lf 878288798956634136))))) (node (node (node (node (lf 565257) (lf 1134996726496591896) (lf 137447141163034) (lf 565257)) (node (lf 11879702697) (lf 918817895323631640) (lf 11879702697) (lf 11879702697)) (node (lf 12544308438262711230546) (lf 131949851967560) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664576213) (lf 639585917232857096) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361898509) (lf 810742501865848876) (lf 1071965570347876388) (lf 44531361898509)) (node (lf 16711622809) (lf 7527055295275178770462) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 1157555955245629448) (lf 14564384921) (lf 14564384921)) (node (lf 1135045111048913114) (lf 9003083039456151584776) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 84628054252200188107210760) (lf 116559171977288) (lf 1126015363751493682) (lf 84628054252200188107210760)) (node (lf 2105533) (lf 8855364989270316662824) (lf 2105533) (lf 2105533)) (node (lf 1004422578034032798) (lf 2416189466) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490077) (lf 9076870017950147264524) (lf 3490077) (lf 3490077))) (node (node (lf 22542605918217) (lf 6198817656675055681552) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989720716) (lf 810743598894448686) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132507057873101) (lf 141302814277682) (lf 132507057873101) (lf 132507057873101)) (node (lf 3408249) (lf 1125982378402201622) (lf 3408249) (lf 3408249)))) (node (node (node (lf 92369178460297) (lf 1080953531236483100) (lf 1044950569250865178) (lf 92369178460297)) (node (lf 64324987412517) (lf 9150296715071022415900) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443416773) (lf 1080976069211586636) (lf 16443416773) (lf 16443416773)) (node (lf 69826975031351) (lf 9224047651573859532808) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114910844559501) (lf 94568939765804) (lf 1126035154961088548) (lf 114910844559501)) (node (lf 499741) (lf 86869874901022) (lf 499741) (lf 499741)) (node (lf 104576584825608357357961242) (lf 1157533965281181708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527069) (lf 1125976880844062732) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478164998020239958042) (lf 1117004868713644108) (lf 8781695121958818873412) (lf 10478164998020239958042)) (node (lf 46184589230149) (lf 6715425585324827770924) (lf 46184589230149) (lf 46184589230149)) (node (lf 1827033) (lf 141303216979994) (lf 1827033) (lf 1827033)) (node (lf 3424565) (lf 945833992576598030) (lf 3424565) (lf 3424565))) (node (node (lf 385069) (lf 8043591143241168617488) (lf 385069) (lf 385069)) (node (lf 131405666967695) (lf 9298239972726016966702) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 1157554859760517188) (lf 62129856700463) (lf 62129856700463)) (node (lf 3441023) (lf 1107967979624382486) (lf 3441023) (lf 3441023)))) (node (node (node (lf 112711552868493) (lf 927831144039825438) (lf 1108016358136594458) (lf 112711552868493)) (node (lf 65424633258023) (lf 8043600157037493141532) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 1080981566769725526) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077785) (lf 1098953083654012936) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14295670937) (lf 819754099167117364) (lf 1044943972181000230) (lf 14295670937)) (node (lf 516143) (lf 1080950780444147742) (lf 516143) (lf 516143)) (node (lf 6241820701) (lf 78067741761550) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711701987074490430) (lf 1062926485121449996) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 86441664369572614550765582) (lf 1135023665269669972) (lf 9076870049835984470086) (lf 86441664369572614550765582)) (node (lf 57729259987013) (lf 918828887084433452) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 108856349065249) (lf 1925283) (lf 1925283)) (node (lf 3457353) (lf 891790796242960398) (lf 3457353) (lf 3457353))) (node (node (lf 1062952877965025420) (lf 7600761203478323494936) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436448841) (lf 8043744285419708792884) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991999184944) (lf 1157560358258262098) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 927831143100301328) (lf 8560235088593331830806) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 96216999387275) (lf 878301994170105896) (lf 127550328553508) (lf 96216999387275)) (node (lf 8120639543) (lf 9298140883638609985564) (lf 8120639543) (lf 8120639543)) (node (lf 9076770979996205891734) (lf 141303216980001) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445854497302812360920) (lf 1071931485487251464) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 87421443301523) (lf 107214598111286) (lf 1062957271447273522) (lf 87421443301523)) (node (lf 499769) (lf 810740300359565352) (lf 499769) (lf 499769)) (node (lf 6376087639) (lf 1157555955648282638) (lf 6376087639) (lf 6376087639)) (node (lf 3375377) (lf 8781532961585907662860) (lf 3375377) (lf 3375377))) (node (node (lf 1319069) (lf 131952335110256) (lf 1319069) (lf 1319069)) (node (lf 7315529805) (lf 8043708252224643252268) (lf 7315529805) (lf 7315529805)) (node (lf 16108036264) (lf 107756703236129) (lf 16108036264) (lf 16108036264)) (node (lf 3539291) (lf 8707908115977032499214) (lf 3539291) (lf 3539291))) (node (node (lf 130853696299150) (lf 7822194189957278826520) (lf 130853696299150) (lf 130853696299150)) (node (lf 5772050515) (lf 9150666024534118629430) (lf 5772050515) (lf 5772050515)) (node (lf 9445818463007429755056) (lf 1157560360539963508) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 878296495538143256) (lf 108856349081626) (lf 878296495538143256) (lf 878296495538143256))))) (node (node (node (node (lf 1170973288927690760) (lf 756694358065217564) (lf 1062957271447273498) (lf 1170973288927690760)) (node (lf 11879686289) (lf 6198817663272125448220) (lf 11879686289) (lf 11879686289)) (node (lf 14564368595) (lf 8855365009061525962828) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028021) (lf 8707502788712033533960) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907356971112272592904) (lf 107213927022636) (lf 1062964968028782628) (lf 82209907356971112272592904)) (node (lf 8254890011) (lf 8855220868584682405918) (lf 8254890011) (lf 8254890011)) (node (lf 1117012018962530456) (lf 639588115115261964) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 68727329366109) (lf 8781289767206029213708) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14563877015) (lf 119857706909768) (lf 1126029657402867762) (lf 14563877015)) (node (lf 1450145) (lf 8043735271623384268840) (lf 1450145) (lf 1450145)) (node (lf 778273) (lf 3355713562) (lf 778273) (lf 778273)) (node (lf 3440927) (lf 78067875921934) (lf 3440927) (lf 3440927))) (node (node (lf 57727112241161) (lf 711647910793822224) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898083468) (lf 1080959575597318190) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091597) (lf 141303619682354) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506553) (lf 891795194289356822) (lf 3506553) (lf 3506553)))) (node (node (node (lf 24740957921293) (lf 756694358199435294) (lf 1108000964973576218) (lf 24740957921293)) (node (lf 11363716799950966136868) (lf 7527028272577902870556) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48934106587159) (lf 8855401038958056620110) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775538391) (lf 891787497707880456) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7674638256168252833928) (lf 107214061240366) (lf 127550328553510) (lf 7674638256168252833928)) (node (lf 8389107765) (lf 8043708244528061857822) (lf 8389107765) (lf 8389107765)) (node (lf 122060556427474) (lf 1062926485121409036) (lf 122060556427474) (lf 122060556427474)) (node (lf 9445872513900345131228) (lf 891789696731217932) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832607389) (lf 963883580894396494) (lf 9076861041537218084932) (lf 14832607389)) (node (lf 1630279) (lf 7822230229749414133804) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 141303753916442) (lf 1810649) (lf 1810649)) (node (lf 3506491) (lf 1107963581577854990) (lf 3506491) (lf 3506491))) (node (node (lf 7315267629) (lf 8043699229632225706000) (lf 7315267629) (lf 7315267629)) (node (lf 131406606491791) (lf 819754093060210740) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507192090799) (lf 1157560357318737988) (lf 132507192090799) (lf 132507192090799)) (node (lf 734170311808974864) (lf 1044917583901769750) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 918828891648401546) (lf 963877533244899358) (lf 3355754532) (lf 918828891648401546)) (node (lf 93696104730989123407855654) (lf 7600977378459460927516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068499) (lf 9298239996915272777818) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445145505848) (lf 882780298319020040) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 116560313385106) (lf 918841538447507508) (lf 1071972167417741350) (lf 116560313385106)) (node (lf 4228309023) (lf 7527046293573482151976) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 882783596853862414) (lf 14832853205) (lf 14832853205)) (node (lf 1056889) (lf 891789696731332620) (lf 1056889) (lf 1056889))) (node (node (lf 122608365592719) (lf 1080981569252753494) (lf 9076870068527682142312) (lf 122608365592719)) (node (lf 57729259970569) (lf 1116987273641525292) (lf 57729259970569) (lf 57729259970569)) (node (lf 133056612024482) (lf 141301337702436) (lf 133056612024482) (lf 133056612024482)) (node (lf 3440973) (lf 1071934784022134798) (lf 3440973) (lf 3440973))) (node (node (lf 3288719399) (lf 6198817661073102192664) (lf 3288719399) (lf 3288719399)) (node (lf 5436416017) (lf 981883683269722164) (lf 5436416017) (lf 5436416017)) (node (lf 132507192107241) (lf 1157559260223012968) (lf 132507192107241) (lf 132507192107241)) (node (lf 981874338628845584) (lf 3355738138) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 113811198713999) (lf 918841537642201128) (lf 135247849472036) (lf 113811198713999)) (node (lf 3825541145) (lf 756691603649003550) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 137449759055994) (lf 5973401685) (lf 5973401685)) (node (lf 9445854496202495295672) (lf 7748515291257270468616) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 118208171548823) (lf 963870386754863158) (lf 1126007667169984562) (lf 118208171548823)) (node (lf 466977) (lf 954855485617012776) (lf 466977) (lf 466977)) (node (lf 6376054863) (lf 88520752578582) (lf 6376054863) (lf 6376054863)) (node (lf 3490065) (lf 8707754992490189996044) (lf 3490065) (lf 3490065))) (node (node (lf 3020234789) (lf 136350381621368) (lf 3020234789) (lf 3020234789)) (node (lf 7315628109) (lf 8043735273822407524396) (lf 7315628109) (lf 7315628109)) (node (lf 16846282987) (lf 127550328455201) (lf 16846282987) (lf 16846282987)) (node (lf 3473761) (lf 9003083042754686468110) (lf 3473761) (lf 3473761))) (node (node (lf 1450033) (lf 810731500642664472) (lf 1450033) (lf 1450033)) (node (lf 118211795902611) (lf 1135007170112225334) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846348531) (lf 630578717038575624) (lf 16846348531) (lf 16846348531)) (node (lf 819744752580083736) (lf 130849265991706) (lf 819744752580083736) (lf 819744752580083736))))) (node (node (node (node (lf 40133852274697) (lf 819744752848519196) (lf 1126007667169984538) (lf 40133852274697)) (node (lf 16174686353) (lf 6715326497336932417564) (lf 16174686353) (lf 16174686353)) (node (lf 14295916741) (lf 8043735291414593568844) (lf 14295916741) (lf 14295916741)) (node (lf 1135043461982863540) (lf 675614713312362504) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 79724190736521) (lf 954857689941966892) (lf 1062977062656868388) (lf 79724190736521)) (node (lf 417819) (lf 810734799177547806) (lf 417819) (lf 417819)) (node (lf 6241869851) (lf 88520081489932) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792889672658288700) (lf 9076473701182937939980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14563877001) (lf 10939777096) (lf 1126035154961088562) (lf 14563877001)) (node (lf 1614019) (lf 981877086199955496) (lf 1614019) (lf 1614019)) (node (lf 761889) (lf 107756703195162) (lf 761889) (lf 761889)) (node (lf 3375401) (lf 1062927584632979470) (lf 3375401) (lf 3375401))) (node (node (lf 89464347826477860678565896) (lf 9297870661063897497616) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7449731143) (lf 8855355985369596788782) (lf 7449731143) (lf 7449731143)) (node (lf 1135039063399416012) (lf 141304022384690) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3416479) (lf 1107967979624366102) (lf 3416479) (lf 3416479)))) (node (node (node (lf 86321394720907) (lf 783715955963707422) (lf 1099005860212703258) (lf 86321394720907)) (node (lf 31339772796967) (lf 7527046286976412385308) (lf 31339772796967) (lf 31339772796967)) (node (lf 47834326425623) (lf 1135020364251758670) (lf 47834326425623) (lf 47834326425623)) (node (lf 136356019716278) (lf 1107960283042889736) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 10537345171) (lf 954858789453594670) (lf 891820483057057830) (lf 10537345171)) (node (lf 12685058221) (lf 7896161313535881281566) (lf 12685058221) (lf 12685058221)) (node (lf 137453853434066) (lf 1157559254048997388) (lf 137453853434066) (lf 137453853434066)) (node (lf 9445872510601273245884) (lf 1071933684510392332) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52228882915351) (lf 1117005968225271886) (lf 9224471022924181962820) (lf 52228882915351)) (node (lf 5771952199) (lf 9150395803058917769260) (lf 5771952199) (lf 5771952199)) (node (lf 1777873) (lf 141304022384666) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 891790796242862094) (lf 3440961) (lf 3440961))) (node (node (lf 7315365933) (lf 7896161305839299887120) (lf 7315365933) (lf 7315365933)) (node (lf 1071978771065200782) (lf 98964502806580) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 131957436268718) (lf 1157554859894734918) (lf 131957436268718) (lf 131957436268718)) (node (lf 878288798419763216) (lf 1125982378402398230) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 25840603766799) (lf 1116982328389730334) (lf 127550328455204) (lf 25840603766799)) (node (lf 1107989974287310998) (lf 9298077833243826683932) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804116164759) (lf 9298276037806919712880) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554745) (lf 1098953083654029320) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 30238650343447) (lf 963869287243235380) (lf 1108013059601661990) (lf 30238650343447)) (node (lf 8523341855) (lf 783718698971414568) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 1157533965415399438) (lf 14832804045) (lf 14832804045)) (node (lf 2105585) (lf 1071933684510507020) (lf 2105585) (lf 2105585))) (node (node (lf 999903581619609742) (lf 117660831432790) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 99135754527527676485861384) (lf 7896125292435443646508) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 141303082745892) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440975) (lf 7748515294555805351950) (lf 3440975) (lf 3440975))) (node (node (lf 7449468967) (lf 8043492068447412797464) (lf 7449468967) (lf 7449468967)) (node (lf 14027448465) (lf 963870381587365942) (lf 14027448465) (lf 14027448465)) (node (lf 132507191877809) (lf 1157559260491448428) (lf 132507191877809) (lf 132507191877809)) (node (lf 89619862372368) (lf 127550328438810) (lf 89619862372368) (lf 89619862372368)))) (node (node (node (lf 113811198828687) (lf 963862690173468712) (lf 1044942872669356068) (lf 113811198828687)) (node (lf 12416639145) (lf 774706002158518302) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 74769341095944) (lf 5973385289) (lf 5973385289)) (node (lf 8389615707) (lf 9076680864566774104072) (lf 8389615707) (lf 8389615707))) (node (node (lf 819742003801809042) (lf 1080963977066709046) (lf 1071965570347876402) (lf 819742003801809042)) (node (lf 1564861) (lf 1134999473396187176) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 141297310908438) (lf 6375989279) (lf 6375989279)) (node (lf 3424537) (lf 8781596011980690964492) (lf 3424537) (lf 3424537))) (node (node (lf 30239724216359) (lf 5829855753602429288464) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114897932) (lf 8855419034664868462636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 141303082745894) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375473) (lf 82465922433046) (lf 3375473) (lf 3375473))) (node (node (lf 7583703087) (lf 810731504266543128) (lf 7583703087) (lf 7583703087)) (node (lf 8929188018558074372242) (lf 1080977167783411784) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 7305541231908302716936) (lf 68727597867093) (lf 68727597867093)) (node (lf 927831143637172248) (lf 107756703334426) (lf 927831143637172248) (lf 927831143637172248)))))))
set_option maxRecDepth 524288 in
private def p33685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b745fa859506320c3c9169221019e03345dd8a5104ea1e440e95221920e1b745fa86db24422fda916c9b1120e1b7c5f886dd17ea165436d8bf7169a15fc6ef92218c0248ca4d8c6df0dba15ac9164791806a1b7c5f886dd17ea2f8c2ad84850db62fdc36892210f2215f44d8804f17c948b62fe89070dbe2fc436e8bf517c6156c24285950db62fdc2a2853b1ba615fc2be8b4d17ca48b41cb8035009e01444d88a510f2209ec13a8a072467033c5dd522d885e241e483833317ce14ec2a285950db62fdc36f8bf117c648b41c68be4a4630304005522f8dbe1b742b5522d8afa0c9c6d7522b8192459a913c2251b212aa6064800a8f231b6c5fb82bd09aa1b7c5f883d9041605ac36e8bf50da20c6c32c878f0f221b8c37287090de61dd409880990a56050402e92011551488e18c83150359486e04e86f30dca1bfc0884d9781ba1b6c5fb86d10a660c6c18384d5057a14ac17e814702ba2aa26b1c04900151e0600a819e8b2b1b745fa8595090a2f8a2cacd970db6358c2bd86dd17ea2fdc36885410a7614cc2ca85fd0bfe18045f38bbb0862033c0688325140e29445f1816909aa0af43c086e30e121e7409786a1096e12b45f647818dbe2fc41ea86dd17ea09ec0b486d10a8214cc37e874b0f1e04341ac865701ba110c313846d17d516566b1857b0dba2fd436f8bf10db62fdc368859514a2135415e92210d460bd43ce86e30f0217541ea8be28b2b1b7c36d85950b3e16846b1857b0dba2fd45f886d1244619643c787910f2e1b8c37286e90f3a1e0c3819227140e05a40888019243626c4914c20b07b21752913c6db17ee1b4406680cb17ce2eec2669225856e1a8a911c27b04ea281c0658bbaa4430af426a86590d46487e3c7921d8f3e1e7290dc54506360c6402780b6a43300546d652178bea45ca6cbc6df0db616542d086dd17ea2fdc4828907062a485c2ab85fb23622eec3008d96a42f17d42ab4db38dd61c126b1c6df17e21b745fa855b17c532fe6ed84a71b911cbe6c782a11bb516562ba854b0af61b745fa86db17ee1b4490b8bbb0c3e180415b82751be232fc2ca8be509a21a8c3d086e50e5e0a8411a4cbf8dba2fd436d8bf7197e485c5dd86010a96187c36f85a70712358a65fc54b0dbe1b7436d85450a760c6418781c90b4e0e3c65f842f0c3932fe6d98cbea42f152c36e86db062a0c3c90b861d0475485e2ba86db17ee14ec29980d114a212ec5f681270cfe34fa6d9c6dd17ea1b6c5fb8315061e485a6cbcdf10542365a6b1cdb3002a358a90bc60104762eea90accbb0376357a909c0b902b932fe65f8319061e358c0e481bb169931566e3839f1bd5309636f86dd184a15f462a52118dbe1b6c2b9859ea41f09340c3520d88ba0d0a905c4dd027148262b48676a40f08540d24a4385620ab4521520585fa195c8ec873ea407475c0995201860e14cc0af51d18a56474420951ff8da6130c34091fb8a5647ec36551fd8a5646848fdc7a90ee147e6371872d046d47de170820f03d547d68e386cea3e70b8412d51f187fa12da8f7c31123db0c040f54cad8be6155a654cca9195a0c722f7c6df0bdd47ae26b84d9066947a639e82fca3cf07540d851e58b9216ca1fec3fd07fe17ec25d51e3863e0cca8e3d1c705f9056e0b6815aa3c30c8400551df8bee18f250ac6d30dae28528eec6eb0ef9476e2d481f0a3b31b943c851d78a561c243cf8772a3a7130c8e951d5a35604b28e9c4ef23a508c61668230a3a711dc1f5852b081a47463b991cf8f3e1d923bcc6e90ef214aa8e6c139008a002a8e5c52f07751d6e3bd875aa39309a431782fd2342471e39d87a98f561ea28e1c4a9213908c6155826904460bf48e18230a38b1e7c39651c38e5a1e7c39e51c189560fc28dfc5750b4946f6217823aa377085415f81c89acf359c6b4831ca37305c40908541063946de09982370e1646d63c9872ea36717dc2ab51b1857e08ea8d7c28501a505660b68158a35b15d42ab51ab8e1e0bf43748742a3530a7c8585195863e46528d3c1b30361469618f800a824305c4090519f857a467a8d1c7ab0e650d0e19083428d9f1b4c27e86cea3431b4c367519f8daa135417e81330e7a46763cf8708a3371b642e9919985fa1e143c38740a32f1b5436c8586a32b107c20051938efe46463d5875ca31f07740c14c3f8dbe1b6c61f85ad187546363168561067d462e0898470a3130e641b4517d87420da25c8cb910aee1b6c3468b910aee1b6c29d853322fa12da8c3c6df0b7945fe21e834097231b6c5c8868d22fe14ec29984b6a30b077c0d851838172002a8c0c1e3030d45fe5c886db22fb17ec344517b849e45da8bcc191030945de1268d0ca2eb031400551738dba1b6c210861ca2cb0c8c8b2516b806202128b2c41f066936561b583669a0f0e7c1b44b2b8dbe1b6c8b58b2a97270dcc1b34b918db6152c2ba868b0a7614cc25b8499060e0c640f6854d0a9636546ee81df06d21b7c18a830707320e7c6df91710692378422e8d0704c609545c885ab1725365624c8307063207b41b3917303be36548b25173a2d606c28b8c6dd08b618f26cac29f1b2945be018916d813e02128b5c6df0db616042c18bae96572cac2be8b28a2d3153c2a691678062002a8b2c1df1a5d458e69784a91b9945862c0858318ad457e0ef8dd4a2bb0f54104855f0ba5) (ReplayFast.packedGroup 6 0x31c636f831b24022b3c0918d3280930c6418a830f060e01248dc40c18db61b7c63186dd1b2e3182024c0350dbe25bc4b8804900160c6c36d86df18c61b7463086d10a7614cc18380bb0186030405f815d188a2f643128a73159e13342ff82b718e2366c699870f024a1ba462c87a5097219e434f404986361b6c36f8c630dba3184299830700620584567804914e6365e0668d97008e011462289350b4e2e1c2ff81498b06377a024c165006a1b6c36f8c630dba318436884d5057a366c38486e30e7a01245c38149164209e410082d105f9052636e86df18c2009460789c504060522024c6db0dbe318c26a8165006a366c38486e30de200c400c8319061e0c1c0208049138a24d41e9809d03fa2ec40f892110395052636f86db18c613541eb86d1090a059c3b9852b09f6313c39e86f1057a150418a809d0132006400f814914260bf4090826f01f216528dec167024a13d48eb8130a36f1b442a2853b0e121e746cd86a3006a15ec1cb517b8f2e1c0e3bd8702a2e707fc2ea515fa2be35ea6b9cd7303be37026afc1ad1abd36de2b985bc9b5703e40904d9b857a04ca619c60124491e4661987911b4a0d4c6d64d8b8dd205a438181109abf1b7c6af855b2379357e36f8d9b181d355e61087709a97151429d838e991714ac629c6ff0f261dd237ac03124011b9e37386f48edf1bac3b74c218f561c4a604c0b901a92e2e2b985be941f07242d04335863e0cd2483c11117ea04ca064c0c90db61b7461a86df0c3a152c2cf8c830dbe1b6c06486dd0c3a152c2cf8b8b1269032649a86df0db61504299840508420324190854d12e225ec2cf857d1b7e372c30984691bc210f44af46138dba17c431e843307dd12ae36e8c8a819312ac2108c35181224d436f86db0a760c6c1878d4b0b2a03242a585530be2184c2cf8a0f1852241c08980b9239a034a483c5410a6611b46298c2e819312ac6a58595084224d436f86db0a8a15042998d5f1aae11b46178c53141e30842cf9211120e03248b483bf0685357e36e863e9aaf12ac6a58c351812044c05c80ff126a1b7c36d831b1aae167c48391692401355e5c58a0e9a971b7418a830704b609742f88c8b88ce18f2255c421186a24d436e86db191617c431e863f0c3e10cc11e822709564884614922689571b7c36d859f0aea12aa645cc35181210842a08533062a0c1c234825d0b2a32fc64580151a9645ec6a24cbf822602e40814c538dbe1b746294c8b9b16355c6db4c839abe36ba61ac31f1361302649a86df0dba1b6c29d853306320c5461a922f190630cc6078c131916167c2ba854b035a45cc58084b50aba32fc6044c8b9b5648bc18c8315035a322a619c79106ae30ca6e9cdbf1b9610f46f04c83986a48bc36f86dd06320c546418da51b5a0d4c6078c130aba06b45804dab8dbe1b6c60a857d181d355e1288d02986b374c36f86dd1aae15b2614c6df0db630a461a8c629abf00546af4d57862a0c640d244ab895600546b48d571a4b129c1f944ab9b5634946dc84ab07e5283e6c88de1062a0c1c5074dd3926a46dc9118c8b17171b6c6e9857d0b0248845c54dd38dbe1b6c63192211851322e36f86dd1916374c6308c0f237b158459051b786421b7c36e86db0a8a14cc18c830f0b4e30842cf92110a96153c0e483450c3a48ac1df4c8b8dba374c6d78c8b06ae366c609517786e636da6cdc55d1601365e36e86db019a032c3124c5398a615f46308c898c5a313a629c6dd0db631943168c52990b1b7436d861f01a2187261ac581171530a636f8c2898670d446de4c2f9b3645dc6c24c298afa160c5c34bfd8dba1b6c06380c50c4926c62178334926b1b6c61a89b10dbe30bc49a857f24422da249ac9b11abe24d45fe833518512ff64d88d5f17fa30a600a8dae97fb26c436e8c330db630d45f88bc70c0210bc6ef4bf1862a0c3c8de4ba18dd61be2528c167236d283e6bf825d049e16524d8c6dd18661b7c61786db0b4e283c4d8859f0aea46ec2b68b0b0aba1cba4d8c6db0dbe1b746198c35178e3084300859f0aea26c46f849078db61b7c48385a6941f1b7c36e8c33185e00d45288019141e2e845f88c211bae156c5fe4c218dbe1b7436d861f0a96167a5f8c0350db61b7c5288019141e15ec36e8c1b0b3e152c2ba861d17e203445304c1b862a2fde187823a941f1b7461986db186a18042ff8bc7184203440678a61141e059c26a82bd0266122413d811117eb1c243cf86fc94a31b7461986db186a2fd43008a51178d2fd636d86df0dba30cc6178319062a2e840d68b0b0aba167c2ba89b11bb52e8636d86df0b4e00d42bd8c2f0da215142998319060e15642cf92110aea2fc4530804b137205ac10583d90baa1e2437486f7013201740f883bf1742018c60d4bf18db630d4368853b0a66059c26a82bd0d461e94374870f026212ec0938c288f0b1b9c3c24a518db630d436e8c330bfe30840688a61057a15ec26a86d102ce00d4099870f0dd21e9435089b18cf21b6c61a853b0a6612ec33f8c28920f0c6418781c88f233214641834f19111d3e3c3874e8b2b1b7c5f88be307aa1b745fa855b0db62fdc9168b4d0afe1b4410285d50f0a1b9c3bb87410f061b9437f89b10b2a377c3008bbb0f22281c13d8169120e1214068810d1b2e2942916c59524430c6418781ca8e4f1bac3934791920e)) (q (ReplayFast.packedGroup 6 0x14ec29984bb0636017490086db157a07841d28a9117562ea45d1867d0e11309e65e83791bb9308e2d885af00912af669782a51bd52a4636f8abd157216b45484c19984e308c2bf8b60937b24d436f86db182e16ac5ad857f18311bd637a86df0db62e9455c8c3b00be26f40218041182e160c5b84c898712167a590cb95180616b45ff470582220d7459087048c1f183c2ab4c858db208242af85d498f7085c0594c71823a035a631c3e5043e02d2630c2c90d79174e36c85d298a71b6c14486170ce5313e15e86a0988b15cc2e24c298ad200aa60dc327079e0dfa60ac52b1aae053a607c47f064e0d6a3b7c167055e049c097471d829612bc3b7871c826705ac01c84d302652fde0b382b9006e04ca266c6d5099a18143514bf58a56314c0864333a45e012436d86dd18ca30542ad833297b32e1c9178bd897b707241c785a686670ccc6eb8d5b0db60c54187823b1b1e08bc5ed4bd999e233943238cf2970f17e48b846f989120f64105816b0ab6007c04e835f0df22c863a3875294e7133c4834a138f121bde3bd86f692f7082c1ec8098866748bc36d83330dba31940248c150ab648646ad43338db625ec2178332938b13546cd873d0d4525c619083308f3b135415e86a3025e1cf63d2870f8ef61c3a396c5f10aad18963128a71025228ca374c6e9054a0a7c6cf4709825234fa375c6eb0e391ba669f82a11a391b968cc85d48c4b049c0918ac8811f023c4c6803d1359023e01c803b1489012636f853b06360c3c024808f027229ca047c6dd0dbe318418c8307061e0c5404780dd0c4a46e4509827b0912151418d8049016e271436d8c63057a13543728c0f003e190a312c6db0dbe318c15e84d50dba318400c86e50c4a284c24487088dc70de4650464382ce1b8a312c6e50db61b7c63182bd09aa059c02486d10a8a14ec18c830f0c8604bc38786e90f4a1a8c2bd81d30c491b9604780dd0dbe14cc18d830702ba048c56741498dca0522389c4810e13059c13d86e382222fd409741498ece103a047c6db0dbe318c26a808f0dc61b4436e8c610f3a05242bd8c3317b20af435185fd1835052604786e30e12052438986df00920c3c18c81d303822e1a389c6df00920c3c18c81d3242a2e1a312c393185224d20a4c6df0db6318c064c2bd09aa02460b38132811f1b7c0b386dd18c21bf40478a13091209ec086408f8dbe03245ec878f0dba318436d8315060e023c32180cf1a163114240809104de165412f85f10c39024618a86431a160c1c36e86df18c21b4432a862704be165490b8c88811f012436f854506360c6404789c5022602da047c6dd0dbe31843128c4f08f61dcc38a86db18c613540b380490da20524174826f0b2a03d40898acf09f614ac0a78091011e31ea0a4c78f0dbe1b746308625189e11ec0a4873d0db6318c15e81670da20bf432186550c5a165407a82d1159d052636f82f5040e2c8436e86df18c21b44321811302921962312c6df01922f643c7873d0db6318c15e816700921b7463086d10a8a0c6c18c80f701f22b3c2ca826f05ae0bf43218113019e02dc62289c50902081c32c8b210293156491140c98dbe1b7463080c9090a303a064c6dd0dbe318413a86db18c61804368878f0cb21bf40a48a130db61b7c63186dd18c2180411380490e26342c31280c9085e352a389c5590dba1b7c6308319062a044c6af414984ea059c244810c80931b6c36f8c630dba318401a8049142605a4244827b0e2631c438986db0dbe318c36e8c6117ee2f64300896f12e2052400580b917fa342a389c6db0dbe318c36e8c6117ee2f643008713159e0124509827b091200d43688315060e037406f859504be189c32a878f0dc61c24642872d14e532160b484d51b351cb636e86df18c20124509827b09121b4436d8c6317ee2f6430080dd0e262b3c06f8595062a0c1c12f86270caa1e3c371879d0e5a0adc4b78971046a05240058bfd018e34cc62284cd05461a7a0a4c6db0dbe318c36e8c6117ee2f643008045008e2e1c2d3893501920522391c7870e45241e0b4890697ef0c545fb86df0e262b3c36e8c610092284c13d848902d21b6c63186d1062a0c1c2fe80c91a1a473467d80df0b2a097c31385f10caa1e3c3718c8514e6135415e91b699f733ec00a8d02a39b1b7c3898acf0092284c36e86db062a0c1c5f88d970c3a17c412f859501be3222686c0c90bfa1b7436f8c610092284c13d848902d225bc36d8c6312e2037405c810d00161bf402386e314e6035426a82bd085e46da644c6dd0dbe31842a085331a1a11b46444d978dba1b6c20e85f50c3934de17e810f0e7e1bfe3c986fe8e271bd436f896f12e21c4c0054c7194e613546cd8bf50219316639f82fc8deb0c6c37a47138a660c6c18392128ddb06240c140f382d2486a060c6ff0f261bca024c035009203cc06e86df12de1b6c63189710dba318436885450a760c6c0058031018248045398acf02ce135415e8d9b0e161c3c37286e90ece1e9432186ed18e21a8c2ca80c90af603e41c68c4f064a10bc23d84131889190e36d86df18c61b7463085ff0c0231140678bd881e71b7c36e8c6101de02fc07980f1159e29cc62785950c8618b40918d368ddb1b6c36f8c63057a13540b386d10a7614cc16b812302621c1c38786ed0dd21c4c3d2814b0d3e13d433c84bb18b1) (ReplayFast.packedGroup 6 0xef6219843d068e43421adc7850ee909060de824103610a4e089802c84830d6c120824b04a206f40ea919704460a4c0be81fb002a003439f8d5b07e61264250864d0c6246341de8321063e42fa326d1970cf21b346af87b51b0246621ded1970aba191c32683bd0b11356e11e8433087a10d421d862d1ab6396465f8fa49ab710cc19083430732356a1adc1bd06b606c28b9c2d923911c1624387048e3b059438e515d82ce480a6cdc16723a9313e16991fe938b059c4e24a51856a2942619c4c92379306e13f91f287fb0c8c1fe4a73890629ca389c4cf0e251e760b3879c981f059c8cf47ab879e303a3cfc4cb18351e4e36a8c4e8f0f1b5c619477d8db245ca3bdc1671b351dde36e92088e8f09fc12d46598dae196232bc6d70cad194e36b86528263059c098412f82ce04ba096c16702591b2e36986ca8d9b1b4c36646c78da61b1a364c6d30d9102560b58094812f05ac04b46558dae195234ec6d50d3902760b5809c813305ac04c45cf8db2173a2e6c6d90b99175636c85d4822305a4088410b82d2042a086c169021904260b48108821f05a4087469f8daa1a7a351c6d50d451a6e36a869a8d431b5435045d18db2174239cc7470e711c463a387108ea31dec3a8471b8ef61c6a3b0c7870ec11d663c387588ed31e4c3b447678f261d9a3a6c7930e991cc63c987308edb1e7c3b647558f3e1d5239ac79f0e691dae3d5876a8a571df429547758eee14aa3b9c7750a551dc63b9852a8e871dc429542fd8e860bf23a0c74105f9444618f9166829705940a5414d82ca053204dc16b0135053e0b2814e990b0f546424c618db6318263dc17318f5133615b84cc92f705ac4bd476f89921dba7dcc6d924513ede18f91ea9cdb05bc9054d83850a481a6bcc285236130fe6118c3e816f05cc05b40b182e602c205ac173016902ce0b980b2827305bc09c416182da05820aec16d02b917b636f85ec8bd71b7c2f545e98dbe17a22f3c6df0bcd0ffe19183fe9adf1b648ae434786420d1a1a2c32106891006191840088070c8c20146bf8db61afa33bc6dd0ced19d636e86748ce71b7433946718dba19c2337c6dd0cdd057e0b6815e8d7b1b6c35e46bb8db61aea35cc6db0d711ade36d86b698c705cc6314331863e0cc26adc36906ca0fac30483bc8e7f35dc6bc8733833a0bf439f87218f261c821e1c6930d1d0ef61bb83bc86b707540de829305320a7c1128229045e26c42b1835b086610ec21e84351af2433c39983211e860f0c1a181d909360e641de836493630a7c7fb43c387e20d9c1e184cb03b20ef21adc1d5037a15dc2b1843d086a35b41ad47658b8e0e642e043bd86d60dbc1b983bd0e8b0bf429591dd0e890ef66b789b11b050d6e0ea836706d20ef41b7837307321d943cf800d02f21d2c1ad85650ebb171c2e0473386923fba2b1cd6d07e5005e00b8563222241c48838191030a08f412a8fb9001a39b465f843307e612a480345638ac6441483681bd036245e40ee8255002200347a88fb51db21d2473445638ac61ccc39dc1bd03611cce6a38d49036206dc0df818704a6091417e873b0e8a1eac3a387330efa0a9c25483f307e20d9c21d843509960dbc295456383b607746ad81bd239a091412a817f02fa0054008800d0ac63d4c7db8edb1cd61d26089872b813e00a22b1c2ab0e920fcc25084a9054e1ce439987470f561ed439582350c8e158c31886d90d991d2621d843d086a18b42b3856307aa0d6c3a487ab0eba1ccc1d482a723af12a41b451cd83ba45e40c28f530312063c8e68e6aa3470bf415391a30e7547360088edb013e00aa6adc1dd20e63ca46ad83f309523f5a8dcc73b05f9356e219843d069241aa00bc0171ab646de1278762a3330bf43a38744a2e3093c8bc4d5b853e3f8200bc24f0ec6356c00b8dd7853e3f7200bc24f002e37160d781869b1f00c404f8056802f0a7c12787631fc606c40ea80171adb12646afc5770d1a1a4c2c385c70b7d1b867ed834986420d2200bc1dd07e60d9c1b4843b087a0f1c1bc837307521d743d586e1030a065c00b4349876a0d226adc24f0ec60a7c7ef4763830a05e411243c386ce0fcc1b483bd078e10ec21e83a923221d8a1dec36707e60fc41bb8373086a104a0fac3c30a620ef20f7c1ef060607d26abc53b0a8a0e346748cdb06e626f26a5c77f0e531eac3944c3d88660fca601c6dd009230f42ad8c029a6706446b34d1d80921b7c36d867d187534366e08dc51b7a371c5cc86c10091342e117817c99ff110c1a04c01827a01aa5cccdc10b9236fa319c6470c652b9e36f8ae7173215842ae8bfe97331b7c36e8c390abe300257accff1bcd2b7e36e8ade95cf1b7c36e8af495cb371c6858df495bf2b945cc8ae70ab62b7a5d4c6df0db62e942bf8ba89a1710f46e84cff9b8210f46e64cfd8a7614cc25d4cfb8dbe1b6c024867d18ad2c8636f8b20988f309436d8c4695cb1b7c36e8ae4974f30f45d385ad187130be1cc81d50b852eae5d58cfd185e09446b64b998aba157c5cc4ae5975a2b942b08b96989310cc1a04bab985e093c12a8cfe96231b6c5d58ba9161f19ec1b44af5961e2c442ad8af4972b1b7c36e8ba7174a156c5ca4c47988e19f46244cf1849e061a612c6810cfe0cca5d1cc2518b52ca66ee839f1b7d2a468d385a08e132ca42d58b2686370c6402e830703e2))) (q (q (ReplayFast.packedGroup 6 0x126490883668d1b06f48b2836b0d1a162a1d1c1bd036207740ea85fb0aee0e8c91e836b22ca49bc24c8369073249cc93ad27522de3a9493bc29f1da949d678d829f1e9949ce00692719c6a0a7c73252678aee499c344526f837a06c46afc1d51abd158e2b1926b9fee0a7c85c44b3896212cc2a44d6d83aa35b28d1c0070aad005e0ca857b0cf2468c00b90c0a34749948d152678d26170c2e38586a4cb06f49355261868e06542b1926108ba16248638fc504aa1d8c87852618b1244aa92ac0bb080146a68d48feca48f0dac4b8524184aa45e2915c34507320d94908c36b22c9482e86081dd1ebd47762fd8556a2e343c48639171225d468e0ca857b0cf2005c86b516d8bf6100a11cc2390c4142fe2bb8cac9cfb003c7224d6b873e0d926a7c3e10bd5352e1ee85ea8c6315dc8ea42cf801a39f2120c4a907e106566a58241059e18c433c81951a9e077c6b5873f06ce0d940d88499036e06fc8b686d90b5618d41278253048a468a6b5c4331ad649026a5c2cf032a09043188d4f1a960dcc219843d068e41ea6a7d08306e648441b3473784aa03b2318c1bd0c620d9c915858a8c6306f416781b103be07740ea800d048206541bc83731dde3d8c73e8031013e02141cc836909524062167c2410c6241641b982ce8c6309040ca81bd0c6206c41f683730e6e42fc1cf843d23b91cde1b992530e7e3fb2318c015218d09060ca82410c621cdc9058d4f1a964902921c21103d949061b2839f2481353e9058d4ea47717241b3858524571264346521384f61d12905d2531a9648228b6c5850d1b1a4c345c68d0a961a2a6a5c1df0362160493285b28e6f18c49099253241618c691281bd0b1206c40ef843d06620dac1b384a9204d16261a283990e7109060ca82410b12416c21e873f1fa916269299260859f0d9c2548fd4848349540de873703620b3c12085590c62434c1de83650b12489c1cd81ff0ba6352c0f24dc5873e0d02668c39f06751cde92a9260848306f40d8857b048218c691583ed86ca16bc2c443a3837a48ea0cac3ed19a206541d1843b84aa061a1d1cdc5032a10ec0df81b70ac615dc2d486790e7e0e8c318926f1fb518c66a8834487471cfc93381870746093c1298245054e1cdc39a871b0f5a052c36680670c6205ac36b91e89b8b065421d81bf0ac610f4219916d1b8a490a8b6c43d086619e40c3824f22da0e641a1906aa2db0da425492668dc31c6c17e41958aee158c21d81c1032a07740ea86e1067e0d0439f83991fb23c54750835122d6027c71846e18aee158c21d81c1032a07740ea873f1fb615dc6a885c4832b07740ea8433087a371475b907b1e5a00c49318195073245b4724443b8ac61b8421d523f89320da2370c43d0dc110ee2b1857708761b862bb873f247e1d9221dc433086a10ec37092371b8b0d0c6a8c399076a498c7954cd1a48e0fb493581bf036e15dc6688d510ac619e46e2926f86821cfc1cc85c503aa061c1278253048a35248d1cd4723453716835824f1b8949b68ec87aea4d715dc1de876499a3158c33c922f068e0d14901850907320eac1da8cd103ba06c40df926780d6061c1b482d7049e095425082a702961c6c39b4cd199a249726a8c56308660d1c6a7c33106d610f492041db83ba061a0cac43d1a9e354421d843508661b840db81bf24820ddc1b79267030e06140ed81950e89499e12982450e891b866a78d510b5206c43b281dd06ee0dbc796874323220ea41b484a90dc1497e0ea85c49adb0e646b6836887db495492f83ed20b6499c82c926987de0cac19f5267a4aa48921f6c577037a0fb493391dda4c60d0485f43ed837a15dc92b839923ba0dac1b083ed0669499e1cc91dd24cb0d841f9525fa4aa497c1a2839924c6498482c526386e60d92930c3450732495a92fc73f002a0fbc20291e31fd949768f183310916137c2a4525b891a19ca92cc49907e5495e9158364a4ab10f492991bda37a42ca929c433068d49469278e43001e4162927c015001a395a926c22f0449491e2d4857b248e0902925c1970305492620291e2a48f16a42bd83e90cf2005a922c3210aad490e83d837324830d9c2548fdaa47f0dcc7ec5225a44a478a91ec1c106f248ee1e1923989320d9a91bc1dd036148d68c686cc87db10141f643c38786162a919c4a906ce0fc41b58405066948b68ce876ea4570dac914d225066938de1ab8e368c13191c304522787420d92912c40507dd488e2bb8690a437125406b52198f1e487434f4387870e0cd290ac0f501a5484e847843d241548462548fe2a4171cfc7f152099ab60d122b1c1bd0ac606c2868c36908664342901c4a9240346241a2476583620d942c481d50ec947fe16386bea3e70e641a251eb8be61a9c34751dd836216243aec1d50eb9475618f8caca39b102c1f751c9863e155a8dec29f1fdd467e08980d4a31b1de43d950d187320d0a120c2411faa12a439f8369086610f41cc834320b535ae1a18d5b87320d9239cc365077b0dac198424184820ef22b1c1d51ab509060de82410362075439c873f0ac63fda6adc5771abe171424c91888e7310f4859843b088210d421981bd03620b3c8cb873902fa00340c48fa10526395239cc679055635ac1a1839906d20d94254849b06de0a9c39c852a8e7f12a41f9424184820ef61de83f309523fd2326c3a10681) (ReplayFast.packedGroup 6 0x1b746128c5c996b0c6418381ec992b2af42e84c899baa0d3c6e04c39869e0cf261bc3f508612e560f181829717221444585ad10cd2dc646685ab118d283e36d8a0f0aea2e54343849916e22e2a507ca0f174e36e400a8d6896e31b7c36d836906ce308c5b84b8b974e2e545c586db1bd62fc62ba868896e306c40d98b7097b73ee4509897a979712ec2014ba78cf21ba2548c6dd0db618745f8861e941f2a441908b95141e155c2ba86e897372e6c36f86dd174d2ed60ef8186975f1ea48d04bad862a0c1c12f4b958db61b7c2a5859f06d6356c1a28a918dba1b7c2b58a90965b0dac1b2431b863633d2384c6df0e112a465968a91141f1b7c36d854f1912283a5b8c36b0b4d2af63c287b095232a4455e8b2c96430e241984abd97162af418f86db0aea155c2fd85f71b9a2bd477f83f2941f1b7c36d8319061e153c5074b118de61bfc0884a918a8a2e2c29983b915222c8256fcd8b05f92a462a28b8b0a660ee45d6839f15be2e545888a911bb52b7e5c5915f0a8a2e2c29983b9187e2eb41cf8b2d15be0d4c60185ad175e2c3c36f8319061e32540f08cf522de330c0e48d6903762dc25d7c6dd0dbe30e449e831f0db6150429985750b3e16848ea8557071217ec2fb91bb08d22f2c61b86010c5237ba5d6c545171614cc1dc8dbd175a35cc5ca4bad8dbe1b6c6118b9b0ab601245d78a910cfa371a548c6df0db615d45484b9b98461b7c36e8bad0b562ed2596cbdb0a8a2e2c29983b916421e4436f86db196a0dac2d381b324f20e7c5968dad06ea2e6c8b78ce503612cb62a28b8b0a660ee45ed8b210f222e545968ce4a4f315145c5853307722f6c59087911b7a369493d8b9506ea0e945cd916f19bd32d62a28b8b0a660ee45ed8b210f221b7c36d8cb524f215d493e916f152233962a08545171614cc1dc8bdb164214ec0f0927b19b20d3c672527d8a8a1b7c36d853b071e167a93ccdc71b720d3c6ed4cb58a8a2e2c29983b917b62c843c886df0a7632d493c927b16220e9466f916f071e24d45cfc5ab173d49ee2a28b8b0a660ee45ed8b210f2207845968cdea4f315145c5853307722f6c5908791073e0d3c58881e119ca2cb68b78b2c996b35ac6d24bdb971635845c580151b612cb636f86db0a8a14ec18c830f17b51c265cb870916592e6e18c8315061e0c1c65a8caf069e32a25cbcc230dbe2dc42d68b7295bf2b7c6118ae696431b7c5908c23172e16ac5cd4b8b8dbe2e2a93ac0bf001549ce1418674a4e304e416080d6a4df135c25d4a5f956a048c52f4cdb85ca057a66cccd919b61522935c2e124cf0a0412e526583be33c2930c1df0305497e34f9255a43a47a28cac44107dd06560ca81b0a2cb45941b59194a48f093c0c2519586ce126405d85fb232948f612a81849e2709547895225864648462bb91dc9a530e849314cb38d221a2426d83c2996332cc658831c9a4f34a4693831ca3530ea48c985d2a32f191c2b351719e9a36240f4831ca2db093c1124181849e0602895c3e10bdd435e1bc83731da941f621e92249dd30e648b74e83822600a273bc3511c7535b622087368ddb10f419f456387ba0d1224fd1c70d990fb60078e48832b0d942c085b2802f005c1f68195093e06c42b18365073e35122b1c5810b660e7c774905a893f005c0ca81df1a850fb69048589002e0fb40ca837320b2077c20a843b1f290fb673b8195802e06540de81b107da0dcc0ef91a8887306f40d881bd077a0fb20cac195002e06f40d8921107d9065600b81bd03620fb41b981950ac6005c0ca8439093e408414f90f88ac743ac14f9012893f0e7c39c4439802e06f40d8924707d9105622e834687870b0c35f434d850619ca132c3ab068909861d0873884a723dc122c2650602098200bcd6d002e41f41b9926306ce0e6424c8e830bf610541d082450ac63cd41a88e4d00263afc04f916f0056075437642459ada41f4931841507363a0c2fd837306ce12642788399002e15dc1e181b7037e10e41a6824f048a094c6a48d471fae127c3a24415882a005c6a2cfdb053e41aa21cc5771a890d361a68439067d41f600b8e83059e3f167ec829f20d13bfe24c868a9ddf0774774c187049e41aa741c0171cef06546d3cdd720d935b600b8d439a863f526afc433067d350e14f9056882b1a3420a47658bf6495220ac415002e1d9220ec41d23c51d963b28d432456420a6a1c1950cf215dc9158d43241a3e546a8c2551a8b497c0c34d43873235441b2836903ba0ddc0c3806b04a60954094871d89ea1c7267fc19703091d960ca858920f9105600b9063082a4164346d1f324c5158e197840524a9106605d841b080110560ca905d2412350c6a2836b068a0ec419a8345083210541d58548802f005400b43a3849e388a167c41f23c5005e0ca9261002e0e8c0de8563036207540ee80110d1a1d941678eef1ec6448c8b7839906820da467f843309323f1405e916c8ecb06f40d8801103ba07540068d5f09320da41cc927524e11d3e2b7856b051a19ca2b1c19524c2005c1d1926b0bf606f40d881d51ada499a1d1c559037a06c48cb81d5074644ac9058da7224215dc00687651cee00441bb836f1dd245bc1cc836906820cf423c84ef06be1d3c3ba43a3837a06c40ea926521ae00340ee8e831eda004477f83bd1ab645ba00bc0170ac60e8c8b8868d8d1a)) (q (ReplayFast.packedGroup 6 0xc6418785a7039e1b7436d86d1197a309c6378365038224d41cd839d16ce193c5b241ad8a8a14cc1dc833b0ace0cfc1aa86df0dba1b6c01a875b06620dac3c8861318de0d941cd83a1073a2a440d68c110afe1a5c5ab8051009e29544da897b0de246743bd41ad8ab231bc198836b06ca0e6c1ce8a910db60c6418a86470aba379c2bc81ad15fd15e636e869518aa17dc2bc4a918dbe1b7436d86d100923034605864f8d2a1a5c323864f231a1b1a3c8c5a70dbe1b6c5cc8dc1181a2a445ff475b8b4e1b7c18c83070eb60dac57a8b991b822b9c66f81f1074a1e42573c5a706320c3c5734af586d6169c18c830f0c0e0cf41d08cef15cf00c404f81cb00ad181e36f86db0c0d2b962d386df0db62e646e08c2d182e2a4634a923b18a91d6e3ad8dc118ba06f46a9475b9ad60d941d08cef22de07540d881bd1ac1181e2e4839f1876160c5cb91e486770cec2b383bd0c0e370a309c5c9073e2ffa303c6df06ca0e641cf8de50d8616f42bb8df08acf0cfc1aa85450a76169c1c685670c261b6c3038499184a1a2c25146138dbe1b6c57245678b4e0c641878a9103962d3a19fc355067e151430985a70676377c1aa86dd0db614cc219875b06462bd431e8de10c8e246c6098c110aae19f46f185670aee2ca40c483b915cd2bd62d385fb1bc60a846c8475b8866169c6d78ddf0dba1b6c2a0853b1b96374c218840b0c7a17dc6038c050cfa378a309c5a706aa1b746c8833f0866184c6e9863d0bee0a846f146138a7614cc20f80bb07f90cfe2d3833f1b7d0cee19d875b1b2e478c20285a71b96184c6e983ee8eb70cec2d38c8286770d542d386df0db6151429d833b0eb6365c1c68a9115cb16042c18c0c95231b7c36d8bf90afe2fea3adc6dd0db60d5419d875b0c3a1014548863d0866184c19f8dba95230d5419d875b0dba1b6c30e875b080a1b7c2a2853315220ee457a85c915ca2ffa57acdcd15ea0fba572c1bd073e354a548c53b0a662a441cc91870aee12d45728c250d86160467d4ae59ba22b941f74a91952215dc6b94a918a66150423486df0db62a423adc6df0db61504299854b0be217cc2fa84690eb616f41cc8a9186ca0da42c08583184a2b94626475b8a7614cc25a85590b4e15141dc8d0d0eb617241cf8cd11a3a2b923adc5330a8211a43ad433b8dbe15142a0853b0a660cec2a585f10be617d423484b5036207542df83b918ba1d6e57a8c471bd50cee90b86dd0db6187420283550dbe2a446c581b1185e075424c85c30d160e646e383650676128c3ad8ae495231b7436d861d080a0d542a28533077231745488db106e60cba62ec1b1172f169c18c830f03962e5a2bccd5f0c790d563748c6b06aa15e42a28533077231943748b9b03aa169c36f86dd0db6317459485c918be48ec2c181b098cb15141aa8533077215642d3853b1b8232246d88353191e0cc41b58c650725336600b8de698cb0c64183922719de07b48b7435586aa3194636d2090b4e378c1b58331094531966328c6b8aee461c1cc8c5c98cb31946358dcd18b60d141cc83470866498c92b8db098d7316c6328347086647cc8f281df1aea1cfc68a4c6598b6005c5d28b8718b631942e48de698cb316c19085fb170e15e436f86dd12d6155c2bb8de723e647940ef8d8498bb1b6c77f836898b7169c62d4ba58dbe15dc5d285bc98b72e446bf4c038db61a2a5d2c6df06320c1c1da8577174307ac2df4b0f8b4e0c6418a830f060e378c0de8d6688bb11745d68b870b0d117622e8586941f189c36549c38bee11b22bcc57909321b6c34586e892eb14ec1878031027116ee2a285330b7601f41df479183c22e923adcd97141d162e3c687a90d95161e36d853b0a66161625b868a8af315e490085a71b7e36542c545798ab6012424285590dbe1b6c36885450a8214ec2998319062a0c3c183875b0b0a161c1b583cf066215e40db81c106e60ddc6548369073213f42958ba1068a1e446d2801922fa027466c809f13851d6e1b3836b0b060cc4303c37303620da46178c231b61128e1b98db886ab128c1aa80490cf619e429d8533097633ea2bcc37318d5128e36d86df06aa19e46128cfd18ad0d562ad85790b4e181c63683d50da21b0c1b584d10eb637746c582050ba21e242c58dbf066236bc1aa8779094648022c5c5a7069e162a3adc5a70a8a14cc2d4875b16520ee45878c028eb747cc587836909323172303c55b0b9215fc34a857d0cfa19e42d385450a7614cc49a838d0c0e365c25a8c5c8c0f362c6f245798ab615e430385810d8730941b346078dba1b6c2ad897512e6169c62d8dad0c0e37845c385f91b7e155c31e834f1b5e478c1fb833122d20dac9138ce88c0f156c6d6803518b615e410286dd0db631941ea85a70a8a14ec36186c10ba21e243ad8c31071a478c6cb84050c0e377a3adc75b0b4e31b4368879f0c0e377c6cb8daf06aa0dc43bc4dad8b4e1b7436d85450a760e4c65d8c3106ea162e1988dae8af31b7436d897512e631942d3858b18b615e46f086c11b1637722bcc6790b4e17e42ab8d8b0af1316e33c85a70dba1b6c29d85331b9612d42538c5a8b1717242c5836b06e60cc46d88d8b984a30be36f81b1185e0da26b9c6db0d1132d60c88182941f184c6e845a7941e075436f86db036206cc2d3836b06ca0e6465a86df1b6d33962b9855698bb) (q (ReplayFast.packedGroup 6 0xc3c91781cb03a6376c587835516ad074e06e804903a6151429d85a70c260e3437481ad0dba15042998347068a478c34c83f708da17dc31f845d03591a662a285330d311ba60018007028d1a668888c6b077d184e0248ae50b4e184a0e9cae50b4e1b7c36e85450a760c64187839303a61dea2c3c50105be1d12024c0dd0092051c05d8586828f06b419086dd0db60c5418381470016154c12d89030c7e2eaa2c3c5870dd1170e3d486cc8677296c0918ab0818b02ec2c3404980920ccc062833b0b770c6418785a7039e151429d839315ca1b6c299868b093212dc2e1864f136a16ec19a464f8c9e1b7c36d8a5f0afe2acc0918a5c8c9f28fc0918a808b872b9437183668b77107c4da433b974e330c2d3853b0a6612ec69f854507262b9418c830f039e26f40e081290ca103160248333174e1b7c29d8533006203146358d3f097633d409e833b0b76170c0ea91a7161e19422ddcba718d62b9436f86db073216ec6c381dd1532193c54b46519432049c543433b8dbe16fc8c381d5073201aa18dc5fb0b0903160188ae5035a0c6c32880c50675194618d85330db614ec1f485848637151429983bf174e0c6a062c1ad0a8a00c429983bf06861b7436d80c50be61874345853b0a66031e1fa84b6818b00c42d3922106320c1c0f885450a660efc0d68709018a0e945ec8ce0818b0c6418381f10a8a14cc1df8ae5175230fc2c1836480930ccc0248ae5035a169c2a2853b0a660c641878307018a031c4ba8c031cda011c02284b707d22e941df81f10ca20d0c1fa8335131a1c244c286991aad26166118b2b1309263657281ad0677005c19d49858dbe308c5cf46998db604f437a857f1575194618c830703e2151429983bf15ca333469783a503c22ea438440c7818e03122e5c6db0287153c2a98688818f06b419086db0a7614cc34584b7017617ec005854f0d1103160a1853b0a6612ec1878139174e34fc1998ae50db6194406380c50b9600c40238cf5027a2a2c2c08ab4818b2e9c36d80bb018a2ff46e88d9f1be212a46b4822f17a9031e328853b0a6612ec1878139174e34fc19980dd15ca15f42bf8699028e02ec5fe80c71ba237c425485ff16ed1a66018804719ea04f454046518a7614cc25d830f02722e9c69f833301ba2b9436f86db0ca200c40238cf5027a2b345598583151119465d386df0db6194462b85cb095202ec6e84651974e1b7c0a380bb018a2ff46e88df1095218045e945cb974e06b419086db0016050c58788ac8acf169c2a2853b072644441c6433381ba159a0a3cae5035a0c8436f86dd062a0c1c00581430aa6096c31f8bab112615fc47f41458e1e04ba0a1c5a72441012606e8533060e01240ae81428093151429d85a715ca24d41c68393006a0124199857f174e06b419091e3018603340678145057a1354048870f0f4a1a7c3008b4111d6358a0a2c8351ac629120a1c5a70a8a14ec5728935072600d402483330afe2e9c3688aff1652051c4f089d513e6059415e84d50262013c386870f233a261437387a504160f644bd869f0286051417e86510ee1051e5948aff0b4e151429d8ae5126a0e4c01a838d00920ccc2bf86d102d209ec24481470d32050c0a289ad131a0af426a81310e1e467417e85cb0ee12636522804f131926b657286070df301841b24699864a00d4546804f13421be4557414796522bfc2d385450a762b9449a8393006a0124199857f028e2a34519804f057a13544d08697826218d64bd85958dce1c320a3c48904f605a42a2853b0b4e2b9449a8393006a012419980dd0da2037c0708595135a013c554820b07b225ec37986e723b2051c31a8654828f1a6434b8741028e1dd2554c48904f6151429d85a715ca24d41c98035066606b44c682bd09aa04c45d6870b0c4e2e1c8ec865515ea17fc1f749ad8a8a14ec2d38ae5126a0e4c01a8049066615fc5d381ad064222bc52282bd09aa04c4386870f0dce1e944bd869f135a17fc300804316f22aa45a04b298a8a14ec2d38ae5126a0e341928393006a0124199857f00a201344f989ad0df22d6257fc5450a76169c5728935071a01245d381ad15fe365c5948b4f0c8e17246f88ba51bc92d3e5948ae5245e2e9c00b8dda965306b45c383e915ca48bc0248ba71bea37642e48ba506752bfe57a920303592bd60d68ae5245e01245d38dd11b922e942e48dcc95cb169c5d38c5b1bc524d63038934937b1b7c36d89bd16c22e042be8b7e937b06cc36f86db22c226f2397c27b0912195c2e987850f290d8e1b18399187a0d0a0d6c1ad245e2b943974ae78ba6284c04d4ae5972206b49178d7a952309341124a55824629ba251c5a70946378a3bdc77b185526f636f86db183126d618c8315061e0c1c4da837919520dcc4dac5a71b5e0dd465d47918b560d923bdc6dd0db630c42bf8b648eb70dd41b246c3a3b21dca327c57d06c9184e36f86dd0db60c641878c31185615fc0e58b648c0f01242be83328acf14cc183815c867f10841ff433b9bce2e1c6e641ad8ace06b419d83bd067d15e61d0833c867f1b7c2de85770b8607543618d8706320c5418783071a66060a19dc33b06aa0e6419e433b8ace0ef40d686df1ab616f42bb86c31b8d06b619d833f0b4e151429d8533077206b41c9857915ca0de4657457986320c3c2d381cf0af20e7c30389bc8af3) (ReplayFast.packedGroup 6 0xabc0b186d305a62b2a0fec16d12ea048c0b9899d13be2abc0b1816f061a14f453681fd05d209b413d8273154e2b145518aa915860f6431283770c4e18ec56084f90d961ecc3bc8ab50c2e1afa1bbc16d02de048c3128173133a0f6415785430626058c6298675069a2ad4563868b0ab217f46f9869f0f461e943c287790d8a1c220fec29b12ea048c536817302da2674557816302de0c342a3853d062e2b4410181fd0416194454a8ac306ee17ac2d485b9155a2adc312864f07ae13f435e86cd156a4632568c975024605b44ef8173133a058c53682af18b21bfc00d811094df007c0884a6d82da1b6436b8ac315522b1234cc16f02e21a624bac16f061a14f40b8897514de1afc5368acd8c2e185406d4acb803a081c56f4a6d82de05cc4c583170a8e25d453789df14da09ec2448acb0bde29ac10586d702da28ac1688aaf02c61894280829523321ed436685ab06d12b2e0b78a6d0dae14f418686bd0d7e17f40b68a2b05a205cc4c5882d1056058c2a383170ab242fc32c85eb0f3229ac1059199055a072c52049758d26277c345897494a718645344975955e05bc0b9898b12ea324c00f8a52957729b40918ac4956b048c26a8ac693bf05b40b7817113be048c4e846c38dae09ec24486c30cad2abe29e830d0cf21af40b6816f150e1892554c547062e15a42f74a998dce1d02545c0df04da1b840a74a8782da05bc340867d00f5297e64f83791a55297626c91ea94ab059c0b28a20948b140c23549f393e6321c0c88c7e93e7063c0cc8d7686ff004400a837e93c336641178d6489ef11e427b852a938f00b405a44298512186433b4423884610a40d649c3827a039a4e0c5f70aea1a424dec5750be61a9434749b587ba17b24d6c1cd113118262058608931b07b4040498582e605bc02a497582e605c40144971831215c249ac17302da020a3c8c16d02e2040467b477b8a020b7c0a64775857a1a7a34cc40501b507461ef8698818f135c28180c6839b073418581d08e13082c1ec85d288e709ec244810f0182026a237c4730a5e11ba37ac3d309961dca1b8c36d06e21dca374c48b068d1b8e2b185ec8dbf158c2f746dd87ca00aa36dc43f07dd1b1e36383a5074243fa368c4db0d791b1e7ab839f1e9d1a6610880770165193e34586910be61afa309c5bd0b8a184610985ee8c0f0a0412d45cb8a16336a2ddc4a707e116de87d835121d90e561ed83be87230e5429c83908b4f18fc322848d0ced164625383688b0b141428484028afb0e941b44567a4e618e42ab45498a1a17122a2c0350391150621f83408a770f742dc82130bd914ce285815a896716f403b85be895718ec1a644a3891a19d222ec5190a46149433e82d324bd02f605e845f0bf20ffa1fdc7272332091c0cd43f7859a09a48f440fd8a1603f4171815c86ef16442db85ea86ab1af42bb8cad0d7d0cce24a8676863b184416185570aee1af218dc11f00510c662eb85bc862b175c2e0430f89b2137c20043078bae168a024c04922e10bae024925c83a7012425941ad809215220a3c0490639046608c872a818b06f4685407b94aa2b1a024c1ad00922e9c63640498db6050c0a380c515ca06b419085a70a7614cc18c8315061e0c1c00581d30062073c02483790dc626d419a841f096e32c425489bc809306b419080c50016074c6358319061e169c01881cf12ea2b940a3893500921b7c175920d00f6193c6508d2f03820cca175c049035a0314190800b03a60c6c2558c6b06320c3c2d38031039e2b940a389350dbe14ec29984b7137a458c19981c105d50cce3c88b6286371b6c29d85330635074e63581d285d72b9400b8cc083a706b402485450a660efc90686db0a7616120a3c049018a31ac0a385cb0acd051e0d6854515ca14cc1df81470686119c00b8cf2828f06b42a28ae50a660efc1aa834308ce3362024c0c500921ba40a38c6b1a120bac0e9856706aa331a175c04918d634245728319060e0de41b98c9b1a0600c49178699198e07c468283a50b921bd20e9c049018a051c6358d090a8a14cc18c830703a600c466383bf03e20e940f08b9c83a714cc183815d0a760c3c09c85ba80931b7436d80dd00920bac1bb845d18a2074c1fd814683a7012422e86dd0db60ccc56881ad06ee0c6418785a715ca074c36f8c5f0b022e240e78ba5060e00c402083f703e2271c677805f176511761bb82eb15ca074c1b9836b009203740d683210b4e1b7c36e8319061e15f42c1896b18962e1422e81cf174a155c4b88db107ee0fec8b444378a020b7c8fd437783a60dac0248ae5174e1b7436d853b0a66128c19a841f1a7e12ec6e884a917450dbe16f86cc85d72b940e9860705d618bc313804901ba1b7436d8315060e0dbc2be825f17e50dbe57281d30c0e0bac31786270092037436f86dd062a0c1c12f8bee85d710cc0e9836b15ca2e9c0d682eb086e0dbc5c3897122ed0dbe6e885411b9d0bae5d384330c2606b41a18ae503a6181c27c837706f20dbc02486dd0db61b442a285330ef21dd43d986e70d8e1b2c2d482eb05be0b741df805d01321c242be8bb300ee271a384c6df0dba2b2c03a89c08c2731d463985418dba477a1fdc6db0a7614cc2c283fb180511762a085330bf6270a1fbc5a9009215142998319060e0efc0f88b9a86ab0e9459641d380922e9c2d386dd0632))))) (q (q (q (ReplayFast.packedGroup 6 0x25d4556469b8bee46b234cc20b07b21b92349c16f02e6262c043807d0406082c52085990c85192e263869a86b70f641ad8fb88c1701f44de85fd010e15ec2a1831302e605b40b78171024e04a44c389c90c4a1a0427982d30c9628c4158869d0f361e8c3d487850d961b3431385a90cea15647dc8a2d0ad2182c50b464b82e205bc566464982da05bc043862514560b444ef85fd02c60a5c54382a30c2e293413991e9238a08d2321c16d02de29ac0918ac2893705b40b780870c4a150c189867513be01f40b981710bae15a401786430936007401189b28c8705b40b78a3b024629e2305c02f003a126e6498c910d8232321dec547062e17c432d8ce50bd90e262b9872c8127024c043407b810e05b40b7807a844f0b4c36541cf82462932049c16d02de2aea043c07d039e15d404385f70d1e1a4c4de830d062634c46888d19047608bc34c860a810f024c0e785fb00fa05bc0438c9f0aea1a3c1c48401080a1a4c4de8d3102e2034c113860a871305cc0b7800100a6167402a40938626150c03e81cf137a19cc69a830d062e0c1469386f90e2a33dc2208093071248a4690438982da05bc03e81cf010e26f46988c690a8614f40b88325077a10c460e8a1118862afc6208a6706da12241578c3281270c14186816d02de0c4c18b8d270df21c5467b8d350882150c03e81cf137a19cc0438c9f1a6231a40b9853d02e20e241f98d210862126c25083bd188626fc55f8a671422192c32482d1055e190c8ae80931b351c560b78087193e01f40b980dd0e2a01541c48d11002a348238ac0010f211be62a1853508da150c0b7807d039e26f40438c9f0a7a05c4590843118111a5e2cb85bc877b0c4c1868317060a101420587651a4d021e1de83651a261a5c1cc817302da48dc0d88cc903aa021a34bc1bb1a210ef61ba83bd1a41183e2b985d70b7d13d610585d088bb16342ab41fd8912484a0e7c1cf1a7501f60fe8d2b0d2e0c3418b81cb00f9073e1508d1880fb073c01a860f03fa05bc03e817300b626a44c4836b05a213d437c84c9055e04c43838c21029a117454a8d2c839f183c0fe8d2b02e60c342a3853d062e327c0e781c10726297c4d346f982e60c3429e86bd1a7619fc4d5460f83fa01f4307836b02e605bc52f805b036601540188cc900be06c2307c16f03fa34ac03e81730c1e06cc0e08c9f1342014a307c1fd00fa151c29e871507261be43078cc88b2b165404e471583fa05bc03e830d062e26140e78a3f16c2132427a82d1055e1c52544c711025d1c5637c814d063b0c7438a4985930a268601886f9199124d632d856a8d2f06f4688460f8062356c49a445d874a0d921a6c27b0912481214ac70f0edd01f60b681fd00fa117454a830d052a05cc18b8305055e183c264834d13422a240f8805d0d2e00d401b81cf15192a260b6830d062e2a6c0d781cb15190d36695834d1a59183e6958d2d02da0d34564445d82da07f469d83bf02da07f469d853d061a1af4307407d83fa05b4186853d00fa1af469d845d0c1f2b1c3408ad288bb01f40fe8d3b02da0efe33f867d159105160a282fc80fb11740fe816d0a6a05cc1868547062e2a542f58ab9077e01f454b8081035e00c40e78a8880fb05cc0b7807d06ca0dac02a8a5e88bb07f40b685470a7a0c5c1828399152a17ac6968ac3159e16c454b836103e22acc1c9803112690d563b8831da33a04ba14ac1fd02da05bc2a38317102628ac40a831d145a17ac1aa829514610c760b6816f03fa34ac18e8d2d14660d362d685ab03290c760b7816d069a28c429e830d0d7a15dc35f816f02da20540b88813063a183a1a6c16d02de28ac0fe8693052b19fc3458d3a83fb150c189817302da058c0b7830d0a7a05c455781fd0252049c4e48987155228b436c820b07b22b1414a85a90c4a2a5416986bd0d9a28c43d687b10f52131c158921d0f0a1d0c34f85d3091217f42ac8677145d0a56562816f03fa04a40b9816d024e261c5548a2d07b2082c36c817113922abc186853d052a1afc51884c7056218941698ad102da05c40b789c90a86058c3a187450f5209b413d86cb143e28bc313834c852b2b140b781fd025205cc0b68127130e2aa451683d904161b640b889c9155e058c2fe82951462131c158869f0f4a1de42418489144e28bc30c8a1d0c4a09cc22e4295958a05bc0fe812902e605b40938987155228b41ec820b0db205c44e481631596185c30d8a2f144e09ec24484c30ef21894169829505f92b2e29e830d158a05bc0fe812902e605b40938987155228b410586d902e2272455781630a8e0c5c1828a1d055609cc31282d305fa466437b87b50d9a16b450d81f100ba25ec01a8393039e288c01d86508c1f183c06d4aa983fa05b40b78ab703fa04a40938adf159605b40b788151026151c18b85eb06aa28c426386d502e6261c0b889c9155e058c2958db31442007c5728a2f155200bc3458c9295cb05b40b8816f139209ec0884adf82da05c40b789c915a3121c5104acb82da07f4094812702de05cc4c383d714412b1625281fc956f13cc3124a95861a14f42bb864e86df14041b74a6fa43219621aac30d0a7a0d52536c6d30c4925d6381848714dd07f60b689df12ea048c0fe82e9890e2ab20fec16d12ea048c0b781fd14f20ba431246c584ee2b2a174c9df04ee05cc0b68123133a) (ReplayFast.packedGroup 6 0x13da263c16b0de90fde15583f6897f0af44e242f184160bc203ec1ff00f912f62bb91b289571b543ce42978c2e0a5a0b6c28d02d901ee244807a893713543ba41ab885e478a0d4c1ab062206a2233c5770b790c562b98314863315cc18c44298bee19121e9c4d50f250f061468776877f12442144333851e0cca1dec48d09550dde2748c6086771264219840286270f7c05943058bae15b217ac3030622096a178c3d90132284c27a42ef897e14b425e42e9890a156c32b429785860a2435d85370ced07ce10681ea82db12443bb414183fe174a043c2ab04d21d0203ec5af0ba501ee13d8656803705b40b7808700361892017c2ad0406466200dc02f010e01ec093816d02e205bc09489c904f612240b989870dae01f42bd81630d0213cc169801b1462131c15886a10f4a1e9c3bc919907a60f641018a23145a166c328401b85a601ec0178087024e05b40b8816f0252272413d8173130e1b5c03e857b02c6006c2628a230b2e16745168651055a1a642ad8a20803701f4043807b024e04a40a082d309e61a04017816d02e205bc4e4827b091205cc4c386d70626058c18287430a561ea46d986cb0c4e18ac50f801b021e037412f414182de05cc0b6898707a60f6451185971459024e0888413239e1bf2017c07b010e049c03d80870282024c017413f88ce0d1a017c3130a8601ec30586770ab204fc313808700fa05cc0b6816f02e204a44c389c9052e285c13b8207003a0ba451685d7005e2884646848707ae0bbc392819d03e62c4404d41f382da05bc18b830500ba078c0f98a1a85df05bc0b9816d130e0f5c0b889c9090e14d42a386f70ea2026c1ae805d066e0e9c1e08a2485d305b40b7808700f604a40b9898700fa15ec7dc877f0f521894113c681044d024e043807b0282024c189854300f6182c33b8559010e01f42bd817302da05bc0b88129130e27245168a2104160f647dc8487003e1e2437b8751013a004c1af429780f6021c0b6816f156d05060b6816f025228ba09fc07b0a860c4c3058672812701ec0438543062605b40b78129145e182c3bb407b810e01f42a1831302e605bc174882d1056262c09f8207041628ec321807b01261ddc2b483bd0ce901ee174813f02de05cc4c5869d040e28ec17a816d145605c44e88305091201ec08780dd01be1d1c527407b85d204fc349807b02de05cc4c58203148201f4043820b0c86166c52d84d105e215ec37e921d09361a8209fc16d02de0ba4515817113a2021c1bb813f027a0efc17782ab149a1be40498489021a05bc174813f00ba05b451581731316017c52380870c4a0a5c0a082d10df61ea419d43bf82da05bc04382e906ee04fc51586250da60a5c0a0813d05a205c44e885430626058c1df858f0126149c8dc8c590f521bfc365810f0c4e120c339861514d1163e244827b1a6d0efe0b782e902e6262c0b8801b13a10cee18b830523b61b3214bc16f02e60ba44c5816d145604fc043813d06ee0b440b889d102c60c3429e8679052e1aec31286d30c92024c244827b18b21bfc00d810e827f0ddc19d816f05d2021c0b68a2b05a205c44e881731316058c186853d027e19e414b86bb0c4a1b4c324809304f61d04373801b013504fe0b8816f05d227440b9898b00360ddc19d816f05d205b451582d102e6262c03e85430626058c04d86f7027e0efc04986730a4e314c4de8a4d18ee0aac17e43bf82de05cc174898b067605b4515817113a20c4c182847301ba037c12f8a4e827f05bc0b982e913160cec04d86ef0f521bdc0b68a2b05a205c44e880870c4e0efc0498473027e1b2c31243bf86ee05bc174816d14560b440b185270b1e0bf415583be8b1f05bc043816d14d9149e0b8816f05d2274413983bf8df229321bbc33b02de0ba4043816d14560b440b9898b06ee14441df86250a4e1a7404d86ef0b1e1ea4507469d82e205bc4e881730036262a2c7c3bf02de0ba403d82b10daa05b451582d102e2274403e857b0a860c4c0b186f10dee487417e869d04f617f433980928a4f05b40b782e9145605cc4c58317060a017402f8a4703e20ba40b7816d145605cc4c5806114c6017c52380870c4a0efc19d807d0af616a42dc836f192a190a1dfc2a5010d0dde0b7807b02da021c1bb83be893705b40b7808706ee01ea1dfc16f05d20ac436a833b02da28ac168817113a2021c03e857b0a860c4c0b186a10f361e943d387a9233209ec1398093149a189428086cb0ef2189c2418a530ce50cee0b782e902da28ac168817113a205cc4c5882b105a021c03e857b0a86058c293851b07a60f6419d86430b36163c2cb807b14860efc35087a7233209dc136827b1476293c04985690acd0efe043816d02de0dde33e862485d3021c1bb83bf05360ba21dfc17302da021c091899d00fa05bc36c86d50c862b1c2cb85991562016c01c8c6686ef05cc0b6808702462674105864300fa05bc10186510b362ac42cc8ab500f60abc2bd83bf0f261e94387813285d305b4043812313be0ba40b680870246277c03e857b02de1b94136827b04e62a9c0498aa30c4a1be403d8ab50d162a1c3c987a50f361ea438a84f9158218ec24d83770c851c560b9816d010e048c4ce81630ef20f6436586430c4e126a37cc07d0a860c3429e8c530c2e270435d46e582e605b40438123133a0abc4ef816305fa)) (q (ReplayFast.packedGroup 6 0x33e241cc045189a270c01280cb019a02fc0b2883d18860c7c42988391092210c0ba832b1a99310e0b28045189a270c05f883d004a032c0058841188e20da41ec83b107a002a4e1c16b02ca01144c88c4d047a044c06589c323ee06bc4c949c382ca05ac4ca899102d2263c0ba8d0f199e270c67c4045989a0b14621899d008a31460b581650f7e1ef493a4c4f9afa0774673499d82d605947368139019603344ce84e9132a266c4cf86050a4a147c17b82f30cfe1a7c3d091b50ece08d4209829f00263272626c16902d605944bf8c4d18870b140258c430a7204e2626c16b02ca05a44bf89d9035e276c1708c4b842207aa623c1751a1e0a7c6a34c43809631ea60bc04d182d30fe04f8c3e9883009c13f89d2987f0b8c0ac8c3d81f6002a556d21f0cb12a7e1f1804d09ce0e4a53bca9f14fe29dc61d8aac98170f946054c3b82ea30ba5b1c2e316c5274e1628147042a085c013474185021d024e8c16902ce27444e9867b13a930261408daa97e31a945f84bf9884230242fa83ff159e140c5fc84709867034c06b84e302711d062478daa8e2b1c543a04c31986212a4256912c9863407c2539012985f30bc7f484a71fb930be25691c2985b30b486d84ad1fe130b625384a91ff930ae7ce90ad0886423a613c44101d930967f086951fc9308e1a2846e94db0204536808498270aac6094c1d87ca17b260cc4e90271305e2738138982709c48dc4c118a1a01d40ad4c0d82260402605c21f016530262fa8400980f0b841098146980b175c2d1859f058e138435d4c038aee1a1a5ffc4d70916140c0d64bfd87be0d125fdc00701ad2fe690d862097e704d42754bef8ae215ac10e81a497b30b8c12e4bd5850a0a242b84bd391a2236419c88de8aff231c446857f11952ee61508e408c170b5c305458f89f2163a3cec48b0f390d6e0b5835a886f1b4c21b44bf8daa12fa03ec3cb00f92ece143823a975b0e842a04bab8642459a5d4c5090c892e9e1cf833c8b6716cc50f4ba58d4a46fa5d1c5d70ad52e7e05c8fb297231a942d04a1f9722060a1b1c32d002a288400a832d06c6287c7ed40e782ca05a40734b9d843a17aa5cdc15301052e262f8865b0c392d5e21f8dc4865b12a419683f0952f0e7c8eb436387d20d8a34dc6a50b3d0d8e57f8b9b24060d8c5ab900f0d362e248068a9720150d8e1b1900697372bfc9018aa89733175c2b74b91831215ba57fc01515fe375a545c01515152d8e13f825c95ff00545c88b6317322e6c57f8b6317362e6422083631fc20a847f48b8914212e6e9018fe69733480c5104b97805a00a410d81a69723480c00a8fd48b67171c2d94b898012001c5c3c57519592e1612791809703093c0ed4b7f83be41125b3c4b700352d8e14f8b6316cb00547ee4b63a40600545b1869b16ae3fa25b1c3631fc12d5e25390d11a491a6e00480070d352d3e1508f8e965b085c4ba4b2b813e38b2562c25115892ca605d903296230a848214363802a0d8a587c65b126a15c410e8d4a95ff11046b6812907e52bd605c8fbc95cb02e47dd4adf81723e3255bc2a11ca50d8e1b18ab71fa92b3e2f88ace95a746840a78ad18dd61ed2567c65b0c412b1e2168622952f102c8ca4363952e2b1c55b837306c6129c7f48fe30012001c25e80171fcd2b3632d863c952f2b1c5668373152e0d8a566cab70d3a3f5a55bcac706e62ada1a4c43306912b2e1da834495930a847fe4ac78176369a562cf8d049a3fea1c5c0b901763f22017c26b005d0e0e1c1838a95870ecc1d681ac865b0cb41b34ac189b612da55fc30303951cf639e83d295770e942d94ab98d3e1cf40644ab789520d8a55ac2e103d52ace8d58132956309348c04aaf896e1a42554c0b91f0126a61cc89a91e312a1e05d8a86954f02e405d8fc2954702e47bf4aa1887e1cfa54ec0bb1fe12a6e05d9012952f12a45104a8d81762a3254ac07b22f6043a53cc0bb14f12a2e05d8a8a9523476403d424188160902546c0b91f9d2a2e05c8f98950f02e47da4a7981723e12536c50d02b929ae1cc8c4894cf02ec8824a5f81723ec2529cdb30f4d293e0ce87270f15291e05d90ea948707749074a31a03e0a7c87b4a2b8322283a511c09f004d288605c8f7c943f10fc9344a11a39a3f92507c24d0309277e05c8f86938b0d3c72549bfa0de065c82b49b38a5a14e41dc49ab8422051a4d4c1d522dd269e172815c934314b429b846a87170e2c0d6498b8a0a49ba4c2c219043e015a4bac2bf039520b611d82c101a91e7624780d5007e00a23cdc16f02e6014a3c9c28701a9161e0b285868f2304d406a477f870602b402b4777871604d402c41cf839e28740938aa2839f04a40e74775860205823b2c3731ad51d1e17285c48e832ee454e80e113e91c5638a8aa101be27f238ac0e501c62772382c13501b11be67ab822f1eed1bd610880b48ddb1afc34446e589b61ada0e3c1c7038a051a328c48b0ca110ee0ef843a8d8b077c65a46c3887a0fba34ec24d17691a66248866e8d2708bc8b64417882e0ffa328c48f01ad19261a786ec8c8708bc5484625842607aa1fdc26b07f507f60b481fc8b0f1b4c2c3460b82d22a2a2c7c6d322e5024e241809286b71b641ad434d82d20d322a1c16b0d8910de0b284368a4f05a438244f789e6313a043c2cd010d00be0b5802e89eb05a436144d58792) (ReplayFast.packedGroup 6 0x17b45148a250b520ce41d440fb82b21ebc0b28167007e0064020804514aa05ac4c38025142e286c40988150a52149417c82f705da145c07d8a2500e2002c0618a2703ca0cac1af40fb82b21ebc01f816702ca286c020816b130e009450b8a550a52149417c82f705da145c00c82f30f2a195c51780fb03cb1d4c39381e481f70d7407d83390c7628a2179c72303cb06740ef91a1146505660b28167007e0064020804514aa05ac4c380a7004a285c03c8a2d014a07945128159146507960b38165102620540b5898700e2002c0618a2703ca01a640988150ab2158403441e58ece1d34390816702ca204c40a85290a4a147c17c82f7033e0d7c1b192310176103c50e822f1b1905663a691d9007e059c0b28a1b008205ac4c38025142e011452a805d050214a429282f705da145c00c85b101f6189c8d087b10ec20ea419c8a2902c618ec32b8a2e81f703ac1ae85590ac228bc24a927281d70ce451480f9048901e60b38165143614a429282f905ee157c03c819d033e077c2e987890ea200541af40798e421e0c6b785ad14650116020803f0a520be40b3816b02ca00640228079130e29540128c0b142e28b42af80eb144a0c4c0e882171436286407d87210f0635bc2ea81e10382325a07dc2f905ee06740cf81dd0376325a075c16502ce28cc2af816502ce14a429282f905ee05a411e85ab0ba61e243c587510e4e0d740ce8339145203e407581db198902ae29482f905da145c033c5ab0ba62af436640458082011403382e301ea14340b04067808a010401f816702d605944c3881514aa204c01280ad0156285c03385590abe15845168069945e17b424a85b50acd019e0b3803f02ca01040b58987004a285c0558a55008a0e6400c8067156a286c0ee81df00d21ce466b406985f20bdc03487210f0101a66758ce302ce05941cc85290f06050451685d724c6313a033c16702ca285c294852505f20bdc0ce871f0e4a1c8439487510f060d7419b81f502ce059450b839905f20bb40b585a91ade28b42dc8a1b00d20792022c34501f6019c0b38165007e01040228a25145203e40ac41638ab21584517863b094505660b28169047a0e840758cc481f710cc1a1803f02ce059403c8a55144a0ce4033ccdd02d6059403381dd1ae101e6020804585c603d40ac4041807e05a40b3816513920b8c0228159007e01140b3816902ca272417187e102d625f43f180fb001601e44e582170082212203cc16902ce00fc022802d23ee06bc4e6404582ce05a401f87e102d625f40b289c90fc601b461e816702d200fc0b5897d02ca272403989cd008a06bc4e5404582ce05a40b5803f12fa027c02283090fe501160b38169007e05944e482e302d625f40528163028e0b1c04f825f039a05740b3816902ca27240b5897d00ea273c03989cd0a0e27044ea89d1188a16c46f4403f808a0b8c01f807901f6057429681390612096a03cc04505c600fc03c82c102c609f40a382f3014a057c296813885e71efc02282c102d205ac171816304fa051c40489d3100101e641e87e70ffa1efc02282e302d205ac12d82f30f721edc400807923050bce3fe87bf05e6011241ec7fd0f7e00fc02282e302d205ac41e830b156a2004424c0b3108714c40af483d8f7e00fc6194809841e009a3f3c7bf04fe00b2179c07300da05a417987e7001520064c181af13011ff63df803f008a0b8c0b182c513a61fce18881c88f7f1efc02247ef932235740dd8cb68f7f03d414082e304b500fe02282e3007e0a040bdc0f504b500fe02282e302d205ac01f809f00621ee401387b7001603ec0ae850d183645ba01fc04505c605a40bd804b007e02ac026815f0a0e14343f78c3f0fda2ad43df47ef82d21ff4404836110011f9e3f687bf835e1fc2179c7ef035e1fca0bdc04505c605a40b1816b1882009c4c091f7035e260a073c2e1135502fe10b81c8808b039c0bd804502ca02fc41e87bf058a085c02581c8808b05ec022816902d605944bf89d90096029441c417b81ce05a40b2817b01961f943f3917482f7039c022816902d605940bd809f18a225fa0bdc0e7008a0bcc05f80cd0f7e029c0bd88428f7f05ac0b287bd0f7e002a421c165066a26543458843064e212c426800a9087214c428800a8d17211c424800a85e7039c0b28169035e276c4ee87e70fca460c60d8c4713ad039e022816902d6059407382f312fe01bc0d789da85e70594073804505e601bc1408031014e05ec42180250366044c06580cd066a096c17f8e6d027213a43458245132626541938a770bf210624cacca7037635324c9c1af1525210e0d78a8e85e7039c022803102d6059442182c90582267c1798991837a070465142f382ca05ac0d78993132a0bdc1798113019a306c4cd898f0c0a13340ba87a1236a08da421c5250a3e05ac0b281390196033427384e9132a266c4cc899f0b06181426687a10ece104c193899681cf0114018816902d60594073897f13220b144ce40e7808a00c405280e710730b140e440e7808a029c018816902ca2764073817b89ce0e3c06691e281cf05940b489d9008a00c411e8a8101ce044c64c837506623402022c165047a313402289c3004a044c06580cd107200fc0bd8a7f150a210c19a8a81064e329c0088d4c90870f8c60b830b016505ee0b2884302f605dc53a484381ce))) (q (q (ReplayFast.packedGroup 6 0x4fe4528963128e24a441582b9090200f4048870b0ece104c1938916819300dc01c8898817f032405f84e509d21abc39c40c9857e049400391b106220a1c3c881c8817f0afc092836d093202fc5f9864a817f0afc29b852d017e25d41c181c8817f05243ab81250aa61874144800709ce03541b685fd017e14e429b852d0a9e085c106821503a20e1c3c1802b0ade048433a813f01921e042df83b88f071f74064c0c90e1e1e9433f849a8f03232c4b6854f0b8225048b580630b5e1d8679a80151ec5074610a82170bfa07342bd84bf12da1f74444891d005615bc010855f1c0105263ab84e706da12642fe85370a5a05242bd8383237607420a4c4e70eae20bc41986d5024a209c00380d506da17f429b84c1039a25d4027820d042a1eec40d816b07b205244148821102e1eec41780210abe00ac2b78e5b181205fc40f47578432166c4ba436d86da1d5c27384d910551d5e15f81250bfa02fc260864b026a1e0441388230af61d5c410436d857e04942fe80bf098204ac1b68965129e1364498864b0f0215ec48e875788fe0c9c3cf84130ece1d5a325c54f0ec207321b6c12b017e14b425f80c90af61c340e689750dce1e041818217041a086426c87d7118625844bd805d00be057c42c40bf857e13042a780352376073405f81c90af607dc188820d043208ec2fe86af0b3e139c26c81d106da25844b287d711860af41ec86a30f461e142e885ad12cd0db615f8035237602fc0e6857b0392083410c8311047617f4357854f0b3e139c26c81d1024a001c06a8553061e049c2558889129e232c1b6890302fe192a0a4c4ef07d611dc0a487728c97154c003830f0a9e2974616436d91961f7400182f501f203d44ad808110c20fac02f8f1c83a320ac4198817105e19fc32587a30f0a321441041258a9e137c27081d106da00d409281cd057e1d862cf821903910db63b0842d06d91d8627184df0af61d8439cc78103990db606784d706da138c27084df0a9e1ce42d291b11af20c04133828904fa1e0c3f18795100e1efc40747e392c625cc3dfc0c90f731c3c3d2879b8cfe0f4a3cac4c10aa6153c244879511121a3c4b28c2f185a0abc0c789068f2b14b4064870b0e1e1bfc3d2810d07a603740ae867f11f6037c42c4783898220ac41987e1102e20c433f87830f420ac4350478389121bfc088802310411ce627184df0e721e060018055165a01621b6c5530831074629c852d05e504961b684e31032137c44c80390f861d8426b88a50a9e13842d2800300b20dd41b090c5113a074444681dd1ec201d441d8125202d1d86271836d09c2135c26f88990006016429c852d085a0bcc1bc88ad0aa6153c1b98ef10d2a1a1c77a436d8006138c26f805909ae138420285390a5a130421682f30836033c1b681c1037a3ae475a8ec104823a821b6c54f0b4a000c02c836d10461ce439ec1bb06ea42021b6c54f0b4a000c02c82b906da1ce401e89290376425c25484a70e7a04ba39ccedd053e3aa21b6c2b902ce24c44b2880f007a32e47768efd0e720db425083ef233a11f43b8475f837630ba3a8c8330b06208a39ccedd053e04c2392c0070dd20d1c246848f08a2113c45588950fda09144498725005a1ca6014821b0e4f069c1428c708e4b06a4432856100461c7e72d8e8d049e39aa2b3c559007e27cc6a0819718f9151e2a3807500ee29ea2a3ca8300e62c9a29ec49101b514d6105809a8a4b02e460645179d16392c1178e6a894717dc911446d87fe262c2014173864605ca207c50d00ea0f7c608815f05fe0c0418182e3016a103c65f4423a0720a84801440f87be02d4059840f07be0eea207c1130172103c09a80d301aa10b411d440f822611440d68bfd00510cbe1a7832e81cf242448585568037006c07342f380360bca075c01b01d50e3e00d8c068713006c5ff438380360e0a195c01b1585071e00d81c6861b006c21142eb80360baa0e9c01b03a506b600d81ac828f006c0a342f7894e0d9a0b8c6d305b231620b7c7c902fe1f1200dc01b02e20c3200dc5470a7a05bc1c7838d05ee103c1c4801a82e717ec8d6416f82de362414f8d2082df00540098ca502e605bc195442583ba2232207c0030f350e26002879a82e302ec0b8417d832205f21afc3a523ad0cae17b805a82e305bc0b8841f01a90c5e18b8bdf01c22a9218bc0e301be2aaa186c5350a7a2d9a17bc2f7062e0c340e481cb02e605bc02a8003000a006e00d85750aae006c29a853d0bf62d9a189c1a50add006e29a853d0976006a17cc5f718050bde1b5923900350bce212842b03590bb6284846c84c7124490d4235806e29420f2c48f09260ffa0cec21b016d05ee7a3839f1e7d058e2f683890bdd056615280fb85423f5a075c48b09c206b2038c2e30206056a037c10302b901a61348223046901060209147095a4082020c4a9094e40b201fc041050200fc022c2e302f500fe0228041007e059c0b58165130e2054409806900de01c4005407986720d72038c0f105c2181a034c167007e0594020816b130e009450b8045014e029404f881314aa205402e85290a4a0be417b85170032286c03c8a2d02b21d7c03480fb0c4e058c0758a2500e2002c078824482c7204c40a805d05020d743a98727033a077c1d48a2500e2002c078826305fe02fc0d78a1880d30a042ac816300d2) (ReplayFast.packedGroup 6 0x2ab214ec02f103a154c003854f02f220cc14e859f09be0c3c26c8623104e20ac302868f0eae19fc14f911c853b00bc40e81791066001c06c842d09ae20ac275867f222e08bc8ac40bf805e001c05f84e101b10a6e1638599052b08640e5418d85320a6a0bcc4e1052902fe14a84d70cfa00bc2a9854f0d1e05e44348889102e2204093867f201e08bc05f4179831a062c26b802f098205e4474881d057a1e4414c854f0aa61a3c14d829d0daa1e44415867f0d42367492a47918daa059c8f4921d233a0f4c152812e853b20cc4b28167024e1dbc68d91aa85370a6c14e900e870b0e1419a4777841a07b205fc29f017d19f6017867d0eee051414f842d21751dde0178007053e036429c852d05e6106c8588241216919f62a9854f052a135c34784ab9ffa0a847f54295805e051600380d8827f001c092c4df01b100be2a9854f027e049426c8687005d02fe44484ab102d00be3c882a5024a136433e87910cfe05144158295017e00bc2fe87770af612aa3bbc03503821dda3c8c0bf052a0aec0dd829f20f119f614a8145024a136405f813f1066259409389790d020aee0dd8fe8852b051409284d9027e0a544198965024e1e4415d4295852a001c0a2812509b202fc2a9830f0a6e14b4415867f05761d441c18c2f053e06f488b42bb824a02fc29b852d0f060e0c7574295852a049426c867f0cfa259a14ac0bf057600bc2fe84c1157102fe09284d9028a00bc2fe813f017e0a5445644eb8aa6153c3434295914a206433f849b052a1e92092c13f017e04942a783350b4a13ac44c87e30f291f9e3f39117054a401a3f3c2a1053e412a3f1c3790f7e0a7c1ba90168f7f0dd48774795817e04fc27588ad028a206415e800300b200bc2fe84c10ea219e455c479386721eaa3a8c7511dca0a7c7574751854a0a8475144eb8a9e02fc09f85a50006051402c8125066a13ac4198931007a1d443afc1bd06e63ad23a8c7510eed13ae0a2813f000602fc02c854f0b4a13aa3a8c29f1db913ae2a9854f0d121d7c2c184eb0cfa20d401e87508ebf24cc33e84eb03821efa275c4eb0ea11a7e09881c109d706ec85542b18b521b320e8ceed002a3af20a2c13f024a02fc27384dd026a153c2a9868f0aa6001c200854f0b4a0cd40a288ad0f261a7a0a2c54f0b4a154c0038401066a051434f84eb0e7a1d7c49441458aa6001c200833503a22292017c13f017e04942608553000e153c01782c109ce137409a80cb04761694200826705120a143478145115a22943f6889f115621946168c2f0cfe120c15885ff032229ba0a2c54f0aa61a3c0038401066a1a7c3c9814509d61e8439e86ff124a24a43fd8875185a30bc241818f02211e4e49889650e7a070c617469f8ea21efc34f893112ca0dcc618469f8b061a7a0a2c2ad028a13ac39e86a10d3f19fc49444eb8386160c6178928828b0ab43a8869f0d2a1efa017c13f0aa6153c34484eb005e049400380d5050e08ec154830b05fe04fc05f84c10f263edc1c38335070a259445286d5028a1f5c01b8bf70ea21c3c3df87a50fc51e4e2758167005e049400380d5050e08ec154830b05fe04fc05f85370a5a13042a980030f260c3c26c8965114a251c36a8795006a0e0c02980910e221f9c42c812308461e0c612873908161a5480b47e78a5a13040ae815f00ea03dc49d895309aa245a3cac6d50a5a13040a287d7006e080c5fb870f0f4a1a7c3ca812310b2057408980f5034a23ec44082cd04d6303a3cacea508163a9a0a2c1670a7214b426080b70226009412d815d110223ec42c8201059a09ac09181448f2702fc00180590f261e540e087bf037a0a8475947e38d2a1a7a3dfc1bd1d891a7e34f82a11dc11e563c980bf027e000c02c8125113222b444f87950f7e0c9c44a47bf9de21a5477a479586f222623c9c54f017e04fc2d281250f26226444f8895064e44e415090ee8f27153c05f813f0b4a000c02c812509d6001c06a828704760c2c17f85390a5a1d4401b803d0f9a02dc3bb81130246057442547519e1a0a8476e44eb805e049409f80bf0006153c40c882b104e13647db80590b4a208c3a8879309d61dda3c9cfb709621cf47848eed08163bf23bbc1491fc113ae411873d1e1a0a8c76e402f824a001c06a828704760aa418582ff027e02fc29c852d0982154c001854f09321004275868f0f2615ec3bb8385185e30c43ca88191066209c3df86d50cfe04a435088130f4e057408980f5034a02dc40f88170f760b3401747958aa6049400384990802153c09f868f0af61ee43ca47bf8eae102c0dd8ea68f73049c3c0840b08451e564a787b90edd1e4e003812501aa0a1c11d84990a9e154c09f868f06160bfc05f852d0f2a1e4c44f894f024e19fc3c147938a9e154c09f84990d1e02fc3df88ad024e1e4a3dfc54f0aa604fc24c868f024a154c00384990802049c3c0867f08463fa4205901f070e00447574795800e12642a785530d1e100406a88191066209c33f87830252204c0ae811301ee0694414881707d6436c84e818f1d091e4e3c187918d0225e23c1d04b037a3fa23c0c12720a60a848054757a06a129c8294739837a411a09fc125000e0b0c274813f0f2608ea1b6c899064e227a09fc553024a001c26d840109ca0cd435384c1017e13a42fe8617027e07466188015185d05260dd81bd1d51)) (q (ReplayFast.packedGroup 6 0x18060aa838502a60c3a1c2c52102aa000c044841b070a148400181550112106c122859b00ba13b4126884505a20a7c150814d0e361ecc36589048b37055400190770b36020c008800d1dc6027c738459b8aa6153c28386910c011486281842b8aa6153c348842b0c020a7c82a442b854218020aac5530a9e10ac0aa85030a4207bc2de8213156a1a442cd861f054a40ac2318f8c8c3f45442318fd28b37154c2a786910b36180688f82a52019166e2a9854f0d22093447d8905053e1a0482a4521885614841a28f6a8a43153c2e2842b03ba22ec1d28345229d137612688b282ab10ac2a783431ed607740aa88bb074a17148a7415588560d0c7b5910102aa09147e6824d09ba141c422813d205513762a980070a9e100c47d9145094e1a448a8442b8856154c2a784330a061a443268f7b054a3c8a215c42b0aa6001c29083a1126e166c201893b0c0212a421f8f8d02ab07bc2a784dd02aa181631285bc8c0344342ffc29f206d166e1d0923e8a433d6414f8f228857153c29081dd03be10aa290c54f11760e841cf842a882f154c003841689c7045c0d644df805e0d1c228832a89bb153c20d85c489af0dd407344bf889a0572252c5530a9e1a5c343449b805e0d1c1a28509085b0eac0d6442b8b8a3de220dc007020249ac08243859f3e000c0418011001a2cac74f437f8aa6001c1ff850308010c3e7de829d853e3e32120c3eb1b52474a0e1c0cd23e105e600c818f035221a209bc3e10ad502fe03881371c8e39241a780be826f01c40cb905906ae02fe48d855d123101c644288870ab621c202cc07102bd00be2a7802f09c2135c02c85530d1e0562017c02f000e0a740178007017e0362092d07106e641a205fc05909ce0cd47e280bf0aa6001c26e84010a9e139c017862300b20e1409b864b0b4a425c85482411fc102fe2a9800709ba1004273802f0c4602fc02c8373126224a44928605213612a47f240bf861e01640178553000e153c092817909ba238420080be82f300bc092814482b3056409ad079053e3fa2092c059005e154c2a784d709c605e4347829f05423fa205fc68f185d016601785530a9e02fc09a812500b2070c26b84df11aa1a3c14f82a106e610ac80f41c3817e15ec092802f037a223c1c281cc80b3049405f857b005e1394270805911aa0cd40e6888f03861d7a092c02f000e04941bf8385017e15ec1bf80590aa6153c26b868f002a10b409a822f085644fc152901a870b00bc003870486ff02fc2bd81cd037a26b409a830f115a08ac117802f098204fc1b9837f09ae138c452881901221c3c3d2849b0cf622ba1bfc553066a188c778430f805e001c17c4135805e001c09a82f989c20a7627480d8824b139c0924179903a23a42a9854f11c21a3c093867f201d04fe2bd81c306f226b202cc00309d2016402a82c702f104d605f802f000e04fc06c8135026e139c325833521ae06f444c413f827e135c26f80bf0a7214b421682f308360a7434a893112ca0dcc25390ea853b43cc8858373094e24a209fc0bf09ae14e429682f3027d074600a90ea82f3085c0e5413f837a005485890f7230a005c87882f921e902fe2a780bf09ce13a409f859f0b4a086409a8838827f02fc27384dd0aa6138c0038401066a00bc2748623027e04d40e6837f045e45547849047037612a4452413f817e139c2718335005e04d40e6888f0376074205fc02f000e036405f829d02f200bc09f84d711c223a42a9854f0d1e049c33f904a817f05e405f802f0aa6153c18784df0b3e08741c2861f051a15a40d34385805e04fc14e81790a9e0c3c26f80bf0b4a06cc26b88e111d206242a9868f024e19fc3c08d0b201d0c3e14e8179005e04fc47480bf0a6e154c2a78623070a236c2908215097e072417f8309034e0c3c2cf88d50782175c47388d103da17fc19388b12192077c89d430f805e154c003830f09b2129225fc02f11b6154c31188e90a6e14b42a780350706167c1e084be8a4300bc09f88db0aa60a740bc862311d202fc29b854f0b42223c1e081bb097f239c2ff84be894b23842a9854f0d1e1ee4618413f800e00bc0698179005e154c563813f02f202fc01785390a5a12940a284df05e614841bf822f226a3c240dd837513591486145800300b2015410a84eb804a0692252c02f000e153c092859e86ff3b740dd87bf135904fe14e8179017e087409f837f051606940d3891d004a15642b487dd12e60f5c24282750fba0ad426084a50cb21e3c8ce809102662fdc01a8931115a166c0e644a58dae1f7415a84c1000608bc301894f09be135c498805512ca00e48ae841b09423b621bfc02f057b001c069413f817e08740178007027e1564275413f817e0874017800709d61b5405f821d053a00bc2b482bd12360dfc29087a10f461e9437f8759094a04fc49744a58e1e0ad40b3853909820f3c3bc860102621e7c252894d09ae258a300c03500721f6c0ce8019004a2034139c2730221148626683d3129a135c33f896286ff0a7429c84c10a4211e423f8959129a0e2426f8963125e1e6c3d1875906fd0af615a84c10f0e0af43d284850912120438787f9121e0a2c26f81a51212009409987ca853b02fc01784c1103a0a740bc88330c0215642b488311042121415e4601817e0a74017821d000e13ae0d3828b01a50af613a87870c02) (q (ReplayFast.packedGroup 6 0x19a4028866f0ade21c41f287a08dfb17743a7449d85120a34434828f0fd20a0c4368051000e1bf424e810310fe1d640bc862f1115127633480510dfa19bc146828f05060a24434865f005e06b427687e910da0c44180850b0a0620dc445888101be0b5c43886d3106e21e400c81690006121c00f83c90ade1f04631805d0112053c0f68c210e3616a43a187b3093a0dba37ec28f05060a34028828910d219a432f802f035a13b400c87e910da000c18883010c4e1bf4285888b106e21c416c80df003e1f0405a805d0112053c0f6871b0b521ecc8d046fd8aa6191232fc02f035a154c5d4865e8cd3001c14482628cbf1fa4436802f000e06b42868509111603fc382887f084318bc0bccfbd1f3e08bc7e84051805e001c1468283051e19ac32f80510f4e05e443687e9084213440d6850d0a1203fc41b870510fe18bc3008fbc89a30f7c3e0847d803e21c2210c28d051e05e43f487a700a21a5432f866b005e0a0c23e81ad078a0f7c210848710e111f63f4886d000e143428480ff0e0a21fc3178e2c884305e414687c1051e1fa4028869504ce0c2418883dd07b622141058527046f21d444287c10006153c02b88650b4600ec2c08e0282f31e9c02886950cbe19a433585fd005e001c146828905060a3c133830102f21efc1e2853107be0f7426887fd046e11f43dc80ff01ae1084234832b02bd15163fe87c911da23fc10384870abe392c0ba88930a4f1514079447d862e0374400847111da23fc19b855f0a4d08de1ef87fd062e0f6c19883dd0a62001c1a381030dfa1ee4115870502c201fc40088f711fe22cc23e85ad046d2006128824d1cc11efe0178007035a143428480ff0f7e1fdc3f2880501ca1a8a3dfc02f035a142428687050d461e043dcc7b91c511a8e351871f0f73387c0c88e208d4701a43518f910e1f06647d446a3831e1a8a0bcc02f000e233c3fa870f035a143428480ff0e2a237c3178faf1f3e05e4716470f87be0f743fe88d10e1e23923d3c0510d2a197c334866b051a0a0c147888b0f4e00bc2a98007035a141428685091022241407f84030e0a25743dc867b123e008c18b824f1c591ee6286886306220c041d883b303da02d446687df02fe017c00e8e0c8f4f0a0c14686690cbe1a54028888b07be0f7426887fd123e25bc482870f8abe1c7a37ece511c861a8412788ec89a301441ed83df078a0a3c26887fa846f1ff408886fd0e0247143c282370e1e23b46b788fe8e1f1ff438f879503221f2c45a8c8105aa150a351c197049e428a034c9bf031e066485b4051800e0a24147830906221c3c03487b70ffe0f3426887fb0d461fb40e4805101a51e8e01087f88d470a3c034870f0f6e0a343f482890fea0a0c3fb86950cbe19a40ba83450ff200843dc87be89a30a3c14687e905121fd414187f70bfa001c268861501ad13463db820702d6099c1848311101e1b5415b84d10b061fb40e581c90af600d435187a30f4e1b9c8cc809905aa01748f787f08b070dac001854f036605d401d858300ae169475e47f391e6088c46c4069835601a23f1c1911c891e8600f87c08f3739941a78e668f2b064472b834f1cb11a8672489c51c8d0c5e3cd8e4480d305a438786950cbe19a433585fd000e0a341448283051e099c18483110602035c2108615062e01a43fe86a111da234448e87cb0daa081c3d082308d431ff400380d7068a154c2a787f30d421a3c3f1829f0f2a064471d46a1805e06b42028553000e153c1c4850702061c143448e2f1c4e470470e406990da21a443888890f82121c15b801f02221bf48e28068862f001c06b8421068a17f42a983c50a6211a408186a1039601bc5f88705062e1e943fe887910e20ce443f47fd803a008c3e547a59c5e0a9470e46a1868a1a843fe88d117a61e923fec3450ffa23b444a89130f9605d4071801d1c3d1ff6243802302221bf48e287a50eae05d415982368f4b008c7248e590322149a350c3450d411c3e34a865f0cd2001c146828905060a3c184831101ae034c210842f0c2a0d143fe88010a620f941f187a48d4321a443887590e1e1a823d2c3450a9e167c0e587a50aa6153c347802f096d20062a9854f016e012c34487a48ffb1fdc3fa87e9068a1fe411187f38f7e16dc3cd47a58f4a233c43488d100461e543cd87e30322093c74647e38542398a3d2c7a510da21c411187dd8b6e3994733834f1cd516de2db835306ae43a23dfce4520d60d4c83747b99ca2093c72147a58f4a1e040118223112a05d44df47a58f2a05d444987a184461e6e72a81911cd51e5655b8e448f23219c0ba888c8f0f0ce4020478190da008c476475990da038c43f4757913a0ce4451470f8eae0ce443c870f11391d5e43f88a30e1f008c0ba8e1e862f11bc38286a1062d1c1638288f701be2152382c0e101c62112350cfc11f960d5c712431788de0c5c43889130cf63e5c0c78e248d2f2084414833910491a56146828f005919fe03b91ee8cfb21b43118c3b11f519ee7d28faf087a3e9a312c7e902fe1fc2311c8930096207a30fc17514a1180e58a84cb160d180614c8501053e0a842ffc14b15a21b2a2cdc6d9041246e2290c4fb0a022572215c60304ea19521c2c3850a0a10aa1c2c553000e055429083430b360e14283815308060914300824d11ee23ec2ff902b095245122ffc43f0bfd) (ReplayFast.packedGroup 6 0xcc420f88ff0eb2394c47b8a45094a17ba095c171021212740178007051a0a24141828f04ce0c442ac866d0cc606b40b7862509ae00b405b82b70fee233c476848701a6044409587010c461c8c0ba8201033d0ade15b83a31c591c8610482011151135e0b88051051a0a24141828f09ae233c345c02d0459135e0b78109005e19b40d6866302e20a34141828f062200b426b467d917624f42d689428c4b001c07f850b0205135e00380b51caa2004710815301fd05be084802f0cda06b43318171093a0144001828d05120a0c147802702de395411688cf0f4220048f78b9b1c4105be147828d004e0424017866d035a198c0b88553000e000c2a7828302de020c28581530a0e0d0c20186910f4a0adc47988ed11ee1e1c47d42b790020954738416f893a0a0c8f7816f050612748f782b7051e0a340cd80270ab205c4028828904ce0c2418883cd09ae233c45980631c32382c1178e0e89af081c3d0817f116a121c08880f30e0200d439181c90f22067a15bc8f302fe22ea0cdc6250fed05c6084849d005e0a3c33481ad02e2066c124c7a30f6d066e084802f0cd206b40b887fd093905c61888109003202d4001854f051a0a0c147830102e2171c0cd87f70d16135a0cdc3110212006405a81710b8e1e9c24e8209016e0924028802f0aa6001c2a7828d0506099c18481690336141c03984030d221aec15582b70cfa24ec4a988c312ce16bc2c7467d985a063c61742b7806a241445989030cfa0b74607419b8b8e000c2a783110602135a0b8c249093a0a34141828f02e201a40cd82230f01066e11187f682f31ecc38d877a82e313b41888109003202d402e8249093a01440178003051a0a0c147826706120c042ac81790fee1ffc40588110da60b6434580890fca07b40b285a90bae1afc0e5880f0fda0adc0ba820102e246e439087a91842066c3678255029d1a2e2a980070a9e142c28380730806201c3128691185905e633183110212006405a8249093a01441468283051e05a401181790f021a2c07180df1226142c423468b923e0b64369834509da154c00380030d16022445a850b02a6141c0bf8913080619ea345c05d005e001c001826706120c4418081ed00e6175c34586bf0396053c48e889518420adc10091b882f3001c47f87a70206255c07181790c5e25ba124c49d05120a3c12447a78006153c18883010a16135e2de81ed0111042624e8289051e042426b82498fea008c4684109851e0a34016853f093a01440178289021223641a288d104920f941f188e50ade0cc446a855f1cf23a041938bd306c2236c61b88e084930a3c144828d005a04243fa88d1090e236414188cf0a7e0f1424e805104ce0c4418087c70f42081c8f781ed00ba16a436f809b0cde0c5c37786f30c4e1ea437f810f04921b3c47547a18f8e236400188b1010a05fc0318e0c8e670c4418091ef03da01742d48ae689af135c1478283051a127432f86df0dfb088c03446df8bba15ba26bc28f05060a3424e865f06220c040f684d70dbe1bec37e87330fe21fe42d7802110160f943db473380461ff445a83e50b5e246237ec7ff0046243237dd0dd0332418a36fc28f051a1274188830103da0a0c32f84d7000615bc1a283e50ffa02143ff87f10f6e018c0bd465f8f021fda26bc62502fe008c45a419383be22ca084c4d7093a0a0c18883010212064c466852703d9150e47f8bdb0f91135e028822d093a05fc1418109120908b632f8e548327241411183168213014424e85530006153c141828f04ce0c2418883010a86145c18b865f0322064c63e8e4f045a04243ac85bd0bb20f941f086df03960cc402b86a11c8e135c6fb41098b5207b40ef87f1116609340b886ff0211197e72f822f1c85150e3698051093a0a0c147826706220c042ac852703da1d642a188bb11e61ffc16a81fb02fe05a472a8e5f045a1cca2a1c6d3093a01440178283051e0c242d885ab0fe222cc46382d907ca17843e288b50d7e121c46582b70a85149e2a785dd0b791276028828d05120a3c188830110d2127429387bf0cde197c43c86fb0dfa00b40f68867111616c43acce4d0f4e39ba37dc28d0cbe01443df849d051e0a244348283005e099c18881ad09da1fa4436802d10e21d64243850b0222222c41b87a10df60b6406f89c7184201740a7465f8f7e149c144828d10d20144141828f0df2197a3dfc49d05120a34434805105060a3c246802d0eb11be629f83dd0ade19ba293c49d05120a34434828f0fd20144141826706120c4433286f90cbe0f7c1ee83db078a009c3e08871110a08dc243820b0a4d1be6147828d005a1be43328663093a0a24146886900a200bc0038283051e0c443ac80d701a61efc0d680b708ae0134404c33108611efe445851710f2153c1f283e3110a16f4198834510e216ac350879b0f4f08bc74746f9851a21e4332849d051221a4028802f000e0a0c14783110602009c06b87590df21e8428581ad07c221d4198843107ea0d8444047a18f82009c43c87e910da001c00180ff106e020c06f80611c111d663f4800702061d643a7ce1f1c4608bc715449d851a0a3c1448869050612743a786630f411be644287c110f2000c2a7888b0b7a16ac0f68867010a018c37c8f348f431fa4268886d068a21c400f87c107c60cc411185b68e9f0a3414787e9093a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea436586810561135616181cf0592135227bc4f909af2ce426ac0eb096b123c06d44578ab214dc31382c705860b4c59f85a917461adc33c91df0d92123c3d78a9113d510d629b8627058e0b0c1698b3101c62cfc24281cf0cbe0b2451e8167111e224418585ed0bde16a4356859719ca2ccc2fc83cf23fa13cc158c4b51675038e32f82c705862cc41648a3d02ce223c448830906160ac42f685ef0d62165c5a08677066619c45998475091a27ac6728639079e2ce459784f904da038c5fa42b18616073c32f82c705862cc444788910ad22b545a084350aae16342f585b50aee2cd422b82b10d66199c0d64457858e0b0c0e786610cb606b437284e516760d845994435858e0b0c0e78b410ad22b5432f8b31059228f40b3860d0562189c3308637035a2ce427284e109b611e41fccb33166e2cec1e784f685630b1c16182c9147a059c18482a924b619cc2018b3908ea12444f584f9166e008c13b8a73022200d437f84d70ee5073e16382c316620b2451e82a90616073c59983f90c4a0ac21fcc52f0a5a0b1c161830908fe121423c8b37167e2ce430a854508ae2022158c3cf07f213b40b384c70a560174375831d14fa141c2868b3b06c22cd20e7c2c3058e0b2451e83f909da2cc40b382a90616073c4d2843514fa0b4426a87b50a32197c29583c907aa2cd459e85050b2e2d0459d85eb0d020ac232fc2c3058e18963698b408a3314bc27682c705860c2423f848508f22cdc59f8b390a8a140c3138b3b16821a0436544d585520c2c38886eb02620c7401a805d016510d61fc81670a1a142c5a08b3516721b4c54484d4839f0b0c16382c9147a0fe459882a9025e0f5c51e84ed02ce1c1c38881cf0f5210d453e8061166a14245a08b390da611e4295443589da141c2868b3b16822cd41698662839f1c1c3b58c210f521c4451e83f909da059c0e78b39063a29f4283850d16762d0459a86d305a61a0436583cd095e10d429543f98246049c53e85071675073e276850b0a0629f40e7831d85a205320b8c12d058e0b0c1648a3d02460aa418e412d858e0b0c240812d166a0b441648a3d0246223c448830b0982146426784d309922cdc5998b3b0a0a0e240d68b39092627ac59880e104f6052c38b86ff02e2006400f89a5016e010c00583f9096a1a14341855689030b1c16182d1059228f4091848109a62ccc1f183e107b62cc44d28b3d166a156c030814d0e321e1438485ab1681120616382c3059228f41e286d702ce18948ce877106bb1214598435582461b5c0b382a9166e12041aa412d858e0b0c16882c9147a048c36b8167025a2ce41ae865f0e0e46743d48c21029a199459b84810ee20f245984665858e0b0c168838916762d04331c681074a1b321aec2c3058e04b459c82c9147a133c1ae848b166d197e16182c7059228f4312c123055204ba096c2c705860b441648a3d02461b5c0b382a9061604b4375862509aa2cc2312c30b05520b0c16382c9147a048c168812d0e2e1da423d84cf166e0d7424989eb1662038419c84470c522d021aec2c705860b2451e84c91676130431281ac825b11ec0a6814b00ba018407089a513d602cc05a8025006a006456a8b310ac20f2419c835d0e9646740964625858e0b0c16882c9147a048c154830b0a062ce45a0847b0c52189436787ad0f66467438d814d00ba01844d280b3006a04b2312c2c705860b2451e81230dae059c154830b0b5216ac59e85eb0b2e2ccc26983c706a9188e31486ca8a8b185433945358246049c53e8b3b0a0e057a26bc2c705860f141e783d516662cf4272859723c60e5a263c3cf0ee246740988035007202cc4d2414982923a840e08fe082130c2408444a5894a131c52c84c314b5131e26284cb14d1129626784d30992307a215c4810855127627f8c1482430a3c24a812088bf131c3a687aa81e303c400544218062363c162805488071254147867287a318bc36543a387a217421c9c3d90a690926124908d03823ada124c1bd03763bda0cec3db072505c6070810e82130c2c0d2405187be067200ec28d05120a0c14780070aa6014424e810902e214c429785050a1a142431284030492197c2a98645003a1c143f280e5100900761d1845f003a1fd440884211009117e3ef87d308421f1a1d1c019005e0c4433f80b506560e8c0c7817f1f3e233431788c0874719ec7c88fa11f5a08bc46f424982e2014414181090aa61424322828f0c4a14341468289005a092415b822d0e2a3882124c7f7119e1c143a7417185120a0c0b888cf051e1fdc084849d005e001c146826706120c440168263035a0f141ef83dd0ade15120b8c109093a0144017828d05120a0c1478669035a0f141ef83dd07b61be4016856f066205bc0b887c711ca09242af88d08493081c72d873302fe22c20b8c317005e001c116824d01ae1ee4218845f020505be3fe82488257200418b4109893a00bc0038283051e04240b8812b02de1a5418b83a3035a1994246880102061ee21d1c1710256127434a831702de01441448283051e18943dc8345049a08b472c87f517a6037c285884082df05c4028828d05120a0c14788cf0d160a3c146802d02dd067e2a785bc82df0a0c4798289119e04ac0b88109093a01440178007051e0c4428b83170322035c13181ad0c4a0d144768e490d42157c5da82a10672) (ReplayFast.packedGroup 6 0x19c59b83e316660c9c1f28b3d0db20b2451e807b099e14c41e2853902ce022c29587730e221d9c3b7840d16760fa425b408b858e0b0c0288039134a0f7c096403985860b1c59882ff05520b2416182c700a2019c0458a3d00f62cdc26780390a6a04bc385876701e22cd41ed8b33064e1034250836881e30b0c16380f080730bfc15482c905860b1c0288067011628f402e8039025b03c459a40ef8416156c8cd403987b60f745998b3d007218d4099408b947a01ec59b84cf0a620f1429c81671122036c0458b3d0db214ac388812f0ede048c59d8a7d02ba03bc07b91f08117022c51e8b37099e0f141f08b311666016c193803922ba0cd4655407b966e11fc598406780a20b2416382c3147a059c1548067167a0f941f08b31134a2ccc03d8523090a11e459f8b390c2a0ef40b68b2f15aa0b34103826b156501ee16482c7058628f40288067167a0f8459984d307ba2cd41f289a5078a059c15481330e1a1c44373807b0a5603c627e8b4080f70b2416382c3147a01440338b3d07c22ccc1f289a500722cc41e286d705f62cfc04e861502da008456a4067858e0b0c0338b3b059228f43b782c70586019c59d805100f60f6c59a84f116620b2451e84c90db214fc1e2816706121c1c8ce87a90ee2121459f85450c4e089c5a040e381ee057203dc2c705862ccc5a082c705860b2451e80671676014429f830905a61a04279807b167e151431386cb245a1eb203dc4f3058e0b0c1648a3d0db2014418482ff090229f4279868105a613241e281670ede04b48ce86cb0ee2189c3158489165e27ac07a825e80cf014429f853905920b1c1618a3d00f62cfc07886790d5a1aa45a082d300ce2ccc26980e316720fd4404412d89a60f140b387b306ba1de2033c3c507c60f6c4d28b31166a082c2ad84fd00cd03c602885310a7212ea071c47b0db201441e2853905920b1c1618a3d02ce0b4c078855b166101ee02885310a7212ec18480510a7e151416382c3111e2244096405185860b1c44782c9147a2244184830b00a21304288851b099e134c2648b3716662cec5a082d300f62cfc2488615035a151433b85050c4e156459a80e3167a16ac8d087b10f0a17342bd86e5025b1a148d940e38b2e17ac25e86e480f70b1c1618b4105a60b2451e805109922cec2678b3707122ce42698b330a3a144426082a906160bfc096862914fa141c0d6849313d604c459e85972256038c2ac86790b1601ea098c27b16622ce431482d30ab60ba41a6878d041607fc3d489a51646468403991da81c7165c372830d0719014616382c316820b1c1618051167a073c5988131035a05c42488b3f0ab6038a0b8c1cf026206b423a82c705862cc40288b3d07aa197c1648a3d05520c2c17f819d167e156c0b881f109f212d459c41f18af6059c18582ff0ef20d541ad8789134a17343be85a90b562c8c2a381f0833b11d40b3848d092a2ce44f584f90ee614ac8ae86ff0e2200d4097812314fa057406e810b0032007c05b89a48263197c16382c316620b2451e82a90616139427084db16662cdc59d847f026105c616382c3166212140e7865f059228f4154830b02e206b427284db166604c459d4171858e0b0c1698b31090a014459e83d50cbe0b2451e816705520c2c17f853701e22ce424789eb02e213f42808b3514fa03f4597862b069a01ec10581ff0f1e2694591919d00ee14d4097417184f6059c3b981fd22ba1bfc10580350222269400c80b681e313e431487790f661e5c36586530cf217f435b40e3858e0b0c5988051167a0f540e784e101d606b459c849309f218a427a89ea80a30b1c1618b41058e0b0c0718b3f039e0c2c1698435035a0d6459985970bde17ac2ac85a900a203ac2498b3913d613e431491a124da01ea028c30b058e0b0c1ac8b330b2e17ac2d485ef0ab2073c21a81ad05620b4c59880e3167e121432f82c9147a059c447889106120bfc0b88b39092e13e431491fd23420f241eb87af166a26948ec865704de09e45978ad5004a014405a825f006203c20b8c2c705862cdc2cb82d3059228f4154848f13d606743158b2f01fa29f4091850102e21c4c0a68019003e017463189a4833b0b4c03d878d0f1e1ea48ce86cf01222cd401a819c86b3073c21a81ad058e0b0c16484f7058e0b0c59883cf039e0b4c0718b3f090a197c1648a3d02ce1d0c3d483590b524684314862b16722cbc075835501fa29f21acc4c705920b1c1618a3d02ce073c32f8b3101c62cfc24283cf0e861ea421a81ad05a60c2c2f6855906b2115c8d04359858e0b0c1648a3d02ce197c5988485079e1dcc3a6830b055204c436084f509aa27ac59c8493166e0c9c1ac833906d1131e16482c7058628f40b381cf0cbe2cc40718b3f090a0f3c3a187a9086a06b416986cb08af18a426b4131879e059c093836109e6131c59a852b00ba1c44375831d026229f401c8075134910d616382c305a62cc40718b3f090a197c1648a3d02ce0c2c27286b509b62ccc2f58b3b079e16a434083f989e648d2158c2c705862cc40718b3f090a073c1648a3d02ce189c15881ad09ca138426d83f88563038c0e782c3086a0ac422b8acf0be203ac31e42b18a6e189c16382c305a62cc40718b3f090a073c32f82c9147a059c4478891061617ac35685970b1a2ccc2ab83cf0bf2135459c84f90e86)) (q (ReplayFast.packedGroup 6 0x153c01f864f0d7900fe2fe801d06ee0a6c35285db052e0964090803f095e0db4445887b10e2129443a44af92ce24a44a38917094b1b4c03d43c786fe13b42fe862706ee0a6c2a98289188a165c352838f0c8a140c1e3836d12ce24a44a38859122e1b4c0b2807a86db30c4617817506da22521e3c88b10f621c443c84c3110220dc43a847f078e1a0421b449f800e036416480030bda179c2cb89851831120e47588d9108222c40b6c2db02d911760ba827286ef08740d342978bde1ac40a342898a9e184c2f3427384821a841ab83512115095e24182728483391c83f819720b108d619384cb012508c66fb8e01032237e20fec6d3093d073e23f848713c9067630a869882c712541478674824f0a340d3407b879e132c03d40dba0b2417c1a7905a811f022c37d8e5c8117063c0c88e8880b7022c02d85f7011e0c2c18880db0cee14dc22e86be81b7016c04586a5097a179a047c05b011612f42f6405b81160a5c02d85f10666023c18482c90a7a19da047c333052e1aec27084e901b5016e02d845d0bde0c2c35c405b852e022c31385fd0cba18540b181fd0aae07dc18582190426087c2c6852d0bce0ddc36885a90b6a016c04786d3039e049c5928b33147e2b5c5ad82dd02ce0ad413891f4824f12943138127094a296c5e28b09046a26da093c19d0da60b4c34086cf0f5a1ea48ce8127146e095c524419d9606295c5e0827105a606720e7c05b094a189c12081cf06c213cc36982d30d0246843d687a9233a049c11882571495049e15681270d3d073e0e782d30da60a2436741cf9376298c5e48b0d0076073a144c7b10dce1ea41e384af04ae28ec4d1828915c512be1e38a4d135e2e34144c03d00c6026212bc7ef1825090636986270482290459d8add16de059c16984fd175e304a120c627048218ec27982d323421ebc3988361166a2b645938b4704e205fc1118256848313cc1698681048246843d6876d095e0d845b683eb16d509062798681024e28f451a898902d614a2118ca3b06c228e2047c4a5011e2c2c5308289178d023e04782410a3e08c41b08a71039e2c7a28fc1af171d0a264dc8b69046b09c40ba823484832e0c1b08b728463299458981cf84e2187a045c08b0cea19c429b860d0aae16342f785e7061615dc29a408b86220c24133828f05120a3414185ef0bda16342cb85990b52155c306866f0a6e11d424684910d760cd433c85fb0d0614e404581cf04622bbc5df8bc717ae2eec5e68bd1055a0b3410083cf098a0c9c27783eb1b521d12118c51f04622f8c5f28bed17ce09045f5451f96162c7c58c8b01163a09061e78327048108c610081750446352411841cf82d2281c4ff89e902ea088c6a3408b8a8e073c28f808b0b1e18bc4f08dec8b1f05a44f18a01140a05d41f58d5481170acc27c808b040214a636982d30b86304a045c6d305a61b343d987b5233207e404584c3898613142658b1689872c242618b0481171b4c3bc808b079e2c0c29d8ae08a3f13e436982d30d9a1ecc28f858f15da2bac26283cf0ef1147e0b4851f0a5227d44fc89fb064e16522c7c20109f20b4c1fcc6cd0f6a1b4c1569198839f1b4c1fc8201039e2f3c5e189fd09e613141e7816905a60ab43a243f98da62bcc583860313ce2c6c16c83cf02d20fe20e7c20102ea163c5f48a0305a613cc0b481ce8b1f088c8349075239a41b22a3c6d30a8e2f7c5de8a0b15f205a410081750461151e36984f90a8e2edc57489f705b20ab41008169093d151e2c78af115ee151c57d458f856608040ba85f50b262f742c78a088beb2f84506858f82d2163a2c9c4f907d6355416981ce8a7314e42c945cd804604422c9cb4d16822e0c5be8b6916b22de411183eb064e43aa29cc53916862d445988b530a8e2d5229cc6d30a7227c45ba8adb16be2dec59c81690046132c1e784f3191609ca29cc6d309f2164c1e78539079e1b4c19384cb0b2a27b45a5816923a5165627c86d305b218bc6da91fc8b272d745b08b451666151e1f5862f0446443229ccb4913de2ddc16c862f02d213148fe45358d761af43068ce48a5b13942c986bc8a570a2430b823a8a470b7c365451d891a2e8a28dc5310a7e11aa28cc5590c8e064433781a915f913de28285070111089e101822685db0d1c176834489eb044c07f442d876210b2240c3df090113c62bb84670b8a084c55a44d78366479a26acc63016a13261f185a2898f005c81844c18a7e472a1fbc251184d0a9e155822307ee1cd415344b58a0a0f6c0d644978a120baa22dc45b068d109e73f80171cf508e62f9866b084e08e2242c6e923c5120603b86f488af083c8f681a4886b09f412e840d85fe08ea1e8c57708ce184c2ef912a87270cc48f183db05e50d761ae834f1ced0d7671b902286b720b406b435986160c4411d4355a11208bc8a1434da4e2035219fc48f01a90c362fa833e85f713e431142b189f20f42154cc210295097e10e827f028d067627986d302ce0abc0ce422797ee00dc2ca41fd843a0f042b4816283e315dc2df41cf8da60aac0cec681093d05c664280210abe293a0b6c50100ca16c4569413385160692098c3cb235104be1e585af00fa464c1d4412d803e09b4243810e81e31c245098392811713f41e4877880f711fc19391d080cf0b2460b40518c2a19da01cc2c70586014401c89a51662) (ReplayFast.packedGroup 6 0xf2403c40e18a4225744a188cd123e25bc032812e812b14840b2854f0b8a0114093895d128623ac44588cd055609c40fd806504be304c8cc82fd18421d4c37b831d029e048c0708835102239b409080cd006a00644a880950fbe019c48f87931265097e6698cd519da05d48c2412782ca1b4c29187b30f521c6c093816d041322c4433838f04120804463829b111905b603285b1063a0a7c7ab412791b221e445d81fb182502ae0a191df008a00742a986450c4e19e412d80dd024e02ac0b2852104be0b4436982df0a461ecc3d4871b029e017427881ef093e120c164814703ee0e3c0b68c1310f10e3e609886685a323ac41a888b05a20aac164827108ce0a6c1c7844688cf250c0b2846712de166c610814f00ba01940f788cc84bf02ac0a191df003a19e412f88350592051c10a820f088f22bc21bc1af1199097e29085530c8a007412d80dd0c4e00bc16f85230f621ecc3c2871b029e01748fb849f0592051c12f852503ee086c29e81a90ab2196c35f857b0b9e1f64030893c8157477c0a18045003a154c32286270cf221544318813109e210416984f905921b2c0a387a9015620dc10a820f107606bc41f40ab83ee1b4c1698c1302d6159c05587bd043e2172093c5530c8a477c00e825b01ba189c33c812712ba218c4a1891f09f60b44091833908f2052c22387690e2d049e21b8515024e144442345158a222152093c4790a22213c1698339024e1b2a288c1230a8d10de288851509f213f421b89128a8f148416f85fe8a7314e445c445d910a2464454845d11c914f633e8b710b6216bc4b74437926e213c4a18479086d14d62ee85348a73219c458888d0f8a160c46545379eea3a5c1be8f628a6b00bc0f8846703d61414295c3af0359147e1be875f046213ce01087c289d3001c06a422789a6089a272c6d90dae25aa270c27309c206640c790c289c339e426cc7950d410b5616a82d91761133610485d4825f0ce409744c382ca05ac4c744af80be3dc2252c13b08661c1407287f6893f20d440d816d10490f1e10c85ec8783140403d437f810a057a1b8c4d90a0606b21b6c44104aa23da1abc4d90a0a12da17cc5750d4a17cc3444205840a0f542ea42979d2207047994257802a3e42120c3231f4e0c7c7d1832d1efd08ce018809f14d908b604189a70109067619185f919c9049e3d78769088d016e12b8a530999010603985ca807f00fc18f8283008a127c191837f024e0d5c02d836d008206b426d86af0d4e17bc618821f11c6220c453802b02ea0902020c36d007e0c7c141832306fe0d5c02d8127046600ac10f85ef0d4a010487682a1226101061b6837f024e00fc18f82330056087c2f786a506e2307414b832306ae08b4141849f008a15340ce82e105c617142828041118a238c441892b114e252442d896903f60acc13883cf099611fc2c3423386fe0db42fe803f063e0a0c191835700b6049c116832104660f041e382f90d410f1e276831f078e0a7c71a43c7863e0c840cc835310fa21dc6d08da300f50f0673c800d20fd0dc601f831f06460dfc1ab804500120a3c06b436d807e0c7c191837f06ae0024022833301ad0d5e30a84e108610a0e272836c80b70dfc093822d007e0c8418f8045093e0d5c1e3805b0cee0dc410f802b04e5016e147828300b50dc61bf85ef0d5e06b435286b10bda00fc022822d024e127c1e383230a9a19d41b8838f0b8a1414617892b064e25221b8c127007e0114191855106e206743229095214a140c25383c0893f08642cc85ee878f0d5c1e3817511ba0c9c46b43c791420c9c44d435790fa0c9c43b42f9863e0c841a9835720f5016e18f8321005a09cc02d886a833b0dfc1b882f9035a08b4022803f033a0f1c191804105de0f021e3c5510a9a1a4428285030b8a191433a83110bd90be6116837f008a00fc26d83c100821a9c355866f0946179a020c323063e0c84020419d86e208b401f837f0012011410985ed033a0be40d6419d80120f1c0b1819d01ad0f1e191831f0aa20c84322850309460f04020cc31069e01021e0c8e3044623f21b8c03f045a0c841bf8551046600b4015828f0666058c10f8c1d052e17bc17f86af0c8a06b42848465188a07541b883c7078241aa1e3c323063e0d3c0248fb1175a43aa1e0c321196a42ca1b8c31f21da00548374233863e0c843ee422d807e0dfc02288d3078e23bc111823306660f04016887300d2145c3f1822c846700fc1bf804511a60f1c47782230556185448881270bfa0c7c46988ef04d20c8c2a8854d10e601a424f85ef0b2e166435780e7112e06b40ba84ed20d2351c119906d1a92101c8da8370893f21cc109821f116e00ac0bf8e54878f00fc1bf804511a60aac14192730cee248416983c70432084c44b81af116d0f1e01f804511a6049c43982710c76245449084f90bfa189c2f785ed0b3216a444b91a102ea47e43d64127843a049a1bfc03f00120114131405b863e0c8413986a10fd60c7c19085b70046088c437403f807e0116161852a807f016c00e802f0aa6001c131867500a206b406b803f0a160114322403f803a001c131802f035a014406c84ed01ae19dc2fe849f23c600fc46d88eb11a22104369816500f60db446a403f805e06b400e8675059201441bf84ed0cee0f1c2848505007e0db62cb838c807f154c32282c9005e))) (q (q (ReplayFast.packedGroup 6 0x384314843681c306bc46440cf807e001c08281010502097418182cb08360374048812700f214840b28403086a094c29281a501c21b4c31488c9110e0a7c06740e182ca23344bb888b053e1b5c067c1fb0552304a048c12700f214840b2803f000e19e404880cf087a038420d8105020208f4140825d05fe0c0c0e98229086a090c292822a84a723ac31488e6845742d483681a51cd208ac0c7888a8487001c01f8079024e024406780e1020a08a421a81010502097417f855302ca148420d823d0606074c33c83ff0a4a0b3c06681a50486415c7eb822b024620d2121d24f02ca08ac41a888b0246063c719422b8c52232444388e703be075c2944229807e01e40b28521024e024406780e10836001c0808105047a0a0412e82ff0606074c2a785530d1210f435281cb03b2001c114830d220d08a600381bd061a41b20ecc8af0c5222aa0e9c54f0aa61a2421e80070cf2125420180450a8a1a941ff9107039641b485a81bd115e223444781df03ae14a40c240e1887a110c2a98007048a3ed40b683ff025e124400e830d0ce5033e048812700f200fc0708347019d05b6314862d120904be4bb862f1201033e1228553000e3ecc0978441094a241487c862907fe2404067816317f2100a070c091024e00fc2a980070a9e106c08281010502097434482ff06060d1c83580e1119a18a446484030d4a43f40e581bd11190386859802f0a9e077c0ee90ff1e9e17141db83af09c50246093803f0aa6153c070816d083623043448347216606bc0ef88a3012243fa0b6c24511ee0d1c097cfb304aa42ca070c95d024e01e401f800701c204bc0b3c117020104be23a82df0da605942a98007048a23dc3158959092212541ff8945100a244c8f180df1f623ed419384090696489c24e836481c3049c01f812f01c2106c12288f70c9a3c4c79d40e1825e257409380790a4200fc33c88c101c20b7c79d81df06de1ecc38d814f01ba095412940e180f2230401785530a9e019402f89370fa60f7c070412f868200bc01f8127025e06b44ae800307320224287841b03a6091447b862b12b20074339816d005e059c0d5838c82db154c2a786a50d11059e4898331124e0ca47d890b106da43aa097c95d0006153c48983410732020c1f183e50662249c2598957065216ac878412780f2148401f802f000e19e409390bd20ee04bc0828fbd0e0a059c0728243100a257429187af23b205b41a3910103b204f47ac8385035a08a449b83db002a0cc487a42298006153c1cc839f010644640fec3e50b79076601f8127201905b623a8493092a0d1c8f1891312b2440487a834f0cad059e01f8079024e04bc00381051f7a23dc2528553000e0d1c880843f221a0ffc8068123019a207a097c03f024e091483b800d0a4a39c2093c03f0aa6049c2a78691025e0e1414f8ffa825f00bc2aa800723e1049e03c8521007e154c2a78679025e1a24093890511ee148c3d787b30f6a1ea48ec871b0c02129406788cf05560b7c3698165053e1dec02e816704ce0a2c8f7919903b208220b3c0cf119e124c2a2890108f609d47f3822f0ca9049e2a785530d221264344840500f200fc0038679048a03740808281092609742a282cb053e14842a3814b12ba25dc38b847b024d0506114822b03f904be03c803f000e08f4082812f12ba039414e412f8c02037c072824d100a419406788df045e43942178015219501e642a867910c600fc0978245108a0b6415887b50c5e01e442886d30aa6153c344830f0e0a1f940678841055609a41118d99217a41dc8cc81f7036a062c41d8837053604cc012885d04161ef2097c07910a2218c42a84f9007e154c003854f0cf2037420d8105020220fc140849305ba1a2434885450932217c314847b05f61ebc093c76907e21112048c29b0b7d01e60a1800710aa11dc43186d309f200fc33c82d300f2217c31482fb0f5a1ebc3d9919d239e476437f842b1082024408087e5048a1c1413d810c81230b0c0178287019608ec40985fd0d4a059c15784cf0ef2024420983c5006a0dec1928397109501e6431800710aa00fc00e81270c5e01e44224127808a21040038553080a0ffc42a803f024e041442282231f7a443421f83472201049e003801d007e01e6122825d0836040417f8303107e100c35281cb035e20ea01fc0790286477c00e85530c8a00bc2aa8007007e0b8412d8101092a042428281ad07ba47c40038101092a0074028856f0a4a083c0d241098aa6153c348403f80f2477c0a1801d0aa6191401780070a9e00fc17f86a904b61a440808505092a0ccc0d683dd0ade044c08440ab800e098a01fd1df028601e401f8553005e000c2a78347015602041ef81270cba038607081ac824f01e4001834723be050c01f80ab01020f7c022802f000e1afc4e0850504c606b201fc02f03e20f7401f865b0bae1afa070c5050d2102ae0fa8078812b0cc4499891f12a201f619384e080f3154c2a7869123be050c02285530c8a189c001854f0cf202ac16582ff0606096417085c5011201e442a8863109e210441f84f90d9616c43d8878500fa20dc0fd852919d607746c0407d803a069c2ac856900fa217203cc54f0b8a00742908095034a069c00c85590ad214f407085230f5e1ec43d9874d0f0a1c6c03c88bb121a24f41ea814080f305b446088b508f2) (ReplayFast.packedGroup 6 0x14fc298803f005e154c003854f05c6096c07a842b0052481c23dc56f0cee1a44186c30d096d11ce2a7869a8857026c01f82e3019e14c401785550aa6001c001854f0b4610ac239808503da0c2c34486910d7e18548f84473807e0b8c421442b807e026c00e82e304b603d4014854f0b460974017855304de2b342b781a506161bb2137c0290a9e168c0018057035207ec0b7826e819f00741a3853f0a62154c001854f0b7e16f41d782e507320f6c1ef81eb03e6058402b85a3041e15bc01586750c8a03d40fd816f019e09be7258e01027e3a1a067c16f0a9e168c19880cf09b224620fdc3df005611ec3f440cf8006015c2af8895067a092204dc531007e153c04d85bf0b7a0ebc66d409b807e154c31e809b04ee04bc0fd84730cf209bc29e810f0ada0b943bb854f00561a442158493093e01c406789770b5625aa24fd0df21463a3424ec18f24c1124e0018053104a1f3c486893f127a227401b855b1e0909be2a9863d04ee04bc0fd8473068e0e641ed826f00ff01fc0f7426f8ad60cc409785530c7a09bc86f90cb21aa0d3c48f891905d316b445a426f866204bc2a9863d04de124c8429091069e077c45a426f8ad604bc2a9863d222a077c46688c11192231c45988b509f209bc123858b05d1124e2b583310006153c0c880710516069c10a80570b46120c1248c39226e07047794483915e22a42d6888c88e70d1c8a7847302da0e641ed83310ad644f461c915688e7438c856810f0ada455c0c8807082db000c042816c84ef0b8c933416d868e3de48a790e303ba0e8445d412f82da04bc4ac41fb87be094c29e81fb05160dea0fdc3e3066215ac1a381fb017e029c056818b225e452c7b88f0307421d6a0fdc56b0aa618f413b409b8aa618f41a3803f0a9e026c1f183df0ad60cc42de81fb005a094c29e80bf04ef222c443887f00e218a48ab425385ca490a05fc08f017e42820fdc531000e2d8c10d81a90206069c05387748137026c014856b035105b60b6895d0c5623da087c2e504a5026e016810f0136062e067896b0abe246a067c55d0ac2246204dc02d021e05bc2b685530c7a3a3404d8805102218a4406409b9c96396c0c583471d02154c31e8e8d0e3e0f1401f81fb12d625643ed890108860b8c12e809b0e66077406741fb9d1a07ec3ef86290fa507ee72d8e8d0e3e0f1401f81fb12ae23dc171824504ba0374399847303ba23020fdc3471d0214c41e2803f02da110c171847300ba057a087c56d0aa618f444588870f8221fc3f4807110e218a400f8e8c811739340458e5c813709dc103809b08e61bcc4ac86ff03f6043a23dc3db09a208da192c02306490aae40287f905561fb223bc7571129119e442858110c900f6208803d10310dd67b083751d29104623380370821119e3dd803b1045111e11187c8888b221443688690db2021a03ec3350f9a1f2c03e87d0886f138400a8272886b0d440c790ce885714c40178555000e070a209d14906a23a1a208c03d0f9903267678ebd031e380a01ec0c9007a1f0a1e4c39f1e0d0e3e3e1801f0fd90dee10d84ea86db206434b824885bb000c1f283dd010a0f84198854f068e154c4c282190bc608742f282d10dba0c3c19c889501ce243416e88b48673008427082730f2a08c40478e811d0e0df46b543258ac209cc18ec1bd1d0d0c3e43f886510f20aac43842fd842607b217dc28b005206a216ec03b00c60b4e3af8e9485a31f4c3e187cf0f960aae19c8248854f0b3415342a98ac2437a13ac54f07be312c2e04271848e2a62131c3af0006153c04283e50b81097e1d7800303ce02a40424253841e07b2121c243107e018c3de424380ca01843e24229803a08a2115c3e5003a1b746148376845315a41bb4209800602041ef808883f711ec23c891a83b319ec0ec90d5087e43620ecc441088643320b1c00303da07bc1088082824f1ee40b1812683a7129438287e482c7063c38741278f723e440cb8f9a815702ac0cb81991e4d03860ee81e121b902ae798818f1e85024605580911e7502ae0ee81e1217102460ef8f5680f33dfc1278f8c807f154c2a7803f024e0244055895d00f2091447b862b12b2038446f8141808a1a22070c24511ee09441278f910aa6001c2a7822f1f5a0c347d380e124b21a1a070c6a5002e3eaa03cc0790156257416f80910a4200fc2a9854f0cf2037420d88c10d120a7c0d7814b11461c6c14d87b312ae16b436640cf919a18a446440ab824e00fc067824502da04bc04885530a9e1a2402280ab120a088c47540ab824e00fc067824502da04bc2a785530d220d1c3448045003a024403c852102ca001c33c86d305be18bc467829f01c205042fe86a50c2a0ffc47a80ab0cea2fec09081d30d9a16a40f7816300ba07dc107814d10da308460941d388ee1eb43d991cf0e36052c220844308220054844416383de00bc00188ed00f623c425a8d4f010600942b74141803a001c131867281c309142a788b3035e224c14d85bf11fe07fc2d681411855033e048812700f2148401f8553000e153c33c80dd08360414080828104ba1a2416582ff0606033c35281cb01c2058c22380450da615640b2829f02961c64610871b0dce1e143d986cd03a6082444681a5004a15a400c88b50f8a231c102820307ae070404e41d38b5206bc2d885ad113a352c45440e183b2)) (q (ReplayFast.packedGroup 6 0x3548ff4037807e00bc2a980070a9e0d3401b80c70d1d00de01f850b005e001c15e8155069a122c0d68029082200dc168804505860f0c2b8823b0af60c040af8171025a05bc0c582310376392a0b8c00307ba176417e808482ab0af400380d5028503ce00e848d062619da01bc155006e00a4168803f0a1600bc0038893112a1f0c1c7826d090e0f5c0b882bd08222194103834d01e6122c01e81ad07c205842b783be82e300a4003817110ca104406941718af61f0c44a83d7090e09b41c7803f005e001c103834d01e60444245803d0e0206b43c283e1190a22a20aac0070406034a01bc02902aa0b4433c87f70ff21edc3f080370fda07342bd82030fea09a415a817103920c2435681a5101e0b343f486d507a6081c92a417183ee085410682190fd2066c0b8880a8407073415f81c905f20d6201bc7f90f6e0f5c3f0802902aa00dc15e84110fd205bc1358202882300bc0038285033206941ac86190699080e63c82028573390c0dd8df884e309341278a9484070ae41018037013a37e41388dfa87ab24042b088ec825b00a42b581a910da21c43f487c100e2221400f8fb91cb639ac3c4824d0e0604b20b0c0290ad606a40e6816110e21fa443287c100e2205c00f80371c0105860e6856b005205bc3908317046205840c58e5b1d0e070445588951152224c1ea824f0e5e07048c243ad818e1a421bfc1ff04161f121b6c89d115216ac457430f839a3a5c15884251da1035630d80d4861b00ec3af80c885bb14cc01f42d585ca07b2168c0fd007d0aae00183e300a60e4213bc3ad0689094e2a7874702b906660d281a9043a15aa0b6c8f3116616c4482416b808a035a0b0c7e10fda00dc3db415582d605a43db40878db2173c5ed8785010e1f1a098c65d06b5026e0aa90e280c705bc3e0847d0fd100fe01f809b00c600bc0d68417005e00fc04d85530a9e2aba097c5b700d221c208ace79002a392a057c46710e9026e2a9854f0a0e1a4203fc49f22ad018e01780070006018c1ee83e107ca01fc04d80af061200740a182950d7e015c252803d235e00a41a38571061e05bc11840af80c60f9404d8029022a01fc1f083310a9e000c1ee8347007e0694097813105361aa402b8147015e129418782e50ffa00f406485c51bfa37fc3b28e04826304bc2a78531005e154c0038130825f026c03f854f0aa61a2401780070d7e0f0c067c2c901a5026e031811500fe0f841f283dd0a6200fc01780030136033c0a1829b0d7e0bfc164803d025e17740f6837e825f0f8400183e500ae0f741a3855306ee0ccc36e830f0c7a09dc0978f051c0e066476140cf8a9e14c40178553000e033c098c30d0d0d033e04d8063022a01fc1f283e1007e000c14d86a9019e015c25241158bbe084c16e40cf87c20f9414a803d0006015c2a783dd0aa6051c17182e50c8a171404285e9019e06242b4812f02da3b4c5ca8e98819f001c2b880450c2a036204dc07f00c60f941f083dd068e00bc2a9800306220c2400e82810516072c31e812f0ae2015c18781430d7e129401e8ec31da60644782407f80c6000c1ee83e50a6200fc2f185d900fe026c18081ed010a04540b0409b80c6178401f83dd07ca17640a186a500fe0ccc2a9863d04ee04bc1f080030536015c35685e30a9e051c1728691010a05b424c8e6d007a15f474c407f8286018c1f285d90bc60f74298803f000e000c03f830103da021402c407f80c6000c1f286ad0bc60f74298803f000e051c17182e5020602140ad40638a6200fc003809b003a018c03f856f06f6086c0d280a700b102be15587fe80ff050c01f809b019e018c12983df0a7a00741a3853f0aa619d433b864500fe1aa4171825b01ea051c5cb8217015e086c187808b811e022c83181972141018e01f853f0136007403185590aa619d432282e304b603d40038143008a014406b407f8a9e11cc1628b9080c700fc04d801d0a7e154c003854f00fe018c09882c50b42011435286730c8a0b8c90a825a858b154c2a7859d0d11018e03f83db06d600fc04d80cf003a0d1c00180630262014c0e182d10eee15bc29e808505890b462a9854f042a1a241638146858b3dc4913914a83870bfc55f413187b614c401f802f0aaa154c00380030a9e04c4042805903861a42098c03f0136033c00e853f0a6200bc2a980070a9e043c23d406380fe0f6c01f809b019e00741a3853f0aa6073416882c500c60b94087856f00560c3c33a86770c8a129412d836d01ea00dc0b788af115222742d58e8880c700fc1a3809b019e01fc1ed82c5039a0b44298802f00060214031803706da04e417f815e80c714f445788a31152227444a888d09f2082c3ab806302610b160e682c5021e14f477c82b108ed0b160e6856f00560c3c75d8e01031e3b3203fc03f0136033c00e853f0aa619e421586450cea19cc23982c5039a129401e841100fe0ac675f81bd1e0d01fe1a381cd007a104412485530c8a0f1403f84b5099e25bc4ab87d9123224b447f82d5105e1b4c27c816b08f20ac4269918c899f160449985ad117112d67858ecf1dba093c0c9407f83de01fc02e839f0f9e24f4491858117b510462a98645115e228c45488930c5e3c3c24185ab00fe227201ec411007a2262252c02f0aa6153c09c84938d521a22162c00300ae015416281cb042a15ba215c09b003a) (q (ReplayFast.packedGroup 6 0x22ec0bd80bf10ce15bc039819709b102fe0d49207003a15aa029c345038e014c05f835103be3cf205fc1df1e7d014e48c85af1219007e01b803f000e014c29f848b091a123c014801f031602fc0d941c783be38320d9c00303aa02040d483c7008201c40f081c4831700dc001801f03aa020401f8053091e00a424681b30ae2018c0e3818b03e507ee1a78191232d07ce0ee8e14838f00fc029848f005206cc031848d0ae2396c0c5c07100b7154c2a7829b0d11007e01f8053091e00a4297853f05d6123424581c7031608540d492071b0615ac180829b0bd60bf4465857b0f8a22d445f87f11162007c02d418b805215c403181150ae207cc10685ed00e3062c03841c7807e014c2478029091a06cc0fd8203038e07cc0c585b903ed080e01f8053091e00a40d98063091a15c4297853f05d604520fdc39903ef154c2a78689053616f20f9c8b51192158443341c790f2219c2dc8070836712340d492070a3a15ac18482948337077c7934053807e050c14d80530ad60b1c2b7821503961a941de801d011e071c0d9819a839f000c0ea81e1010207360ef8f48839320fc46387c5119a22d445c88bf0a021b6423f845e833700dc8f382e6813b0054858407f8a7a3d5c03ec29f1e41014e029821505f6069a029c1430536023c01a819b00fa027418081c30af61a9433b91b10056062c03f82e103de017402985430dfa145a03fc301006e01fa04ec07d0336050c14d80370eee027401580d0813b00dc0018081007e00bc284802b035a022c1ed809d015607843e2802111690276198811503160074028809d10ba1f64496891912de252c28084d90da611fc19b845e813b157c174891e80fb050c14d8037005e000c2a7807d012a07cc2df409581060edc295407d8b52066c0a1829b011e00d401b803f005e154c2a7867905960c040e185bf0b7a15ec352859d05c2142433b86910c7e00ac24d818b035a11a41e283f500fa025410381c90f621b9c3c2809d099a008448c41c986de1b2442f862b1089066e0a182c70536023c01a803709861f04442820b039208340e5857b0d4a16740cd88750b520e8c178878500ba47bc55a91b10889072644283d9041600dc41b867910ce017c04c86ef0f522e2c1b7888a838b3d0c0ef8f708337050c14d88850f8200dc41b808f006a00fc2bd81c50d4a066c433877703de0c0402e867700e22f6a0cdc8850f82017c5ed802b01e601c2068c003010607bc04580d1015601cc70581911c1905c67a98f31045e3dca0b7c54f0b7d0296052803e82830504020416b889e06b20a0c02b0ada000c04080d10282219c44285af10f105060c58072816700fc2a9854f0a061a1a047c1cd058a02cc14d82190c9620e415f854f0aa61a3c003808f007d04b6121884f0f9e017c45d4121835a03ac084c48f06b502ce0e684730a9e167c16381c906b200bc09c80b281a3090c0f088ba8167153c01f8553000e1a44047c0c701b101fe0018081005615bc33b80411716062c03981e1116222d43e280210a2d01ce0558e14808315bc01580410316023c85040418ade000c04088370f82219c03884ae806f00fc0398037021200bc0038533018e03dc1a64037816601cc084803705a200fc285802f0aa6001c2a780d1035a0f8c1f280ad066214cc02080c701ee1a240b5807e81a300fc03981090a1600bc299844d096d02ce2078036816306b424780b30162086c01640a9805e04e2052c48f09162fea039c03f0152123c246848b000e034401680730ad61ca2039c03701a2029401f80a9091e00b403a854f00e6171429f848b000e17b42f581a305f20d6a068c03700ea153c03985c5007e02a4285853f05d6123c246848b05a2001c03f821f0bda02fe0aa80d680ff154c31f854f0b8a0d142b5853d00fd02a601b807300ea0b4401f850b005e154c003854f035a0f8c1f280a90146029c13b8263066214f405f801d01e61294068814702a21a24090810b808a034a068c5530a9e124a05fc5530ad618fc03fc1a9017e222c436888700e218ac03f40c18ad6062c20984e0810f15ac0d480c900e23c0201bc2d1007e142c0178553006e03dc24781ad010e030413b863f08e1030601f803701ee0b72043c03f0a1600bc01b848f035a0f1407b82d10aa6001c001854f003a048400c822b0056050c022853302ba0174116827705fe0c0c172869107b60ebc23881a7018e156432d80d90d7e30642bd80350a86014c06087d9088e1f7c3e2837f0b5a364c04340c1812e2f6c3788919129624b43aa879e80a71f1c5ed88e4806f154c2a7803700a603440a0802900a605540d48063006e0b0416885530006478c0608301060608ec31f82f9094a070c02b912b02e221b4038871e8183478c014805302aa06a401b82c105a200fc285802f0aa6000c2a7813902ba057c3448691006a037402e812d035a11d425f80c10336035414d828906ae015a060c0630fd221c43e0810b07ae030404b412da3c600a40d4806302de07dc0cd8871039e04b20fbc00307c20a6c02b419b805206a40318171831604520b7c1a9062e39ac43880710ac61e6a0aacbd517dd04b60d487e910da221c038827b04e2396a06ac0030536165c02b4055805215ac1f381a903f6062c1374053807e001c06b85530a9e0eb201bc00701a6000c01b805300aa00bc00381430b3a) (ReplayFast.packedGroup 6 0x12a05bc8d90b6222c2052c1ed003e00dc01f80030a9e0294044802d09a90296003850901d6035a025c0a1061200bc35f806706220c040f68025050209fc01f805b077a007c01b8027016e165c2b6804b0a1202940d6404b80060204096853d01a2012c79a8f77045e21a205bc0a10622009413f8067007e0ef400f854f0b4615c42f640a983764612033c0a106220c040f68025050209fc184805b007e0ef400f8037005e153c01685710412050c35f80c70152168c1ee8063025a0344705886900ce219a054c59707b60502050c03f004a0ef400f8037005e0284181830b05ea097423280f908a606b405486bf028502a6181854f0bc6031c2d1813700520f6c0d4816302810286012801f007e00bc2a980070a9e02840a380bf0d121a4435f8121016e02a41a283db07ba168a05bc53f00b6007c01f802f000e000c1fa835b01b204e43bf8c08815314fc28d825908d10286012805b007e001c17f825b01f2033c0a1405b8aa6153c13e803d831608ea012c01f007e00bc0038003004a14240a6803d00ae0f7c0d6848b091e016c06b835b06b20a144e3405b807a00bc01f80250a12007c001814d00ae0f7c0d6848f0e56028424685530a9e016c0aa89b50b4632ca02dc025003e000c0a6803d00ae001c01f8509005e0f7c085404180ee07ba01ec03d00820d640e681ed17aa1032020c03f029a016c01783310aa6001c2a780d301b2123c21883f50d2100f602d802f007e00940a68509003e00dc0208019007a03840d6403d8a9e0f141ef83dd041200f42d1830f010e223440d87c5044e22e2043c1e103be3a4a020c05b029a00fc0128509005e007c01b80a9008203840d683df07ba0882020c509005e01041ee89b5035a12342b840418a12153c2d1856f01e602dc03883df007a010475d8ecd010e03060de9184816f00bc0d680b7091e0582054c05b000e02a409991af034902a60a6801f005e154c2a7830b043a168c376405b829a00bc00f854f0152016c0cd8199034a08a418581430b461afa03fc20f034a0c040f6405b81520534012801f007e00bc2a980070a9e016c1ee85a302e2068403f81c703d901fe01f80a9005e0094003801f029a016c1ef802907ba030400c8331006e000c0408113019a07d419b81c907be000c040854f07ba168c0da830f00fe017c0dd81c383ba418a02fc83b00be1f0a03fc30f00fe14dc0dd8898836b0f7c00180810122153c1ee85a3090607840e7807f045e1f1c46a803b05a505c6054802f007e0094003805b07be00a414581c3034d016e28481ad0916123c014821b00b61c9a054c03f004a1424017819b0152123433b81ad07ba15ba054c007005e00fc012819b036a053400f80370006153c2b881c5039a020405482c1059214e42d28d4b00e201040f08170839b0534012801f005e154c2a7853b03da168c0e3c2ff0dd9071601781c3861604e20dac50907be04260d6848b0211066e01783090271053601f80250a1200bc00383db035a122c247819b24e2066c003803f004a142401783db035a123c245804d06b600dc0018301062226340a6419b800e00fc0128509005e0f6c0e3414d807e14241ca40e18916123c2744025803e00dc01f802f0aa6001c001854f004a07bc0b1808305fe0c0434480bf0d221afc06381ad07120422063c3e5099103061608bb2816b077c7b1407f9e4e3ca403e84dd1e21019e048822f00cd01f60cd8f3480cf07347bb404b9e5202443c888b0804b000c01b8089007e00bc00380bf004a012c09683e518c6087c0d685ed09161234247857100b7068c1ad404b800600dc044804b068a02d2025c003006e022400f807d0096223441f88bb116613fc16b8165055a0a7c78b8f151996053411f81b50dc1012e14f81df1e2d00960128003006e022403f4025806e00fc09680c7004a0074246867705ce15bc10d8146804b031c017803f006e04b400f80070a9e15ac025821b0352069c012828500b61afc2d1806701a5016e01b803f003e04b4063804b043615ac0d38285000e06a401285530a9e1a3c02d80ad1865016e003838901ad012e2b58345009604b40018089005e001c2a7807101c2016c5d9835901fe00b44e3851b09aa080c16783c3116a219c2bf80c0818f154c2a780c703170b0c34440c7807e154c2a786890d22031c1648144817f00fc2a9854f017d03860708791044641ba0b8c171038a22c2085c6510359023e246848f0c7e03fc611405b916223640328840809f0cb47f1404b908a23cc03288b2803f023c00f804b000e013c02d810b172e46bc016410b811e007c02780ad007e00bc2a9854f091e06b405fc5030d21016e047801f009e02b4025803f005e001c02d856f0ad6009424681ad021602ca05ac6c7012222ea027c08f003e013c24080b50146012c01f8553000e153c05f87770602070c34486a50d2246c41c480d8817f013c00f8481016a023c051804b007e00bc2a980070a9e02fc14d80b30d0e06b41c4833e817f007c2a784b2816b07dc0f7404f811e007c0278331042e00dc2a781f318c602d40c580bf0ade0f7c1a285c1040622d4463886704e6157c27084350229080e0f0808b10f2019441b41f3811e007c0258037007e00bc00380030412022428481c7835a06ce245833e8317013c19882170a9e318c05a83df068a17043b08053116a))))) (q (q (q (ReplayFast.packedGroup 6 0xf740f8405f9e560a5c7968e0b06a2225202dc1d5006e00fc017854f00b6017c0d6806500cf0f742df40658a9e17041f2812c80bf14242e2405b83c20174012801f007e077402d85090a0626f403390e108c2005c04d405b83ba016c0f08025003e00dc01781ad05f243840de883b00be01941ef889c809702fc025406780b6077487090d3037a0e8444e405b83c2070a025c03700b6075401781ad0412009400f82f90096000c03383df07b6015c198808700be078415881bb0382429a043c1d500fa026404381bb11320de41ba40999eea04fc187406780ce00dc02d81d5005e06b41048025003e0be4025803f08660d1406c809901a6160406381d5025a01941f1884a813300fc2198037003e0094025805b005e06b417c806701b2075404c812d03c20f8c491858103ba438204cc03f086600dc00f80250096016c01781ad05f2019c06c81d5041202641f189230b023d140ef8f748133012c01b805b03aa00bc0d6820900fa00fc012801f05f2019c21980d9035607fc2e38091078a0f9c3e782ab072200d404c86f70f1203840d482fb0052069c08980cb05ea1fca070c90d0ab206f410240d9868a0754104883b112a227403285af1eea3da406c83e30f8603847b191e3083a10141f78f6c81c30d441a780f081b30cc444c83731ec5019e01b805b03aa00bc0d68209004a007c17c804b0312000c06c80e107ba0f941988345025a015c03e80671132227429b81df02f5019e06789230f9e019c29b40e183aa08240c4800310ba22a449680e107be0cc402b87d900ce00ec15840e1927a019403e8345019d03660ea8209072a0f841f1893d11520d1409680c7819e01f202dc0bf003e016c446804b004a00dc01781ad05f2082406383e307ca0f7c06ac8b9118e22ec1a2858101a7034c1d083a52299034e0678f32818f082444680c7072a22ec0968345019e3cd41cf8f2c819f033c0de8f66819f06f41cf8f74818f1f1444681890006015c45c803b05620cc4033c03b0ebe3a545ca8ece80b7012c0128037007e00bc2a980030a9e07bc107807f03da0c0434481a7017e1a940d68277014e00a40418b0f2315012e01b803f005e000c2a7804b0a1206b406383df07ba16fc10791ef08ae069c012803f093600a449a918a809700dc01780cd0a9e16f42e2802f0006031c29391ef06ed00f60b281690fc9009602d8067009600fc247803d004a00bc2a781430d7e14740d480cf1b6e2e5c014867f0b7d033e01e803f004a00bc0a186bf0a3a06a42458007043a1c9a063c3af03fa025202dc03f000e06cc025c54f0aa61a4405f803d004a00bc0d680c705fe0c2c1848535034d00f62a9854f0096016c01e4069824e04ac06f8069101a1fe4128824d0551016e0258287005a001c01b805b01fe009400e80a104ce16a433c80cf0a26034c41b885f10c621143f2862b05b21b243d786ff0b9a211a069c2870a02222c482881101be2f5435140cf809602fc017803f050e00b4003802506020d642a780cf00ba07ac2df85c518c60f745ea81ad0bde122c070814301aa49c2067c679004a16a4025805b04ce007414380d3019e02fc017802d000e00dc07f8309003e154c2a780c7196606b4182847501b2222c482881101be049a06cc16505be0dbc0a787af0dfe036406f8781022103663f487ed04020fe2069c04b050e00dc02d802504ce16a400f8679107620dc43188450fca080416c816907f1033e38b871b0dfe1ecc1b78977120a204406f848902190156425893302f20dba025c025007e00bc003805506160c4402580cf0bb61afc0598108819f012c02a8311004a00fc01780070a9e0424052c5090b79012e02a83110606012c01285a9003e00dc01f83c50a6214fc36f80d30bbe097c24d867700e209d4050822108d2075416780a5019e036446788d10f8e008438f40d98566145c2798894819f21a41598864814b1174052886d10d221c441b88870f82130c13482d701dd0156012803f005e153c02a848f019e0bfc05f81ad01b203ac1ef85bc814b01c427280a481d700fc2478037005e000c2a780951741036602a80cf007e123c01282ff005e02fc0d680370006153c1f283dd012a07ac2e240a5814a09ac13c8900814b117439085d30f1603648cd80a501d61c7c09782470496437a075c89302ea233a052d06f07f6029206cc9f31ab1034e01586dd014e09d2067c03f00aa123c01780c7019b02fc0d640c7804a007c01785530a9e1a2435f85d90b7a0f6c2d140a18aa618fa02ac04b006e00fc00380ff00aa0d6c24580bf004a00fc0178553093606b423886df0b4d019e164814280ab0074148404b804a00fc0178553000e153c025830105c21a242df85c5017e0f74090404b807e001c02a87410096035a02ac02d0526181a025c03f09160ef4012801f006e00bc00380030a9e3024069806708620fd4050825d048a0c2422c81ad00aa012c2e080c723de0f8c041404b803e00fc1de8c0900aa00940258571006e00bc00185d907ca018c04a842723de04b470a8e0b1c1a38647098e1b069e1462063c01f005e154c2a785a30d7e1a3a052c18720bd01561ef83db07ba0152050c4a30049019e01f8025005e153c198814305921afc2cb8381092e16f2025c49b089e114412240258286019c050831106020094140827f0612016c01786bf014a) (ReplayFast.packedGroup 6 0xb0c5674023a00a09347f940218c8a18fc4d0851b0a1612340d6401f85ca0b8407f401b803e006c0128553007e0084246848b0c4214bc17c853f05d6123c11c8037090206640318022806f00a45cb80410b7215aa011c155033200ea00fc025007e008429782f90a7e0bac017801f00460e3445c4023807e0084245801f117e132c45a8327091e1fc424688c904f600942fe823901260064011819910cd007e00d80250aa600fc010848d091618743548037091e00f4310801f0a5e0be429f82eb08ea17f401780070cf201141428199036600640148b97043615642b58d4b028e16a416580490096013444c884b125e24cc0fc836f0dae014a026c04d123e25dc0288950809b1b4c0268847112a246c1b781f900a709ec15691c6809b013442f885100a309ec11a404d8da614041b7807b0f5e25348ec827b0cb1012e01e87e50ff2200c50a881107821fea024c04d072d011601b803f0042123c01e848d08ea00942fe801f0ae200b4024844f08a21c9412281f9009613940388051008a20dc44387e910da0b6c13d865901be1e647cd81b923310116012802105f2015401f848f091a00dc04580530046011202ac31d1c95014e12287e500d21fda028c16f0097008401f844f08a2091400f848d0ae21c94247852f005e00b401282f90a7e0bac00185ef043e0e3403180570572045415b83d510d9012601f8021091a15c400d802505f214fc01b8003009205bc2f7821f01021302024c0210a7e14bc1dc801a808b24642d6891e803700942a9803f004212342458621003e14bc17c853f05d6123c01b854f068a0114024805d0036012c2b8802d18c601442e0820280a315c444688c90fe222d419288668097006c01f8037003e008401282f9091a154c2458621008a14fc2a782850436069c2b585c51739006e017803f004214fc01b801f004a14bc17c848d0aa6122c310861d0d520114024805d01620bac247800703aa47bc108801b138e028407f81b303120134025829f00a21cec0c18fd480a3060c7fa404b8096014439d801521dd014609290771f260954478404ba162005482b4049807e00dc00f8021004a14bc17c848d0aa6122c310861d0d52011429f82eb091e00bc003854f0cf2012c2b5857117aa08745ce81470b5206cc2e281e9016201340288053028e07a414f8049002a3ca2029cf1b06e60152028cf55053e3c7a025c2eb009600b41428b9680970d1400181a9009602240ea861109ca01c40288e87001a427a028c1a9068a01444328437112901461a281bd2116392c82f907f037e06dc1a88847121a1fe40c384ff0c15012e0d48c6300ca01c47b781bd1e6101161a2852f0a7e0bac247848d0006020c01481550352018c022812d00ca385c0de8e0a808b12340aa81a90a5e14fc175803b8c2201c408a4021804a007c01b80030096016c010803b008a2e9402883e50dba015c1a2833100be092402980610e7a03241d0887880c3248c42580610f99014e0e0805280bf20ec44e80610f85014e124875f0742248a028c02f0199011601d80210096009401f802f07c20dc40d680b3137a0a0c14491e30c2a15c201dc02100b60174029804b004a007c01b803f005e153c33c803b035a140c05980a5137a07bc433888d107e22ec463812d0a7a233439083cb06de1ec43c285d10ba616042ac855d1172232454f801d00a201140a2403b804214c40cf80868043016c02e80530096009400f803f005e000c28481ad05f20f7c1ee83db00ae00ac01081ef10ce223445c88c70f8a160401d80c880430f6c19883dd0ade0f7c015800300ae0eac02f8865112a1f0c454889909c200842af851f1d0d017e2b7802b0006015c124805f0ade00ac001805710e21f0411b8183011a0d4c766405f84920cc402f8909061a1f2a02fc4e104e60d441a781bb1c01016e029804b004a007c01f802f0006016c28481ad05f20f7c1ee83db00ae00ac2b7833100e60eac1d7805e80e70f742b783df005601f40f78867118e22d42af807280fb0f6c19883dd0ade0f7c015800300ae00bc195807d10ca225419c87c280fb15bc015800300ae092404c807d110a21c43e08875046e0d4c01d8bda80fb0cc4064873d00f90266198856f0056000c02b80af00fa0c342c087d880fb0cc42a9854f01ce0ce43e6405b80fa016c05f808780a6012c012801f006e00bc00181ad05f2021c1f1802b0ade020c06881ef10cd021e0018087010609dc05380a30ade0264432836d01150266198809910f224f449185810e7a032204cc56f0662026443a892d126616ac0454099849215bc04c84670b021d7c48c837d09c1026639e83c8810f07bc06a888c80b701f4029804b004a007c01b802f000602fc0d682f907ca1b741f08083066207bc02d407d805e01f40cf83e1019901f62a785bd000600dc03e802f012a0f94066407d809600bc0668025003e2e942a785bd00061b741f285dd068a0cc402b805f80be01940dd81bd1d290196432889500e602ac26c405b8006015c433888d11720c343e240538a9e075403285c5005e0334001803703aa0194044805b00fa012c012801f05f2014c1f083e30ade0d1401580d110ca033c43c40538006021c02b80ad07ca0cc40298760810f0cc4043406580b60754012801f006e00fc01780030a1206b417c820907be0f6c02b8331010e)) (q (ReplayFast.packedGroup 6 0xb4059802f014602c40d68451077100b6017801f014602c40d680930036154c00380dd011a021c01680990dd20ed437180ad068e15c4200848f012201d401d4087815e013412680dd003e000c044825302ba02fc171816c805b00bc058801b0aa6001c0168433087e2f2c04a402d815e0cdc026824d01ba00bc00f80a3016206b4049801b0aa6001c0018a0f01da062409d80890076031c22581e5092e0914016857100da23b414f835c8077007c05180930162000c0448399018e006c01781ad092e01b4043848f009a001c04a80c901fe11bc1968acb01a600ec0c980be8193007c05180930162000c0448399018e006c0438433048a137c0644087805e10cc00d808701930d0404c40c7805e06b42a980070c7a031c0f281010166091403940c78aa618f401781ad003e006c00380c7076a026406481670489031e1a383b88163007c00d80030a5e026c04480c7076e0ecc06780bf015e0264064823d1769026e00f804d0a9e152428581530a1a02fc05980cd01a9024e00f804d003a026c05f80930162055c0a9850d04b602cc06ac16d049a02ba058c0930452007400f80a3003600bc2a98007035a1244246849523c60ffc1a3802d00da025425c8099016210fc059810302622f62058c01b068e0264026895312ba244c3408351053e3902051c00307ba028a049c09b017e007c00d802f0aa6001c001808901020e6410f8c1d01a2031c195846d015e026404a8093080a1b6c1a0843d01a9024e2a9802f003e000c04480d1000e006c063846d04120cac04c80c9012a02bc0d6809309da02fc00e91e300da037c12e8245059603740708945117e251c21e80b081c3154c00f80030112001c00d846d012a02bc02e8407081203841f581df118103864b38859122e1b4c0b2834b1829037e0578095003e000c04483990c4e150406ac1df01a9034600d8553000e124424684950cc20d1c1ff810101320914064409b8452007c00d802f000e000c13180d101120ed41db809b013206b404a8491091a12548f180c9020200b403682450166198421f832d06ba244a068c01f04c6013400d802f0aa6001c2a78549035a1244246849507fe00b404a85c5073201d4031829f0b223902066c2450aa60b8c31e801d04b5031e01780030112082428481ac8163006c0ef915b095a413a04ac04d0036031a039c70503a62012033d20f0165010604a80b2803f019c00f802f000e0334058807300820402039c50900e60eea066c0e1003d019e00f854f019a143466d815b01ee0d1c068806703e9033600f80cd01be0344070c3db00360cc406cc0d900d9037e00d801f01a601342848007054202c47928105047a076a06cc01502b10356026883f0c022332069c04d00362b22068c02f035a0eec2478346819f154c0038584803f033400d801f013201341508f250036056400a826100d9007e00f834308c602c200fc04d053e007c00d804d05423c941d083450131007e017801b0976013449d80cd003e02bc2118299054202c479280dd03ba128445d81ef19b616a4427814b0e361ecc3668942803f00bc00d84bb019a24ec00f8553000e153c0f281ad019e04d47928ffd03ba22ec0f791ef0a4e16f41bb9043032221e2067c6811285033614f804c819710fc21e8600819301342a980070c8a041405980c911ee0a7c01d40c9809a006c21f80c7853e108a00fc0b1018e001c2a781ef003e1812063c54f0b8a02fc026801b053e0a847fe8f2503be0e9445d40bf809a006c05ac29f05424142059c04d053e013400d8b4e816302bc026801b053e0a847c78a431e4902be00d804d014f0a7c56440958e0a09340e98a028127000c27b4091800629b40148092811b000c181821f14d90136026801b0aa6001c04680a7015a02542368091054a4002048c553000e1004245802f065610b404881ef119a1a0446140ad803600bc28284ba814f02342a9800700360254535846c812b013404a9189011b0234052c0150155023604680690099023604680a5001a029a055c01b02b1029602682a51c65025625384ad2005023600d808d059e0bba046c08d0a5e01340178003059e16240538011014a400c8008ea3094e24ec1cf83a120123c6404f809502a6142c7c0843f12a5029e02682a51fad0236167802f003612ec026801b005e000c05290031fae129c008893b0ea2162480083a1011a3c62052c2a50099023604f831b011a08b2026c01b20f2403c0088015001a3b9487b8e73059e1624881804d05de06348c4893b073e0e841ce839b1eb6027c3eb80970dde1ea43668966811b06b4089808c81470f9404240a18036489204dc1ad091a12441fe409981320a7c152910281334004150902c81270c040d2408d814e00a2045c1bd246d021e230816a807300e435f407d803605ca03dc5fb0962106203cc381066101ce22881ac80e30e9c19e4061a4961d74030406d946201a615282a11ffd01967a681dd216101860cb856480bf19cc201848d0205016e92486da80b306448c7405782263a0c016821b00da069c180815e80ab006c25e40538a16038a028c573060d013625484ad221d012e17983870359012602480b51e7901260ee81e1218d011692986328083143402c403f83c62aea01dc03b00f100f62b98c0480770374562400180021e7201bc0092345009632d85f10c3a) (ReplayFast.packedGroup 6 0x1b0c7f840578056017c02b9055059e01cc81b405780be00ac03b8075035601cc807869320a5011e023805680e701cc8f1405789ea32fc285805680eb00ac03a807680ff0b3c015407583560b3c03a407980060c7c672407780be011203ad0350d26400a02fc00300be00ac03a9165206e162481591e304c2101479186db00222b7c8888eac80eb00ac02f80750b1206ac8f1840500ee1a4c83e900080ef1b0c8144075a2ca131c590808680bf017c015406380060c7c8d6405f9fce017c7ee858920fa3f6a02fc0631fcd00ae02f802b00d301a480f4073880a16ea037c2a11c65019e21e8d2480c3000c8c1405f8056013600a804581f63fa2015c04d005601147f68fd900c24052022c02b009a019c02f802b002a3f7c03f80451fa9017e015804d00be019e7f390411ff6018611e917880bf00ac026805f00ce017c11e806f00c201e2037c0030aea01bc7f8832323b901be0018575047a01bc2ab85fb2006493481a406f86420c8c817902103f640d2033c2f900f208f4030c01722f240ea015c067005640747ec80611fda407417c8077203500ae03a8015002e3f8417c806f1fb610f4015834080df01bc042406780e6019a043c0111d4d001e0038346809b01340334075802a3f9a026c04d00ea3f5400a8fec80ff3f647ef86491fb501d60398075002a46dc7ff40759fb23f6c03a843d05f22842039c00300e6404c0b9806080e7005402fc00300be3f72031c00300bf05cc03a404d80be018c033832100e63fcc7ea8fed1fd601fc7fc804d00f101fe117860880e701cc80a8fd90322491c7ff4073802a3f7c022cfd7049e0c8400b8fe1009a01147f2406380ce017c03190151fb23fb454d800300b2004478d8bab1d49018e031807280f3005c7fa4063802a000c2ba832123ba3f7202fc06700c601e4031805f00fe0054042cfd51fc63f947eb824f03b647341a48f1480ff01bc03cd01b1fb23fb403bc6931ffd01ce00a807480df00547ea92651fad017e02f80679fce005480e405f80c601bc039805f002e3fd4818904500ce10542bb81db1f123c7c1da8d5080eb005c7f0405f80fa3f74819900315fe003471c83470a3a2e8c5cc82ed0346017a037c06f00e7404c03e806080df01bc00b8ff52062105421d8f8880df000c03e8ff11fba461480181bb15fe2e147538bab1e39018e0018321009a42fc0378063209d01be0378017208901be00b8ff51fc2077c8c2900722da05d40c040679fea40c412a84151f11018e7f38ffb01824122030c017202d01360018b868037000c18f8113230602e42178335233e035c160801a8087010c74140479d06011c14940419d060a4c0208047843609fc0d340418006478465f84f508c6015a01dc003248900be4b88184800f001c1a2402b87320c641cf8fe2804f009c8e683ef24923f62013c433087e3df4013802b197e38c2015c43f004e3df421985fd0ab20d4c19e8ba707323f8c51081031faa0ccc030854b0c81009e7be823d1faa061467f8189052638c200fc32f06c230e200ec36b1ad5006e27380470271001e224832a8007007c013800300ee02ac0ea80af030606240c7802b0039000e001823d0035000e057802703aa01340338003004e0754057801f009a001c0a9810508ca33c41c280ae8037009c0ea8187015d000e055802703aa02bc0018cb5009a006c14f8b10803b013400d829f1771000e0018189004e07540c180ae8007000c00e85708007000c017803b00821b7c0d64041804e007c0f480070ae21234330849504ba01ba01dc027003e000c0f4802f0dbe06b401d825d0cc215c201dc027015e01342b8848d0cc2125420d80408007009c00f802f000600ec10982fd05aa0bfc18082e101060f9460e81ad01a215c401380af003e0134017800700fe0dec00c80ff013e02cc09c824d00e6207c3fb8901108a122c15781230e2623d201dc02700c6058c1818301017e02bc026801b053e0a840ac8075034e410c0c8803a80eb006c0ac802700c6000c00f8083017e02bc2b7807f013e02a43a84063803e02fc01380af009a006c2a782e5021e1ddc0ae836d00760a7c150815905761e0c0c787510b46390408c83828077221444585ab10f1009e2a780270076170429e80be807700ec0318095003e013400d8075013614241d9883f11822334065809880eb01d400d803b010a01e404c40858036056400f802f0656121400a806c80f3006c1cc80bf032a1f9c19b80a5077201e40364075803e006c1db80a5072601b2031c3990036154c0038063013231242364063803e006c0178553000e0cac224846c807702bc013854f03be16fc05f402d801a3902013c54f004e1714013803b0006007c042821f011200b4059802f014602c40d680930aa6307431e8571000e2d8c081811b06f500ee001801f004e021410f802d016602240a8802f014602c40d68093009a153c247848b01fa171405f8c1d02da15c4111803b050a051c16084e8807702dc4754027805a02cc017801f014602c40d68093004e00ec22680c6804f0e6401680b3005e007c05180b1035a024c00d8087076a0264624801b0132007c03a83990aa6001c31e846d012a045c003810316c6009c031804d053e45fc71f4087803e00b405980a30162024c043802f035a045c2a9863d000e040c5ec8b63062215c44da4087803e))) (q (q (ReplayFast.packedGroup 6 0x1640198aa1003500ce02c804500662aa202cc04500b201842c490010b12017c016804280c3011400d8363240643a202fc4410e7d016602280570b122e7a02bc36314bd008e734831f093a442402a8022808b011400d800100ae0b3c00080150022006c02280570646025493b40578022015c18f8095053e3b6202bc015053e43aa011ce69221a008c7da404b80620182022c01b053e006c919801b07d200040088015001a015c02584a91daa399404f808521e20d9c1b4836b0732363c210804522de079c0e540578b12014604d8ed4805b00b49304045862a135c028403b8322060c0c28223035e05f2015c1dd00550006000801a8017175c0ee8a1e8003000405d803b0002002c14f80451ea22a84019ca970066015a022c00900b22a1c533813d032201145ca910900aa443202cc3a106be2eb48bf80568087002487f8055220100ee00080bb0002002c021803b053e002401980851eae01547ac4043802a010c02c8a4304c22a9a02cc043002a0984875405780122b9402a8af48017005400580571eca48cc7ae40578b12480c7af400b80020054005858900ae480c5538347027a093421980ec80af480c875400b8096015c919838b00162ac42bb914080af0024890835f0172448c7e08055027a0fdc892404ba1d248cc87c4001853e0002012c32300a900060008015059e0092022c4430e6d009603e80650e7643ba000c001004a00ee14f8f50806710f439f4025853e000400a92331e99002e18f8589013206ac8a2835522d9000614f800122fa07741d0812900d50006012800d008a002c73490f9011209941a28033068e0ec4000804a80170094022800d1cd2002c01d80590116454a01dc1e3074a300402b400b863e002c01d803280af16247e44045802a482c015c02b030500960128043895245f201dc0430661009601292030aee004400a8057012217dc14f8ed722022c8400b90fc804b00942fb801506be022c022857500c600ec8914059863e002c5908032804b01641af85890049016600a920300af0a7c8744045a26616248a6403fa1e243b40c8804c807b003473240399db61b1476f402d82ee4612015c177246d009e00a8a46804b43fc8a78b811ed1008e0c7923c803f02ec005401b803612ac00d802b0bee3f5400a8fed063e018c02a8ff508723fda00dc03f004a00ac00d801f007a008c0138023032200b401c82a120a6060c0d78d0a8073064480784a70306075402c801106d23c647748ea280473f7c81f9043200a08bc2538225047a008c7c383f3086632fc0068e3a803f00fc00d801f005617dc031803d0072009c0c88045009a400481480c5204901362bb8185030608f40ea842914d61712022c5f700c619e40c8818300e62dfc0c886c5018a413201cc01f005617dc031803f00360fa40128fdf207e40141178225047a008c7c3804d0aee10a4251868908ca2b0200dc03f0056007c01285f1007a015c0378045003601e4016805f054234e469e80392095017e8079007094e004402c873b06d226a4751401b805a006c02f402d80d200b2037d0430542401202bc67900c6028c026805700de01cc515801b0d8a3e2a039cd1b1a2e00e4803406f8d8a003471e4069801a01ba013cfdb004e3f9202fc073205a3e3c5ab905080af3f6c7f08fe303be0e7c0ca404d9fbe40ec060903c807f009400f831f007e3f748179003032206141268f8514f2003471c804700c100fe167801e807b162400f402f9d56025479040038172000a012c03f009a00ac00f802f004a162401e80732096403c82980c50e7605fc926403d80ae0a8402b9001010a402417b836b007a0cd202bc01116423aba012c02f063e023461a842f004a14b45c4403f8056007c022802f863e17dc02a806300ae06ac2c4805f00d200fc042802e80d302e413080851e42021c0088eaa80bf409c060902480af3f8c7f081df032a02141cc83451fb5013600f802b009a0b3c211404d863e17dc02a8063009a0b3c03a404d863e01547ee8fe308b602147ed402fa012190c7c5401f803e01a4026801f8056017c054807f202e007c68f8d230cf200bc80a8039832206f40c1818503ae0a9c0be402f80fe405c00f81bd0bee3ffc02b8577005e406c11784a30d12136c01c402f8cb618fc11e802e80ff007c03f90151ffe004402c8ea51e3628ac7c1800d0e9238d203fc5750bee00ec808807f010a4062054c02b00be005400f400380064692052c0030339028e00186308137000c5d54099800646ca04ac00322cd024e0018ce48123000c8e4408d80061cb2044c00323c1021e00191108017000c005403f8e724614826401f8bee3f641b180871fbe007c7f0837300263a8401f8fdb069e34a41b28d6b1e2a0e647f1916907a2039a01fc36300063f8419084bd1fc617240ef803f03623c545d58148803f021c0468fdf07e2022400f8fda8113000c2ba85f72489021e04380891fb5023620582f91fc902260448fe124c62e4c1cf849909463f8a044c07f010a3f8a043c0030bee0c848d6868d1fc1017e02f8076810b077c1cf85b280ff175c30781d5143d017e015800302e601fc191921100be005402b407f9fb2000c0b98fe106e60c8c9088fe308b635ac7ed407796ca404a03ad031018240ca02fc015202d015e06090188057015c7fd802b0b12478c7f7840500fe) (ReplayFast.packedGroup 6 0x27c041802d01ea00a2016c54d002e00742de809f22de07a4002808300321544322863f00a600e461483771445008600b801d22de07a4002809f010600641918551064200b412d80208033007400b85a9006e0c8c1908035003200bc02e809f00760904237824503b224e447c87d5079a025c37787a92322257c27e82d90d9e1b341d4825100ce42d201dc749005f00dc1918007003a005c190854d0b8a16f41098ab503d60b94013801b048211bc0ec813d10ad00761cc802e802f00dc1918551064200142a6803d0226047408f8017013e0074017839901060b9412d815d00a6141c3488645185a00ea017c03706460c7c00d8369095200ba00ec09f0646154419080050a9a45bc04089b30a1a11ac00e84b703b21a446168954807b00dc014809f002f002c00a81ef064207d4003831f0092005c45e403b83b22552016c551007200b431f4039851a0a3c511401d864615441908005013e08cc040801d004100de00d8031853e007a016c28104fe288a00ec00505c20b8c0404007808e001c7a092331e2d001e78b8f3b000e0a8c7a54007817600740038f3f0bf602840268f46804b41ec000912680470a8400fc023002a008c005802500623f5c196801f20d900960278023800641a4000806c802f0e841d291228007005c8b280170006008a00ec0010015005e167800300360a7c01d400f801e00f2005c017001600947978323005a17ec0038f2d0126007200bc00b005a009479780071e5a00741918f33002e015479b402d80163ce400582a11e51009600580251e560cb478a4025801648cc78a400b8016369c01280451a8900960058025008600e2012c00b074200fa005c007005a416c00583e9004a00dc848906b083e02f45218056806f001c2fd801700a100960168007004a424a016c2610017001c005801d1a890096003802c80170c8c0058055000e00948498007005a009601b8025001500de01b83a100b20a848439263215501661d0805e806f0294005c0070016416c7779090805b0a84835400b801617ec2bb80368017002c02c802c80bf41a493190708017002c82c8d2920c1002e191800b0bf6024a02ccb81054242ba005c0590016419c150905680b30e8400383e90c9a0d941b484ef098a15e406d83cf08f207740c19237030e01ac1358201055a0b340b2812901ca1d1438e82a11a91015e7cc80071f2d0146031908c806f00dc02840438742010a028c3a10c9a0cec1b4404d9b8a0cec683404b802a0044773401d803a02ec025401d803a41cc00e829f1fc50076028801d1f8a01340198f2880a3012c00e8323012a3f1400980331d65013e0098eb28097012c84c801d009e420a026cd6b065201c200ec2cf003a42649198fe2803b0074025c03320da00cc54b8fd6803b107c00e8334808701641b4403f985e0da200fc323003d00ee152910e8073008c82e402fa0ba00548604007882a001a007c01500263ac2003c45b001e2b2c2c48007005e3e847c082a51f7e00047c9402f800e00bc85c900900720004839402f800e00bc21d800f0176026c01f402f800e003c05d809b0075001e003802f053e3e2a017c007053a49940204007800e26c405a800f00ba0fa419080012106004c14f8b29005d001e00380430d3a439c1518ffa808710ec053400780f6001a01cc2a52235001e003800f88b60b3c019804b001e00e403d8347082a10cc2248455035a0d141ef8029020e010c00d404b9e5200547a64043809600540218f9280973ec4021c13d01d100f682c80111d91003e0219251001e00f400a8e7c801f003c5c09085001a39fa007c015001e2e04728403d807a41a2023cf27002a3cf2021c0431c1600547084043801a003c795404184ae3e8a01fd0f500263b8a01dcec7002648ac85840398b120362016d079054a006a013c0b909e9008e0008da6800748cc00d40018072004400a802d0006008c0008027064600ec8b28040807702ec013c011002a00fc0138a8c807300ec016c02d0072000c0118a670176010c3629108808706440048055247a4432016c001005a0c8c00a8011059e025476a4041812a3baa01fcefb010e44a201cc003150e00e401683230002004404a8e9a807300b400880010646005402582cf1da900b6001800100223b6404381d08007006c14f80390006008c0169005032200249209261201a0154804402d805a2a8401c402d8072000c01686c5007e16249208042807f0d8c00490f100aa490487a402d8072000c011900500be00b401f4039808200ec01c40418072000c011829f13bd00fe004911500aa444a01cc00300ae48cc55440038066000c0118001007e0c7c008803900820644930923d012a3b8c0268ede8083025476d4039863e02540088ed7159600e201fc0030046000400a801100a243b40c8926121da06440c28255007d000e00880470322000c02086c50002021c76f907d009a3b8a023c0410046000404380111db501060008011002a3ec476a800d0e92399201fc03f21e9000e011800100220034001809b1d3601046fd400380c20c7c00680110046000400180951d39000e0438003008e37fa030c011002a0004028c05121d10166254801a808b480c00d4023804600ce14f801a804f09343b14023806601140008a87004e037405d802323c6030c39580111db1009e02280270067)) (q (ReplayFast.packedGroup 3 0x3e167801b001e002c14f801f0139003e167801b00620012004c00320f50016928800f00030014019801f000242cc00f801907d216240044001803e00641f4800900b6000200cc0bb0032007414f8a9c803b006414f800300ed006600f90b4800302e400083631515000600c8041003a3e547c1800105463f1a00ec0191f620d8c543401980063e8414f8aa2802f003472a4009a16a0d8c8584005812a153400b801d000a01742e285bd042607ac55a82e5004e00742a880190646001402e854d002e17142de8213156a191400481eb05ca023c01b83210482291400d84a3027a30b442d4005806e001c010801d000a) (q (ReplayFast.packedGroup 2 0x1c0228000800f0cdc003800f001300cc85a4007806600440008ec71fd612a400b917d000d00068de800b00120004009801a8017000c0118015004900068de80030002006483d4001a37a00540058001001a39d200dcecb0006012c75b400b801600ac7ae4019801600041f640178002005a002c0050015) (ReplayFast.packedGroup 0 0xcc00f8001000a000c6a14005806e0012000c00f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33685 : (runProg 6 (evenMask 217) (s33685,get4 s33685 0) p33685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h83 h85 h89 h100 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u10 := (R u74 Z459 74)
  have u93 := (R u29 Z1466 29)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u201 := (R u202 Z3326 202)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s33685 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4092,(R (R Z7435 u77 77) u89 89),(R u65 Z28 65)⟩,⟨(R u32 Z1212 32),Z4995,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2134,(R Z5765 u100 100),Z2134,Z2134⟩,⟨Z2959,Z6725,Z2959,Z2959⟩⟩,⟨⟨(R Z347 u67 67),Z4294,(R Z7526 u82 82),(R Z347 u67 67)⟩,⟨(R u96 Z1445 96),Z5213,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),(R Z5979 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u29 Z3121 29),Z6850,(R u29 Z3121 29),(R u29 Z3121 29)⟩⟩,⟨⟨(R Z560 u67 67),Z4502,(R Z7703 u89 89),(R Z560 u67 67)⟩,⟨(R u96 Z1644 96),(R (R Z5381 u100 100) u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),Z6253,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3436,Z7022,Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z4736,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1962,Z5501,Z1962,Z1962⟩,⟨Z2750,(R Z6433 u83 83),Z2750,Z2750⟩,⟨Z3827,(R (R Z7296 u77 77) u89 89),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z160,(R Z4150 u100 100),(R Z7454 u77 77),Z160⟩,⟨Z1250,(R Z5063 u100 100),Z1250,Z1250⟩,⟨(R u74 Z2172 74),(R Z5801 u127 127),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z2996 u114 114),(R Z6766 u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z382,Z4344,(R Z7553 u82 82),Z382⟩,⟨(R u29 (R u21 Z1484 21) 29),Z5241,(R u29 (R u21 Z1484 21) 29),(R u29 (R u21 Z1484 21) 29)⟩,⟨(R u37 Z2306 37),(R Z6044 u77 77),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3182,(R (R Z6932 u77 77) u82 82),Z3182,Z3182⟩⟩,⟨⟨Z616,(R (R Z4588 u100 100) u127 127),Z7734,Z616⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5414 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2465 48),(R Z6310 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3510,(R Z7078 u77 77),Z3510,Z3510⟩⟩,⟨⟨Z1034,(R Z4783 u127 127),Z1034,Z1034⟩,⟨(R u37 Z1990 37),(R Z5558 u127 127),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R Z2782 u114 114),Z6533,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3876,(R (R Z7321 u83 83) u89 89),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z276,Z4202,(R Z7477 u77 77),Z276⟩,⟨Z1364,Z5097,Z1364,Z1364⟩,⟨Z2205,Z5838,Z2205,Z2205⟩,⟨(R Z3049 u115 115),(R Z6792 u77 77),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 Z488 74),Z4398,(R Z7590 u83 83),(R u74 Z488 74)⟩,⟨(R u96 Z1557 96),Z5298,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2348,Z6096,Z2348,Z2348⟩,⟨Z3222,(R Z6956 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z739,Z4642,Z7778,Z739⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z5442 u127 127),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2482 112),(R (R Z6349 u82 82) u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3617,(R Z7100 u83 83),Z3617,Z3617⟩⟩,⟨⟨(R u21 Z1105 21),Z4898,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2028,Z5617,Z2028,Z2028⟩,⟨(R Z2836 u115 115),Z6588,(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3986,Z7353,Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z309,Z4246,(R (R Z7496 u82 82) u83 83),Z309⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z5164 u127 127),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2232,(R Z5870 u127 127),Z2232,Z2232⟩,⟨Z3086,(R Z6816 u83 83),Z3086,Z3086⟩⟩,⟨⟨Z519,Z4450,(R Z7623 u83 83),Z519⟩,⟨(R u96 Z1603 96),Z5331,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z6144,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3329,(R Z6989 u89 89),Z3329,Z3329⟩⟩,⟨⟨Z775,Z4694,Z775,Z775⟩,⟨(R u37 Z1873 37),Z5476,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2648,(R Z6388 u82 82),Z2648,Z2648⟩,⟨Z3684,Z7132,Z3684,Z3684⟩⟩,⟨⟨(R u21 Z1164 21),(R Z4936 u127 127),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2070 112),(R Z5667 u100 100),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2878,Z6684,Z2878,Z2878⟩,⟨Z4050,(R (R Z7406 u77 77) u82 82),Z4050,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4104,(R (R Z7440 u77 77) u89 89),(R u65 Z32 65)⟩,⟨(R u32 Z1219 32),(R Z5014 u100 100),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2141,(R (R Z5782 u100 100) u127 127),Z2141,Z2141⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z6732,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z352 u67 67),Z4306,(R Z7532 u82 82),(R Z352 u67 67)⟩,⟨(R u96 Z1452 96),Z5218,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z6008,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3153 u93 93) u127 127),Z6870,(R (R Z3153 u93 93) u127 127),(R (R Z3153 u93 93) u127 127)⟩⟩,⟨⟨(R Z586 u10 10),(R Z4554 u100 100),(R Z7714 u89 89),(R Z586 u10 10)⟩,⟨(R u96 Z1648 96),Z5385,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),Z6280,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3452,Z7028,Z3452,Z3452⟩⟩,⟨⟨Z989,Z4753,Z989,Z989⟩,⟨Z1969,Z5506,Z1969,Z1969⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z6494 u89 89),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z3831,(R Z7302 u77 77),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z4166,(R Z7458 u77 77),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z1309,Z5067,Z1309,Z1309⟩,⟨Z2179,(R Z5810 u127 127),Z2179,Z2179⟩,⟨Z3005,Z6773,Z3005,Z3005⟩⟩,⟨⟨Z389,Z4354,(R Z7558 u82 82),Z389⟩,⟨Z1519,(R Z5257 u127 127),Z1519,Z1519⟩,⟨(R u37 Z2313 37),Z6062,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3191,(R Z6941 u77 77),Z3191,Z3191⟩⟩,⟨⟨(R u29 Z634 29),Z4602,Z7748,(R u29 Z634 29)⟩,⟨(R u2 Z1725 2),Z5427,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2469 48),(R Z6324 u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3536,(R (R Z7084 u82 82) u89 89),Z3536,Z3536⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4808,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z2002,Z5564,Z2002,Z2002⟩,⟨Z2787,Z6543,Z2787,Z2787⟩,⟨Z3880,(R Z7326 u83 83),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z283,(R Z4216 u100 100),(R Z7481 u77 77),Z283⟩,⟨Z1372,Z5118,Z1372,Z1372⟩,⟨Z2217,(R Z5856 u127 127),Z2217,Z2217⟩,⟨Z3055,(R Z6797 u82 82),Z3055,Z3055⟩⟩,⟨⟨(R u74 Z495 74),Z4410,(R Z7594 u83 83),(R u74 Z495 74)⟩,⟨(R u96 Z1561 96),(R Z5306 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2352 48),(R Z6110 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3233,(R Z6961 u83 83),Z3233,Z3233⟩⟩,⟨⟨Z744,Z4656,Z7782,Z744⟩,⟨(R (R Z1817 u67 67) u115 115),Z5447,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2487 112),(R (R Z6359 u82 82) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3652,(R Z7104 u83 83),Z3652,Z3652⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4904,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2035 48),Z5627,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2841,Z6632,Z2841,Z2841⟩,⟨Z4002,Z7363,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4262,(R (R Z7512 u82 82) u89 89),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1414 32),Z5173,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2236,(R Z5895 u77 77),Z2236,Z2236⟩,⟨Z3093,(R Z6832 u89 89),Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4462,(R Z7688 u89 89),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1628 32),(R Z5342 u100 100),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),Z6152,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3337,Z6994,Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z4708 u127 127),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R Z5480 u127 127),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2672,(R Z6400 u82 82),Z2672,Z2672⟩,⟨Z3719,Z7141,Z3719,Z3719⟩⟩,⟨⟨Z1194,(R Z4951 u127 127),Z1194,Z1194⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨Z2888,Z6697,Z2888,Z2888⟩,⟨Z4058,(R (R Z7410 u77 77) u82 82),Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z4118 u127 127),(R Z7444 u77 77),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u96 Z1235 96),Z5036,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2160 u10 10),(R Z5786 u100 100),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨Z2979,Z6738,Z2979,Z2979⟩⟩,⟨⟨Z360,Z4320,(R Z7537 u82 82),Z360⟩,⟨Z1463,Z5227,Z1463,Z1463⟩,⟨(R u112 Z2280 112),Z6022,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3157 u93 93) u127 127),(R Z6887 u82 82),(R (R Z3157 u93 93) u127 127),(R (R Z3157 u93 93) u127 127)⟩⟩,⟨⟨(R Z591 u10 10),(R Z4564 u100 100),(R Z7718 u89 89),(R Z591 u10 10)⟩,⟨(R u96 Z1652 96),Z5394,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2456 48),(R (R Z6294 u77 77) u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3458,(R Z7054 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z993,Z4769,Z993,Z993⟩,⟨(R Z1973 u101 101),Z5528,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z2764,(R Z6516 u89 89),Z2764,Z2764⟩,⟨Z3860,(R (R Z7307 u82 82) u83 83),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4178,(R Z7469 u77 77),(R u65 Z221 65)⟩,⟨(R Z1328 u10 10),Z5071,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2183,Z5814,Z2183,Z2183⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R Z6779 u77 77) u82 82),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z401,Z4370,(R (R Z7578 u83 83) u89 89),Z401⟩,⟨(R u32 (R u29 Z1523 29) 32),Z5280,(R u32 (R u29 Z1523 29) 32),(R u32 (R u29 Z1523 29) 32)⟩,⟨Z2327,Z6074,Z2327,Z2327⟩,⟨Z3202,(R (R Z6946 u82 82) u83 83),Z3202,Z3202⟩⟩,⟨⟨Z695,Z4614,Z7758,Z695⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R Z5433 u100 100),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨(R u112 Z2474 112),(R Z6338 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3575,(R Z7089 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z4848 u127 127),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z2020,(R Z5583 u127 127),Z2020,Z2020⟩,⟨Z2807,Z6556,Z2807,Z2807⟩,⟨Z3884,(R Z7343 u89 89),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z293,Z4226,(R Z7485 u77 77),Z293⟩,⟨Z1376,(R Z5137 u127 127),Z1376,Z1376⟩,⟨Z2224,Z5860,Z2224,Z2224⟩,⟨Z3068,(R Z6804 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u74 Z504 74),(R Z4430 u100 100),(R Z7600 u83 83),(R u74 Z504 74)⟩,⟨(R u32 (R u29 Z1575 29) 32),Z5310,(R u32 (R u29 Z1575 29) 32),(R u32 (R u29 Z1575 29) 32)⟩,⟨(R u48 Z2362 48),(R Z6114 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3264,(R Z6967 u83 83),Z3264,Z3264⟩⟩,⟨⟨Z767,(R Z4670 u127 127),Z7796,Z767⟩,⟨Z1822,(R Z5466 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2518 113),(R Z6367 u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3658,(R Z7121 u89 89),Z3658,Z3658⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4916,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u48 Z2044 48),(R Z5642 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2864,Z6652,Z2864,Z2864⟩,⟨Z4022,Z7395,Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z330,(R Z4274 u100 100),(R (R Z7517 u82 82) u89 89),Z330⟩,⟨(R u32 Z1424 32),(R Z5186 u127 127),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2240,Z5942,Z2240,Z2240⟩,⟨Z3100,(R Z6837 u89 89),Z3100,Z3100⟩⟩,⟨⟨Z541,Z4478,(R Z7693 u89 89),Z541⟩,⟨(R u32 Z1633 32),(R Z5353 u100 100),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),Z6160,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3393,Z6998,Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4720 u127 127),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u37 Z1929 37),Z5484,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R Z6413 u83 83),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,⟨Z3758,Z7159,Z3758,Z3758⟩⟩,⟨⟨(R Z1198 u85 85),Z4960,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z5704 u127 127),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2921 113),Z6708,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4066,(R (R Z7416 u77 77) u83 83),Z4066,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4130,(R Z7449 u77 77),Z141⟩,⟨(R u96 Z1242 96),Z5058,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2167,Z5794,Z2167,Z2167⟩,⟨Z2988,Z6745,Z2988,Z2988⟩⟩,⟨⟨Z377,Z4334,(R Z7548 u82 82),Z377⟩,⟨(R u29 (R u21 Z1477 21) 29),Z5233,(R u29 (R u21 Z1477 21) 29),(R u29 (R u21 Z1477 21) 29)⟩,⟨Z2295,Z6037,Z2295,Z2295⟩,⟨Z3176,Z6899,Z3176,Z3176⟩⟩,⟨⟨Z600,(R Z4574 u100 100),(R Z7728 u89 89),Z600⟩,⟨(R u96 Z1656 96),(R Z5402 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R (R Z6306 u77 77) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3464,(R (R Z7071 u77 77) u89 89),Z3464,Z3464⟩⟩,⟨⟨Z1005,Z4775,Z1005,Z1005⟩,⟨Z1977,(R Z5548 u100 100),Z1977,Z1977⟩,⟨Z2775,(R Z6525 u89 89),Z2775,Z2775⟩,⟨Z3864,(R Z7313 u82 82),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z262,Z4192,(R Z7473 u77 77),Z262⟩,⟨(R u74 Z1349 74),Z5080,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2197,Z5832,Z2197,Z2197⟩,⟨Z3029,(R Z6786 u77 77),Z3029,Z3029⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4386,(R (R Z7584 u83 83) u89 89),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1533 32),Z5288,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2344 u77 77),Z6083,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3206,(R Z6952 u82 82),Z3206,Z3206⟩⟩,⟨⟨(R Z721 u77 77),Z4628,Z7762,(R Z721 u77 77)⟩,⟨Z1770,Z5437,Z1770,Z1770⟩,⟨(R u112 Z2478 112),(R Z6345 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3596,(R Z7094 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u21 Z1100 21),(R Z4875 u127 127),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2024 u101 101),Z5592,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2823,Z6568,Z2823,Z2823⟩,⟨Z3976,(R Z7348 u89 89),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4234,(R (R Z7491 u82 82) u83 83),(R Z298 u66 66)⟩,⟨Z1405,Z5158,Z1405,Z1405⟩,⟨Z2228,(R Z5865 u127 127),Z2228,Z2228⟩,⟨Z3078,(R Z6809 u83 83),Z3078,Z3078⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4438,(R Z7616 u83 83),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1579 32),Z5319,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2376 112),Z6130,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6985 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z771 u77 77),Z4682,Z7847,(R Z771 u77 77)⟩,⟨Z1839,(R (R Z5472 u100 100) u127 127),Z1839,Z1839⟩,⟨Z2628,(R Z6377 u82 82),Z2628,Z2628⟩,⟨Z3675,(R Z7126 u89 89),Z3675,Z3675⟩⟩,⟨⟨(R u21 Z1151 21),Z4922,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2050 48),(R Z5649 u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2869,Z6668,Z2869,Z2869⟩,⟨Z4034,(R (R Z7401 u77 77) u82 82),Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z340,Z4282,(R (R Z7521 u82 82) u89 89),Z340⟩,⟨(R u32 Z1431 32),Z5203,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),Z5955,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3105,Z6842,Z3105,Z3105⟩⟩,⟨⟨Z548,Z4492,(R Z7698 u89 89),Z548⟩,⟨(R u32 Z1639 32),(R Z5376 u100 100),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2407 48),(R Z6237 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3399,Z7005,Z3399,Z3399⟩⟩,⟨⟨(R u2 Z897 2),(R Z4730 u127 127),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u37 Z1934 37),(R Z5493 u127 127),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R (R Z2731 u85 85) u101 101),(R Z6427 u83 83),(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩,⟨Z3762,Z7168,Z3762,Z3762⟩⟩,⟨⟨(R u32 Z1203 32),Z4982,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2116,(R Z5757 u100 100),Z2116,Z2116⟩,⟨(R u113 Z2933 113),(R Z6718 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z4082 u100 100),(R (R Z7420 u77 77) u83 83),(R Z4082 u100 100),(R Z4082 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4094,(R (R Z7437 u77 77) u89 89),(R u65 Z29 65)⟩,⟨(R u32 Z1215 32),Z4996,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2135,(R (R Z5767 u100 100) u127 127),Z2135,Z2135⟩,⟨Z2962,Z6726,Z2962,Z2962⟩⟩,⟨⟨(R Z348 u67 67),Z4296,(R Z7527 u82 82),(R Z348 u67 67)⟩,⟨(R u96 Z1446 96),Z5214,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z5992,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3137,Z6865,Z3137,Z3137⟩⟩,⟨⟨(R Z562 u67 67),Z4506,(R Z7704 u89 89),(R Z562 u67 67)⟩,⟨(R u96 Z1645 96),Z5382,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),Z6256,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3437,Z7023,Z3437,Z3437⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z4737,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1966,(R Z5502 u127 127),Z1966,Z1966⟩,⟨Z2754,(R Z6437 u83 83),Z2754,Z2754⟩,⟨Z3828,(R Z7297 u77 77),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z161,Z4154,(R Z7455 u77 77),Z161⟩,⟨(R u29 Z1255 29),Z5064,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2176,Z5807,Z2176,Z2176⟩,⟨(R Z2997 u114 114),(R Z6768 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z383,Z4346,(R Z7555 u82 82),Z383⟩,⟨(R u29 Z1485 29),Z5242,(R u29 Z1485 29),(R u29 Z1485 29)⟩,⟨(R u37 Z2309 37),(R Z6045 u82 82),(R u37 Z2309 37),(R u37 Z2309 37)⟩,⟨Z3184,(R (R Z6935 u77 77) u89 89),Z3184,Z3184⟩⟩,⟨⟨(R u29 Z621 29),Z4590,Z7737,(R u29 Z621 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5418,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2466 48),(R Z6311 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3512,(R Z7080 u77 77),Z3512,Z3512⟩⟩,⟨⟨Z1035,Z4794,Z1035,Z1035⟩,⟨(R u37 Z1992 37),Z5561,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R Z2783 u114 114),Z6535,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3877,(R Z7322 u83 83),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z277,Z4204,(R Z7478 u77 77),Z277⟩,⟨Z1368,Z5100,Z1368,Z1368⟩,⟨Z2209,Z5840,Z2209,Z2209⟩,⟨(R (R Z3050 u115 115) u127 127),(R (R Z6793 u82 82) u83 83),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨(R u74 Z489 74),Z4402,(R Z7591 u83 83),(R u74 Z489 74)⟩,⟨(R u96 Z1558 96),Z5303,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2349 48),Z6100,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3223,(R Z6957 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z741,(R Z4646 u127 127),Z7779,Z741⟩,⟨(R (R Z1812 u100 100) u115 115),(R Z5444 u100 100),(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨(R u112 Z2483 112),(R (R Z6350 u82 82) u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3618,(R Z7101 u83 83),Z3618,Z3618⟩⟩,⟨⟨Z1114,Z4899,Z1114,Z1114⟩,⟨(R Z2029 u101 101),Z5619,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R (R Z2838 u115 115) u127 127),Z6592,(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩,⟨Z3990,Z7355,Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z310,(R Z4250 u127 127),(R (R Z7497 u82 82) u83 83),Z310⟩,⟨(R Z1411 u83 83),Z5167,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2233,(R Z5871 u127 127),Z2233,Z2233⟩,⟨Z3087,(R Z6817 u83 83),Z3087,Z3087⟩⟩,⟨⟨Z522,Z4452,(R Z7628 u83 83),Z522⟩,⟨(R u96 Z1604 96),Z5335,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z6145,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3331,(R Z6990 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z777,Z4698,Z777,Z777⟩,⟨(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),Z5477,(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6392 u82 82),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3707,Z7133,Z3707,Z3707⟩⟩,⟨⟨Z1167,Z4940,Z1167,Z1167⟩,⟨(R u112 Z2071 112),(R (R Z5671 u100 100) u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2882,Z6688,Z2882,Z2882⟩,⟨Z4052,(R (R Z7407 u77 77) u82 82),Z4052,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4106,(R (R Z7441 u77 77) u89 89),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u32 Z1221 32),(R Z5015 u100 100),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2144,(R Z5783 u100 100),Z2144,Z2144⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z6734 u82 82),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z353,(R Z4310 u127 127),(R Z7533 u82 82),Z353⟩,⟨(R u96 Z1456 96),Z5220,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),Z6012,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3154 u93 93) u127 127),Z6871,(R (R Z3154 u93 93) u127 127),(R (R Z3154 u93 93) u127 127)⟩⟩,⟨⟨(R Z587 u10 10),(R Z4556 u100 100),(R Z7715 u89 89),(R Z587 u10 10)⟩,⟨(R u96 Z1649 96),(R Z5389 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),Z6284,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3454,Z7029,Z3454,Z3454⟩⟩,⟨⟨Z990,Z4763,Z990,Z990⟩,⟨Z1970,(R Z5508 u127 127),Z1970,Z1970⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z6496 u89 89),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨Z3832,(R Z7303 u77 77),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4170,(R Z7459 u77 77),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1312,Z5068,Z1312,Z1312⟩,⟨(R u74 Z2180 74),Z5811,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3006,Z6776,Z3006,Z3006⟩⟩,⟨⟨Z391,Z4358,(R Z7560 u82 82),Z391⟩,⟨(R u32 (R u29 Z1520 29) 32),(R Z5271 u100 100),(R u32 (R u29 Z1520 29) 32),(R u32 (R u29 Z1520 29) 32)⟩,⟨Z2314,Z6063,Z2314,Z2314⟩,⟨Z3192,(R Z6942 u77 77),Z3192,Z3192⟩⟩,⟨⟨Z671,Z4604,Z7750,Z671⟩,⟨(R u2 Z1727 2),Z5429,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2471 48),(R Z6330 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3563,(R Z7085 u82 82),Z3563,Z3563⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4811,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z2009,(R Z5565 u127 127),Z2009,Z2009⟩,⟨Z2795,Z6544,Z2795,Z2795⟩,⟨Z3881,(R Z7327 u83 83),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z287,Z4218,(R Z7482 u77 77),Z287⟩,⟨Z1373,Z5119,Z1373,Z1373⟩,⟨Z2218,Z5857,Z2218,Z2218⟩,⟨Z3056,(R Z6800 u82 82),Z3056,Z3056⟩⟩,⟨⟨(R u74 Z497 74),Z4414,(R Z7595 u83 83),(R u74 Z497 74)⟩,⟨Z1572,Z5307,Z1572,Z1572⟩,⟨(R u48 Z2359 48),(R Z6111 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3234,(R Z6962 u83 83),Z3234,Z3234⟩⟩,⟨⟨Z747,Z4658,Z7783,Z747⟩,⟨Z1819,Z5449,Z1819,Z1819⟩,⟨(R u113 Z2515 113),(R (R Z6360 u82 82) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3653,(R Z7106 u83 83),Z3653,Z3653⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4906,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u48 Z2038 48),Z5628,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2856,Z6636,Z2856,Z2856⟩,⟨(R Z4010 u100 100),Z7364,(R Z4010 u100 100),(R Z4010 u100 100)⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4264,(R (R Z7513 u82 82) u89 89),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1418 32),Z5183,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2237,Z5914,Z2237,Z2237⟩,⟨Z3094,(R Z6833 u89 89),Z3094,Z3094⟩⟩,⟨⟨(R (R Z537 u3 3) u139 139),(R Z4466 u127 127),(R Z7690 u89 89),(R (R Z537 u3 3) u139 139)⟩,⟨(R u32 Z1629 32),Z5343,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2399,Z6153,Z2399,Z2399⟩,⟨Z3339,Z6995,Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4710,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1924,Z5481,Z1924,Z1924⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R Z6405 u83 83) u89 89),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,⟨Z3733,Z7143,Z3733,Z3733⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4953,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2084,(R Z5697 u127 127),Z2084,Z2084⟩,⟨Z2890,Z6700,Z2890,Z2890⟩,⟨Z4060,(R (R (R Z7412 u77 77) u83 83) u89 89),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4122,(R Z7446 u77 77),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u96 Z1236 96),(R Z5053 u127 127),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2162 u10 10),(R (R Z5787 u100 100) u127 127),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2982,Z6739,Z2982,Z2982⟩⟩,⟨⟨Z372,Z4322,(R Z7538 u82 82),Z372⟩,⟨(R u29 (R u21 Z1471 21) 29),Z5228,(R u29 (R u21 Z1471 21) 29),(R u29 (R u21 Z1471 21) 29)⟩,⟨(R u112 Z2281 112),Z6026,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,(R Z6888 u83 83),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z593 74),(R Z4566 u100 100),(R Z7719 u89 89),(R u74 Z593 74)⟩,⟨(R u96 Z1653 96),(R Z5396 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),(R (R Z6298 u77 77) u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3460,(R Z7057 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z996,Z4770,Z996,Z996⟩,⟨(R Z1974 u101 101),(R Z5531 u127 127),(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2768,(R Z6517 u89 89),Z2768,Z2768⟩,⟨Z3861,(R (R Z7309 u82 82) u89 89),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z4182,(R Z7470 u77 77),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨Z1329,(R Z5072 u127 127),Z1329,Z1329⟩,⟨Z2189,(R Z5815 u127 127),Z2189,Z2189⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z6782 u77 77) u89 89),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z403,Z4374,(R (R Z7579 u83 83) u89 89),Z403⟩,⟨(R u32 Z1530 32),Z5281,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,Z6076,Z2333,Z2333⟩,⟨Z3203,(R (R Z6948 u82 82) u89 89),Z3203,Z3203⟩⟩,⟨⟨(R Z697 u10 10),(R Z4618 u127 127),Z7759,(R Z697 u10 10)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z5434,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R u112 Z2475 112),(R Z6340 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3589,(R Z7090 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z1095,(R Z4863 u100 100),Z1095,Z1095⟩,⟨Z2021,Z5584,Z2021,Z2021⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z6560,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z3885,(R Z7344 u89 89),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4228,(R Z7487 u77 77),(R Z294 u66 66)⟩,⟨Z1378,(R Z5152 u100 100),Z1378,Z1378⟩,⟨Z2225,(R Z5862 u127 127),Z2225,Z2225⟩,⟨Z3073,(R Z6805 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4432 u100 100),(R Z7601 u83 83),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 (R u29 Z1576 29) 32),(R Z5312 u127 127),(R u32 (R u29 Z1576 29) 32),(R u32 (R u29 Z1576 29) 32)⟩,⟨(R u48 Z2363 48),(R Z6115 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6969 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z768,Z4674,Z7823,Z768⟩,⟨Z1828,(R Z5467 u100 100),Z1828,Z1828⟩,⟨(R u113 Z2519 113),(R Z6368 u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3660,(R Z7122 u89 89),Z3660,Z3660⟩⟩,⟨⟨(R Z1147 u82 82),Z4919,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u48 Z2045 48),Z5643,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2865,Z6656,Z2865,Z2865⟩,⟨Z4026,Z7397,Z4026,Z4026⟩⟩⟩,⟨⟨⟨Z334,(R Z4276 u100 100),(R (R Z7518 u82 82) u89 89),Z334⟩,⟨(R u32 Z1425 32),(R Z5189 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2241,Z5946,Z2241,Z2241⟩,⟨Z3101,(R Z6838 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z542,Z4482,(R Z7694 u89 89),Z542⟩,⟨(R u32 Z1634 32),Z5357,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2404 48),Z6164,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3394,Z6999,Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4722,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u37 Z1930 37),(R Z5487 u127 127),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R u113 Z2708 113),(R Z6416 u83 83),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3759,Z7160,Z3759,Z3759⟩⟩,⟨⟨(R Z1199 u83 83),(R Z4965 u127 127),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z5705,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2924 113),Z6710,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z4068,(R (R Z7417 u77 77) u83 83),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4134,(R Z7450 u77 77),(R u2 Z152 2)⟩,⟨(R u96 Z1244 96),Z5059,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2169 74),(R Z5795 u127 127),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2991,Z6746,Z2991,Z2991⟩⟩,⟨⟨Z378,Z4336,(R Z7549 u82 82),Z378⟩,⟨(R u29 (R u21 Z1480 21) 29),(R Z5234 u127 127),(R u29 (R u21 Z1480 21) 29),(R u29 (R u21 Z1480 21) 29)⟩,⟨(R u37 Z2300 37),Z6040,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3179,(R Z6921 u89 89),Z3179,Z3179⟩⟩,⟨⟨Z601,(R Z4578 u100 100),(R Z7729 u89 89),Z601⟩,⟨(R u96 Z1657 96),Z5403,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),(R (R Z6307 u77 77) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3465,(R Z7072 u77 77),Z3465,Z3465⟩⟩,⟨⟨Z1011,Z4777,Z1011,Z1011⟩,⟨(R u37 Z1978 37),(R (R Z5550 u100 100) u127 127),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2776,(R Z6528 u89 89),Z2776,Z2776⟩,⟨Z3873,(R Z7314 u82 82),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z263,Z4194,(R Z7474 u77 77),Z263⟩,⟨(R (R Z1355 u82 82) u89 89),Z5083,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2201,Z5833,Z2201,Z2201⟩,⟨Z3035,(R Z6787 u77 77),Z3035,Z3035⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4390,(R (R Z7585 u83 83) u89 89),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1534 32),Z5290,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6084,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3207,(R Z6953 u82 82),Z3207,Z3207⟩⟩,⟨⟨Z724,Z4630,Z7763,Z724⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z5438,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2479 112),(R Z6346 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3614,(R (R Z7096 u83 83) u89 89),Z3614,Z3614⟩⟩,⟨⟨(R u21 Z1101 21),Z4878,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2025 u101 101),(R Z5597 u127 127),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2829,Z6576,Z2829,Z2829⟩,⟨Z3978,(R Z7349 u89 89),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4236,(R (R Z7492 u82 82) u83 83),(R Z299 u66 66)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5160,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2229,Z5866,Z2229,Z2229⟩,⟨Z3080,(R Z6812 u83 83),Z3080,Z3080⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4442,(R Z7617 u83 83),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1580 32),Z5321,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),Z6132,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6986 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z772 u77 77),Z4686,Z7851,(R Z772 u77 77)⟩,⟨Z1840,Z5473,Z1840,Z1840⟩,⟨Z2645,(R Z6380 u82 82),Z2645,Z2645⟩,⟨Z3677,(R Z7127 u89 89),Z3677,Z3677⟩⟩,⟨⟨(R u21 Z1159 21),Z4923,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2058 112),(R Z5652 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2870,Z6672,Z2870,Z2870⟩,⟨Z4038,(R (R Z7402 u77 77) u82 82),Z4038,Z4038⟩⟩⟩,⟨⟨⟨Z341,Z4286,(R Z7522 u82 82),Z341⟩,⟨(R u32 Z1432 32),Z5208,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),Z5956,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3108,Z6843,Z3108,Z3108⟩⟩,⟨⟨Z550,Z4494,(R Z7699 u89 89),Z550⟩,⟨(R u32 Z1640 32),(R Z5377 u100 100),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2408 48),(R Z6240 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3432,Z7016,Z3432,Z3432⟩⟩,⟨⟨(R u2 Z900 2),(R Z4732 u127 127),(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1937,Z5494,Z1937,Z1937⟩,⟨Z2734,(R Z6428 u83 83),Z2734,Z2734⟩,⟨Z3763,Z7172,Z3763,Z3763⟩⟩,⟨⟨(R u32 Z1206 32),Z4984,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2122,(R Z5759 u100 100),Z2122,Z2122⟩,⟨(R u113 Z2936 113),(R Z6720 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4086,(R (R Z7421 u77 77) u83 83),Z4086,Z4086⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4098,(R (R Z7438 u77 77) u89 89),(R u65 Z30 65)⟩,⟨(R u32 Z1216 32),Z4997,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2136,(R Z5772 u100 100),Z2136,Z2136⟩,⟨Z2965,Z6727,Z2965,Z2965⟩⟩,⟨⟨(R Z349 u67 67),Z4298,(R Z7529 u82 82),(R Z349 u67 67)⟩,⟨(R u96 Z1450 96),Z5215,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),Z5996,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3139,Z6868,Z3139,Z3139⟩⟩,⟨⟨(R Z564 u67 67),(R Z4510 u127 127),(R Z7712 u89 89),(R Z564 u67 67)⟩,⟨(R u96 Z1646 96),Z5383,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),Z6272,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3439,Z7025,Z3439,Z3439⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z4750 u127 127),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1967,Z5503,Z1967,Z1967⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z6444 u83 83),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z3829,(R Z7300 u77 77),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z184,Z4158,(R Z7456 u77 77),Z184⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5065,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u74 Z2177 74),Z5808,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z2998 u114 114),Z6770,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z385,Z4350,(R Z7556 u82 82),Z385⟩,⟨(R u29 (R u21 Z1486 21) 29),(R Z5248 u100 100),(R u29 (R u21 Z1486 21) 29),(R u29 (R u21 Z1486 21) 29)⟩,⟨(R u37 Z2310 37),(R Z6046 u82 82),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3189,(R Z6936 u77 77),Z3189,Z3189⟩⟩,⟨⟨Z622,Z4594,Z7739,Z622⟩,⟨Z1712,Z5422,Z1712,Z1712⟩,⟨(R u48 Z2467 48),(R Z6312 u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3514,(R Z7081 u77 77),Z3514,Z3514⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4800,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u37 Z1993 37),Z5562,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R Z2785 u114 114),Z6536,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3878,(R Z7323 u83 83),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z281,Z4206,(R Z7479 u77 77),Z281⟩,⟨Z1369,(R Z5101 u127 127),Z1369,Z1369⟩,⟨Z2212,(R Z5849 u127 127),Z2212,Z2212⟩,⟨(R (R Z3051 u115 115) u127 127),(R (R Z6795 u82 82) u89 89),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨(R u74 Z491 74),Z4404,(R Z7592 u83 83),(R u74 Z491 74)⟩,⟨(R u96 Z1559 96),Z5304,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2350 48),Z6105,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3228,(R Z6958 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z742,Z4650,Z7780,Z742⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),Z5445,(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨(R u112 Z2484 112),(R (R Z6352 u82 82) u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3619,(R Z7102 u83 83),Z3619,Z3619⟩⟩,⟨⟨Z1137,(R Z4900 u127 127),Z1137,Z1137⟩,⟨Z2030,Z5620,Z2030,Z2030⟩,⟨(R (R Z2839 u115 115) u127 127),Z6596,(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩,⟨Z3994,Z7358,Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z320,Z4254,(R (R Z7499 u82 82) u83 83),Z320⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z5171 u127 127),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2234,(R Z5872 u127 127),Z2234,Z2234⟩,⟨Z3088,(R Z6829 u89 89),Z3088,Z3088⟩⟩,⟨⟨Z531,Z4454,(R Z7630 u83 83),Z531⟩,⟨(R u96 Z1606 96),Z5336,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),Z6148,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,(R Z6991 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4702,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),Z5478,(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6393 u82 82),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3708,Z7138,Z3708,Z3708⟩⟩,⟨⟨Z1173,Z4945,Z1173,Z1173⟩,⟨(R u112 Z2076 112),(R Z5679 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2885,Z6692,Z2885,Z2885⟩,⟨Z4054,(R (R Z7408 u77 77) u82 82),Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4110,(R (R Z7442 u77 77) u89 89),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u96 Z1229 96),(R Z5016 u100 100),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2158 u10 10),(R Z5784 u100 100),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2973,(R Z6735 u83 83),Z2973,Z2973⟩⟩,⟨⟨Z354,Z4314,(R Z7534 u82 82),Z354⟩,⟨(R u96 Z1457 96),(R Z5221 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),Z6014,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3155 u93 93) u127 127),Z6872,(R (R Z3155 u93 93) u127 127),(R (R Z3155 u93 93) u127 127)⟩⟩,⟨⟨(R Z588 u10 10),(R Z4558 u100 100),(R Z7716 u89 89),(R Z588 u10 10)⟩,⟨(R u96 Z1650 96),Z5392,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),Z6288,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3455,Z7030,Z3455,Z3455⟩⟩,⟨⟨Z991,(R Z4767 u127 127),Z991,Z991⟩,⟨(R Z1971 u101 101),Z5516,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2762,(R Z6505 u89 89),Z2762,Z2762⟩,⟨Z3858,(R Z7305 u77 77),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4172,(R Z7460 u77 77),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z1314,Z5069,Z1314,Z1314⟩,⟨(R u74 Z2181 74),Z5812,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3009,Z6777,Z3009,Z3009⟩⟩,⟨⟨Z392,Z4362,(R Z7562 u82 82),Z392⟩,⟨(R u32 (R u29 Z1521 29) 32),(R Z5272 u100 100),(R u32 (R u29 Z1521 29) 32),(R u32 (R u29 Z1521 29) 32)⟩,⟨(R u37 Z2315 37),Z6064,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3193,(R Z6944 u77 77),Z3193,Z3193⟩⟩,⟨⟨(R Z692 u10 10),Z4606,Z7753,(R Z692 u10 10)⟩,⟨(R u2 Z1730 2),(R Z5430 u127 127),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2472 112),(R Z6334 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3564,(R Z7086 u82 82),Z3564,Z3564⟩⟩,⟨⟨(R Z1041 u82 82),(R Z4812 u127 127),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2010,Z5581,Z2010,Z2010⟩,⟨Z2796,Z6548,Z2796,Z2796⟩,⟨Z3882,(R Z7329 u83 83),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z288,Z4220,(R Z7483 u77 77),Z288⟩,⟨Z1374,Z5122,Z1374,Z1374⟩,⟨Z2219,Z5858,Z2219,Z2219⟩,⟨Z3060,(R Z6802 u82 82),Z3060,Z3060⟩⟩,⟨⟨(R u74 Z498 74),(R Z4418 u127 127),(R Z7598 u83 83),(R u74 Z498 74)⟩,⟨(R u32 (R u29 Z1573 29) 32),Z5308,(R u32 (R u29 Z1573 29) 32),(R u32 (R u29 Z1573 29) 32)⟩,⟨(R u48 Z2360 48),(R Z6112 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3235,(R Z6965 u83 83),Z3235,Z3235⟩⟩,⟨⟨Z748,Z4662,Z7787,Z748⟩,⟨Z1820,(R Z5453 u127 127),Z1820,Z1820⟩,⟨(R u113 Z2516 113),(R Z6361 u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3654,(R Z7118 u89 89),Z3654,Z3654⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4907,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u48 Z2039 48),(R Z5637 u127 127),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2861,Z6640,Z2861,Z2861⟩,⟨Z4014,Z7368,Z4014,Z4014⟩⟩⟩,⟨⟨⟨Z328,Z4266,(R (R Z7515 u82 82) u89 89),Z328⟩,⟨(R u32 Z1419 32),Z5184,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2238,Z5934,Z2238,Z2238⟩,⟨Z3098,(R Z6834 u89 89),Z3098,Z3098⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R Z4474 u100 100),(R Z7691 u89 89),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1630 32),Z5347,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2401,Z6155,Z2401,Z2401⟩,⟨Z3341,Z6996,Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4714,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u37 Z1925 37),Z5482,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6408 u83 83) u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3735,Z7154,Z3735,Z3735⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4954,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z5701 u127 127),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2891,Z6701,Z2891,Z2891⟩,⟨Z4062,(R (R Z7413 u77 77) u83 83),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4124,(R Z7447 u77 77),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u96 Z1238 96),(R Z5055 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2164,(R (R Z5788 u100 100) u127 127),Z2164,Z2164⟩,⟨Z2984,Z6742,Z2984,Z2984⟩⟩,⟨⟨Z374,(R Z4330 u100 100),(R Z7546 u82 82),Z374⟩,⟨(R u29 (R u21 Z1474 21) 29),Z5230,(R u29 (R u21 Z1474 21) 29),(R u29 (R u21 Z1474 21) 29)⟩,⟨(R u112 Z2287 112),Z6028,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3163,Z6896,Z3163,Z3163⟩⟩,⟨⟨(R u74 Z594 74),(R Z4568 u100 100),(R Z7721 u89 89),(R u74 Z594 74)⟩,⟨(R u96 Z1654 96),Z5397,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),(R (R Z6300 u77 77) u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3462,(R (R Z7068 u77 77) u82 82),Z3462,Z3462⟩⟩,⟨⟨Z997,Z4771,Z997,Z997⟩,⟨(R Z1975 u101 101),(R Z5543 u100 100),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z2770,(R Z6520 u89 89),Z2770,Z2770⟩,⟨Z3862,(R Z7310 u82 82),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z247,(R Z4186 u127 127),(R Z7471 u77 77),Z247⟩,⟨(R Z1330 u10 10),Z5073,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2192,(R Z5816 u127 127),Z2192,Z2192⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z6783 u77 77),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z404,(R Z4382 u100 100),(R (R Z7581 u83 83) u89 89),Z404⟩,⟨(R u32 Z1531 32),Z5283,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2342 u101 101),Z6080,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3204,(R Z6949 u82 82),Z3204,Z3204⟩⟩,⟨⟨(R u74 Z715 74),(R Z4620 u127 127),Z7760,(R u74 Z715 74)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5435,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2476 112),(R Z6342 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3591,(R Z7091 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u21 Z1096 21),(R Z4865 u100 100),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2022,(R Z5585 u127 127),Z2022,Z2022⟩,⟨Z2816,Z6561,Z2816,Z2816⟩,⟨Z3886,(R Z7346 u89 89),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4230,(R Z7488 u77 77),(R Z295 u66 66)⟩,⟨Z1380,(R Z5154 u100 100),Z1380,Z1380⟩,⟨Z2226,Z5863,Z2226,Z2226⟩,⟨Z3075,(R (R Z6807 u83 83) u89 89),Z3075,Z3075⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4434,(R Z7603 u83 83),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1577 32),Z5314,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),(R Z6119 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6982 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z769,Z4676,Z7824,Z769⟩,⟨Z1832,(R Z5468 u100 100),Z1832,Z1832⟩,⟨(R u113 Z2520 113),(R Z6373 u82 82),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3672,(R Z7123 u89 89),Z3672,Z3672⟩⟩,⟨⟨Z1148,(R Z4920 u127 127),Z1148,Z1148⟩,⟨(R u48 Z2047 48),Z5645,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2866,Z6660,Z2866,Z2866⟩,⟨Z4028,(R (R (R Z7398 u77 77) u82 82) u83 83),Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z335,Z4278,(R (R Z7519 u82 82) u89 89),Z335⟩,⟨(R u32 Z1426 32),Z5195,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,Z5950,Z2242,Z2242⟩,⟨Z3103,Z6839,Z3103,Z3103⟩⟩,⟨⟨Z544,Z4486,(R Z7695 u89 89),Z544⟩,⟨(R u32 Z1636 32),(R Z5374 u100 100),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),Z6168,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,Z7000,Z3395,Z3395⟩⟩,⟨⟨Z894,Z4724,Z894,Z894⟩,⟨(R u37 Z1931 37),Z5488,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u113 Z2712 113),(R Z6424 u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3760,Z7163,Z3760,Z3760⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4979,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2110,(R Z5706 u127 127),Z2110,Z2110⟩,⟨(R u113 Z2927 113),Z6712,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4070,(R (R Z7418 u77 77) u83 83),Z4070,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4138,(R Z7451 u77 77),Z158⟩,⟨(R u96 Z1245 96),Z5060,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2170,Z5796,Z2170,Z2170⟩,⟨(R Z2993 u114 114),(R Z6764 u77 77),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z379,Z4338,(R Z7551 u82 82),Z379⟩,⟨(R u29 (R u21 Z1481 21) 29),Z5235,(R u29 (R u21 Z1481 21) 29),(R u29 (R u21 Z1481 21) 29)⟩,⟨(R u37 Z2303 37),(R Z6041 u77 77),(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3180,Z6923,Z3180,Z3180⟩⟩,⟨⟨(R u74 Z605 74),(R Z4582 u100 100),(R Z7731 u89 89),(R u74 Z605 74)⟩,⟨(R u96 Z1658 96),(R Z5407 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2463 48),(R (R Z6308 u77 77) u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3467,(R Z7075 u77 77),Z3467,Z3467⟩⟩,⟨⟨Z1014,Z4779,Z1014,Z1014⟩,⟨(R u37 Z1988 37),Z5551,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2780,(R Z6529 u89 89),Z2780,Z2780⟩,⟨Z3874,(R Z7316 u82 82),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z267,Z4196,(R Z7475 u77 77),Z267⟩,⟨Z1360,Z5089,Z1360,Z1360⟩,⟨Z2203,(R Z5836 u127 127),Z2203,Z2203⟩,⟨(R (R Z3046 u115 115) u127 127),(R Z6789 u77 77),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4392,(R (R Z7586 u83 83) u89 89),(R u65 Z447 65)⟩,⟨(R u32 Z1535 32),(R Z5291 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2346 u77 77) u101 101),Z6088,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3208,(R Z6954 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z735,Z4634,Z7764,Z735⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5439,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2480 112),(R Z6347 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3615,(R Z7097 u83 83),Z3615,Z3615⟩⟩,⟨⟨(R u21 Z1102 21),Z4879,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2026 u101 101),(R Z5611 u100 100),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R (R Z2834 u115 115) u127 127),Z6580,(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩,⟨Z3982,(R Z7351 u89 89),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z300,Z4238,(R (R Z7494 u82 82) u83 83),Z300⟩,⟨(R (R Z1408 u83 83) u89 89),Z5161,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2230,(R Z5867 u127 127),Z2230,Z2230⟩,⟨Z3081,(R Z6814 u83 83),Z3081,Z3081⟩⟩,⟨⟨Z512,Z4444,(R Z7619 u83 83),Z512⟩,⟨(R u32 Z1581 32),Z5322,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),Z6133,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6987 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z773 u77 77),(R Z4690 u127 127),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1843,Z5474,Z1843,Z1843⟩,⟨Z2646,(R Z6381 u82 82),Z2646,Z2646⟩,⟨Z3680,Z7128,Z3680,Z3680⟩⟩,⟨⟨(R u21 Z1160 21),Z4924,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2064 112),(R Z5665 u100 100),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2872,Z6676,Z2872,Z2872⟩,⟨Z4042,(R (R Z7404 u77 77) u82 82),Z4042,Z4042⟩⟩⟩,⟨⟨⟨Z342,Z4288,(R Z7524 u82 82),Z342⟩,⟨(R u96 Z1440 96),Z5209,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),(R Z5973 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u29 Z3109 29),Z6844,(R u29 Z3109 29),(R u29 Z3109 29)⟩⟩,⟨⟨Z557,Z4496,(R Z7700 u89 89),Z557⟩,⟨(R u32 Z1642 32),(R Z5379 u100 100),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),(R Z6244 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3433,Z7017,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z4733,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1943,(R Z5498 u127 127),Z1943,Z1943⟩,⟨Z2748,(R Z6429 u83 83),Z2748,Z2748⟩,⟨Z3764,(R (R Z7293 u77 77) u82 82),Z3764,Z3764⟩⟩,⟨⟨(R u32 Z1209 32),Z4985,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2131,(R (R Z5760 u100 100) u127 127),Z2131,Z2131⟩,⟨Z2946,Z6721,Z2946,Z2946⟩,⟨Z4088,(R (R Z7422 u77 77) u83 83),Z4088,Z4088⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4102,(R (R Z7439 u77 77) u89 89),(R u65 Z31 65)⟩,⟨(R u32 Z1218 32),(R Z5001 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2138,(R (R Z5773 u100 100) u127 127),Z2138,Z2138⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z6729,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z351 u67 67),Z4302,(R Z7530 u82 82),(R Z351 u67 67)⟩,⟨(R u96 Z1451 96),Z5217,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z6005,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3152 u127 127),Z6869,(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨Z565,(R Z4512 u127 127),(R Z7713 u89 89),Z565⟩,⟨(R u96 Z1647 96),Z5384,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z6276,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3451,Z7027,Z3451,Z3451⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z4751,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1968,(R Z5505 u127 127),Z1968,Z1968⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z6448 u83 83),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z3830,(R Z7301 u77 77),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4162,(R Z7457 u77 77),(R (R Z188 u66 66) u67 67)⟩,⟨Z1307,Z5066,Z1307,Z1307⟩,⟨(R u74 Z2178 74),Z5809,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2999,Z6772,Z2999,Z2999⟩⟩,⟨⟨Z386,Z4352,(R Z7557 u82 82),Z386⟩,⟨(R u29 Z1489 29),Z5253,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u37 Z2312 37),Z6061,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3190,(R Z6939 u77 77),Z3190,Z3190⟩⟩,⟨⟨(R u29 Z628 29),Z4598,Z7740,(R u29 Z628 29)⟩,⟨Z1723,Z5423,Z1723,Z1723⟩,⟨(R u48 Z2468 48),(R Z6322 u77 77),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3515,(R (R Z7082 u82 82) u83 83),Z3515,Z3515⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4804,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1996,Z5563,Z1996,Z1996⟩,⟨(R Z2786 u114 114),Z6541,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3879,(R Z7325 u83 83),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z282,(R Z4214 u100 100),(R Z7480 u77 77),Z282⟩,⟨Z1371,Z5110,Z1371,Z1371⟩,⟨Z2214,Z5855,Z2214,Z2214⟩,⟨Z3054,(R Z6796 u82 82),Z3054,Z3054⟩⟩,⟨⟨(R u74 Z492 74),Z4406,(R Z7593 u83 83),(R u74 Z492 74)⟩,⟨(R u96 Z1560 96),Z5305,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2351 48),Z6108,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3232,(R (R Z6960 u83 83) u89 89),Z3232,Z3232⟩⟩,⟨⟨Z743,Z4654,Z7781,Z743⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),Z5446,(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨(R u112 Z2485 112),(R (R Z6357 u82 82) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3620,(R Z7103 u83 83),Z3620,Z3620⟩⟩,⟨⟨Z1141,Z4901,Z1141,Z1141⟩,⟨(R u48 Z2032 48),(R Z5624 u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2840,Z6600,Z2840,Z2840⟩,⟨Z3998,Z7361,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4258,(R (R Z7500 u82 82) u83 83),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1413,Z5172,Z1413,Z1413⟩,⟨Z2235,Z5879,Z2235,Z2235⟩,⟨Z3092,(R Z6830 u89 89),Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4458,(R Z7632 u83 83),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1624 u93 93) u127 127),Z5337,(R (R Z1624 u93 93) u127 127),(R (R Z1624 u93 93) u127 127)⟩,⟨(R u112 Z2389 112),Z6149,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3335,Z6992,Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4706 u127 127),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),Z5479,(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6398 u82 82),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3710,Z7140,Z3710,Z3710⟩⟩,⟨⟨Z1184,Z4946,Z1184,Z1184⟩,⟨(R Z2079 u100 100),(R Z5692 u127 127),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2887,Z6696,Z2887,Z2887⟩,⟨Z4056,(R (R Z7409 u77 77) u82 82),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4114,(R (R Z7443 u77 77) u89 89),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u96 Z1232 96),(R Z5028 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2159 u10 10),(R (R Z5785 u100 100) u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2978,(R Z6737 u89 89),Z2978,Z2978⟩⟩,⟨⟨Z357,Z4318,(R Z7535 u82 82),Z357⟩,⟨(R u96 Z1458 96),Z5226,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),Z6016,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3156 u93 93),Z6878,(R Z3156 u93 93),(R Z3156 u93 93)⟩⟩,⟨⟨Z590,(R Z4562 u100 100),(R Z7717 u89 89),Z590⟩,⟨(R u96 Z1651 96),Z5393,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2453 u127 127),(R (R Z6293 u77 77) u82 82),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3456,Z7032,Z3456,Z3456⟩⟩,⟨⟨Z992,Z4768,Z992,Z992⟩,⟨(R Z1972 u101 101),(R Z5520 u127 127),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2763,(R Z6512 u89 89),Z2763,Z2763⟩,⟨Z3859,(R Z7306 u77 77),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4174,(R Z7468 u77 77),(R (R Z192 u67 67) u100 100)⟩,⟨Z1316,Z5070,Z1316,Z1316⟩,⟨(R u74 Z2182 74),(R Z5813 u127 127),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3018,Z6778,Z3018,Z3018⟩⟩,⟨⟨Z395,(R Z4366 u127 127),(R Z7566 u82 82),Z395⟩,⟨(R u32 (R u29 Z1522 29) 32),(R (R Z5276 u100 100) u127 127),(R u32 (R u29 Z1522 29) 32),(R u32 (R u29 Z1522 29) 32)⟩,⟨Z2318,Z6068,Z2318,Z2318⟩,⟨Z3201,(R Z6945 u77 77),Z3201,Z3201⟩⟩,⟨⟨(R Z694 u10 10),Z4610,Z7755,(R Z694 u10 10)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5431,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2473 112),(R Z6336 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3566,(R Z7088 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u29 (R u21 Z1044 21) 29),Z4833,(R u29 (R u21 Z1044 21) 29),(R u29 (R u21 Z1044 21) 29)⟩,⟨Z2013,Z5582,Z2013,Z2013⟩,⟨Z2797,Z6552,Z2797,Z2797⟩,⟨Z3883,(R Z7330 u83 83),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z289,Z4222,(R Z7484 u77 77),Z289⟩,⟨Z1375,Z5133,Z1375,Z1375⟩,⟨Z2223,(R Z5859 u127 127),Z2223,Z2223⟩,⟨Z3066,(R Z6803 u82 82),Z3066,Z3066⟩⟩,⟨⟨(R u74 Z501 74),Z4422,(R Z7599 u83 83),(R u74 Z501 74)⟩,⟨(R u32 (R u29 Z1574 29) 32),(R Z5309 u127 127),(R u32 (R u29 Z1574 29) 32),(R u32 (R u29 Z1574 29) 32)⟩,⟨(R u48 Z2361 48),(R Z6113 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3236,(R Z6966 u83 83),Z3236,Z3236⟩⟩,⟨⟨Z749,Z4666,Z7792,Z749⟩,⟨Z1821,(R Z5464 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2517 113),(R Z6365 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3656,(R Z7119 u89 89),Z3656,Z3656⟩⟩,⟨⟨(R Z1145 u85 85),Z4913,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2041 48),Z5638,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2862,Z6648,Z2862,Z2862⟩,⟨Z4018,Z7377,Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z329,Z4268,(R (R Z7516 u82 82) u89 89),Z329⟩,⟨(R u32 Z1420 32),Z5185,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2239,Z5938,Z2239,Z2239⟩,⟨Z3099,(R Z6835 u89 89),Z3099,Z3099⟩⟩,⟨⟨Z539,(R Z4476 u100 100),(R Z7692 u89 89),Z539⟩,⟨(R u32 Z1632 32),(R Z5351 u127 127),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2402 48),Z6156,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3392,Z6997,Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z4718 u127 127),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u37 Z1927 37),Z5483,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),(R Z6409 u83 83),(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,⟨Z3741,Z7158,Z3741,Z3741⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4959,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z5702,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2892,Z6704,Z2892,Z2892⟩,⟨Z4064,(R (R Z7414 u77 77) u83 83),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u10 10),Z4126,(R Z7448 u77 77),(R (R u2 Z61 2) u10 10)⟩,⟨(R u96 Z1241 96),Z5057,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2166 74),Z5792,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2985,Z6743,Z2985,Z2985⟩⟩,⟨⟨Z375,(R Z4332 u100 100),(R Z7547 u82 82),Z375⟩,⟨(R u29 Z1476 29),Z5231,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2292 u100 100),Z6029,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3175,Z6897,Z3175,Z3175⟩⟩,⟨⟨(R u74 Z595 74),(R Z4570 u100 100),(R Z7726 u89 89),(R u74 Z595 74)⟩,⟨(R u96 Z1655 96),Z5398,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2460 48),(R (R Z6305 u77 77) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3463,(R (R Z7069 u77 77) u83 83),Z3463,Z3463⟩⟩,⟨⟨Z999,(R Z4774 u100 100),Z999,Z999⟩,⟨Z1976,(R Z5547 u100 100),Z1976,Z1976⟩,⟨Z2774,(R Z6524 u89 89),Z2774,Z2774⟩,⟨Z3863,(R Z7311 u82 82),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z261,Z4190,(R Z7472 u77 77),Z261⟩,⟨(R Z1333 u10 10),Z5079,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2193,Z5824,Z2193,Z2193⟩,⟨Z3028,(R Z6784 u77 77),Z3028,Z3028⟩⟩,⟨⟨Z405,(R Z4384 u100 100),(R (R Z7582 u83 83) u89 89),Z405⟩,⟨(R u32 Z1532 32),Z5287,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6081,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3205,(R Z6950 u82 82),Z3205,Z3205⟩⟩,⟨⟨(R u74 Z716 74),Z4626,Z7761,(R u74 Z716 74)⟩,⟨Z1765,Z5436,Z1765,Z1765⟩,⟨(R u112 Z2477 112),(R Z6344 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3595,(R Z7093 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u21 Z1099 21),Z4871,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2023,(R Z5588 u100 100),Z2023,Z2023⟩,⟨Z2817,Z6564,Z2817,Z2817⟩,⟨Z3974,(R Z7347 u89 89),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4232,(R (R (R Z7490 u82 82) u83 83) u89 89),(R Z296 u66 66)⟩,⟨Z1382,Z5157,Z1382,Z1382⟩,⟨Z2227,Z5864,Z2227,Z2227⟩,⟨Z3077,(R Z6808 u83 83),Z3077,Z3077⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4436,(R Z7614 u83 83),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1578 32),Z5318,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2375 112),Z6129,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6983 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z770,Z4678,Z7838,Z770⟩,⟨Z1834,(R Z5470 u100 100),Z1834,Z1834⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z6376 u82 82),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3674,(R Z7124 u89 89),Z3674,Z3674⟩⟩,⟨⟨(R u21 Z1149 21),Z4921,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2048 48),(R Z5646 u127 127),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2867,Z6664,Z2867,Z2867⟩,⟨Z4030,(R (R (R Z7400 u77 77) u82 82) u89 89),Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z336,Z4280,(R (R Z7520 u82 82) u89 89),Z336⟩,⟨(R u32 Z1430 32),(R Z5198 u100 100),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z5951,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3104,Z6841,Z3104,Z3104⟩⟩,⟨⟨Z545,Z4490,(R Z7696 u89 89),Z545⟩,⟨(R u32 Z1637 32),(R Z5375 u100 100),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2406 48),(R Z6234 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3397,Z7004,Z3397,Z3397⟩⟩,⟨⟨(R u2 Z895 2),(R Z4726 u127 127),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u37 Z1932 37),Z5489,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R u113 Z2718 113),(R Z6425 u83 83),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3761,Z7167,Z3761,Z3761⟩⟩,⟨⟨Z1201,(R Z4981 u100 100),Z1201,Z1201⟩,⟨Z2113,(R Z5707 u127 127),Z2113,Z2113⟩,⟨(R u113 Z2930 113),(R Z6717 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z4074,(R (R Z7419 u77 77) u83 83),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4142,(R Z7452 u77 77),Z159⟩,⟨(R u96 Z1247 96),Z5061,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2171 74),Z5797,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z2994 u114 114),(R Z6765 u82 82),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z380,Z4342,(R Z7552 u82 82),Z380⟩,⟨(R u29 (R u21 Z1483 21) 29),(R Z5237 u100 100),(R u29 (R u21 Z1483 21) 29),(R u29 (R u21 Z1483 21) 29)⟩,⟨(R u37 Z2304 37),(R Z6042 u77 77),(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3181,Z6930,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z606 74),(R (R Z4586 u100 100) u127 127),(R Z7732 u89 89),(R u74 Z606 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5411 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2464 48),(R Z6309 u77 77),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3508,(R Z7077 u77 77),Z3508,Z3508⟩⟩,⟨⟨Z1015,Z4782,Z1015,Z1015⟩,⟨(R u37 Z1989 37),Z5555,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R Z2781 u114 114),(R Z6532 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3875,(R Z7318 u82 82),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z275,Z4198,(R Z7476 u77 77),Z275⟩,⟨Z1362,Z5093,Z1362,Z1362⟩,⟨Z2204,(R Z5837 u127 127),Z2204,Z2204⟩,⟨(R (R Z3047 u115 115) u127 127),(R Z6791 u77 77),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨(R u74 Z486 74),Z4394,(R Z7588 u83 83),(R u74 Z486 74)⟩,⟨(R u96 Z1556 96),Z5292,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z6092,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3210,(R Z6955 u82 82),Z3210,Z3210⟩⟩,⟨⟨Z737,Z4638,Z7767,Z737⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5440,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2481 112),(R Z6348 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,(R Z7098 u83 83),Z3616,Z3616⟩⟩,⟨⟨(R u21 Z1104 21),Z4883,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2027 u101 101),(R (R Z5616 u100 100) u127 127),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R (R Z2835 u115 115) u127 127),Z6584,(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩,⟨Z3984,(R Z7352 u89 89),Z3984,Z3984⟩⟩⟩,⟨⟨⟨Z308,Z4242,(R (R Z7495 u82 82) u83 83),Z308⟩,⟨(R Z1409 u89 89),Z5163,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2231,Z5869,Z2231,Z2231⟩,⟨Z3082,(R Z6815 u83 83),Z3082,Z3082⟩⟩,⟨⟨Z518,Z4446,(R Z7621 u83 83),Z518⟩,⟨(R u32 Z1582 32),(R Z5330 u100 100),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),Z6136,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6988 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z774 u77 77),(R Z4692 u127 127),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1844,Z5475,Z1844,Z1844⟩,⟨Z2647,(R Z6384 u82 82),Z2647,Z2647⟩,⟨Z3683,Z7130,Z3683,Z3683⟩⟩,⟨⟨(R u21 Z1161 21),Z4932,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 Z2065 112),(R Z5666 u100 100),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2876,Z6680,Z2876,Z2876⟩,⟨(R Z4046 u127 127),(R (R Z7405 u77 77) u82 82),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨Z346,Z4290,(R Z7525 u82 82),Z346⟩,⟨(R u96 Z1444 96),(R Z5212 u100 100),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),(R Z5977 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u29 Z3115 29),Z6846,(R u29 Z3115 29),(R u29 Z3115 29)⟩⟩,⟨⟨(R Z559 u67 67),Z4498,(R Z7701 u89 89),(R Z559 u67 67)⟩,⟨(R u96 Z1643 96),(R Z5380 u100 100),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),(R Z6252 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3434,Z7018,Z3434,Z3434⟩⟩,⟨⟨Z941,Z4734,Z941,Z941⟩,⟨Z1950,Z5499,Z1950,Z1950⟩,⟨Z2749,(R Z6432 u83 83),Z2749,Z2749⟩,⟨Z3826,(R (R Z7294 u77 77) u83 83),Z3826,Z3826⟩⟩,⟨⟨(R u32 Z1210 32),(R Z4990 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2133,(R Z5764 u100 100),Z2133,Z2133⟩,⟨Z2958,Z6722,Z2958,Z2958⟩,⟨Z4090,(R (R Z7434 u77 77) u89 89),Z4090,Z4090⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33685 ok33685)
