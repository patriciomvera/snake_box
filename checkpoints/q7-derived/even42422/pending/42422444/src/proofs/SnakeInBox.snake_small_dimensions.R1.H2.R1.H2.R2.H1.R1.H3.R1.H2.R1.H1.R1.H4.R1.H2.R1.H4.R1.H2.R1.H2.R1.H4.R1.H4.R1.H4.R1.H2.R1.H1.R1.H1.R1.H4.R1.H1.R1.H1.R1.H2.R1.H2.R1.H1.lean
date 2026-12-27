import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s35414 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3539297) (lf 9002956961756329164850) (lf 1204363)) (node (lf 1417261) (lf 963856090486456348) (lf 1417261) (lf 1417261)) (node (lf 2105505) (lf 9371909876321398472788) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 675618010907656204) (lf 1777873) (lf 1777873))) (node (node (lf 26939175837705) (lf 7895963147455695224848) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879702701) (lf 963857189998084126) (lf 11879702701) (lf 11879702701)) (node (lf 130855844044942) (lf 801729253887852558) (lf 130855844044942) (lf 130855844044942)) (node (lf 17114718383) (lf 9002677718788222386190) (lf 17114718383) (lf 17114718383))) (node (node (lf 84628054252200188107210760) (lf 6420223625954293252120) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 65424633258007) (lf 9372026947921477763116) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771141) (lf 882798996258062378) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554793) (lf 9002893894868871446548) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3489988645) (lf 7527046286976412385308) (lf 3489988645) (lf 3489988645)) (node (lf 1126004372998078634) (lf 9371927874227233570870) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122060556427474) (lf 765686706262343688) (lf 122060556427474) (lf 122060556427474)) (node (lf 3375377) (lf 7231925407792333471780) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 127557442535506) (lf 40134926016521)) (node (lf 130304812884139) (lf 8043537107742221467678) (lf 130304812884139) (lf 130304812884139)) (node (lf 12101460473106039078920) (lf 141296371073032) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 62129453998121) (lf 10066509836) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013723795) (lf 7379517363785671557136) (lf 12013723795) (lf 12013723795)) (node (lf 102816619602099) (lf 7379517376979811090472) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948559) (lf 1157532866306408468) (lf 16174948559) (lf 16174948559)) (node (lf 132507057660081) (lf 7748515294555805351950) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6040043548) (lf 7896026202248525037592) (lf 6040043548) (lf 6040043548)) (node (lf 135801968320663) (lf 9371783754641110941742) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470487) (lf 1157560356110778418) (lf 52232641470487) (lf 52232641470487)) (node (lf 69277487677498) (lf 9003083046053221351444) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 12282306727) (lf 9371729701549977747484) (lf 12282306727) (lf 12282306727)) (node (lf 12684992669) (lf 8855419042361449857082) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 5534689829625983565832) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 7231925408891845099558) (lf 3522845) (lf 3522845)))) (node (node (node (lf 42334217707533) (lf 6715299469142098378768) (lf 135255903092846) (lf 42334217707533)) (node (lf 61026049810447) (lf 6863008537417445982238) (lf 61026049810447) (lf 61026049810447)) (node (lf 639052) (lf 1157555955245629448) (lf 639052) (lf 639052)) (node (lf 1117024664621220008) (lf 1062947375842476044) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 117108525703317) (lf 9371864802941729341456) (lf 117108525703317) (lf 117108525703317)) (node (lf 64324987412501) (lf 8855364989270316662824) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211795902611) (lf 1071945232067444758) (lf 118211795902611) (lf 118211795902611)) (node (lf 16645005524) (lf 8781695092272004923406) (lf 16645005524) (lf 16645005524))) (node (node (lf 120958896832669) (lf 981868289972715544) (lf 120958896832669) (lf 120958896832669)) (node (lf 12416639157) (lf 954858786836348974) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 17248911468) (lf 5973401685) (lf 5973401685)) (node (lf 69827243729007) (lf 8707628897198181531670) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 101716168335525) (lf 7379535384781250838556) (lf 101716168335525) (lf 101716168335525)) (node (lf 17114325179) (lf 1080973870054113352) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 93467615510536) (lf 14967070935) (lf 14967070935)) (node (lf 3473719) (lf 7231925411090868355114) (lf 3473719) (lf 3473719)))) (node (node (node (lf 96217938927759) (lf 8855139796094808195088) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 9371783745845017919518) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472298815684) (lf 270348) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1957999) (lf 16778215436) (lf 1957999) (lf 1957999))) (node (node (lf 5838921751) (lf 6715317487938654404632) (lf 5838921751) (lf 5838921751)) (node (lf 103915996881045) (lf 8855220876281263800364) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 1157518573862993958) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204444672183) (lf 90169885884436) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 999903581619609750) (lf 9150296715071022415900) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 67623924949035) (lf 9371909858729212428340) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368537) (lf 1126027460996972648) (lf 14564368537) (lf 14564368537)) (node (lf 9445881518900173848766) (lf 135249997512726) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8560118009301034123400) (lf 8855355975473992138780) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1056817) (lf 8043744299713359953998) (lf 1056817) (lf 1056817)) (node (lf 761937) (lf 127552476479496) (lf 761937) (lf 761937)) (node (lf 3490125) (lf 9002956957358282653738) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 319497) (lf 3457393) (lf 115461874925636) (lf 319497)) (node (lf 59926403964965) (lf 981870488995971100) (lf 59926403964965) (lf 59926403964965)) (node (lf 46184589230149) (lf 9371927891819419615318) (lf 46184589230149) (lf 46184589230149)) (node (lf 1712289) (lf 738671705165299724) (lf 1712289) (lf 1712289))) (node (node (lf 82209907429036952849072136) (lf 6420241635954756255760) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11879686313) (lf 9371927861033094037534) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 10805690382) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 6125057700878335901710) (lf 1974385) (lf 1974385))) (node (node (lf 119307280507017) (lf 8855193843688383250456) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107957927) (lf 7379517380278345973806) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 17248370730) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445854497302812360920) (lf 129752305074196) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 98967590600869) (lf 774704906136551452) (lf 98967590600869) (lf 98967590600869)) (node (lf 8389107771) (lf 1144014369366966326) (lf 8389107771) (lf 8389107771)) (node (lf 137453853434066) (lf 945830694041518088) (lf 137453853434066) (lf 137453853434066)) (node (lf 3490065) (lf 127554355527716) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110511187435657) (lf 3506557) (lf 135254024044626) (lf 110511187435657)) (node (lf 8707709976289488486564) (lf 7527046288075924013086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455598217) (lf 738678858701897736) (lf 114912455598217) (lf 114912455598217)) (node (lf 61579698176040) (lf 11006148620) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 1220629) (lf 9371765723749927010320) (lf 1220629) (lf 1220629)) (node (lf 837769598330101906) (lf 819747499480105000) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027432081) (lf 945837291111456788) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464106941382832) (lf 127552879132686) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1946329101) (lf 8043618169236979400728) (lf 1946329101) (lf 1946329101)) (node (lf 9076626847213796245654) (lf 7600977388355065577518) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 13154394180) (lf 119311441748119) (lf 119311441748119)) (node (lf 139654822838458) (lf 8707601875600417259542) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 31338833174565) (lf 8043591149838238384156) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228341807) (lf 9372026955618059157562) (lf 4228341807) (lf 4228341807)) (node (lf 14832738461) (lf 81372987424776) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 7748515307749944885286) (lf 3522847) (lf 3522847)))) (node (node (node (lf 41784394874893) (lf 7895891089861657165840) (lf 137455463252086) (lf 41784394874893)) (node (lf 97318524510375) (lf 8043600158137004769310) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436448837) (lf 1125988426656464904) (lf 5436448837) (lf 5436448837)) (node (lf 62129722466349) (lf 945863679390810124) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 954848893111279762) (lf 927820696397660176) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 101716973740197) (lf 7896161319033439420456) (lf 101716973740197) (lf 101716973740197)) (node (lf 117661972979858) (lf 747687708901818404) (lf 117661972979858) (lf 117661972979858)) (node (lf 136355885252788) (lf 9076870019049658892302) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 4228112407) (lf 1143997876692549656) (lf 4228112407) (lf 4228112407)) (node (lf 12416622761) (lf 9371927869829187059758) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 16375619700) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634616894) (lf 7231925400095752077334) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101716168335497) (lf 8855274910680699322396) (lf 101716168335497) (lf 101716168335497)) (node (lf 12819226783) (lf 8043708269816829296716) (lf 12819226783) (lf 12819226783)) (node (lf 14967038159) (lf 9224137723566407106568) (lf 14967038159) (lf 14967038159)) (node (lf 3408193) (lf 7748515309948968140842) (lf 3408193) (lf 3408193)))) (node (node (node (lf 113811198697611) (lf 6198817656675055681552) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959783715618958) (lf 900806795214782494) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 129757137707204) (lf 141302814277644) (lf 129757137707204) (lf 129757137707204)) (node (lf 69826438094895) (lf 1098993765584617484) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118208171548823) (lf 8043483061248158040088) (lf 118208171548823) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 7527109346167288709164) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 11140382753) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783959) (lf 91269397528596) (lf 17114783959) (lf 17114783959))) (node (node (lf 270367) (lf 6420223628153316507676) (lf 270367) (lf 270367)) (node (lf 103916399648939) (lf 900819989354315830) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 1157560360003092588) (lf 1794139) (lf 1794139)) (node (lf 1056889) (lf 8781596017478249103382) (lf 1056889) (lf 1056889))) (node (node (lf 3087368235) (lf 7896134290838605381660) (lf 3087368235) (lf 3087368235)) (node (lf 1564849) (lf 9371909873022863589454) (lf 1564849) (lf 1564849)) (node (lf 1056849) (lf 135249057988616) (lf 1056849) (lf 1056849)) (node (lf 3391829) (lf 7748515314347014651954) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1179963994568507400) (lf 3375481) (lf 134153572876356) (lf 1179963994568507400)) (node (lf 26941055082509) (lf 1144000075715805212) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747322053) (lf 9372026973210245202010) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908903) (lf 9932275724) (lf 1908903) (lf 1908903))) (node (node (lf 792721505079378056) (lf 9371720687753653223440) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 16174686377) (lf 7527046293573482151976) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 1157554856136638478) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 7748380186566983991310) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7969822190145161576596) (lf 6715398552731947221016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015642841255) (lf 8855256906177794457646) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406036) (lf 1157562554597195818) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445854496202495295672) (lf 137448886583316) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1368103) (lf 6862972507520915324956) (lf 1368103) (lf 1368103)) (node (lf 4094009373) (lf 918836586887086138) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 5460875831733246869512) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 135250937036836) (lf 3424537) (lf 3424537)))) (node (node (node (lf 109961364504713) (lf 3408255) (lf 134155988795496) (lf 109961364504713)) (node (lf 1062952877965025444) (lf 7379481342685233922078) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 128107132035209) (lf 801729253485199368) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145129) (lf 1044926379994693644) (lf 16175145129) (lf 16175145129))) (node (node (lf 28589181566997) (lf 7600959357463881646096) (lf 28589181566997) (lf 28589181566997)) (node (lf 102266796662930) (lf 7822320299542938452008) (lf 102266796662930) (lf 102266796662930)) (node (lf 8855378520966094717072) (lf 1157559254585868308) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727597867061) (lf 135249460641806) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6241361933) (lf 900803496679899160) (lf 6241361933) (lf 6241361933)) (node (lf 3825655833) (lf 7896134300734210031662) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068439) (lf 1157559257807093828) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727329366109) (lf 6567788570245471715350) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31338833174537) (lf 6863008536317934354460) (lf 31338833174537) (lf 31338833174537)) (node (lf 4228309023) (lf 8855365006862502707272) (lf 4228309023) (lf 4228309023)) (node (lf 8523604059) (lf 6272568599774962565128) (lf 8523604059) (lf 8523604059)) (node (lf 3506473) (lf 130853024677926) (lf 3506473) (lf 3506473)))) (node (node (node (lf 43432789811215) (lf 6198808649475800924176) (lf 9076861049233799479378) (lf 43432789811215)) (node (lf 131403519221903) (lf 7527109338470707314718) (lf 131403519221903) (lf 131403519221903)) (node (lf 5167947789) (lf 141297176444940) (lf 5167947789) (lf 5167947789)) (node (lf 61579966644268) (lf 1098986069003108364) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 1237015) (lf 9371900831738748370960) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 8855401018067335692328) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972369477) (lf 1157532867380150308) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528440148023) (lf 7231799298206673846292) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6375858207) (lf 6715326497336932417564) (lf 6375858207) (lf 6375858207)) (node (lf 16711622825) (lf 1144009971320455214) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 16778535034) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889951) (lf 7748515298953851863062) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 101716168319113) (lf 7600959364060951412764) (lf 101716168319113) (lf 101716168319113)) (node (lf 516157) (lf 9371900864724097204300) (lf 516157) (lf 516157)) (node (lf 14966972575) (lf 9224173752363426136072) (lf 14966972575) (lf 14966972575)) (node (lf 3522881) (lf 127554758180906) (lf 3522881) (lf 3522881)))) (node (node (node (lf 927837191354318991) (lf 7526983229984559317008) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3288719377) (lf 7822347315643144585246) (lf 3288719377) (lf 3288719377)) (node (lf 7449862223) (lf 141303753916428) (lf 7449862223) (lf 7449862223)) (node (lf 69276682272814) (lf 6051198666989325418510) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 819742003801809042) (lf 6420178589958019465240) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9002857884217955877012) (lf 9371864818334892130348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771155) (lf 945847192018108454) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050661371592886) (lf 93468420816916) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319071) (lf 7600815248872875294748) (lf 1319071) (lf 1319071)) (node (lf 138001528610995) (lf 8855364996966898057270) (lf 138001528610995) (lf 138001528610995)) (node (lf 778331) (lf 1126030759531855982) (lf 778331) (lf 778331)) (node (lf 2105585) (lf 8707908120375079010326) (lf 2105585) (lf 2105585))) (node (node (lf 96218878664843) (lf 7896161312436369653788) (lf 96218878664843) (lf 96218878664843)) (node (lf 1548465) (lf 9371927887421373104206) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 8781596009781667708936) (lf 1827033) (lf 1827033)) (node (lf 3539285) (lf 127555295051826) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 4899151881) (lf 3473785) (lf 8707809066472044118084) (lf 4899151881)) (node (lf 97318390292645) (lf 7379454321087469649950) (lf 97318390292645) (lf 97318390292645)) (node (lf 14228750533) (lf 1144050653250683000) (lf 14228750533) (lf 14228750533)) (node (lf 135255904026790) (lf 1107966880112607244) (lf 135255904026790) (lf 135255904026790))) (node (node (lf 936845490254913672) (lf 7822203192758487072784) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 31889461510195) (lf 7600842277067709333544) (lf 31889461510195) (lf 31889461510195)) (node (lf 5436416017) (lf 1157562552718147598) (lf 5436416017) (lf 5436416017)) (node (lf 132507192107217) (lf 7748434229762512535566) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6107160605) (lf 783709906368053272) (lf 6107160605) (lf 6107160605)) (node (lf 135801968418983) (lf 8043618181331607306286) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 17248436274) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 8707908119275567382548) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3691372583) (lf 7895990175650529263644) (lf 3691372583) (lf 3691372583)) (node (lf 12685107373) (lf 927843786141843514) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 78074452492296) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 9224317882944665042980) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11476787339) (lf 3539327) (lf 134156257230956) (lf 11476787339)) (node (lf 34637770743847) (lf 783713204902936606) (lf 34637770743847) (lf 34637770743847)) (node (lf 1044953874296242312) (lf 17248092168) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136905372803273) (lf 882803388063301644) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 99516071190675) (lf 8855337954478412857360) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538661834789) (lf 9371846801737359360040) (lf 33538661834789) (lf 33538661834789)) (node (lf 5772050515) (lf 10067386390) (lf 5772050515) (lf 5772050515)) (node (lf 68177774944308) (lf 8781596013080202592270) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 121508719730837) (lf 7896161310237346398232) (lf 121508719730837) (lf 121508719730837)) (node (lf 8120639541) (lf 927837189072076846) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270019068054) (lf 17248698450) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 114852675792889672658288700) (lf 7231889371298733047830) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57728185999369) (lf 8043600157037493141532) (lf 57728185999369) (lf 57728185999369)) (node (lf 8523341855) (lf 8855392028460266979400) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 90169080578056) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 8560235097389424853030) (lf 3457327) (lf 3457327)))) (node (node (node (lf 43433863667727) (lf 7379400270195359711248) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904783) (lf 8043618172535514284062) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928551661581) (lf 93469293232140) (lf 59928551661581) (lf 59928551661581)) (node (lf 16108069036) (lf 15838576652) (lf 16108069036) (lf 16108069036))) (node (node (lf 47832447000599) (lf 9372026932528314974224) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322573461) (lf 9372026945722454507560) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158341) (lf 17248321572) (lf 64327135158341) (lf 64327135158341)) (node (lf 65978684325942) (lf 8707538824106122330132) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 105014031999119) (lf 7822131141761518780444) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094124083) (lf 9371765743541136310324) (lf 4094124083) (lf 4094124083)) (node (lf 16711885015) (lf 1157559258746617938) (lf 16711885015) (lf 16711885015)) (node (lf 140204578693311) (lf 127553416003606) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 6789194545579406164104) (lf 8855337961075482624028) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 499761) (lf 9372062994310682837068) (lf 499761) (lf 499761)) (node (lf 778329) (lf 8707745983091911983112) (lf 778329) (lf 778329)) (node (lf 3457353) (lf 135251339690026) (lf 3457353) (lf 3457353)))) (node (node (node (lf 26939175854093) (lf 6346436645261274316816) (lf 26939175854093) (lf 26939175854093)) (node (lf 7583703085) (lf 7896161313535881281566) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 1157515273717448718) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 7748299121773691174926) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 963870386419851410) (lf 7822131139562495524888) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 65424767508531) (lf 927836089560449068) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510330785941) (lf 1157559255793827878) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528440295481) (lf 97866467393556) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351717) (lf 756690507627036700) (lf 1351717) (lf 1351717)) (node (lf 9224227824150620029098) (lf 8855392018564662329398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8255135827) (lf 1157562559697469558) (lf 8255135827) (lf 8255135827)) (node (lf 3514795) (lf 9224480004834669281302) (lf 3514795) (lf 3514795))) (node (node (lf 102266259734699) (lf 9371900838335818137628) (lf 102266259734699) (lf 102266259734699)) (node (lf 1515681) (lf 9372062995410194464846) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 8781713103371979554824) (lf 1810649) (lf 1810649)) (node (lf 3440993) (lf 135251876560946) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1196170) (lf 3375473) (lf 9076743938051301589042) (lf 1196170)) (node (lf 26941055131685) (lf 9371909845535072895004) (lf 26941055131685) (lf 26941055131685)) (node (lf 9445588753034933305504) (lf 1080980467123880020) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 9529573388) (lf 2105561) (lf 2105561))) (node (node (lf 82208726765350394861289480) (lf 8043537100045640073232) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879702697) (lf 8855419026968287068190) (lf 11879702697) (lf 11879702697)) (node (lf 1071978771065200782) (lf 1157522970298957838) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16040714415) (lf 9224038647673139658766) (lf 16040714415) (lf 16040714415))) (node (node (lf 84628054252200188107194376) (lf 6715371531134182948888) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 65424633159703) (lf 1144008871808827436) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307415701) (lf 11408850977) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775554777) (lf 9224254823753788719124) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3490021413) (lf 7895981168451274506268) (lf 3490021413) (lf 3490021413)) (node (lf 4094124085) (lf 1080963974449463350) (lf 4094124085) (lf 4094124085)) (node (lf 1126021967399051474) (lf 801715503818178568) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3408145) (lf 97867541135396) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 129756465823826) (lf 40134926082057)) (node (lf 130304007577765) (lf 8855193846986918133790) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532535098593320968) (lf 725157614459142152) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66527500509225) (lf 1044917583901540364) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14161207443) (lf 7822239221555506102288) (lf 14161207443) (lf 14161207443)) (node (lf 100617462112403) (lf 7822239234749645635624) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448465) (lf 10805739540) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464107210014928) (lf 8781532962685419290638) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6040272924) (lf 8855256894083166552088) (lf 6040272924) (lf 6040272924)) (node (lf 7010591510958326464662) (lf 7600959373956556062766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 1157562555134066738) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578660539) (lf 6125057705276382412822) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12282355879) (lf 6862999529118679597084) (lf 12282355879) (lf 12282355879)) (node (lf 851282596235411612) (lf 9150566947541339553850) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832853149) (lf 6051198663690790535176) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 97867675353126) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42334217805837) (lf 7379382255796850196496) (lf 137454926381166) (lf 42334217805837)) (node (lf 61026049777679) (lf 7379517371482252951582) (lf 61026049777679) (lf 61026049777679)) (node (lf 737356) (lf 1098966828892192776) (lf 737356) (lf 737356)) (node (lf 1941613) (lf 1098976173398310924) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 7822347307946563190800) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987297813) (lf 9150512894450206359592) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410819158163) (lf 1157559254720086038) (lf 120410819158163) (lf 120410819158163)) (node (lf 16645005492) (lf 9224416950041839468558) (lf 16645005492) (lf 16645005492))) (node (node (lf 990895282853224596) (lf 1080947481775046680) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12416639145) (lf 9150548926545760272430) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 15973228654) (lf 5973401673) (lf 5973401673)) (node (lf 69826975227999) (lf 9002776802378071228438) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 92919941079177) (lf 7527109337371195686940) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819292335) (lf 9372026963314640552008) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 7748398197666958622728) (lf 14967070927) (lf 14967070927)) (node (lf 3522871) (lf 97867943788586) (lf 3522871) (lf 3522871)))) (node (node (node (lf 113810124972175) (lf 9150287701274697891856) (lf 113810124972175) (lf 113810124972175)) (node (lf 7010555477762724118670) (lf 7600959365160463040542) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 120960239378628) (lf 1318924) (lf 120960239378628) (lf 120960239378628)) (node (lf 69826572574799) (lf 1044950569250865164) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 100615582834835) (lf 6862891440528599253016) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702859460773) (lf 783720901484331052) (lf 134702859460773) (lf 134702859460773)) (node (lf 51132995510293) (lf 1157522971909570598) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 8560027921910960783380) (lf 16712130775) (lf 16712130775))) (node (node (lf 999903581619609742) (lf 711654511353249820) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8254873651) (lf 9372026952319524274228) (lf 8254873651) (lf 8254873651)) (node (lf 16711885001) (lf 1157562558757945448) (lf 16711885001) (lf 16711885001)) (node (lf 2105473) (lf 137449020801046) (lf 2105473) (lf 2105473))) (node (node (lf 8560118009301034107016) (lf 918820094212669468) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 96718788214909369626001440) (lf 8855401038958056620110) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056861) (lf 129751499767816) (lf 1056861) (lf 1056861)) (node (lf 3359055) (lf 9076743933653255077930) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 188431) (lf 3482023) (lf 127556503011396) (lf 188431)) (node (lf 33538124898317) (lf 9371927859933582409756) (lf 33538124898317) (lf 33538124898317)) (node (lf 5100863557) (lf 1080981566635507798) (lf 5100863557) (lf 5100863557)) (node (lf 9445732885817342951584) (lf 765693303332175884) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 82209907429036952849055752) (lf 7527046280379342618640) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879686289) (lf 1080950780309930014) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 9530515470) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946281) (lf 90169483231246) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094446217) (lf 756688308603781144) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957911) (lf 7600878309163263246382) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 1157552658992398378) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812360888) (lf 130851816718356) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11544101029) (lf 9371720694350722990108) (lf 11544101029) (lf 11544101029)) (node (lf 4094074925) (lf 8043681238323460374586) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 1044909887320064008) (lf 6241869909) (lf 6241869909)) (node (lf 3522833) (lf 129753378816036) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110512261177481) (lf 3539325) (lf 137453047332946) (lf 110512261177481)) (node (lf 1062946280693907620) (lf 8043555122140730982430) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107668906181) (lf 747686057956655112) (lf 128107668906181) (lf 128107668906181)) (node (lf 65977744687144) (lf 882796790993436684) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 29139004497941) (lf 7527109330774125920272) (lf 29139004497941) (lf 29139004497941)) (node (lf 102266796671155) (lf 9371765736944066543656) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948553) (lf 1157540562887917588) (lf 16174948553) (lf 16174948553)) (node (lf 9445818463007429755056) (lf 129751902421006) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 4093878293) (lf 7822320290746845429784) (lf 4093878293) (lf 4093878293)) (node (lf 9076653869361651826838) (lf 918829989817319470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068499) (lf 17248583748) (lf 135804653068499) (lf 135804653068499)) (node (lf 16846110906) (lf 8781388851895389683734) (lf 16846110906) (lf 16846110906))) (node (node (lf 22542605918217) (lf 8855247889082935050268) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228341791) (lf 9372062984415078187066) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 8559955857719852957704) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 115459861659686) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1171471) (lf 8855121781696298680336) (lf 8781695129655400267858) (lf 1171471)) (node (lf 97318524510351) (lf 8855256897381701435422) (lf 97318524510351) (lf 97318524510351)) (node (lf 7315529805) (lf 1157562552315494408) (lf 7315529805) (lf 7315529805)) (node (lf 68726792233005) (lf 1044942872669356044) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087250813074) (lf 7896161305839299887120) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973740181) (lf 8855392010868080934952) (lf 101716973740181) (lf 101716973740181)) (node (lf 119860996235410) (lf 765702107411333156) (lf 119860996235410) (lf 119860996235410)) (node (lf 2023543) (lf 9224480000436622770190) (lf 2023543) (lf 2023543))) (node (node (lf 6375596055) (lf 6346391615862070296604) (lf 6375596055) (lf 6375596055)) (node (lf 12416622745) (lf 1080959576402952238) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 17248977012) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186097745982) (lf 97866601611286) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 128104447402121) (lf 9150422815860589019164) (lf 128104447402121) (lf 128104447402121)) (node (lf 17114325167) (lf 8855365009061525962828) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 7231925392399170682888) (lf 17114587351) (lf 17114587351)) (node (lf 3440961) (lf 8560172049193664806954) (lf 3440961) (lf 3440961)))) (node (node (node (lf 783713206245908618) (lf 6346391609265000529936) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1450033) (lf 7600977379558972555294) (lf 1450033) (lf 1450033)) (node (lf 1062970472298815684) (lf 141303082745868) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69276749652046) (lf 1108000964973576204) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 118209782161559) (lf 8855139800492854706200) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 8043618180232095678508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 11141390374) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783927) (lf 8560036929110215540756) (lf 17114783927) (lf 17114783927))) (node (node (lf 270365) (lf 6715371533333206204444) (lf 270365) (lf 270365)) (node (lf 138001394393267) (lf 9371846809433940754486) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869907) (lf 1126029660020228204) (lf 6241869907) (lf 6241869907)) (node (lf 1056881) (lf 9002956946363166375958) (lf 1056881) (lf 1056881))) (node (node (lf 3892674603) (lf 8043708243428550230044) (lf 3892674603) (lf 3892674603)) (node (lf 1564833) (lf 8855419053356566134862) (lf 1564833) (lf 1564833)) (node (lf 663585) (lf 137448081276936) (lf 663585) (lf 663585)) (node (lf 3424597) (lf 8781532982476628590642) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1122313) (lf 3408249) (lf 135253084520516) (lf 1122313)) (node (lf 59926403915789) (lf 6420223629252828135454) (lf 59926403915789) (lf 59926403915789)) (node (lf 116561924391109) (lf 1144034160576266330) (lf 116561924391109) (lf 116561924391109)) (node (lf 2023663) (lf 1044916484389896204) (lf 2023663) (lf 2023663))) (node (node (lf 936836693155233928) (lf 7379481334988652527632) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16174686353) (lf 6715398561528040243240) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 1157555955648282638) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991730552880) (lf 8781397854696597929998) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7969822190145161576584) (lf 7600842268271616311320) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015642841239) (lf 9150404811357684154414) (lf 105015642841239) (lf 105015642841239)) (node (lf 9002984002601856041108) (lf 882803394304573490) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056315) (lf 8560235087493820203028) (lf 2056315) (lf 2056315))) (node (node (lf 30239724216359) (lf 7527055294175667142684) (lf 30239724216359) (lf 30239724216359)) (node (lf 8389107757) (lf 9371864826031473524794) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 6051171642093026263048) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 137449960325156) (lf 3473689) (lf 3473689)))) (node (node (node (lf 109962438246537) (lf 3441023) (lf 135255500439656) (lf 109962438246537)) (node (lf 1433647) (lf 7600842271570151194654) (lf 1433647) (lf 1433647)) (node (lf 1044953874766045380) (lf 882794046778015752) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16712016073) (lf 1098969576328445964) (lf 16712016073) (lf 16712016073))) (node (node (lf 46181367611413) (lf 7822320286348798918672) (lf 46181367611413) (lf 46181367611413)) (node (lf 1482805) (lf 7896107275837910876200) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1157560354097512468) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 137448483930126) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 33537050976269) (lf 9371864807339775852568) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120639543) (lf 8043708253324154880046) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568621101266) (lf 14093533217) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727329366077) (lf 91269531746326) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57727112241161) (lf 7527091322972686172188) (lf 57727112241161) (lf 57727112241161)) (node (lf 8523341879) (lf 9150512912042392404040) (lf 8523341879) (lf 8523341879)) (node (lf 6376087583) (lf 7231799291609604079624) (lf 6376087583) (lf 6376087583)) (node (lf 3522857) (lf 134151559610406) (lf 3522857) (lf 3522857)))) (node (node (node (lf 43433863553039) (lf 6346382602065745772560) (lf 9224435001823744327762) (lf 43433863553039)) (node (lf 105015105904807) (lf 7600896314765679738910) (lf 105015105904807) (lf 105015105904807)) (node (lf 7315628109) (lf 141297310679052) (lf 7315628109) (lf 7315628109)) (node (lf 68177036410924) (lf 1107993268392067084) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 2080579607) (lf 963849493416689680) (lf 2080579607) (lf 2080579607)) (node (lf 134702859460787) (lf 963862687556223016) (lf 134702859460787) (lf 134702859460787)) (node (lf 48933972369429) (lf 11006148641) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826975031351) (lf 82473304375316) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 34636696838159) (lf 6862900449926877265948) (lf 34636696838159) (lf 34636696838159)) (node (lf 16711622809) (lf 7527091336166825705524) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 17249026170) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889919) (lf 8560172038198548529174) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 128105521160357) (lf 7822320292945868685340) (lf 128105521160357) (lf 128105521160357)) (node (lf 516153) (lf 8855419052257054507084) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 107761266884616) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 129753781469226) (lf 3547567) (lf 3547567)))) (node (node (node (lf 927837191354310794) (lf 7822131135164449013776) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 7583703087) (lf 8043708244528061857822) (lf 7583703087) (lf 7583703087)) (node (lf 7449731087) (lf 137449758998540) (lf 7449731087) (lf 7449731087)) (node (lf 17114734831) (lf 6124985643284297842702) (lf 17114734831) (lf 17114734831))) (node (node (lf 963857191877664914) (lf 6862900447727854010392) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9002857885867424645268) (lf 7822347323339725979692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 1157540564095877158) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 7748398204264028389396) (lf 2039929) (lf 2039929))) (node (node (lf 1319069) (lf 7822176177757792567324) (lf 1319069) (lf 1319069)) (node (lf 138001528610987) (lf 9150512902146787754038) (lf 138001528610987) (lf 138001528610987)) (node (lf 8255168603) (lf 1157562559160598638) (lf 8255168603) (lf 8255168603)) (node (lf 3416479) (lf 9003056025554968707094) (lf 3416479) (lf 3416479))) (node (node (lf 102815948431499) (lf 8043735265026314502172) (lf 102815948431499) (lf 102815948431499)) (node (lf 1548449) (lf 9150666037728258162766) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 9002956938666584981512) (lf 1827025) (lf 1827025)) (node (lf 3359063) (lf 129754318340146) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 4899282953) (lf 3506553) (lf 9224317900536851087428) (lf 4899282953)) (node (lf 130304007577771) (lf 7600815249972386922526) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 88520216551438) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 747680004065902604) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 8855220860888101011472) (lf 10134659219) (lf 10134659219)) (node (lf 3624304691) (lf 7822203205952626606120) (lf 3624304691) (lf 3624304691)) (node (lf 7583965201) (lf 1157507577538592788) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107185) (lf 8781451897892126474254) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6107389981) (lf 7379517368183718068248) (lf 6107389981) (lf 6107389981)) (node (lf 135801968418967) (lf 8855274920576303972398) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254355) (lf 1157552659529269298) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827243499579) (lf 8781695095570539806740) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 29689901285415) (lf 8043564128240474112028) (lf 29689901285415) (lf 29689901285415)) (node (lf 12685107357) (lf 9371873833230728282170) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 7748272096877392019464) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 7231889380094826070054) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11409670283) (lf 5756068777307456864272) (lf 135255768875116) (lf 11409670283)) (node (lf 25841409253391) (lf 9371729702649489375262) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874766045320) (lf 1157552656710696968) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 136905372803241) (lf 11945787404) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117108257235091) (lf 900799098633388048) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538661834773) (lf 9371864816135868874792) (lf 33538661834773) (lf 33538661834773)) (node (lf 6040485971) (lf 17248206870) (lf 6040485971) (lf 6040485971)) (node (lf 65978550091828) (lf 9002956941965119864846) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 103364831715476) (lf 8855401009271242670104) (lf 103364831715476) (lf 103364831715476)) (node (lf 3825541145) (lf 9371873826633658515502) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568621101206) (lf 15570575464) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 114852675792889672121417788) (lf 93468555034646) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 89464347826477860678582280) (lf 8855256896282189807644) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12819325111) (lf 954873080487510088) (lf 12819325111) (lf 12819325111)) (node (lf 8523604047) (lf 91268592222216) (lf 8523604047) (lf 8523604047)) (node (lf 3391797) (lf 8781596026274342125606) (lf 3391797) (lf 3391797)))) (node (node (node (lf 87420906365067) (lf 7600761199080276983824) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458746027) (lf 8855274911780210950174) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344827939109294114897932) (lf 141299189956620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957301805228) (lf 15972810764) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 3691241495) (lf 1143993478646038544) (lf 3691241495) (lf 3691241495)) (node (lf 101716973625493) (lf 1144006672785571880) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 1157552658589745188) (lf 46734814781461) (lf 46734814781461)) (node (lf 69277219209270) (lf 9002686729286012026900) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 122606218043535) (lf 7895918118056491204636) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341803) (lf 8043618184630142189620) (lf 4228341803) (lf 4228341803)) (node (lf 14564384921) (lf 1157554862176436328) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099734106302) (lf 129752439291926) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8560118009301034123428) (lf 900805695703154716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 466993) (lf 1144026463994871884) (lf 466993) (lf 466993)) (node (lf 778321) (lf 8781532959386884407304) (lf 778321) (lf 778321)) (node (lf 3490121) (lf 137450362978346) (lf 3490121) (lf 3490121)))) (node (node (node (lf 44531361898509) (lf 6420223621556246741008) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288670225) (lf 8043735266125826129950) (lf 3288670225) (lf 3288670225)) (node (lf 131406606491791) (lf 747686058359308302) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203907735727) (lf 8559955861018387841038) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1253401) (lf 8043492068447412797464) (lf 1253401) (lf 1253401)) (node (lf 65425170161715) (lf 7896161321232462676012) (lf 65425170161715) (lf 65425170161715)) (node (lf 134704470319301) (lf 1157560355305472038) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950812216) (lf 107762072190996) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 28590255439909) (lf 9371702679952213475356) (lf 28590255439909) (lf 28590255439909)) (node (lf 1126004373065261234) (lf 954863184882860086) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1007707) (lf 666607512983797768) (lf 1007707) (lf 1007707)) (node (lf 3547567) (lf 91270471270436) (lf 3547567) (lf 3547567))) (node (node (lf 95669055742090) (lf 8043744272225569259548) (lf 95669055742090) (lf 95669055742090)) (node (lf 2105529) (lf 1144027563506499662) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 9003083039456151584776) (lf 1810641) (lf 1810641)) (node (lf 3473761) (lf 137450899849266) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 122889) (lf 3408241) (lf 9224317890641246437426) (lf 122889)) (node (lf 59926672416811) (lf 8855419025868775440412) (lf 59926672416811) (lf 59926672416811)) (node (lf 1613893) (lf 9372026969911710318676) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 945833992576417804) (lf 1777825) (lf 1777825))) (node (node (lf 82209907356971112272592904) (lf 8855193839290336739344) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11879702673) (lf 9150566932148176764958) (lf 11879702673) (lf 11879702673)) (node (lf 1071978771065200782) (lf 882794047180668942) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 140203773255855) (lf 82472901722126) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 84122774184073) (lf 7600815246673852039192) (lf 84122774184073) (lf 84122774184073)) (node (lf 93694038668630720082395158) (lf 7600869301964008489006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771093) (lf 11409825834) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641238745) (lf 115458653700116) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99517413531813) (lf 8043555121041219354652) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094124077) (lf 9372026953419035902006) (lf 4094124077) (lf 4094124077)) (node (lf 137453853442267) (lf 882780298318807048) (lf 137453853442267) (lf 137453853442267)) (node (lf 3440913) (lf 107763145932836) (lf 3440913) (lf 3440913)))) (node (node (node (lf 324281165013975049) (lf 3441021) (lf 130855977467986) (lf 324281165013975049)) (node (lf 130304812884133) (lf 756691607138664478) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135754527527676485861384) (lf 725160912994074632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 65978214719560) (lf 1062931982679457804) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 14161436819) (lf 9150404794865009737744) (lf 14161436819) (lf 14161436819)) (node (lf 102816485367955) (lf 7896026211044618059816) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027432137) (lf 9933168660) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464107210014896) (lf 9002893891570336563214) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 6040272926) (lf 819738703387082776) (lf 6040272926) (lf 6040272926)) (node (lf 9076653869361651925158) (lf 8855337970971087274030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907479) (lf 13153894433) (lf 65427317907479) (lf 65427317907479)) (node (lf 17047707866) (lf 6272631657866327261206) (lf 17047707866) (lf 17047707866))) (node (node (lf 100067236446375) (lf 7527082315773431414812) (lf 100067236446375) (lf 100067236446375)) (node (lf 1564735) (lf 981886981670387770) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 6124985639985762959368) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 8781451911086266007590) (lf 3408159) (lf 3408159)))) (node (node (node (lf 41783321034765) (lf 7600743184681767469072) (lf 135256305746036) (lf 41783321034765)) (node (lf 61027123585039) (lf 7600878300367170224158) (lf 61027123585039) (lf 61027123585039)) (node (lf 737358) (lf 1157559253780561928) (lf 737358) (lf 737358)) (node (lf 68727060930637) (lf 1125997771565187084) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136348821) (lf 8043708236831480463376) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 927833890537193512) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120410953375891) (lf 1157560354231730198) (lf 120410953375891) (lf 120410953375891)) (node (lf 136355885252788) (lf 9224434964440348983310) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1302559) (lf 9372026936926361485336) (lf 1302559) (lf 1302559)) (node (lf 12416639129) (lf 963865986091106350) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 17248927854) (lf 8120901719) (lf 8120901719)) (node (lf 69826975227967) (lf 9076563778673043652630) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 128104447402149) (lf 7822257242551085383708) (lf 128104447402149) (lf 128104447402149)) (node (lf 12819292319) (lf 9372062992111659581512) (lf 12819292319) (lf 12819292319)) (node (lf 17114587355) (lf 8560054936911655288840) (lf 17114587355) (lf 17114587355)) (node (lf 3359035) (lf 7748434245155675324458) (lf 3359035) (lf 3359035)))) (node (node (node (lf 96217938911371) (lf 702640715028725776) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 8043681222930297585694) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 129756332400836) (lf 1056780) (lf 129756332400836) (lf 129756332400836)) (node (lf 69826572574767) (lf 1062964968028782604) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118207768879251) (lf 7822122132363240767512) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859460757) (lf 819749698503360556) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 882796797234806822) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 8707601874500905631764) (lf 16712130743) (lf 16712130743))) (node (node (lf 8191210140627843072142) (lf 9371657643955939688476) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8254873643) (lf 1144013269855338548) (lf 8254873643) (lf 8254873643)) (node (lf 14564270233) (lf 1157555961956515948) (lf 14564270233) (lf 14564270233)) (node (lf 1056895) (lf 8560235088593331830806) (lf 1056895) (lf 1056895))) (node (node (lf 1400875) (lf 9371864809538799108124) (lf 1400875) (lf 1400875)) (node (lf 1564861) (lf 9150548944137946316878) (lf 1564861) (lf 1564861)) (node (lf 729169) (lf 130851011411976) (lf 729169) (lf 729169)) (node (lf 3457359) (lf 9224317886243199926314) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 319503) (lf 3506545) (lf 129755526299716) (lf 319503)) (node (lf 59927477723179) (lf 1080949680798302236) (lf 59927477723179) (lf 59927477723179)) (node (lf 5637734469) (lf 9372026971011221946454) (lf 5637734469) (lf 5637734469)) (node (lf 1958121) (lf 801722100888010764) (lf 1958121) (lf 1958121))) (node (node (lf 97316511015049) (lf 7600833256674315042832) (lf 97316511015049) (lf 97316511015049)) (node (lf 16174686381) (lf 9372026940224896368670) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 17248141326) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913457) (lf 8781388847497343172622) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307280490633) (lf 7527046284777389129752) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802102669491) (lf 7822239238048180518958) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 1157554858015686698) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812229816) (lf 134150351650836) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12080971941) (lf 6641611578635998052380) (lf 12080971941) (lf 12080971941)) (node (lf 4094074909) (lf 8043699252721969889338) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 1062924286097981448) (lf 6241869901) (lf 6241869901)) (node (lf 3375385) (lf 130852890460196) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261243017) (lf 3359103) (lf 129757942218856) (lf 110512261243017)) (node (lf 1062952877965025450) (lf 774706005648179230) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 119310502109321) (lf 1157516372826439688) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712081641) (lf 11140382732) (lf 16712081641) (lf 16712081641))) (node (node (lf 46731190542357) (lf 7600896307069098344464) (lf 46731190542357) (lf 46731190542357)) (node (lf 100067639189650) (lf 8043618178033072422952) (lf 100067639189650) (lf 100067639189650)) (node (lf 14027399313) (lf 1157552657516003348) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 130851414065166) (lf 2007157) (lf 2007157))) (node (node (lf 6241361941) (lf 7896107267041817853976) (lf 6241361941) (lf 6241361941)) (node (lf 9076653868811560468630) (lf 9371864819434403758126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631447) (lf 1157552660737228868) (lf 122609976631447) (lf 122609976631447)) (node (lf 139654822838458) (lf 9002749780780306956310) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 57727112241189) (lf 9150395794262824747036) (lf 57727112241189) (lf 57727112241189)) (node (lf 8523341883) (lf 1144016568390221882) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 8781316786604770230280) (lf 6376087639) (lf 6376087639)) (node (lf 3424553) (lf 127554489745446) (lf 3424553) (lf 3424553)))) (node (node (node (lf 5301739535) (lf 684626316519211024) (lf 9224416987425234813010) (lf 5301739535)) (node (lf 131403519221931) (lf 819742001921966110) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436448781) (lf 88520215609356) (lf 5436448781) (lf 5436448781)) (node (lf 68177238007884) (lf 1062957271447273484) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 954862087519248530) (lf 8855391997673941401616) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 134702591025331) (lf 954855488301465640) (lf 134702591025331) (lf 134702591025331)) (node (lf 119861130453138) (lf 801730904430362660) (lf 119861130453138) (lf 119861130453138)) (node (lf 69827109511255) (lf 6051207677487115059220) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 4228112399) (lf 6420178592157042720796) (lf 4228112399) (lf 4228112399)) (node (lf 16711622837) (lf 9372026949020989390894) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 16510099574) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711701987074490430) (lf 8707664925995200561174) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 97318121808009) (lf 837755300919853084) (lf 97318121808009) (lf 97318121808009)) (node (lf 17114325151) (lf 927853681746493516) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 97865662087176) (lf 14967038111) (lf 14967038111)) (node (lf 3473729) (lf 9224254835848416624682) (lf 3473729) (lf 3473729)))) (node (node (node (lf 927828394321764490) (lf 6862900443329807499280) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288719405) (lf 8043699237328807100446) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 141303216979980) (lf 1695823) (lf 1695823)) (node (lf 69276749652014) (lf 1126015363751493644) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 100615985488019) (lf 702645113075236888) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759956) (lf 7600977387255553949740) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 11141128230) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310192311) (lf 8781397857995132813332) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270361) (lf 6862945485923151052828) (lf 270361) (lf 270361)) (node (lf 138001394393259) (lf 9371864823832450269238) (lf 138001394393259) (lf 138001394393259)) (node (lf 8255152219) (lf 1157562559026380908) (lf 8255152219) (lf 8255152219)) (node (lf 2105599) (lf 9076743922658138800150) (lf 2105599) (lf 2105599))) (node (node (lf 3892690987) (lf 8855364982673246896156) (lf 3892690987) (lf 3892690987)) (node (lf 2105535) (lf 9150566958536455831630) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 8560235080896750436360) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473749) (lf 9224254840246463135794) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1677860873) (lf 3424633) (lf 137452107808836) (lf 1677860873)) (node (lf 90673421238059478307651596) (lf 6715371534432717832222) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13691846853) (lf 9372063014101892137072) (lf 13691846853) (lf 13691846853)) (node (lf 1958055) (lf 1062930883167813644) (lf 1958055) (lf 1958055))) (node (node (lf 936845490254913678) (lf 7527055287578597376016) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1466419) (lf 7379481348182792060968) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 1157559254183215118) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279994892218925104) (lf 93468018163726) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7969822190145161560200) (lf 7895990173451506008088) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 135802505322675) (lf 9371765740242601426990) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002017000365523092) (lf 11945787425) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827377979483) (lf 8707809040083765051412) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 3154452519) (lf 7600842270470639566876) (lf 3154452519) (lf 3154452519)) (node (lf 8389107741) (lf 8043708259921224646714) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 6567680476157833232392) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 8707809048879858073636) (lf 3490073) (lf 3490073)))) (node (node (node (lf 109962438312073) (lf 3473791) (lf 137454523727976) (lf 109962438312073)) (node (lf 26941189349415) (lf 7822203200455068467230) (lf 26941189349415) (lf 26941189349415)) (node (lf 972891882211803272) (lf 1157532865501102088) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16712016041) (lf 11408850956) (lf 16712016041) (lf 16712016041))) (node (node (lf 46182978224149) (lf 7896107262643771342864) (lf 46182978224149) (lf 46182978224149)) (node (lf 31339638579237) (lf 8855337967672552390696) (lf 31339638579237) (lf 31339638579237)) (node (lf 50033618231379) (lf 10066599958) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 8560235084195285319694) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51131384569877) (lf 7896134288639582126104) (lf 51131384569877) (lf 51131384569877)) (node (lf 3825639465) (lf 8855364992568851546158) (lf 3825639465) (lf 3825639465)) (node (lf 999917878962176150) (lf 14094180434) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 114852675792889672658419804) (lf 8707610882799672016918) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57727649128485) (lf 7822239228152575868956) (lf 57727649128485) (lf 57727649128485)) (node (lf 4228243487) (lf 927851482723237960) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 82472499068936) (lf 6376054863) (lf 6376054863)) (node (lf 3391789) (lf 135251071254566) (lf 3391789) (lf 3391789)))) (node (node (node (lf 5301854223) (lf 6420169578360718196752) (lf 9224471030620763357266) (lf 5301854223)) (node (lf 96218744414351) (lf 7822257243650597011486) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241755149) (lf 91270269943820) (lf 6241755149) (lf 6241755149)) (node (lf 132507057627309) (lf 14093533196) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 30238650343447) (lf 9371909838938003128336) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 9371909852132142661672) (lf 99517816152213) (lf 99517816152213)) (node (lf 51132995625029) (lf 11007172644) (lf 51132995625029) (lf 51132995625029)) (node (lf 69277286588502) (lf 7748308132271480815636) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 52228882882575) (lf 7379409283991684235292) (lf 52228882882575) (lf 52228882882575)) (node (lf 9150418326558640242840) (lf 8855256909476329340980) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384981) (lf 1157552661676752978) (lf 14564384981) (lf 14564384981)) (node (lf 140204578824415) (lf 9002893895968383074326) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 128104447385737) (lf 7896107269240841109532) (lf 128104447385737) (lf 128104447385737)) (node (lf 516145) (lf 981896877275037772) (lf 516145) (lf 516145)) (node (lf 9371950412022486253726) (lf 7748515291257270468616) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3408201) (lf 130853293113386) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1187857) (lf 7895918111459421437968) (lf 1187857) (lf 1187857)) (node (lf 3288703017) (lf 8855364983772758523934) (lf 3288703017) (lf 3288703017)) (node (lf 61029271330831) (lf 141304022384652) (lf 61029271330831) (lf 61029271330831)) (node (lf 16175194319) (lf 7231790287708884205582) (lf 16175194319) (lf 16175194319))) (node (node (lf 963870386017198226) (lf 7379409281792660979736) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1499191) (lf 7896134299634698403884) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 1157554857747251238) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440393833) (lf 8560054943508725055508) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319065) (lf 7895963154052764991516) (lf 1319065) (lf 1319065)) (node (lf 138001260109995) (lf 927841587118587958) (lf 138001260109995) (lf 138001260109995)) (node (lf 8255135827) (lf 1157560360539963508) (lf 8255135827) (lf 8255135827)) (node (lf 3449251) (lf 9003074039953478221846) (lf 3449251) (lf 3449251))) (node (node (lf 102816082649227) (lf 8855392004271011168284) (lf 102816082649227) (lf 102816082649227)) (node (lf 2105533) (lf 1080977168588996686) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 9076743914961557405704) (lf 2105567) (lf 2105567)) (node (lf 3375457) (lf 130853829984306) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 22541666230281) (lf 3539321) (lf 9003074065242245660740) (lf 22541666230281)) (node (lf 103915460059301) (lf 7822176178857304195102) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729259970569) (lf 134151224172660) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 765694402843820044) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013707411) (lf 783705508321542160) (lf 12013707411) (lf 12013707411)) (node (lf 3892740147) (lf 783718702461075496) (lf 3892740147) (lf 3892740147)) (node (lf 14027448525) (lf 1157515274120101908) (lf 14027448525) (lf 14027448525)) (node (lf 132507057856721) (lf 9224173755661961019406) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6107389983) (lf 7600878297068635340824) (lf 6107389983) (lf 6107389983)) (node (lf 105015642742935) (lf 9150422825756193669166) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587159) (lf 1157554858552557618) (lf 48934106587159) (lf 48934106587159)) (node (lf 69277555056698) (lf 9003056024455457079316) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 100617059377319) (lf 8855220867485170778140) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058221) (lf 8043735281518988918842) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 8781289765007005958152) (lf 8389369885) (lf 8389369885)) (node (lf 3473693) (lf 93469628776486) (lf 3473693) (lf 3473693)))) (node (node (node (lf 24740957921293) (lf 5829855753602429288464) (lf 137454792163436) (lf 24740957921293)) (node (lf 61026049810471) (lf 6862999530218191224862) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443753096) (lf 1157554855733985288) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 945853783786012684) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117110136283283) (lf 7600977371862391160848) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140480991253) (lf 7822347321140702724136) (lf 29140480991253) (lf 29140480991253)) (node (lf 6040502355) (lf 1044923634303172630) (lf 6040502355) (lf 6040502355)) (node (lf 68177573347380) (lf 9076743918260092289038) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 120957017759892) (lf 963853891463200792) (lf 120957017759892) (lf 120957017759892)) (node (lf 8120639529) (lf 7896161322331974303790) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951382) (lf 17248878696) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792886373586534460) (lf 7748398205363540017174) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 89464347826477860678565896) (lf 819740902410338332) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12819325103) (lf 8855401035659521736776) (lf 12819325103) (lf 12819325103)) (node (lf 6375989279) (lf 7748380183268449107976) (lf 6375989279) (lf 6375989279)) (node (lf 3424565) (lf 9002956955159259398182) (lf 3424565) (lf 3424565)))) (node (node (node (lf 96216999387275) (lf 7822122127965194256400) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971407) (lf 9150422816960100646942) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 107762944606220) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906472108) (lf 16375513100) (lf 15906472108) (lf 15906472108))) (node (node (lf 5838725143) (lf 5829873772398985314328) (lf 5838725143) (lf 5838725143)) (node (lf 134702591025317) (lf 7527055302971760164908) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158293) (lf 1157554857613033508) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114800375) (lf 9224047658170929299476) (lf 17114800375) (lf 17114800375))) (node (node (lf 855771900802154638) (lf 8043492070646436053020) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8254906427) (lf 9371864822732938641460) (lf 8254906427) (lf 8254906427)) (node (lf 14564368585) (lf 1157555961688080488) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099733975230) (lf 130851950936086) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8560081976655523119240) (lf 7822338307344378200092) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1056825) (lf 7896161339924160348238) (lf 1056825) (lf 1056825)) (node (lf 778273) (lf 9002893888271801679880) (lf 778273) (lf 778273)) (node (lf 3539273) (lf 8560235099588448108586) (lf 3539273) (lf 3539273)))) (node (node (node (lf 26939175854089) (lf 7379454313390888255504) (lf 26939175854089) (lf 26939175854089)) (node (lf 7583703081) (lf 8855392005370522796062) (lf 7583703081) (lf 7583703081)) (node (lf 130856783577295) (lf 1157516373229092878) (lf 130856783577295) (lf 130856783577295)) (node (lf 132507191861423) (lf 8707529813608332689422) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 13745439023113) (lf 711652312329994264) (lf 13745439023113) (lf 13745439023113)) (node (lf 30239992635415) (lf 963864886579478572) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 801734202965245994) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955258445145505848) (lf 8560172037099036901396) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 28590255439909) (lf 6420241642551826022428) (lf 28590255439909) (lf 28590255439909)) (node (lf 1126004373065261226) (lf 9371900852629469298742) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 138003542139091) (lf 675614712372756488) (lf 138003542139091) (lf 138003542139091)) (node (lf 3358983) (lf 9002758795676143108132) (lf 3358983) (lf 3358983))) (node (node (lf 102266125508746) (lf 8855401011470265925660) (lf 102266125508746) (lf 102266125508746)) (node (lf 1450145) (lf 9150548947436481200212) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 9224443968341068857352) (lf 2105565) (lf 2105565)) (node (lf 3490145) (lf 8560235103986494619698) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 188425) (lf 3441009) (lf 9003083062545895768114) (lf 188425)) (node (lf 24741897609229) (lf 9150566931048665137180) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734412161093) (lf 1144030862041382996) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 1044913185854963724) (lf 2105553) (lf 2105553))) (node (node (lf 82209907429036952849072140) (lf 756683910557270032) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686383) (lf 981871588507598878) (lf 16174686383) (lf 16174686383)) (node (lf 130856783569038) (lf 9529729038) (lf 130856783569038) (lf 130856783569038)) (node (lf 1144046262788145326) (lf 7748308128972945932302) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 119307280507029) (lf 7895963151853741735960) (lf 119307280507029) (lf 119307280507029)) (node (lf 93696104730989123407757334) (lf 6863008546213539004462) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 11409563690) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641238713) (lf 127553281785876) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 98967590600869) (lf 9150359765465805717532) (lf 98967590600869) (lf 98967590600869)) (node (lf 4094124061) (lf 9372062982216054931510) (lf 4094124061) (lf 4094124061)) (node (lf 137453719216338) (lf 9126903816) (lf 137453719216338) (lf 137453719216338)) (node (lf 3457297) (lf 115459727441956) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92919001391241) (lf 3473789) (lf 134154512400466) (lf 92919001391241)) (node (lf 846773498580123812) (lf 6862963501421172195358) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 128107132035269) (lf 1157506477221642248) (lf 128107132035269) (lf 128107132035269)) (node (lf 65978214719528) (lf 1098960780235292684) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 945853788350218387) (lf 819734305340571664) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 102816619585683) (lf 8855256902879259574312) (lf 102816619585683) (lf 102816619585683)) (node (lf 16174948557) (lf 17248190484) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107209818288) (lf 115458251046926) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1286173) (lf 9371765728147973521432) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 900815591307804718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856315822102) (lf 13154656324) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 17047707834) (lf 90170020102166) (lf 17047707834) (lf 17047707834))) (node (node (lf 1384489) (lf 7600869292068403839004) (lf 1384489) (lf 1384489)) (node (lf 4228341815) (lf 9371927876426256826426) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 7231790284410349322248) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 107763280150566) (lf 3490079) (lf 3490079)))) (node (node (node (lf 41784394776589) (lf 7822104113566684741648) (lf 137455329034356) (lf 41784394776589)) (node (lf 91276186993368266130636814) (lf 7822239229252087496734) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 1107974028146950152) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 13153894412) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 810733705035423890) (lf 8855364976076177129488) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93091568025198314593222676) (lf 9371873823335123632168) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119861130461395) (lf 1125988427595989014) (lf 119861130461395) (lf 119861130461395)) (node (lf 16443408564) (lf 9003083042754686468110) (lf 16443408564) (lf 16443408564))) (node (node (lf 2080563215) (lf 9372062965723380514840) (lf 2080563215) (lf 2080563215)) (node (lf 16711622839) (lf 9371909855430677545006) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 16375881844) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186634747966) (lf 9224137731262988501014) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 97318121824393) (lf 8043618171436002656284) (lf 97318121824393) (lf 97318121824393)) (node (lf 17114325175) (lf 1144024264971616328) (lf 17114325175) (lf 17114325175)) (node (lf 14967070879) (lf 9076563770976462258184) (lf 14967070879) (lf 14967070879)) (node (lf 3375425) (lf 107763548586026) (lf 3375425) (lf 3375425)))) (node (node (node (lf 113810124955787) (lf 9371648630159615164432) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715651726) (lf 8855337962174994251806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 129757137731789) (lf 2105356) (lf 129757137731789) (lf 129757137731789)) (node (lf 62129856700463) (lf 1071972167417741324) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 100615985504407) (lf 7895909108658213191704) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322458773) (lf 9371765739143089799212) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 1157532867514368038) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775308983) (lf 9224110708565712601108) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1318945) (lf 6346436651858344083484) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550665770) (lf 8043618185729653817398) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711884953) (lf 1157559260491448428) (lf 16711884953) (lf 16711884953)) (node (lf 1056893) (lf 8707809041183276679190) (lf 1056893) (lf 1056893))) (node (node (lf 32438747504683) (lf 7822347314543632957468) (lf 32438747504683) (lf 32438747504683)) (node (lf 1564857) (lf 963883578277150798) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 134149546344456) (lf 1056857) (lf 1056857)) (node (lf 3375445) (lf 107764085456946) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 319511) (lf 3539313) (lf 130855037943876) (lf 319511)) (node (lf 59926403964941) (lf 9372026939125384740892) (lf 59926403964941) (lf 59926403964941)) (node (lf 5637767237) (lf 1144031961553010774) (lf 5637767237) (lf 5637767237)) (node (lf 2023657) (lf 882786895388639244) (lf 2023657) (lf 2023657))) (node (node (lf 114908697059465) (lf 8043555114444149587984) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879653521) (lf 1144001175227432990) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 1157552657113350158) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 91268994875406) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6789122479188201341064) (lf 7895981166252251250712) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107859607) (lf 7896026214343152943150) (lf 101717107859607) (lf 101717107859607)) (node (lf 8117540287063797563540) (lf 1157555957527330858) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445854497302006923448) (lf 135249863294996) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12081004709) (lf 6715398554930970476572) (lf 12081004709) (lf 12081004709)) (node (lf 8389107765) (lf 8855355991966666555450) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 1098953083653816328) (lf 8389369947) (lf 8389369947)) (node (lf 3408153) (lf 134151425392676) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92369178460297) (lf 3383707) (lf 130857453863016) (lf 92369178460297)) (node (lf 1062952877763674276) (lf 6715398556030482104350) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595131529) (lf 765700456466169864) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 945847186716147724) (lf 16175145161) (lf 16175145161))) (node (node (lf 46732801187861) (lf 8043618164838932889616) (lf 46732801187861) (lf 46732801187861)) (node (lf 102266662445202) (lf 7600959370658021179432) (lf 102266662445202) (lf 102266662445202)) (node (lf 16174948497) (lf 1157554856539291668) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 134149948997646) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 4093878285) (lf 8855337958876459368472) (lf 4093878285) (lf 4093878285)) (node (lf 3825655849) (lf 7822347324439237607470) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164759) (lf 1157554859760517188) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732084845) (lf 6272640665065582018582) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 26940786663433) (lf 9371756723147742019612) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228309039) (lf 9371864833728054919240) (lf 4228309039) (lf 4228309039)) (node (lf 6376087631) (lf 9002677715489687502856) (lf 6376087631) (lf 6376087631)) (node (lf 3457321) (lf 129753513033766) (lf 3457321) (lf 3457321)))) (node (node (node (lf 25840603766799) (lf 5829873768000938803216) (lf 9003074072938827055186) (lf 25840603766799)) (node (lf 97318524477583) (lf 7379535385880762466334) (lf 97318524477583) (lf 97318524477583)) (node (lf 7315497029) (lf 141296773742604) (lf 7315497029) (lf 7315497029)) (node (lf 68177238007852) (lf 1071964470836232204) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 954862087519273109) (lf 954842294161932304) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 103915996995749) (lf 9371900844932887904296) (lf 103915996995749) (lf 103915996995749)) (node (lf 1744981) (lf 882795697723179044) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 6272568606372032331796) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6375596047) (lf 6641539521041959993372) (lf 6375596047) (lf 6375596047)) (node (lf 12416524441) (lf 9372062977818008420398) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 17248993398) (lf 8120901705) (lf 8120901705)) (node (lf 140204578889967) (lf 107762206408726) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 128104984289445) (lf 9371783744745506291740) (lf 128104984289445) (lf 128104984289445)) (node (lf 9371806279240076607646) (lf 954875279510765644) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587343) (lf 7748434226463977652232) (lf 17114587343) (lf 17114587343)) (node (lf 3506497) (lf 115460130095146) (lf 3506497) (lf 3506497)))) (node (node (node (lf 927837190414786698) (lf 7379409277394614468624) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3288719401) (lf 9371864810638310735902) (lf 3288719401) (lf 3288719401)) (node (lf 7449747535) (lf 141303619682316) (lf 7449747535) (lf 7449747535)) (node (lf 61580100878382) (lf 1126034055449444364) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 118209782210711) (lf 6198817661073102192664) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002839869819446395028) (lf 8043699245025388494892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 17248337958) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577650871) (lf 9002758786880050085908) (lf 16577650871) (lf 16577650871))) (node (node (lf 270353) (lf 7379454319987958022172) (lf 270353) (lf 270353)) (node (lf 105015911276715) (lf 7896134305132256542774) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376087635) (lf 1157560360137310318) (lf 6376087635) (lf 6376087635)) (node (lf 2105593) (lf 9224317875248083648534) (lf 2105593) (lf 2105593))) (node (node (lf 102816082665643) (lf 927827293467426844) (lf 102816082665643) (lf 102816082665643)) (node (lf 1548473) (lf 981897976786665550) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 8707809033486695284744) (lf 1827037) (lf 1827037)) (node (lf 3490133) (lf 115460666966066) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 4899086345) (lf 3449251) (lf 8560235113882099269700) (lf 4899086345)) (node (lf 90673421238059478307602444) (lf 6862945487022662680606) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14228717765) (lf 1144046255204171888) (lf 14228717765) (lf 14228717765)) (node (lf 2023591) (lf 1098959680723648524) (lf 2023591) (lf 2023591))) (node (node (lf 7674638256168252850312) (lf 7600842263873569800208) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 32439284441139) (lf 7527055300772736909352) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 1157560353694859278) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107241) (lf 97866064740366) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3959676957) (lf 8855220865286147522584) (lf 3959676957) (lf 3959676957)) (node (lf 100617327796375) (lf 7600896323561772761134) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834291348) (lf 11946696754) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69827377979451) (lf 9076743921558627172372) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 3691323431) (lf 7822203199355556839452) (lf 3691323431) (lf 3691323431)) (node (lf 12685107381) (lf 8855364999165921312826) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 7231763262812585050120) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 8781596025174830497828) (lf 3522841) (lf 3522841)))) (node (node (node (lf 900812294652559497) (lf 3506559) (lf 130857722298476) (lf 900812294652559497)) (node (lf 61026184060971) (lf 8043564129339985739806) (lf 61026184060971) (lf 61026184060971)) (node (lf 1044949476249731208) (lf 10805641224) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638012073) (lf 945849385739436044) (lf 15638012073) (lf 15638012073))) (node (node (lf 46182978256917) (lf 8043681215233716191248) (lf 46182978256917) (lf 46182978256917)) (node (lf 64325255864371) (lf 900812292772921384) (lf 64325255864371) (lf 64325255864371)) (node (lf 49483795300435) (lf 10805755926) (lf 49483795300435) (lf 49483795300435)) (node (lf 68177774944340) (lf 8707809036785230168078) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 85837127663781805736230924) (lf 8855364980474223640600) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 3825639449) (lf 9150512897748741242926) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 14093918290) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419772) (lf 6567806584643981230102) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 57727112224777) (lf 7896026204447548293148) (lf 57727112224777) (lf 57727112224777)) (node (lf 8523341871) (lf 7896161336625625464904) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 7748308125674411048968) (lf 8523604055) (lf 8523604055)) (node (lf 3506477) (lf 137450094542886) (lf 3506477) (lf 3506477)))) (node (node (node (lf 5301985295) (lf 6862891436130552741904) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 7896044219945569435678) (lf 131403384971431) (lf 131403384971431)) (node (lf 7315496973) (lf 141298384551948) (lf 7315496973) (lf 7315496973)) (node (lf 16108069068) (lf 15570108428) (lf 16108069068) (lf 16108069068))) (node (node (lf 47830836387863) (lf 1080943083728535568) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322573477) (lf 1080956277868068904) (lf 134702322573477) (lf 134702322573477)) (node (lf 51132995624981) (lf 11006910500) (lf 51132995624981) (lf 51132995624981)) (node (lf 69277286588470) (lf 8559964871516177481748) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 86441664369572614550765582) (lf 7600770212876601507868) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1531963) (lf 819754096549871668) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 1157555960211685458) (lf 14564384969) (lf 14564384969)) (node (lf 140204578824383) (lf 115458787917846) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 128104984289417) (lf 8043681221830785957916) (lf 128104984289417) (lf 128104984289417)) (node (lf 516129) (lf 9372026965513663807564) (lf 516129) (lf 516129)) (node (lf 778333) (lf 8560172030501967134728) (lf 778333) (lf 778333)) (node (lf 3424585) (lf 134151828045866) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9346855575561) (lf 8043492064049366286352) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288702993) (lf 9371873817837565493278) (lf 3288702993) (lf 3288702993)) (node (lf 12322920488879407095822) (lf 738678859104550926) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16175194287) (lf 81373390077966) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870386419859607) (lf 7600770210677578252312) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 31339772796967) (lf 8043708252224643252268) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206611) (lf 1157555957258895398) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440295513) (lf 7231925398996240449556) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319057) (lf 8043537106642709839900) (lf 1319057) (lf 1319057)) (node (lf 855787295844221098) (lf 7896161326730020814902) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 745555) (lf 1126035157578367094) (lf 745555) (lf 745555)) (node (lf 3482023) (lf 9224434968838395494422) (lf 3482023) (lf 3482023))) (node (node (lf 837765199746654346) (lf 954848891231698972) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1515697) (lf 9372026966613175435342) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 9224317867551502254088) (lf 1826977) (lf 1826977)) (node (lf 3408225) (lf 134152364916786) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 40133852274697) (lf 3375485) (lf 9003083072441500418116) (lf 40133852274697)) (node (lf 130303739125925) (lf 7895963155152276619294) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101532535098593321028) (lf 88519812939784) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66528037642281) (lf 882787994900283404) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161191059) (lf 7600869285471334072336) (lf 14161191059) (lf 14161191059)) (node (lf 3892756531) (lf 9371729708147047514152) (lf 3892756531) (lf 3892756531)) (node (lf 14027448521) (lf 747686058761961492) (lf 14027448521) (lf 14027448521)) (node (lf 132507057856689) (lf 107761669537806) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3892559900) (lf 7822239225953552613400) (lf 3892559900) (lf 3892559900)) (node (lf 135802505322647) (lf 837765196524503086) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907539) (lf 1157559256599134258) (lf 65427317907539) (lf 65427317907539)) (node (lf 68177976049722) (lf 9003074038853966594068) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 11745435815) (lf 783712105391308828) (lf 11745435815) (lf 11745435815)) (node (lf 12685058205) (lf 8043744288718243676218) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 9076437670186895654920) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 7748398214159633039398) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42333143965709) (lf 6420151563962208682000) (lf 134156391448686) (lf 42333143965709)) (node (lf 61027123585067) (lf 8043591150937750011934) (lf 61027123585067) (lf 61027123585067)) (node (lf 6107553869) (lf 1071945231127920648) (lf 6107553869) (lf 6107553869)) (node (lf 136904835670185) (lf 1044932977064558604) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 99516339658901) (lf 8043699229632225706000) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987412517) (lf 7896134297435675148328) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 1062938032812687382) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 9224317870850037137422) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 990895282853224596) (lf 9371909843336049639448) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8120639513) (lf 8855392014166615818286) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 15839010924) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 8560054944608236683286) (lf 2089087) (lf 2089087))) (node (node (lf 97318121824421) (lf 9371765730346996776988) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819325087) (lf 963880279742267464) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 7231889363602151653384) (lf 8523603999) (lf 8523603999)) (node (lf 3359031) (lf 9003083055948826001446) (lf 3359031) (lf 3359031)))) (node (node (node (lf 113809185431691) (lf 8043483056850111528976) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015105872015) (lf 837756400431480862) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 141300398063628) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957301805228) (lf 16509747212) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 47832447049751) (lf 6346382606463792283672) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025301) (lf 7895990184446622285868) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 765703206922960934) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204444672215) (lf 6125057704176870785044) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 999887088878010510) (lf 8855148809891132719132) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 3959840811) (lf 7822347327737772490804) (lf 3959840811) (lf 3959840811)) (node (lf 16711885013) (lf 1157559260223012968) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099197104318) (lf 134150485868566) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8560118005452542083208) (lf 8043699236229295472668) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 401441) (lf 8855392031758801862734) (lf 401441) (lf 401441)) (node (lf 761945) (lf 115457848393736) (lf 761945) (lf 761945)) (node (lf 3391821) (lf 8707809052178392956970) (lf 3391821) (lf 3391821)))) (node (node (node (lf 44531361898505) (lf 7600815242275805528080) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583703057) (lf 8043744273325080887326) (lf 7583703057) (lf 7583703057)) (node (lf 122059751022734) (lf 765700456868823054) (lf 122059751022734) (lf 122059751022734)) (node (lf 17114718415) (lf 8781316789903305113614) (lf 17114718415) (lf 17114718415))) (node (node (lf 84628054252200188107210772) (lf 9371657641756916432920) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 65424633258023) (lf 981879285088993324) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319253) (lf 1157522972178006058) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955257345633878072) (lf 8707745989688981749780) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 2953117733) (lf 6862963500321660567580) (lf 2953117733) (lf 2953117733)) (node (lf 1126003273486450858) (lf 9371909859828724056118) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 138003676356819) (lf 747672307484426248) (lf 138003676356819) (lf 138003676356819)) (node (lf 3424519) (lf 93469494558756) (lf 3424519) (lf 3424519))) (node (node (lf 102266259726474) (lf 9150548916650155622428) (lf 102266259726474) (lf 102266259726474)) (node (lf 2105521) (lf 963886876812034132) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 666610811518697484) (lf 1810593) (lf 1810593)) (node (lf 3514795) (lf 8707809056576439468082) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p35414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44945ac90c1030a029417982b10152352c3578b7d0186249c4c4817d19b526263b6876f170e0cfc0b687710cb2061482b8643170a1d8c1fd86111312004c08187910eea201c34a8273162a444a892c76d0ede2e1c8928b88a23318dc3b687710cb2195c89390570ede2e1c5c483fb1abe1ac45ac90c1014a446415851278ede181c30186c1082218dc21951258d62352a88cc7710cb2000c0f990c4a0af1db43b88b850ede2e1c30e8b6b2232195c82b84112241448e40b8824a2431db45c4876f170e2df43578d4aa0af1db43b88b850ede2e1c30e8b6b0c36415a88fc77b0f2d44760a189bea2331db43b88b850ede2e1c30e8b6b0c36181c30191190865446e0c281daa2331dc432b876d170a1dbc5c3861d16d610443604cb399661bd4656511785ce1b0a88ac40b1a61444e3b883ff07ea444611386589a1b3434635820719b9443e3b88658a21b17f420083f502812c560f78b14a2170fd41f6829906f5442622884429117114410380771115441e1618182a20b08040f451038ee2195a2e7c76d0b9e182a880c5a3028143fe1df8162a1fb18ec38850e3830a438a4c4c289030a07624bfc97f07120e144c4497f92fe0e4c4e650fb8ed215142d685ec98bf129462f50dba1b604da87cc3ed0bea058a86bc5ed21ae13b287bc7650b161c6c87ac5ed0e9220b43fa50f389921602878c05300a223c2877c2810459317e20884348d571dc425586aa98bb317462f8402a1db10442d28462a1d71dc435550e98b3e168420c491391ee013c48950e78f920f8a872c68b0cdd298e06f891c9463298c02980511461298e531804f1645438e0ec861103c5434686883e2a1c306140f150df8ef6200286ec7751029436e2f6879910461fda549caab076e2a4a3dac8230f6943660b985a90281435e3fb90d590461fa23fec7790ffa17b2869c3930fc31664325821708b61edc3ff87e0a1a31f1c416c82f10593e662bb8f98a19f208c3dd50cd8ac61c3a7e0c3631f81432e1b88311055543261b883110561431e31f8710a18b0a241ce8185044d430e09b82c70f36205c3de50c1830a0e7417550bf873a0a24201410f82ea043a670c4110879337e66f8ce108053e867d0835f1f3542f616d90bb8382063285cc561216942de16a80c6a16b05d4089415d82e20efc0ae474d872a42ba290c7650b6e1d3228ec5210a3a17b23e2c82f0f8942ce1ba81fea1631d943a650af8ece16741f181370f92208c3cc50ad8ed61a4c855c3e31012202c3e650a98ece1dac32750a789fa132a852c09d00051fce41787f2a147200c3f1c82f0fc54286173818e965b1dc43b68b51169a1914596509b847607b214cd09b05321db4393837506ae1c942b487711a1207b4119909f8d0e42762368444a1370a643098d190eda1c9c1ab8c9d1a9d0a663b682990e49426615f8182a12f111c207509189b212ea844c77116a541fe05e800285330a645ab50678cd219945b84c7185660a725abc5fd0bea16025a9c21f0cb126be11e81e89357026c001498d835a060214cc76d0e4e419c1ba85690ee20a644c68d1d20ea195a4c6c569211a316a14cc76d0e4e419c1ba90910ad241fc4c68357135e0a6415989ab16ae425a4d5c29905661db4393906706ea42440c8856920fe26341ab89af07f60fb45a9832513562d5e04f90929357190c2fe860708ce0fd42008141135631bc6588457136704a44d949ab856617f41fa840102820b044d54b5385320acc3b6872720ce0dd42b4907f131a06441ab89af16a6003c6384b5387f60fb419180a321250a663b6872720ce0dd4848856920fe263432185fd0c0e06441ab846707ea0fec1f6908905320bb484b8b53064a0c8c3778b55814613225a9c77116a62d543228b56a12f0bd417f82fd18e232cc83d8d7498e315a43b7876d0de214bc84b4299813e132400183570c0e17d401c81f50906003c84b852f18e20bfc14c509798a6423622b8442a11315a4833907f131a0d5c4d784c3211a422484950958ee21dbc3038603086a1902849c00303e6063a848d0670ad241fc4c68357135e1dbc36086c309864224846508f825202da846c18b03e6000a844c185211207ec01c908b801a3232638c6430bfa181c2338c9718e211cc1218457165142260fa8002a1030bf4662507789f61b02668c09f000526be84389af1a95327617f829e935f110c223844f20f6421464e907719a126ae2218457089e314462f809f210126361ab87710eda17f420083fb07ea110c22386572112050463584511a5e106427d84fd1ace32bc17681290582063c4d589af03de19944c6508999ba421c8428d66a10f1dbc1fd83f50d8641f41745085857e0a7283fc56920ea41fa841c1290245420627e80cca0ff15a43b886571aca110c22b8c6ca0fb1dbc27f86c0a0f70b0414e507789fa1062833c3570ad21dc48338d0f20ea195c83b8d64a0f308040f5507783d6083c6365075888e110a833c35720cd41ce32b9071888e41be2b48442969f1b4c5a74bf98da22fe2836c76f05ae1b0a833d05b1a112b863b8906715c141ae2278442a0d30d7c14f50678ee219243258b4a95c32b8c3228ae0a0cb028400150638426115c830c1290091355e2bb8d56960b1dbc5828b370d622ce282fc20f08ae2bba82ec00f1975416e11e81eca0b3125c13e86210d25415e30386030865) (ReplayFast.packedGroup 6 0x29482b82b103e608b288cc9bf0faa1db43b88b850ede2e1c0bd8b6b0c3a03045c4860308020fec1fa8ae70c8e356c6b386b116b2030c1798115170307540c549bf8faa1db43b88b850ede2e1c0bd8b6b0c3a125c5c487630bfa10041fa86ad0d862e0457382790c8e0e4c34a88050ee6208439e859d137e3116062813e970331143b7877102f61b0c32080c107fe0fd45c0509585d2415e301840107f641940884c458eda1dc45c2876f170e05ec5b5861d01822e2430385fd1ab619145b6846b0faa142c3b68771170a1dbc5c3817b16d6187465685fd08020fd46348143025226fa3eac76d0ede2e1c5c48b7d0d5e44746a5417b8eda31145b6817b0026181c20083ff01321f544544d2d8c06181c21a4c4582f6004c3038603188a34b42089095087934b63b68771170a1dbc5c38c451556187c19e817b002603045c487630c0e180c2fe840107f62df4357854b0b2a1bfc40987730fd24494454801d124e045405484ed08c310142304c4582f6004c060876d0ede181c30185fd08020ffc1fd83f5188a415c6b391190c3610f40f1841116fa1b241738d2d195d44763b786c0a233030462286371ab5415e060876d0ede2e1c5c486070bfa1abc5be8cd988221182622c0c10c0e17f4230876d171233640bd80130ede2e1c3b186030bfa10041fd83f5080a10445be86af0a961654622861b0dfe204c3b987e909da02a4696c115124e02b488e4c4582f6004c20fc6070c0610ea0bdc0c10eda1dbc5c38771170a2e24303860307fe0fec0bd861b0c3e2aac20f8c3d087a078c323864515ce2db40c2841116b21b243588c44883f1db43b88b850ede2e1c0bd861f155600ac454841f16da1f563b68771170a2e2432280c10bfa10041fa8c6b007e34b220fc76d0ee22e143b78b8702f6187c555802b1152030430385fd08020fd42358411083e1f54573803d1a5b05044df47d58eda1dc45c2876f170e187c55580c107fe0fd41189121030a1b2220fc76d17121dbc5c38b7d0d5e03043b88b8507fe0fd46358c6f0c8e1b245c08ae682f703043b68771170a2e2430385fd0faa19145b68cd9083e05ec2304cd98eda1dc45c28b890c8e2b9c060876f170e0ffc1fa833d06722aac5ac8b81830a08c220fc76d0ede2e1c5be8b890d5e107c3608c44883f1db43b78b8716fa152c5c486af0ec61bfc40c87770f5e1dc45c287d50c8a2db43238ae70182181c2fe83ff07ea107c2358231085e05e46af81bd0d92061455547d58182350220fc27d04fe2aac01588a882f703043b68771170a2e242088b6d0c8a30f42178d5a81831db43b78b870ee2180c2fe865702f603042a5854f0aa62df45b589270822143428780c30d8503060bd87710cae415c321876d0ede2e1c5c487630c0617f42fa8cd901821ab435786b116fa2d6428680c5080a10444df8b6b0b3a0e5420f877310421cec2c0857b1701107e3b68771170a125c3ea841e8183415c321876d0ede2e1c3b88b8517121d8c303840107fe03044df859d072a2c5439e83db067a0cfc4108aab124e1dcc4028695092e126c5b588a9005a0262060ccd901521dc482b86430eda1dbc5c38b850ec634b437f8813102a206c3b987750ef2208440387950182249c0b6810300264494454911584fe126c34a40c18eda2e243b180c1017e2df45ac859522270e3c39e4d2d867e0ce449380bf16b133660bd876d0bfa10041fa8b7f223a415c321876d0ede2e1c3b88b8517121d8c301840107f616741ca873d162a20841ed833d067e1dcc5558927100a045434a802d092e2daa5bfc76d0ede2e1c5c486030bfa1ab4357851116f92c561ca859d0dfe1cf4409817d904620820bdc77120ae190c3b6876f170e2e145c487630bfa10041fa817b15560cf413e817d01522c545bf86ff102620543b987751042201c34a85e10e7a0e5488e4b7f99b205e40be80a90ee2195c32c876d0ede2e1c30185fd0a8a152c2a78b7f16fa2dac26084110a2e000c84382b103e6444a66ccb1502fa02a43b68771170a05ec555827d0ede2e1c19e90570c861d8c301840107f6336437f85e50aa61a544938807022a1dd400987ad03792c560be80a902f61dc432c82010cae415c3b6876f170e2e2430185fd07f60fd435686af0d622df45ac851705da0bcc20880a505624224320835703d6342a0bec76d0ede2e1c0bd8aab067a12cc82b8b890ec6180c20083fb162a2df40be8cd91a5a1bfc3588b59222a446489288a9003a249c0618114a24b181c20083ff013144666138c3b09fa425288ac76d0ee22e1413e876f170e0cf482b86430ec6004c0de87ad0f5e1dd43bb88070f261a542f584970936040c5b588a90052249a696c7630eda2e243b78b8720ae12cc0bd8aab067a2c540be8b7d0ee22e1413e86570c86181c30185e50a9e1a545b5880708221dd43d681bd002610d266cc76d0ee22e1413e876f170e0cf482b86430ec6181c20083ff102a20643ba8777100e1ebc34a81bd0936004c04c88a8962b1abc2a585950dfe139c86a881282fb05ec3b88657088e196410090570eda2df40be8cad09fa26262078d2c82fb1db45be876f170e111c5c487710c82106c208818305661ac4361911482f71dc432c82010ede069c0be86c3056606140bd8cd882fb1db43b78b8722322dac2a78771170a125c0d386590402415c5c483fb07ea)) (q (ReplayFast.packedGroup 6 0x13224f2c6b122250c8e68f8cf907f60fb4661832313c92ae63b8876d157218745c34ab98ee21db455c8bc297a30ffc1fd90e0978b1e8c3fa4baf828203225c9c791102e1fe23bbc7770f0d2dae40187a3905e1e8a5acd1230fd52b9e0818823026d2306460911c95570d8c14f49bf83860632460c8c10c0e180c5ac84330c1e2e4c46089bf0c2213fc06287710c0617d41fd83ed0a660c940608b7f15ce2dac32b8aaa96ff041404d80f496d71dc43b7876d16d52d6606288c1137e440c0bd80bd0fae29bc6a049bf818a1dc44df8d2b175e195c3018607086a2d644df876f07fe0fec5bf911703c52ebe61c841d1a7926fe3018607086a1dc43b78641222e26fa5acc7710eda2f1c3228bc294df1dc43b68a6f16b2305a5c9c76f05b21b0a555cd1d1ad20fec1f68aaa96ff181c301843d0ee21dbc3b68b7f1ab630545e18b878c462b625bfc6070c0610f43b7876d1ab634bc61e841d178a2ae630f8ab8928f251c368893e96db1db43b78c190ee2305c3038603087a2f1c30e801f18752dae5ae8645182a1b446064b5d8ede1db460c86d1181d2d663248b0294df1dc43b68a6e965b187469e4af18ee21dbc320876d182a251456c8bc30c46008c61d4ae79a42420467d4a6f8c8a192c58049bf87fe0fec4df48c18a164472454c42f0829031606291030eda2f6c3b88bd70bfa10041ff83f504622bc446088a893cb0bf406048c1818a440c3b8876d17ae2f6c1fa83ff04622bc43238d0d1182181c2fa840107da025401c8003221a2794573809b013a058453781171726442c3088cf495cf1db488689e522061dc45eb8bdb07ea0ffc062823115e2191c6358129195d2aee3bd878a937f18440ec48c1818a440c3ea88c0926702a409f48c1818a440c3b6876f17b22f6c3b88bd70bfa10041ff83fb07ea2bc43238d5b0c3a187c5d78abb03c600ac454c8c108c205044f247ab8e4e107e1ab81ea88130294001424582d6430a062c1790ede1db45ec8bdb0ee22f5c30386030bfa10041fa80c50c36187430f8baf15760914460840902de1eac0c28b5d071e107c0a189e508760ce4009802d1266154c0558103058e433c3c7441f8ede1db45ec833917b60e3c3b88bd70c3e2aec30e8baf01520b1c3dd87730f1e107c009802d1266154c081441f8c36107a3d5c4090eda1dbc5ec877117ae031430e8baf0c3e2aec12288c122062f6c2fe840107ea2bc43238c6b1ace00f44f290a1028510263b6876f17b21dc45eb80c50c3a2ebc30f8abb048a23048818bdb0bfa10041fa86b10d5e2d745e8818515e2118462289e4848b181c20083ff00560262062d1030ede1db45ec8bdb0ee22f5c2fe840107ea2d645ae87ab048a06145b58af113ca191c0a18d67018a1abc5e842458f5622a4308876d16b22d74881876f17b22f6c3b886070c0617f420083ff07f62aec320841b0c1e09143578bd10812145c2178099022a2304499801d185a30f414c872f189510261fd83ed05aa0c940608ae7081233d417f8d6888131abc3978409165a339c67d84fd137e33ca596c2ff053235e2573cd1d19c61cbc14c8d22848b22a43b8876f0c1a1db45ec8abb067a19043d5861116b22d740bc8ae7048a0b5468f47ab915218443b68b5916ba05e43b78bd90ee217f420083f50d5a0b9c0a189e516d62aec320860d067a09163b68bdb07ea17f4200814313ca0e542ce816b0c060fec5b688c1048a004c00e8115126509163b8876d17ae126c13e8bdb0ec60ffc1f681bd0f561eb43b9877510421e143e588070e7a02241f18693009609141348b2c96db1dc43b68bd704fa1dbc5ec87630c0e10041ff8099002600a40de89330f5e154c3bb88190dfd2dae3b68b5916ba22a48818bdb0ee22f5c303840107fe06140ea8af1013211844604aab955633d25acc76f05661b0c3b68bdb0ede2f6419c838f0d620acc45481790ec62d6416287bb0ee6204c37f854f175e18dc0c64b5991521dbc3b68bd917b61ac4573c29507f60fb4308860f19f235d4555c32513130bfc06048a987ea440c1ff876d0ee22f5c5ed8d5b0c8e2bc4116876f17b222a46af86b10e5e26246b149bf85361b4425c49898eda1c9c1ab8375053a346a454c76d17b61dbc8368d1b0d861b0415984cf1152355427d898891531db414e84bb06ae1c643938d6290471e64411878e8fb31ddc40447d78c0e10041ff83f500061f540c28033012a00e411647d587fe0fd411844618c8e00f463544258dfe109440c827990161f620bdc76f0d8503063b8876f0eda1d8c30185fd17122e145c3817b16d6125c2a7861d0faa26fc5bf892702da0cfc0608ae704f2191c34a88070eea1e443eb88a90206448421240c18eda1dc45c2876f170e05ec5b5861d01822e241ff83f508c21ac45ac8aab16da19146ad8231224b1dc43b781850c81448620280a90a2d2aae454876d0ede2e1c5c484610d622d645bf8927067e1dc45c2817b16d618742a784970182181c2fe83ff07ea11ac118840502f206142128aab0fba09f40de91198ef61eca230c76d0ede2e1c5bf8927067e26fc3b88b8502f62dac30e854f092e03045c487630c0e17f46b386ff0c8a20645b687770fb222a4230842491531db45bf892702f62dac009801f224a22a25bfc9bf1a9644644df87d501821db43b78b8717120ffc1fd83f50d622d640618b7f05da) (ReplayFast.packedGroup 6 0x1dbc60a860708020ffc04c88d901c630140bd86ad0d622d8c0728bd7007a2c040c2807b17862bc406180e680f71db43b8860707fe100404c88d9182e16740b580790ee61e640bd86ad0ede30543588b6301ca2f5c01f80c501c63014301807b19c103963b8876d01c6301430383ff0802026446c87df0f32305c2ce86030bfa0fec05480e5022a145c4a284050822031401f8495048a116a0bdc7710eda01e43b980e3180a181c1ff8401013223644108799182e0e542ce87630c060fec39c873d0c8605ec0548115128a02ac5b180e500f610f420880c5007e09165378c21030a007456c40e58eda1dc420083fb0c0602a408a894501562d8c30383ff013223645e18af101ca061401e8b0082f71c4c3b687710c0e0ffc200809911b2305c2ce816b0bfa17d45eb803f018a11ac2088bc301ce142c27e85831ab215e460840e78eda1dc430383ff0802026446c860307f60454613801f1289038e3b687710c0e0ffc200809911b220843f48799182e0e542ce816b0ede30543b185fd0d5e152c39e864301c62f5c276803f080a11ac06240e38ee21db4301840107f602a405680e281cb1db43b8860707fe100404c88d9182e0e542ce816b0c060fec09b8c210152007c071c115128901ee308876d0ee2181c1ff8401013223642fe85f51a5a1044062803f18ae0a6463a85850fdd01e63b68771182e0e540b5876f182a1d8c30386030bfa10041ff878f102601e45b1807b128a154c19f810101fe004c05480ad0132301446c801d003e2b645e180e502f20614580803d01ce10f4071851681cf09dc2028411018a12543f040e58ec60ffc1fd83f505e6078c071c6ad0c361bfa03dc76d0ee201e45b1876f0c0610041fd807b022232bc06186c1198501ee3b6876f0ee23054303840107fe01ec46c80990ae60414013802918a501ee3b6876f0ee230540728c0d0a8a01e45b188130fee1e9460b859d02d61d8c0bd80e307a60cf41998ad9018209140738105151a16e42f6815700fe01ec61040e390261db43b8807916c61dbc60a80e5181a15140bd87c9182e0e540b5876307ea0fb41f180e3017232bc37d86d10182039c5468003076a0eac5a68ba9054207d41bb40e38f9205ac3b68771182e0e543b188130ede30542a2817b07c61fdc1fd876d0ede1dc460a85450ec60fd45e8800320ae038c17686ad0df52f463b6876f0ee230542a28c170b3a05ac3b186070bea2f4454685b9076a17b45a6849117ee01a423f4bd18ee21db42fa840101ce03041d383af17522d3403290fe848b10041fd8603022a004c3b6876f0ee230542a287f70f06305c2ce816b0ec600b45e184990bda02242dc804b21f22a320bdc7710eda0fec1fa83db04f609dc1388ad916022d340c290c503e242543b6876f0ee230543b18caf020a091437f40e58eda1dc403c8b6310261f2460b839502d61dbc60a87630c0e10041ff80e901ca03ac54680c106660ec41f1817b195e04140618099180a23642a5827b04ee1bfc56c8b01048b186c5e8417b8eda1dc403c8b630ede3054301840107f604540bd824511b2009c2b98c538c82314665687bd825231a2122c7710eda09ec13b827115b22c045a690c503e2000a0bdc7710eda00a401688d904f62b6203cc7c90f4a1e3c3b68771182e0e540b5876f182a1d8c303840107fe1ac419c8d75128a05ec2ec85450a96153c6068c0517861ef407480eb151a03041d883e302ae012c04a88d900f209123dec60308020fec08887bd198501e63b8876d0c060fec1ea827b00f22b640ab802d151a03a485a42458eda1dc43b78c1502f6153c5e18545181a17643c78d75128a0ce43e487a5182e0e540b5876318a603a40758a8d01820ec41f1815704f601f456c802d184105ee3b687710ede30543c78d75128a0ce460b86b10566204c3c1816b0ec6180c20083fb0df61bfc0bd80a9015e04540888c050026038c00182450ae6236468f8c510115347e3b8876d092a12640628bc3187b104461e4c5180261dc43b683ff07ea0fb413d827704e22b645808b4d005a07c45e18227093226fc042804b04c515ce013802915710916094817a81c71db43b7877101c630520bdc76d0ede1dc460a8339182e1ac43b188130dfe1e3c6ba894505661fdc122817b1961038e07280e3181a1b440604245848a1db43b88c170ede305435882b30ae6330c36487bd9182142c61e45738c361db43b78771182a0ce460b86b105660e542ce816b024e1d8c30385fd0bea10041ff83fb020a026c04c88d9007e03146288bc3157212640f185ed02f203341638c3d0f7a13f43ba88250e7215cc68f4c518c0e180c21e84110199091630d876d0ede1dc460a8339182e1ac41ca859d07fe0fec6288c53048a04140bc8c2103c606dc56c4d75867205ac2a980ab01fd35a60b6859d01562f5a659ccb319611ebe40587ae95cf05b45734d638ede41da6afc8170f21356e2fa840107da02840b047cb8f960f8a690c3631751347e3898583182133ee1fd83f505d602741794cf9814a0bb2673c16d0206022c671c791102e1e123f7c57b18211de63bc87ee995f1db43b88c170ede305435786b1180a030c5b147c38ef61f0a625c58518211efe41787be988b045c5d44c3d8c0e17f42314c3b903630e63ff8794985b09cc34a4bd999de342411e8d4497af0e5409b4b87813e))) (q (q (ReplayFast.packedGroup 6 0x1e942fe83f511b3301c3bac0ad027e284229ac7e90eda10041fd87d70c0604544a4851d0c0e17d41f684351ac614d430787751712184419547ef8eda0fec1f687ee8fd31db43b78c190d5a10041fd87d70c0604544a4833f0a3a186c3b185530dfe206c3ff87950ee217d41ff83ed178e1904307861103b241b41928b890fd214ec3ba47e98eda1dbc60c89490aa60cfc0b684010c0e0ffc0688101003e026446d451d87ea1f5c2fe8401027e14743b687e89183185c29d489188b211ac5ed451d8eda358c28e8bc700f21db43b78c190c3a20866aa85fd0bea16042bb8c128a3b1db450886070c0610ec3b6876f18321474292c33d067e2b6c01689488a3b004c6b187d70d5a1db43b78c1900f21d8c30185f5104225242a9851d0c3e2b6c01588db04fe126c44886fb0d9614cc607852517b6104460380ad194d14960b5859b007e022c3c587870fa6202c40087930bda1494080489180f2126c13f876d0ede30642a9816b102a206c40b87ff0f0a1e540458103007e02b45ed8411180d14763b6876f183220844a485530026358c0b587d70d5a01e43b186030bea32b46aa86ff015a205440d8c07102e1ffc20887f90f2a2f6c08084930b36034428e8535181d20863b6876f183201e40168adb0c3e34f2212c4970c3a153c212481385661b0a3f7c3270fbd1fa63b78c1900f2181c3018433165a2f1a3f0c50b082d1f7e3ba8b888faf230430385fd223a142c23147c98172000a3dec09f01360584547860f0a6f1db43b78c190c0617d41fd83ed0a6e0c9c60780c10da2037c66247bb84aa01ca3cfc59d17ae1e7c39e40e38ee2038c06247a980f21db4323803d14211dd63b68b5d0eea303a3d2c16d067e154c07f8c3b0dfd1e7e41487998ffe1e7a3bdc76f0eda251a3bac0d919891dce3648a0b139e04744b246c9848a298408c8ba68cbf01e43b68a111416273c38c86451ad915ce2b9836306ca33fa2b9cd1106be348a22dc76d0bfa17d43938584887b1dec3d440e58ee2031432f8a6f01c90b1e8558694848b046c08b8a8881cf1db407389a082f70d940f540e78eda2d2408d8b2081cb1db41ff83f518d608b4072886700862242072c03f0082262a03cc3f50bfa10043b6877100f2050450740e38cbe29bc63540798eda1dc40728c0500f203443b8876d0c0e180c2fe85f508020fec1f68161151a0464608858101c625140888caf20fa13f46378d3108c6114406240e580f203443b68771182e0e542ce876f182a1d8c30185fd0bea10041fd83ed0d5e152c0b08a8d023230442c285810e2612cc39c88250eea1fac27380a9015a04444a240e38eda1dc41f685f500f203442008161151a180c06b80d5181a030425f86ef0a6d01ee1fa83ff044e1dc4062865f14de343203cc76d0ee2305c1ca859d0ede30543b183ff07ea01e43b9882100f6039c32189e50e7a1cec5b186ad19f6038c580822700061c4c3b68771182e17f42fa81f30489038e071820101c9039e07186070bfa119a071c07b0ee21db41ff83f5018a440c1188b0114de02f60218c6a80f71dc403d86570ee21db460b876f182a0e5403c8773104216743b1807b0c861cf43578c05187a038a03dc6070bfa119c071807b00f21dcc30185fd018a039c05e817b058e10f428688c10a1d10f604f80a30252326a0bdc0bd018a0ffc1fd83f507da31742278c6a817b01e43b9807b01c6039c06287710eda305c3b78c150c0617f41ff83fb07ea05ec35686b116c602f4054851105da02941638c6b0e5e29bc0018c75045a07cc39342c78ee21db4303840107fe0fd401f8043087902f63b68771182e1dbc60a817b0d622d8c356807b01c610bc03c877301ce03143cc859d02d6181c20083ff07ea2f5c163803f008602f421ec8d91602025411682c58072000a0bdc0790ee60314410876d0ee2305c1ca859d0ec61ce439e84570e261db43b883f507da31bc836837b1a42316a073c0c510421db43b88c17072a16743b78c150ec63014357854b0e7a05ec20c80e682f71fa43cc859d02d62f5c22c84ec81cf1dc43b683ff07f60fd41f680ad128a00a446c803f089e3172071c0790ee620843f4876d0ee2305c1ca859d0ede30543b186070bfa2f0c2a780e3180a1abc39e8643082e11ac062840714de34c427686c9030a05ea071c17900f21dcc41087bb0eda1dc460b83950b3a1dbc60a876301c605ec0738b630d620ce439c82c5052a1c4c3b68771182e17f42fa83f507da0dec122cba90e32312a0bdc7710eda1dbc60a8ab90c821ef2073c0e3015201e43b988210eda1dc460b83950b3a1d8c0c2817b0d5a039a0bdc6030bfa145c20a80e58ee2181c2fe865908cd038e03d817900f21dcc3dd87990eda1dc460b83950b3a05ac3b78c150c0e10041ff83f507da2f5c0728b6301c6236404a817b0d5a09140ea82c705aa02f4001803900b60ddc6228a8c858f1dbc3b686030bfa0fec1fa8c9b05da1444659852f06361bc2122c7710ede00d455c8641018632b20bdc07b0eda1dc460b859d00f21dcc3b78c15072a1eec0bc80e516c620843b1873d0c8605ec89281850fae2ae405e8cac82f71db43b88c17072a01e43b988210b3a1d8c073c73d0c86181c2fe8a6f08ce0312071c7710eda01d401e80e3160103963588339058d038e0c2803280f701e43b987990eda1dc460b859d02d6) (ReplayFast.packedGroup 6 0x2a428e44c18c06181c0a9843482ab1db430383ff0802026446d815316da186c03c816f012e012c3b18785100e04fc0aa9114867b17f4303815308c60cf2249d05705d9116e3b6807b0c06054c2fe8517180e1dbc60c83fb07ea32c465086b309b22d9467c8caa867b1db420085fd07fe0fd45ed9103045a2c0c07180430ae1039630385fd07fe0fd4116846701c9054e04b815300720cf43b683ff07da1844306826517b22d420a9c003067a1db420085f507da054c04e87bc82a7054c19e807b0eda1dbc60c84010c060fec1fa845b196210bc08a89490926301c3598b6505da0a8c0508d5b1712326c06a8a8e82a70cf43b684010c060fec054845b085e04544a48493180e02b40a98a10892701ec30185fd0a22029426080a30c1e1fba22dc33d00f61db420086030bfa0fec20b85110c1e029426080a30fde04444a4433d812e012c3b6876f183201e420086070c0617f41fa833d180e152c69e861d0c3e2f1c56d843b005600b400987a511b625240b7849b01120cfc3c3880b0f26040c0548774867b34f419e8097009601ec3b6876f183201e430386030bfa187430f8bc715b610ec208802b00261e940168bdb0006236c4a4849302de0cfc2a980890f161e1c3e9880b10021e4c08180a90a2213042618c0f1826163487d433d812e012c3b6876f183201e420086070c0617f41fa8039028228440b5833d0c3a187c5e38adb087600ac00987a5005a236c4a4849b067e154c044878710161e4c08180ad015614d46038b6508220614072433d8eda17f404b83f508020504508803900020ffc22d8c691a16314429284fd019a0b5466d8227067914963b6882088d709540ff445b9a36025c3b683f507da00e41bb8d0b06be2eb219ec207160505563b686070bfa190c886846b142200fc5ed4135867a06f204bc76d080217d41f681550eda181c1ff8401026a025c46d85f508fe2fec0288c8c82ab058c5474153880217f41fa8932826b1db43b78c1900f2004c292861d0c3e2f1c56d87a5005a00ac4a488db02da0cfc2a9849b08b6022c67387890f161e1c3ff87d310161f3c400879302021db42fa83ed080203440b28a8f01521d8c2fe83f5189e050c0a9815514220f8c09a85ec88b71db403c876f1832149430e8bc70c3e2b6c01588db005a252430386030c3610cc3d28013080217f41fa854f0386116c33087970152050c508803d01562c0c0c28b648f2f01e424d876d0ede30644a48553067e05b403d876302061e543ff880d0d22443450887a9007e2c0c5ed818508222d943d88c070d6632c22a7c0790eda1dbc60c85250c3a2f1c30f8adb0056236c01689490c0e180c30d843300f610042fe83ff07f60fd40ed85350a9e1e5c3d88cfb175d1ec688680ce8f2f1db420085fd07ea10445ed803f0ae30504508454f80f61db43b78c190c2e32ca29ac07b0eda10042fe83fb07ea02a40a182f3142202ac5b245258eda1dbc60c85350a4a14d43d28d3d085e1f543b6857111b605bc00987b10ffe1e2404587d7101e1f4c3d98809101620643ca876f18321d8c3cb8adb005a07544a4855302061bfc054854e8faf01e43b687630c0e17f434a8643112234aa3cbc1bb03221e5a3d8c76d0ae2236c29a8d3d0faa1e94009876f183201e43b187b1101a1a4c330845b0322072c56d833d03751f563b680790802181c1ff849b012a236a3d2c0790eda09f413f8adb0056236a29ac5351a79147603d876d0c0617f420284e50a3914d63b6853512921dbc3b886410396009c46d87978c1a116e30385f507fe0fb422d454f80f61db43b78c190c0617f41fd83f505e6145c5b286b3180d14d63b6876f18320cfc5e3854f002614d4068816d020201e424b87970fa61f7421145358a6a00c42b8c60707fe100404a45358eda17d41f6840102ca2a3c0b48079178e125c00987710ede1d8c69e864103aa009c46d827f0a6a02243c487ff101a15c432191148ae331e43b687d5160632441098c4e8a6b1db430385f500a211fc5fd451d8a2e301a22dc48504d21db45fd807916a2199c3b68bfb0ee22d4434380531925109640682458ffe1e2209fc27f0936021a03dc51d0c361f5c356876d0ede30643b184010c0617f42fa83fb07ea0fb409f80130c22050c508816b00f6252419f85530dfe206c3ff879502020344307853b06561f7a03dc76d07ea1f5c2fe8401028628440b5851d027e01ec21780130c361dbc60c8607005200b446d8adb0d820cf4122803f21da2f6a122c079093609fc3b186070bfa0ffc1fa808b0f121ffc3d8880d037a44540bc8643046211ac071407b87ea1f5c1fd851d027e1dc43b7864103aa1b0c174876d080217f42fa83ff07da050c508807b1292415c01388db084a089c01c81f302c62eb422d8244884b1db430385fd1606443c01e846701c501ee1fa87d707f6147409f87710ede19040ea86c305d244743b68bc700261ab460c80790ec6100430386030bfa0ffc07d833f0062109404a84050a1e02940018039218a118c03d8b02827f181c30187e9086a1db43b78c1908020fec3eb8603022a25242a9833f0d5a147430d87630dfe05b43f48815102e1fe46b1853508222f6c03c84930eda1d8c20085fd0bea0fd409f8a110b3617b42c08571182514d63b687630d5a147430d840107f61f5c301811512921dbc60c853501a2)) (q (ReplayFast.packedGroup 6 0x1614200804b21f211cc3f48a5900b22c62073c5fd0bea1614200804b21f21ecc12084730f920474599406980be039a033c6070bea185423e405f88da038c30385f50f52017c033806908fa038c68487710eda1854410865908c20a643938c5719ea0d5c40cc20f03d511862fe83f508020504072860708ce1dc42fa83ed06fa161444788711032202445589c3171e11845c848098af6202240cc771103121c644786070bfa119c0f3889516561c5c438488f8bfa17d42c2888f101215ec40a488f8bfa17d42c2860708ce223c438489586ca2022410c0e30ee20ffc1fa822d0cae1f5e22384408f53181c2fa87970905039e3b687a9191a039c392856908861dc432c8c6708ae35023dec1c30315039e44a85fd07ea10040a087710cb2181c23380e31a1217d41f6837d0b0a227c06288ad0fd21ef4073866900ba019441047bd8ee2196430385fd08ce03143de87d6915b03143b88bd3171a2f2433187b2913f17f42fa858507ea10040a087710eda20241b2857b172a2e844e38ba715d6198c0218c6c912b1dc432c80e31a121db4343823300ba0194410872711230d5c0f648218bfa0fd4200814101ca181c23385f507da0df42c2882110e2223c44887150e362e42448c77117a6277c5ea8461117d223e574871b15dd21c62fe85f50b0a181c2338c751ada417c1078ae9023a28a2410c5fd0bea16141fa840102821dc440481e906ca15ec40ccba1138e2e9423088ae902b2bac38b8afe901331d422b8d6c8f5308040718d090eda1eac07182011a121e942fe83f501c60fb41be840102821dc41ff822d0cae111c3d488078bfa17d42c2844308821fa4073c0e70fdf19a4333807881cf1dc407386631636046c4ce47e98af635ca3d9c3651ae51ea610080e31a121dc43b686870f4b08cc0f440e38c0e17d401c847f0eda1ea439381f50ee21a1c01c81f3191a181c2fe865908ce100487c83ff012a1e943ef87b318d631b40718ae108e6199446347b387fe10043038039012a43e43b687a90e4e07d42fe877103e619642338299191a1e943ef86870bea1c942c0856906ea180c3d9818b08ae114467a8d2f0c22070c21d84148fbf225445e805910e11ece3b8865907f60fd484382eb211a359466e8d1d1ace11cc15f889e8f4b1db43d4872703ea1dc4343803903e6323430385fd0cb2119c20090f90fbe31ac63687a508e61ecc57047df8eda1ea439381f50ee21a1c01c829903e6323430385fd0cb2119c2fa87250b0215a41ba840121f20fd40a080770fbe062c3f484730f92013c594803f13291fa667b81c318811f7e3b8876d0d0e19641fd83f5210e0bac8468d651ace11cc58287b3809e1f223d2c4730f491ea6200803907fe181c04a87710eda17f42fa85850f6611fc34381f10cb2119c3d485fd07ea10040a08c671aa615ec44788bf0086217a3d4c0390f661dc43b686070bea11fc34381f10cb21ea42fe84670b0a100487c85fd07ea10040a08c671aa615ec3ef8af713d6010c5e447df80a2350422b8a6c8f53181c2fe84670bea16143b88c4f193232442bd84570f511ece01c87b3191a1f762398d448fab01440298a368f6717d401c8607090617f42c2840121f20fd40a083ff012a1db43d98c6d192635cc2bd8bef13d62fc44628a730e2e00f40278b9515ee07bc59947b38bfa17d42c28401007243e41fa814107fe181c04a87b319321f5c0f881f30f921f54456811710b51f5e63a87710c0e17f432c84671ada115c3d247d58f92013c4ca811916651f263b8876d14ee29d43328a328f6715ec3d947bd8e2a2f323d9c7710eda2fac5f78bf10cca1c5c59981f517291ec62bd84428f532f545e9864715dd1e9606287711796198c576864717991e5e30385f508fe1dc43b683ff07da1a1c30a82628f2b05ac056833b02051e463b5827d0c421a523c5c28b01291e262e287608f0f172c299477596262d3c5a1410b8216032a21cc31305620efc0784437886e180421c46b3893a11fa349c4a50b42182a2c6c76b0d2515c62568094828705cc0a1454f83de43ba29bc28b045914d605284cc8a4b0e5439d40eb8ba60f343078760812f03ac1a280968a3b17bc2f984668983155c2e4849f0c15124e0b4848b00b2116e2f68bc502ad0cf60b7803f0b3604da191c16b072200f409b4155857e0b0c77c4153813e13fc2654113867e154c057c5ed172603fa04bc55b022101ee1fa83fb0bfa180c200876d00f6025c0a9833d007205544a481130a2e116c6038143142202bc2498b6482271db40aa8949012e044c19e803900f61dbc60c84010bea0fb408287c900062d9404f80bb013a301c0b086b3151e0c8c30b853682ab025c0898013067a00e4025876d0ede306403c8763080217d41f6816d067e154c0aa81030f2a1e443ff881710361e1422d80030136027c04e8161151e14dc36586fd0c3a187c5e38adb0f4a00ac46d849b0111116e04b833d0072116c001415582a601ec3b684010c0617f41fa851c8227054c03d876d0ede306420086070c0617f41ff83f50132236c0b7811301a213044a4833f0aa6055440b879101fe1476054851711b1130630180970226100419e803907f626ac08a41138eda181c1ff84010132236c0b781530ede30643b1860307f6044c4a4833f0aa62db430d8155102e20543c886ff09822f1c00f8c350206) (q (ReplayFast.packedGroup 6 0x1e9e3ff87a68f73202c3f2477f902e1dfa3d6c8170fd5004641780108bdb20042f647a98ff617b23cbc7f90bd91e463fb85ec8f171fd42f643e38f9e0f8a3bec7cd07c500463be80108eff1dfc008408982de02220abc16902ad1e2624b87908d67170c359477b8eda1e223bac76f21991dc60bb878a8ae305dc2b8454f8732153a09fc16f027d1d8e3b591148ec3157462f475f82e644023aec17121fd1d6e25290ec8e230d24860409982ee0262049c177012502460bb8090812b05dc04a413d82e604f209dc173027505060b9814082cb05c40b2416182e20582354c7710d511a9e3b886a68d4b1dc435246a38ee21a8a387c76b20b104560ba8114822305d4088470d8ede1c42385c76d0ec11c263b7870e8d9f1dbc38646cd8ede1c2a364c76f0e11057e0b8815e82c705c40b146658eda1d7a303c76d0eb9180e3b6875a812f05d404b45fd874243622fac8170f59160e1f185ed21be1f422b9c50b0831121e36d84bd09031cfc200c5690e590ffe10481e887f7064c0bf43f58f8e0f8a1f6c3e30fa61f421bcc73f0e59091e1af8c9c81cf0824071c1e9032a05fa062c1ad018308240bf40bd853e031425e407b8aea111203cc4870be61202034c0390f75018e01c846a80bf0fd41f680e700be1fbc1bc85f50c0e018c02580790c2a121403481a1033e185c2b987970f52351202fc07900d2067c02f81ff00c601e430a80e700be1db41fa83ed06f61c943ee80030bea181c031804b00f2185424280690342067c30b807b0146131405e80e3018235ba071c401009643e43e480c1028e3312060c76f0eda038c5fc80c081c71b343698b7280d301e43088d3d00f217d430380630096185424280690fba038a034c0790c0e018c025861100f6100430183ff07f610ec03480a3013e044404a802e81cf208403d40e58dea1b62071c771048e038c311861f1761038e3b8876f17e618845d9407b80c601e430a87dd00c601e430a8d4500f6342412086111a7a0ffc1f6804b04ce17d430384850ee21dbc30183f5166a2cdc073868b0c3e10ec6a08a990386444205ec6170c2a18443b8876f0eda2f8c5f48be501ca35bc6ae86cf0c3e2dbc0d08abe80f717d43b685fd00f601e46a980e30bea181c031804b0c2a12143b685fd0b061f742bd80bc83df014c02c887481c717d403c86170c0e018c0258615090a18443b885fd0b061f74071866503de19644558d3d1aa635042bd88ac8ccb1db459d8b3916661c546a940e38bea17f42c186030a661dc43b7876d0466038c6a9857b17da2fac5f886cd0cca35ba071c0e501c635ca123c7710ede1b22071c5fd0bea160c44f407980c600346774067841207aa031cc8d00be000c3ba806304aa017c20085f507da01e4051806702c201ca03dc5810e4901e63b6807916ae1c9203cc0e300f61dd430b86150c22018c3b8876f1932320c6498c8f192e1d0403c868b19221964844820118f2060c15982bf0d863252071c07b0eea018c02f83f507da09543f4407b904232343ba806304aa01a402f806303fe1dd430b86030bea14cc14a86150322079415382a5013a415c6a780e31a8a01ec3a08d5280f71db43b1807b00f203043bd8273075e05b419882470f72202c3e687c107c60c141c780d916c11dd6403877519de01a4050905c915b1a2c5f548ab8ee2355c6b28bef17d6191c57b489f8eda2f9c5f4871517c122563a087208f6715ec22247758ede1db43ba87b3112a1bc417a8d191556354a44ac5191a72354c447c57909791ece6778069014641723bac77507da0fec1928d451aa6353c67787b31a311dd61f6877500c6017c1fa825d0fd30dec0ff40e58ee21db40728b3080c7018c3f48617100d202610381ea8fd31db403187270ede180c2fe85f5101218443f488210a6601a404e82a501421b0c2888d4f1a7a34e465d8d4b194e148c26e86f517f921c618b80f89043029403447e98eda1fa4031480980c6201e14c8cee8fdf1db43f4c72707ea0fb41bb47b38e8226223d4c7ef0ee21db45cb866517351e5e3b8876f0eda2c5c5908b1d16362c1c36786631add1dd68458c7c8d932b04561861d155d197e17e829e88c31d0433840e38ede1db407140e78ee21dbc59b8b350c3a2c8a072cbe90cca2f8a071c77501c61b3c3668b0e81c71db43b7877501821b445a340c58da61c82034c05f0005018e03180691a1102f605e8bf10e2e2fba034cd5306ca07b2031c23300c634442bd80691a1e1fbc22240698ee21db484f406384660fd41f6837d0ee2018c0348657088e4364403406980c617f42fa858507ea0fb41be860700d2354c1b280c50fde11f405e40c58ee235943f48aeb1742191c5d240bd8eda2e545cd8715173101a610081eb06ca354a031c7710f2e08cc3b6868700c6195c223846d0881018e2fe83f5080205042fa858507da0df430383ff045a119c031806903ce03140718771138e2e845c686490179038e40487151721031663a820f1ad901a630385fd08ce17d42c2806915d6202457440698c0e17f423383f5080205042fa8585112a2bbc08d898080c7181c2fe846707ea10040a085f50b0a0fb41be876d01ca031432f80630d91017e034804b01c61e5c02f8d090eda039c39285690fba1112073c3ff00960fb413385fd0bea0fd41be858501ce118458b8b9504821fa2230c5fd0bea) (ReplayFast.packedGroup 6 0x2e6e1078e2896e7115c5988e2896db02941584b31818a2cc410481e91676113c22b8e4696c308f47d34b3196620312261c4c30e552cc610481e91676115c223823303d60d5c33086cb1662184472b8415172e106c5b081a49663082459d8457047a38b24f2cb97034903160628b731f190fee26788168353133c26540c5818a18440d4432d865a2db20d4cb7304120fec38981a9201e08240f583571662111c20c841509f6106c4f2910703060acc15e8b6f200d279627d84fd13ca3c825ccc5cb0e152e5e3958727078e1dea4c5c30113152e4e1a386ce96e718540624b6f814a0aba1fdc0c507f61854812432d899613242ab842710010ca619683e706512db626590710825031645e80c51c511fae22185690e1f132c267840e8d6f0c0414f458b860241a227cc09f09f2132a062c713041203140d4c44f0886194c328840b081e060c0bf858b071e1ad438740c587f603140d486b70fd6202e306900e8fd708245a7860d0fd6111c59847eb9152106427e84fb1b5a441c6fd46b787f603140d486b703ca08240f58b7306ae1fac7d046b7841218345b781eb16da12d62658569046b110c2238418835308240f581e9075218347dd82350352399a062c4b5018a1ada0d4c20908ae0124023880b02fe1104328816b072a12440d681a921590a6626584c70146172c20b85570a75031610481eb06ae2cc445e844705320314725429985322d3c39584150832157427e84fb172610a4400817507fa05dc1fc81db005d2e4e6bd91071b1d2e4628c81990db52dbe27e84fb16dd2db6052835f1f4920062be857f0c151ade25a8fa71662111c20a841b1662111c45e8b650832133c4008e30896b0fec25a9017018a3ea225ac3fb096a1adc06290208d6f08240f583571f7233c46798b6d1662111c20a8419083610a421684cf0d6e3ef4283860b0eaa1c9a5c7c4fb0d8d2dce0528fa096df3efc8838eec96db3ee45378dbc93cb133c27e89e496cb13ec20c49e58d6e3c6a25ac3fb1f76031482543fb87f62ae2243c0051d150fee1fd848709690fee1fd8611090e10144f287e50a36147c7c48cd319ae06e455c4b61834e2d72243c3fb13ca08240f48b3b03d608dc11f90a9084205fc0c181a7066a0e0c5b0820903d207ac1ab8233090d2d86225845306ae146c2918583196a251c1af8d1496bb1a2c3144b1586022c525a4c0110f152c8e217841693cb27941fd4b0f8aee12ea1fdcab916460fec25ac44f1f090fee403820903d207ac1ab8b49088615a4394873f07f6201c10481e9047a2c8c58784b49693082440381e9047a2c8c5878b3588ae113c7274b23961e2cd45a48b5d16c22c8c55c4b6196c22ae25b1c68b0cda110c0f684018e7e10025b0ccd719a6147c28d8405088e06e47c488a916512c8e11e81e90c922c8c3374b5d9f1a2d261048b4f03d208f45a48de516af22a45a8c44715712d3e0d5817e969308240f4823d018a40ba5a3c24103d110862b78471088906e634584210e8a0814106845303711d1611f87450cd9108634581eb03d2193c32883a9046e16641c481b98896160c3d486f904f2189431381b908412d0e0f48fb11c5a115c59dc4410cce194259ac8bd1c592cc610488ac965b1e9c1f14b2b801a3a2a594c0091b710fee1fd86da8f7311dc3dc87a888030d5c2004b23887e12f258ec44f08812c6e20b84150aaa1694305470f8e1e1ce40be8804961f18345874b17820a00d258ac2bf05352c3e3218b0f12892c4e20d84cf082d2c3e58780c5117a38a2587c8bd1cad12d625a900e960f07ac1ab872a960b15dc580c44309762bfe22384cf08312bc61008af115ef069c0c54af1888e192420a841b0c512bbe2238419082a133c20d86b6830f070c0c34aed8dea1aea574c36b055d2b868058ac3889e2ae62bb844295330b7485d4a8f85820a6a546c567019529de170818e94eb0acc0c349e58c2a2792537c209134127964f28f8c94670acc36249e5841207ac3f283570a463d741af89471fe9121e24381a4939f148c79349c3889e136c20749a1836e05fa25ac44f096a103a3f4c1eb03060d5c3f4498b857a0a6a4c4c4dd097125961ab894781420c5c1584945900e3eba499c35f1041244e1cc822c91b3136425c48078aee201a249c3b50925231e08280c8917f1ff441b48bd841e115c456c1eb1157110c1ab889f8ad21caa25ac4b5088520be37a84dd0d75208614e81eb056608040c74817889e103a405c20f08ae194a403c4430976111c22784cf08323e9a400ce330d6f1bd435b86450c491ffe20d844708291fee22b84408ff3113c205448785ea121a3fbc0a105611fd62bb84448fdf0acc0c147eb83061fa615982ae8fcb15dc25e47dd8d221f6e3ec87a88fa705ac86d47d1875a43da089c16d02251e7e0b5879e8f9f1d9c58a476d82d642ba075c76d01d51f3687889128e9b05ac3a647958a9a1e5221cc0a1087114963b385248f931dac616476f8ede43f23e3c349217d1f063b790c68dff1da437f46fd8ed21bf209bc16b026d1d263b287488e971d943a547478eca1d1a041c16f010502160b780848df71da437d47378ece1cda045c16f0115021e0b780868d2b1dac34a410382da040a07fc16d01fd04060b681008e731d9c39c473d8ece1cf239ac7670e691cee3b3873a8d231dac34847a18fa61e823ddc7ff0fb5))))) (q (q (q (ReplayFast.packedGroup 6 0x317e35486a3050e317610d81fa98b7133c25d4c57984e2a1a590c11913992c7e58f8b210e2a2c62629c3610539314610081fa989f137425d4c4b8b7e0ee487a4c4587721d2a620c5bf0772160a515c95b01aa239a470c95101ae2382514c9df14da045c5c64a27929628ac08d8a26921b28a4069890c987b1ddc3ce4c35943e2afc0288880985b0bf414d4c27974a045c5044c21813e429a60cc31701e1305601c81fa982718840bf4871814221c2608c5230979303612081ec94c31c5453046d986021b62603c6cb0e9130160e180348dab1d0436a4bfd86c207b25f8c2c303012fbe103910697d30bd45b64be596c21a425e9c2010f492f2637a86d4976708040bf44b789b212da5ccc45108812e460be879096e7133c2064b6386c232725b0c7d910692d0e103817e966b0d8414f4af1868e1c223cbc16f0f521e5c3bb8d5f01120f6c0814aef812a024c147803495c304f40a0839f01951fde2d3839b02811d162cf85848df30e8411646f78792058a327c02d069e0452326c68b0ca1189e004800f1b65081637a8626837306e430882048a370a1404c4205818a06e404b82051f5608f40f48201031607545ea42059586081221fc009001e36d2102c0c50372081421f81e904023e9c0c5800903aa374a21fc097040a2d820dcc0970372146c227843f089e2cec1078e548a3708140dc9008887f2d8c810442181420aba0dcc205012e2ae43fa844f084210fc5708d251a5212f428d81b8841b156c08a4205818a025c102864d0402083c0c581a7038a07545828933041a38ba326c66103d208f43088b42841b08f40f6819b0012003c1ab82f50fed081604b80c50c9e0804102820f041a062c0d38b051cc61a2c578862716c61d14326844108861da437c86f703ce163c238846f0b0605a40b5811e8c9f2cd40008097018a1c4c85481eb03d208fc11b8b3b088e115c2298419082a133c20d8b051cc61a2c5ae8aef0c4a193c0d386f907121ce40c6882b056641fc1f6816b016e32a259acb35012e03145b98201041e063c0c581a7160a398c71e868b0c4e0b5c37a8e6896e7031459a809703d22cec22b8b051cc638f45778bb305ae39a259ac93301892c1e0be90e6915b148c25c470f88e609045b981e88c93113c3f54299899e15a42654097818a0a6432486cb1266025c59a88ac812f03143878933012e07ac100818b03aa1c3c14c8b06812f03143878299012e1922196c0530111025e1ab8b91088e110c2b48ff51a8635140528b6f05aa0ac419684cd160e104404b81d500692e464548b07913e2f9257bc63f0d89227e0048de48e1f1b2c0628649053240bc44f81eb0402063c1598af70e1e22b622185691fea029445684cd0e4a0dc45cc470f889e1c3c578864b17922fa480f4af7818a208444fc649053240bc1ab835f115a227c387c44f0e1d22b636580a511572e5c158470f888e3fac577841909f6401a14cc60d0e1e192406281e903da22f410083570532062c0d3819b05ea0bfc5b68e3a85330d5c14c86151f4e113c44f470f8c9222b44558233018a079438788bd053203145838bc91ca21bd457b80a50e7e1b5c36a82f50a322db439184cc95ef1c942b4844508da1c9c34383570d1207ac313820115ed2c1e14c88bd048e38e2455c299018a07945c886151f4e113c22185690e4a2c1c39f87570402063c45580a5099a146436a86f51f652e4630a8b91179302945e94b9192663e8a456c8ad0c912e3e144822c915b22f414c80c503ca392c387c44f088615a45838201031e1c943ab88ab014a1c3a455c72b072e0dda14cc0c5053222b40f481ed15e222aa44fc89f088522b614c81e9041e395a355d06f0e590a6611980c50c861b2c45e8bc917e222b4100818b031e1aac1a486870e7e2fbc72b8af1088615a414c84fd0e560e5c17680a517221332456c0c5117a1b2c72b88ad171e2fbc72e4b8f971e39725fdc16100e52fe61a5834102c603c25fbc0091bcd2fce0048d8a97e3031430a86cb17e208040c5818f034e0acc5f78fad1f661bd45f486470c4d2fc606286150d963eb44568fb309f62fbc36348ad95de22b25f7c4fb05ba2f2e20b87750d811ee61ce8281080519263dc864920491fde6e787f71b6d1ee65e581a717de19243dc800f03da066c1ab82f505fe3fbc3fb8f56979703140c5820117952fbe3248bed8c2a3eaa5e5c7b903d119263248bca97cb18447d84a758dea18aa324c60d0c9125160048dcc8c9325143dc8b05018a07a453a8649157129d60f48201018a2b0c5f2818f034e0b5c0cd82ff1fcd1926100844f0c96192480590110dea189c35c81a714e92fae17f829a97d31bd435c4be785fe066a355c6ab0522105425390ea97cb44140c54be388ae113c71c4be1859e2ba25edc18d17b30acc14d49458c8618544a24bd7851a1a9a5eac0091bbd2f4e16b8bb297a304140654bcd9786377a3dcc7b9117a39523dcc7b917972c14561900e8f732c143218615128a08ec3f2851b0a3e15dc221844508a6113c2258d251a521ee25e4c46d0cfe11145e3c5690e492f16868874a978710743fc4bb3831e0abc100841e975f0d240f04bad85ae0ab2355c6ab05220a340c54ba9800a36ea0e9c1d305b606325d3c4a90ee12e6e272881696631bcc36040c5966203145cd81e896e71104324866e818b03145988b731676) (ReplayFast.packedGroup 6 0x1dcc2df850d0c3643ac502827f0d162f12286c17102e625742df876702ee217c0b3850d140a09fc24d83ed0b06207439886fe8a1b05c40b9895d0b7e1d9c0bb885f02ce18241fe86a70cc21d2c4198837107243741f686ff04e21cc44cd87fd0cfa12444f543398ece05cc0bb885f010a05c40b386090d960ce430d86fd1022207441683ed04ee09c413f8985133628145eb867b0cc21d1c3b943398d9602146b5876702e605dc42f860502e2059c30485ff07fa43ac6b08a050d1609fc30e861f0c8a191c1f689d712ee28a44c28839103a1d1c37d854b06721dcc35689f313521c44208850d014a0ac43768534973f0e243b3817102e625741d5817710be1c54042860507f2059c30483fd173e1ca43b98d6b20ee43ac384870d1ac2281436586ad0d1609fc3a38831107205f41f68739066e16544d4907d8d7e27ca83bc08502e605dc42f905d1892007c00e89d70c7e25da82ec17702ea34fc31f802e9a7f05dc0ba8030973f17dc1f58b9f0e56181a5cfc17102e6257438a808502ea1b8436f89b901ee03543958cc6810b17dc1f58713010a2c8630386130cc929760bb817110da09fc52d49cb82e205cc52e8119139523ce0b881731641238e0b8817302ea238c08c88f2963f04fc09480fe91f7281c08b8a84902b045c2ce8a868e2b05c40b9817511f6045c474408582ee05c40b381730c120ff40ba87730eca416438a8a59115e2e944e389290b7e167482e8b9f04ee09fc13d8271102a2e845568b1f17ae43ac31d863d0cfa2e8c5c58b950aa6007c24c80510f521e5c3bb812901092e7e0b989c7174a16741ca817114b216fc1dc8175125205dc457876502ce18241fe8b9f07da20e440e90b10d9641dc5d090eb0c3634fc5d18639171612642a885829a7f2e940ba89290aa61bfc3978d3ea0ef059c1f6880f02ea24a40bb88af0c0a0fe424d8d450b06186c2a9870917452e7e0b88a590b7e0ee40ba892902ee22bc3b2860507f2059c19d8331067e0cdc5568b6717462d6c8368ba1093641dc3848fb90d961b9c5ce90b1173e150445f50778c3618fc2c68b8b101a15443fe506d8c120ff431d90eaa0bb05c40b9905d0ee5417e04487770ef9417682c87150e82198430483fd0d4e2e8469f868b1a76183c6a64b2d81aa0cc45968156a0b305c40b9871b0e2e315a38ac17102e61c54590cb2114bd02ee05d8110a0af0d04195504b87961a0413486170e15407e2d0872aa02f168c0a1500786d20abc00081fc92ab05ac0b78169109e00a44aa4feb8696030c7dfc5610229152e2a586af0df53ef6306870a81df03bc2e681609f730d3435f870c9f530a2c04c4fa58a02141c1c04fa184ba07fa790c39d05d13c6e2d084669ddb19d425086a89cd302dc08d829c9c9f133c0664e3385ae1b1a718c25904960dfa717c2bd1b9f060c14e820106ae07f2659c3bb031e32cc0c64c83893a1ee42668c83099536f627784169b6f136c25d4db386e20c545b64d798e561c9c1e586810ef535d61ab829c9ae7084c0bf4d6f857a0a726b6c2d70319359e0bb817100d9359631b81da9ac71c0436146538e5e194a411cd5f0f950f461e883d3104604da6aec3950e71230630285f71181356e10081829ab305dc0ba81a7003a00dc60f4d578012307a6aac36b0e4d354e20e840c845f00bc01a84ad0ee108ae11583f1045d353e1a0818c9a9700d40178557095a0e026a2c27f09361632671c33f0aa6040429ecce3011114e629e85f10a7135062ab85329a7b013c1da81569a730d0c141819d03c105962e98164975300345d44caf814a32bc1588d3182ba0efc0b1852d1a6132be05283c5195e058c698c5c7099934be112822306fd34b62ac86c89a5734ac1a5818c9a5700bc2b88c049a473a5c690c4731fe9347e1e685d302c534760fe81ff043a0864129837e9a37087c32d4d198b8a1c8c3034d158ac6157c20b4d118b820e042ab8555082d130626085c9082e15541c04d0f88a2102a686c21f0cb9342e2e686f69a132e4439c4cff8aea12ea67dc1fd03f6062c0c78cf9072e0ef4141837e8b5316a40a14cf9831e0d240c541d183a2063267bc41d081533d62aa853a895712ac3544cf3838633c60c5839d031911a610e83f107ca07e40fe8039031609a40e28c9488cb11a42fd846499df0e7c0c74ce18ab21c3266ec1c90349336e0ff839903f5331623984449987118c32d422184420db40fe4cbb8b42118a659c343195932c60ff8cad03f532be1e280ef0b9a0592656c28907320dfa655c57b0e4132a60d283bb03fd329e10c81fa994305dc0ba8ca0993f04a464f4c1982e205d460c4ca1838600ba64dc17302ea027485b4c9984aa01aa64bc17702ea00ba64ac65d19271964648c4a70d51323e04f84fd0832105c26484cb085a170430546a389561a8a646c5cd02bd320e2aa85c9070131f61df85c702c131e616b82aa812702640498285182931d63728b9298df15643844c6d814614bc26447c186a21f023dac59d02fa1ed439d836504290ce619c86b10df531ae2b38353022931a62b3855b0de1319e2b381108c5f18bc33b86a8963718bc8754823904603fa400c5cd0eb91ee62d085a50995017e02f87b88f8f017c58d469380be2002305c05f0d25130602f84c08807017c3e3438180be182a1bfc05f08050bc61bf83e507010bbe17883ef05dd)) (q (ReplayFast.packedGroup 6 0x5cc30483fd0ed61d9452d87730a1a43aa055c171026a05cc4a9812b11c6021430283f90a9a151c2a88a5514ae293c2ed87730b662974322863f0e123ee43738a3d148223cc1c780ab066e0ecc3b6463f82e2176c0bb886d02ea18fc50b801d0e5a00bc624464582e205dc436817312a618242ff803f19b229422d9c60907fa16ca2f3c17102ee21b430483fd0936126452d8a4f0b6718e4875438d825605c40b9813512a616440b387fd105204ac0b88173026a254c2c880850c0a0fe41c686ad0e1a183c367438d82e205cc4a98d5d14bd04d62f3817702e604ac08c88570672272424d827f02e20e343b98765026a16cc471808502ce23cc394858f1ad635c43458d610c8a272c19f85530b061ff4399881b0dfd19160bb817310ae4174624801f003a270431f896c8bcf05dc0b9812b0232215c19c89c9093609fc0b8838d0ee61d9409a85b311c6021430283f902ce19843a58835106e1f642c6861b11e6163c3fe855313961c34356883102fa20dc0b381730b1e1ce43fe838f0a9a268c35f89c4867318241fe8338871b05cc09581190c120ff41c685e713910e360b9812b0232238c04286050bee0fe40b883eb02ea191445f838d1396281c2ed89b101ee0354663874f10450e360bb81730232215c4c8849b0ed616cc47181670aa60e343c587a301a634f21c6c173071919162fb83eb0d0220721c6c58f139904d60bb81730256046442b88e302e20f541dc814d02920ed41d88773132226c44088a071392272c24d801519c504ae09a860907fa04ac5d083398d4e053e30690ea827f16fc622412b82ea04d449483391746154c19f864502e6271c0bb88af02e229641fc816707fa09fc24d813f025a0e341c8812b025e2d6c5758ce7002600748718aac827f05d44948177115e05c452c8173077205340a483b507621dcc6718b1916ce1434009801d1a722ab2096c14f093609fc2c183e3025a04c41228c39027e051c07f414f84fe053a089c27f0aa60cfc1ca8113029f05440a7814b07c6091461c8b1e82270e542ce849b04fe154c19f85830bda05340a48abb027e04a408943398c8a04d40ba892902e6271c0bb88af02e22964042860507f2059c36f833906760cc419b8aad16ce2d6c8368a0717421dcc24d85bf0c8e1b3c3e08c270d962e2c2ce85511895191e0ba892902e6271c0b88a5902ce1ab435f8b9d184e165c2a68d088c8b04d40b881730c120ff43b5876517421dcc2f3c6730d4d0ce609a87930dbe0ce40ba892902e6271c0bb88af02e22964042860507f2059c1f983fd07c6439c3e5861f02fa17d45c58645155a00742f3870d184e186c31c859d0a4a06f45d081790c8e08c45754645826a1e4c36f8339010a19123c9c17114b205cc1dc83b10ee6281c5b346df82e604d44e3817114b20e54613464582ea24a40b989c702ee22bc0b88a590c0a059c1f190e702fa187c5c585e70f81187e61c82450aa21bea2f3c6ad184e167439c433982ee22bc13d827f155a41b45d04135810a05dc0b8816702e61c5419c8117070e21dc09a85d90bce177c2a685470aa2154c53d8a7f14ca2a1411485db0ee60d9c30e83ed04f609fc510873115051876302817106760cdc5108a3f0d7e1f021b3c60507f205c441c882b0e921b2c36786ad06cd176e30285f707f20fac36f8822845305c40b983a7075a29245038772826b05c419c811702ee21dc1c38715010a0fe40b3817307e608a4510801d04f60cec2ed87730c3a2a0c3b5849b0a960e9c5248a07150a187c3228ce7011602a40558785147e43742fa86ff026a1ab40bc82f28c8b0cec13d801d02e205cc1f983fd007a04a4513810304621e4c0bc87af0269152e19d827b003a0f8c2a582450c8918760bb817110ee059c30483fd0d4e19e44088a7300e228dc24887d50752306c82f45db8e2a0cec0bb8171022e21dc13d801d070e059c30483fd0eca0eb42a583ed07c604a441c82450116176c24d874b15061984353422982e20ce408b817710ee1c54042816702e6187411483d306620cfc5248a8520da2a0c24d8a070ee61d0c36586e714fe16dc3e287488e8705c40b98117140e1dcc0bb887709360e1c30283f902ce1c245c98815150e1ca430d86ad1aee1ce441388290fb21ff43a18d44940f18142fb83f907d61b84411cfbd0e1108a619c811702e205cc11483a9074e0eb451b8a4910461dca45fc5f707d62072411c5f707d61a04375870a903b1cac33248118c120ff433d86a684530ce408b861d02ee05c443b808502ce05cc30483fd045209c413f8a3715061a9c39886610cfa19ec5328a730ee612642dd874b0f8b205445f42298672045c30e817702e221dc1c38715010a18140b383ed0f960f8c4158d5f048a1bec5328229150a1f04356881506cf1ce454342298672045c0b8871502ee21dc0b3861d070e1f2c6af83e3048a1bec532873115060fd43e283ed10560ce41c38117010a05c40b983f307fa205454385250e721ac432386ad147e289c3888185052a08a40f283668e6318241fe863d21d51bee00f84990ddb040c322c129011518760b8876b0ed22a0c8368a84867305cc19c8a088a97007413d8823020514362fb83eb0c1e3ef219cc17102e625741d5871507122e7c503833f0aa61cac3b3817302ee217c0b8895d010a17dc0b3860907fa0fac6b583390c0e) (q (ReplayFast.packedGroup 6 0x1a44376863d0d521a9c39d80ab0cf219ec3ea8a728263012c0b88113022e17dc304866108ea1214539412d82ce044c1c390e7025e0fb4415877d0fb21ddc0bb8171022e21dc04286430bee05cc1f5812d010e175c01e803f144e28a432a86a70dda1cec2d9871301561984332412f82ee05c4089811710ee0e1c042864302e6125424d8a290dda19543538a27007a1ed2096c77d0b061ddc0988086822705d449481370cfe154c3b4812f0e3205dc457817114b2059c0898ba104fe126c096814d02920ed41d88ce31632191c009801d003e2ab45c586371a71044e0b88a590bee05cc30483fd07d6044c1dc83b50ee62c6433d838d0d51044e0ba8929026e19fc2a98769025e044c38c80850c86059c30483fd0296186c354815107da20ac35382178b3a1cf20a8c175125204dc33f85530ed2044c38c8177115e05c452c80850c86059c0b9827704e22bac58c86550cf61a9c5c687730b3a1cf424a85bf1721052e32187cf174904de09781130e3205dc457817512520214321860507f2059c3c98137183a1c3430d82c717421dbc31c8aad006e007462141378f2604bc089871902ee22bc0ba892902e22964042864302ce05cc39583390ee61d9409b8ba104fe04b41f685df10561cf45d2413782e205cc39583390df61dca097c1130e3205dc4578175125205c452c80850c86059c0b983dd06620cfc19b86470cfe2d6c50387730b7e04bc35f86a7173a16742a680ad0e7a1e7c414803d007e1ff45758a29093619545d0412f82ea24a419f867f0662191c3028c7482272e940bb88af025e2bac01e827702ea24a40b88a590b3a044c33f8553067e04dc054874d02920f4209bc1130cfe1abc5ce86b116b605d4494833f026e05dc457812f15d600f413b86ad0e320214321860507f20fcc2ff82f30a2e05e420882171716187c3db41138d5a05dc457812f15d609dc0898ba10ece1c640ba89290c0a0fe40b3870d0f261dbc31c8aad17160cec30f83e2826f1ab40bb88af025e2bac13b8113174200f40ba89290c0a0fe45c681370cfe1c343b786391ab22ab209bc177115e12540978aeb007a09dc356871902ea24a40b88a590c0a0fe41f985ff0d621abc2a9833f16b62e7409b80a905e6145c0bc840521a504de2ce87670e9a05443e9412f8d5a1c640bb88af02ea24a40b88a59010a18141fc83f30d4e1d9c2ce812f07b609ec13f8aad17421dbc32a867f171a1ac42a98495007e2d6c0c282f3015204dc3e9879b0296357c07f412f8d4e05dc457817114b202142fb860902262e8432a8b8d092a00fc0978777010e012c027805116322e5433e8482825f05dc45780850d4e044c5d08655171a00fc3b3871902ea24a430283f902ce0fcc30485ff07fa1e7419e8d69015202b45ad82f305da2e7410f81850a2e144462c8aad082a143419d862f18aa1df411c8b18822716743b3871902ee22bc0ba892902e2296404286430c0a0fe40b381730226126c33f870d0f26186c3b1880d101e1f6412283ed025e0cc455686470f82281c5c587730aa216fc3d44719872a2e92163c27f09360b1a2c7c58f0e691bfe24d87db0ec51bb60b88173140a045c541460782e205cc2fb83eb0c0e1dcc30283f90e121c54042817702ea1a5c31d8639006e1bfc376801d004622da37fc17102e625dc08b8a208df71b7c37d412f803a0cec045812f07d91bee30283f90e1205dc45781751252021434b863b0c722ab401b801d0ddb31246238741187d1b7e30483fd0e021b6e30986a88cff19fc5d146a782e205cc62b4685843e07e233fc17102e623ea323c17102e62d9c52081191361191610381828c7f185c30a870a8bdb1a1445f45e782ee05c453988c5009e2cca2d9c27f0d21164613f849b0fb914360528b6d099a0c5c46043d58e821b6a1c7cc3d01150ce62fb83eb1641053e267813585661b1a095c575088504762398440815702ac38c8717151102ae5308a58810b18141fc817702e2059c0b98175010a04ac055811d02362374427833912be1dac13f849b026a053c330838f0ee60eb43a58963106220d4416858f071205f43ec878b0e7216342a986ad0c361c344b0438f829e04ac055811d023605cc0bb8171109e1a0433f894d00e2255c0298c88829f05c40b9812b0156047408d833912be05d446e85f707d6053c38586e90c1e1bac07b895b12a203646608cbf0d1632f20a7c0850e5a354209ac12b015604740b98171023617dc1f585ad0b62256c3b9850d02e604ac055811b023a05c42d789570b6219fc3b940ab82ee05c430483fd026a21b4055849b0932296c58d8a4e815704ac47180ab1396154c19f838f02e205cc09a89530b2205dc436808502ce18241fe814f0ee616c43fe85ed106e2aec88f85b30d4e19843a583d50df6179c527801d0e62285a2d9c12b11c602ac4e5855302ce05c40b9813512a616441c7814f0ee616c4322414f8256238c05589cb0aa60cfc1c7817102e604d44a9859102ee21b40b3860907fa16cc2f6814f0d4e18fa0a7c60907fa053c0b88135071e04ac47180ab1396154c0b989530b22059c2d986458bda0cfc0bb886d0c7f297400a85e7a23e2aec37645b3825605c409a85ad0b5e295c529867f0bee0fac286c6e90e150e36307870a81570e3c0b88135025605cc2f380ab071a16b42d88a570bb61dca1c7c171026a) (ReplayFast.packedGroup 6 0x423a41ac213220d208e1af8818903b1164207481b82760e6c1d081fc902b00bc2b880349023136c26c8f1e9003136c26c8e168fbb447c41547db8376446440747d58582193a3e8c2bd030118ae379862a8f9f3f341af8fec8f8b3bd404d8f3e8f833dcc04d8f1c8f6b0d7c0f547af8566060205ac0fb01691e7e7b8809b1e311e760d68bf08f37003c747440b8062106c205473d8e7a102a3c9c0071b311e3e16080b48f071dbc7ab478189ca413a3bec37503f91dce2f785fb08f9043e087802e8edf001c6ef476d9ea2001c6ea474f89ca103a3a6c28506fd1d0e0038de88e7b304c328473b8792058239bc577189d043e08781110aca00ca399c5550a1d1cc62e187448e330d3438647178696156c85a4715834e06021ecc16907b11bfe397871e8dfb0bbc179837506822db237dc0a5013e0bba376c3c300bd1b9e1af80e1053d1b7e75784d91d4d1ac61af80668d5f180429d448587760dfa23ac47509091a9e1cd81428d230c0414d467f86be421233ec5c702bd19ee75886f51d5119e61a281108a2f132428b84cc8ccb05d40b980c68a2f167c28b4637814a18da311c181081a188c35d464f86be0a72323c09d0c6f0c64156462f862e04c230fc0a5055918761b2905a8c0f0d5c5b745ed8012366a2edc2bf17d516ce0048d988b5314a4264459186ea2dba2c4c5690a69145615f8c2c8a2714542fc85128b0f0d84033458386ae42122a5c2bf0a4b0d8c14e450d801e3a1224ac00f1d0d121673c84e51d75120e06390b9019911d626c84db1d010f8e0d68ea887b31d94620412f825e07e203ec54d00f90f4e3b586fe87a305bc2c843ab82d2312a1d4c5b10fa10e360e18d2a829312740a4408584e602121c4c3431a9d0e1e1298ca881273ea404943678492329a040c5530101077e24d85b28177158405d41dd83be0fdc0ee433f885636f219ec0a118310ce601c8c98866f167429241138142044a041c3c1010503be1e280ee858f0e842d442718abe3ee211cc0391f4105961e6816484530294264416786a6319a0a8c3c11a3105362b2864e8297087c0c74149893e105209bc3691c6104c605082ac825f07ec01c8116825b16242f78586822f00040828b7f100203c2089c31b055902ae1a580c305d90216333858c81071c8c2e2866481030cfc37e4015802a1cac2bd8d5080fb02b408184ed21aa1e3a00ac60507f205dc0b98083138e217c00a827b04fe25dc376807d0cfe1dbc31d86df0e1101f6041801502e6271c0bb885f04fe1bb403e827b12ee09c44cd83db02e225740ba88e907f20fac2a980810202034406a80d7137227ec0ce86ef0655020604180150d4e05cc0bb885f04ee261404289c704fe1bb432a89df0b320f64321878f02fa045c39d407d82e605dc42f827b12ee09c44cd817511d20fe430483fd0026007c040807d13ae18f40f086a904c2313200ac0ab02e6020c4e3817112ba0eac0bb885f0226175c08b812d0ee604bc00a80890f0204c44168c06802b05d40b988e902ee005442f4131822e05cc04189c70d4e0e243b3817112ba0eac0ba88e9010a190c30283f902ce1e0c122817d07c61cdc19f86ad0d9e19fa097c17102e6020c4ae817710be17dc304804b00a227ac242808302e605c44ae817710be01444f5804f133604b43b981170156271c04286430cc219f409f8be50dd904b60b98171010625740bb885f025e27ac096804f0bda266a096c08302e61a9c089859513e605c42cc8a290bae271c1c48767015625741d5817511d205dc42f8167025904be0b980830d4e044c2ca89f302e2166451485d7138e0e243b380ab12ba0eac0ba88e902ee217c0b38051025b2cb44dc8a070cfe0cfc3be87770112004c00f876113ad044e3538113022f1c4c2fb83eb02e205cc3538083138e1c5c5908772822705cc04189c707121d9c055817112ba0eac0ba88e9010a190c30283f902ce1cec40f8829105620b41f68331067e0cdc4dc867f1352281c3b985bf0e921ff4365854d20fa1b3a055c1730106271c0b8895d075605d4474817710be0214321816707fa17a42f084950936124451486ed13d61954353897f01561cec41583ed06760cfc4bb867f0c763bb2055c5f702e205cc1f587130e2e1dcc33c866481070214321817702e2044c38a811710ee02ac097812d07a60d74114867f0aa61a9c40a8525104a209c6af87770262040c08081290016020a098c113022e05c40bb88770e2a02ac097812d07a60214321835d102a1a9c29288290c3e299441387d9075228dc1d38a49002600745108d390c3618f43b186ec825f05c408981170ece2a1a055c17702e2044c08b88770bee0fac138827f146e1bb4055867b103902ae0bb81710226045c43b827f0dda02140b98277144e1954536803f0d4e1ca40558c72825b05c40898117070e1c540b38173025a17642ef85470a9a154c2a88a7f14f619fc53285db0c3a1dcc1f6905906cd04b60b88113022e1c54042864302e604b4198833f149219fc50387730d4e205439490590a4a20a440f882d025e16dc53f86e70c0e1d0c376412f82ee05c4089811710ee059c3fe849b0e921bb43658606825b05dc0b88113022e21dc1c3871502ce1df41f690e707c61f64415861f025e152c0968131102a160a098c113022e05c45108a6502ee21dc1c380850c8618241fe85d70262)))) (q (q (ReplayFast.packedGroup 6 0x3ba2070c6df06ce038426784d90dce0c044c88a5197b21b1a4c8d0691fad1b9e7ec904506be2942070c8ad06ce1b7c0708fd88dbf0d9c06884b3052a029c054800f0c2e3e741af89331ef642144c8829d0dce0acc59684b886cf003c06884b3052a029c5ad8b67026a000459084d917ae315c0058a5b1f1e351c36f8367184e018a5ebcfb514b63eca590c0d109660a54053800117ae315c35b800b06ae07fc031824904a632245908e8a98af35347c890bd06ce3474613c37316412f5e4568fb496cf079430b8ac3184d2d6e5ad8613001e18547da86b700160d5c5eb4b5b961e32f462b861b026a32a430c80d109660a540538b67099e04d46a68b5b158640ea5adc00116b608841b986c705be0dfc1248c5c995332a465ec00f0c2e22dc0a78fb298af003c62b4ca9801e32fc65e4c57826a32a45b38c571f6932fe15f8a64997b3ecc82286b700160d5c0318eae9953183c30b8fac994f080432e4c1b98363fe2652c617209131267938cb71505309e6138f9c944f0c047ec48fb870e0dfa09ac135144e23ec7fd8c491ec6026c7888c7312663e4a64cc00d1d6531ce15e864e989304d40078fb70c2e2c6c8244a27826a3f6c09a8a271ec6026c60c8f10944f04d447d800f1f6e002c7598ffb00c6185c1ab86b7209104d647d8c3f144e04d477c8c490c2a3e8a09aca270c2a04d2623cf3b1877001c6e04aad94b212ea3e9c00f1ebd04d651388fb026a30ec61f87d294bb184c7b04a41800e3732513c8fb144e04d47e18c3f1df2026c52e8f4a944f04d461f8a4101363bc47858a271e1e27ec6394a41826a23ec61d8579188e29045568c758c2e3d82556c8fb026a30ec2bc8c4718ea2ab47ec4c75826a23ec61d8617148329047998aad1f39312e38086c09483197c4fd8f3a826b30fc47d81350c2a29047d18ef91893026c609c00f1e9529061b187d38fa6026c7748c9d0c263c3a3e9c61306c615e46248c11193a3cca09acc3f0af223ec3e981351df23e0c84884bb1fee133c17386c6826b1f4c61f857911f60d8c52081350136424425d8f0d14b3133c528413586c615e425980a7188e04d462586171f22304c82090a10402296472f4c4b99fe136462541358af20d8c84884bb099e0a7409a899098933d840078fb4948330fc47d8a41013631247834c738c2e3ba2633c1a7034931665618f5a948315e41b18c471482185c62bc6112065311e44a8c111eb92906623860f1eb229047d647d3987e15e447d87d31df2026c7a58c111ff2003c30b8fa28fa730fc2bc836319fe13542688c5701363294785844508862994245847108a2048c15c87d298af15e462b91091c41315e1b18a8898970d8c81f8f5f144e197c82286171f65312677c8f0b0c1e289c7874c478af20d8c6238f61112a3d72623c3630af2003c7da88951f6126464c88fb30cbe3d7a622ce8b1887002c7934c4180163d7a61fc5791b6d30f60068f9c98770d8c1b28fc2985b328c7708a831e11309e7d78ceb15063dea609cd4d182640ea5f2c60f208123ee60c8be50c2e23ea60ecac31e1123ee04e80a111f63b4a5f2cbe51832306e04e8f0e9833136c5874c1395063e425f2cbe51636301a5f2c0a109b622b426d8be4980f02740508ed297cb33fc7b14bd784723a3a5d2c31518f12e8e223865c97431cac3938c9507d21dea5cfc0051bed2e760028df0963f1b0c0e88b1e972b15a48414b9389ca2bb25c6c0071be92e2e84b865c96cf2d6c1ab86b696b700046bc81fe829f15dc25d814f14c9296e45683010a46296a599c2010cb528fe51f872a965b133c3634b2194a642f41bf4a2f828e090c5174b1f8abe1c2258dc57718212bae0008a8315d6182462f4aeb880a2a0c10f8aea9633160400a4aeb8bfe18246614aad8dce223a544c29f01b60492315c2b30c561b12543c6690e412a163f985269507000410f8cfa94ff15d48484a7ba00602847b64a738e161c92536cbb303ed29960008dce94c300047174a5f86ca225252ec57906ca223c06e812494b70a6c36c86f3899e1bca52cc4590c99295e379829a94ab0c045554a278af2289a529c21d14ed294663886c6887b42c40ab843d1071293e38086c4949313644564a4185fa2aaa51fc725147b0f043854a3785c6063a24ac00d092928ce36386c114530d346374a2786c62252510c00d1ced285e50b809b01463c1250bcf57013e3b4a504c00d1d2d281e1608f8e940b06b43e849fb86be0a7c0cc81ec8e7b1164109873c93d70e5c17649df848643924ebcfef013a3c124e6c39b0275272e0038de69393001c6e149c585862702311c4e50586188a4e0c4e5211d26e60db87d0936311cc81240e186be0a7c07084b893531164107864c934712cc0dc499b9de202747e149919fee0274786498586be416a4bfc6f50a461b624bbc00b1ced25b620e8b5c92bb0bd45ec4953888e1932379c6f3146525461b18fda92531164109864c91f7003c77448f391e602740508ed091e73d2404d8ef68d471a9435188e985260a4401948bf91d2028c45f48e99e7a027c76748e391c6028c04f8ed682cb3d0c0518fe082bb19f40ae81650e59238e7b2809b1e2523160b5816d016102060408c3b020123067ca80a31e5122fe04d8ef2916f136458748af8426060a2e8c5d102c121de22c8213009121b60d68b4290bf083c83048578586) (ReplayFast.packedGroup 6 0x145c3ef8a6b15ba00f44c94a6b809e014c5354b0b989a05c421a817501422c2c07882f50ad205dc84e80710466359c0bb8175005e069c0cd4c4d886a0cf46754c3185ea0d5c5b64b0b886a322419e9094911b102c61845e7800a30c221acd170643223421a8321014605d40b880f102ee179a446c321014605c40ba843501e20bd44468005186d22360bb817119120ce48348d04886b0c84051829507f205c41f58175111a03ca0e5c60502ee18240ba81cb0869252e0b9817509fa0322446c0f10a5e0c922f3c1a1005d0c8614a888d1a6a00041fc817702e20fac0ba894b01ee0c8419281a1034600bc0358b0a864305d40b8894b01ee17dc0bb86090bfe0ff41f583210c26350c2c0847d0aee01b46448269215e179a4a5c6050bee05dc0b886090a66184c6a1847d00da42bc3fa488d8c0a17dc0b8817501e203cc377853290d7115c10786528a2f05dc0b88517111a252c021886b00b222224a5c17702e205cc42a8059109d22360b881730082014401f894a8a2f145c01f8c4c8a2f05dc0b9888d0086216a20fc41f0c2e42a4861841f216e328430285f7218e326c19e80a50a7614d42b490bb215a42c428b50c7883e17dc1f983eb06ee18543858726a18717dc2ff85812152107c2fb83eb0c2a29ca860c007196d42ee052841f216e35b416b9076961730dc0028c88912f17dc304847f07d60fe41938d17191235346828cb71a86225c180824116151a0e0058c88883f42ec20f8683000242fe1fc817107d605d407880f30dde0c9285dccb7001e33aa20fd0b70d06107c67550b1a0ea105220fc0011a0a107c6b3c009186d107e100817702ea00bc0c2841f055d225e8578d428d0705dc0b88897216201ac3418d66a173003c65b50b1991242560068cea989b05c40b98995009e255a44bcd050bee182423e8d671a8642541fe83eb04ca05dc0b990af216231ec626823d132a00fc44b50b187fa0fac132817702e642c44ca8897007e318a58cc0a30bee0fcc2ff83eb01422c62858c3f907e60ff41f590b0a16f0fcc1fe8226a16309041218cdea15b181430490ac966f1bd459b50af88e63222854c5f70bfe161485441cb805e072c2194b1986ee2c62856c611087542ae0118846a15300541f983eb06f9429e66f8009185d09862fb817702e21824035806d04c211f284fc3f307d60ddc00a50959a860474644440b82ee05d420545038a0614241c0508b86a2422614481e0a10f0f041be50818b4a144283fc1c10592063283ecd150e1141de0d082aca0db142c362505f85ae1b120e6c1cd1e9200da6acc0a5077e356282ec55b022141660c68cad031d338629a8df50aaa172429d4637814a415c31b827105ae338411450578e1231bc2af84c8a09f1c2c3bd85cb0a69400e1a5861e8ab7156c2b084c89daf158476b4fed8ab603e26b0c1c503192d861478098878b0f0c1de83e707ca0ac4174415f878a03d40af45dd9ac203d40b0458d8d820bb21efc5770af640aa1ebc5eb07be0f5c2ee86630b1a2d843a54fcd850a1a1a7ddcef702753ee625384628e9b0f0c3a64fa18952118a7ccc28b044d3e561dd832a9ee700041574d19895e34627b8c2191edb07340c545a78b4e04f267dc2d719f51be614486f89e930a2c0c54f2989ee132a242c34109093c7e26e908e8ddb0d043be86ed21653c7639587270b8a167c2c04f19899e032a789c105045d3bde06380cb0b4e050276bc0c3022132a612d8ca89d9f15dc2bd901a9d7715ec7cc49cf939e3e42740c311034937d605284ca9bab16842c24dc385ae06226bcc0a50a5e0c6c07c4d6b861202846b581309aef184464a4d7196da415c5b74d6b861635a61a580f09ac302840b04d5d800242ca6acc3c5056135462fc853a9a9f08740fe4d09837e34222e8c06b0ba201ba19ac383066920e625786a88f871f0c41c4d398b4e050a19ac33507e934ae18b81a4817f02fc0a14d1985260252684c219031533ee65982ae99cf158c3644ce38d8e1b042b1834d0e11336608a80f0998f13ec2644a8d951a1b12661c341068e1b0a660c23b04823eea65ec2e70319124e2de849280fb165c03e43d382de0f4a1e8c76b07a10eae3b283aa871b0fdc1c64085891e0212654c24d06fd319e1cc837681bb32f463380dd06ae0d7c660800b1951330658d8fd89953018c6544cbf88a2398265ec61718cd32a62bb844308a2380a633c577001e315e2218c4988a238b206ec577024a037425e4c2d843e4282613d0b50bf2050260dc1d50319301e01c81fc96b718547fa413588a2103a070c13501c230645ad4bd79f862d9e0508f3a96b7301c7a5809b1df10b7616e81d0966318447e84b2d8c2a3e3209acc1902692bae14f82f5029f319c0bf413581c204d447d814f12662c824c8cdb5013636a20a7c13501c2053c59648fb9e4e026c770414f8c8630b404d8c48826b03840a78b211322296c09a8577134623ec2218447194e1ed252dcf6101363c3a4c8c0e114b6264430980e10c1e2bac596cac311f52bae3218aeb185a026c7934a5b81c2053c4c8cb2113f6185c52d414f81c215dc848814f13212c8679d809b1de1296e799809b1dd126467af809b1e1923ee7ad809b1e111b9e6798ca103861ef410c88fa8dbf0acc38a43678d162cc431240e181c20d9c30b8b0f09b62c6c60d4367801e03847d1809d1832)) (q (ReplayFast.packedGroup 6 0xd1c37286330ee9313610381e8986f11cc5cc4c3385422e5a154c0a106260dbc1544c2f94a606340c78289060530ae10f851703fa07ec614c18f19f20a0c5414ae1869e07824ffc41101911f6e0828433806a00bc256843285d70fc41fb82ea8f133e1c15f90268e3710746ef40c995c2032238bc7170191194e6578d788c77115c329438f864600f41c74621852218ec36d40af82da165c05680ae87071d941c1871b178916fe3c480210c421f6a21ec5bf00b219a421e4085810a01641da89fe9107123c3338085214611da3cbc3710e5a0f1c1584157876216f40ab4551803e0cc42a881008a7b13d420c4425801237aa1f0cd45084a220a00ac01517590f763cb83dd07c2040e29e81028f0b1e143bb8d5f0f520f740804c2586a20c0a116c39906060dcc1164c2389fe2e1a10bc395042d307e2dd848d0ff92e460b5859d17220cda31ec2910c7a12aa5b5c6390ee92cce1498fcc885710ac20b4af5a02a0d847e34adf8b8e058a0f7caf503de2b7a210c32508420caa585c16909220144552c5bd08b528561a985672169240e2548fa891df23bc50a890701be240a50ac0d501ae2a92477ca1f11de036450a48838936220a109cb3316163f4c1098e3496673e2c714820f1efd2c667e88fd30d163f52585c209040e396256ec3b30e911c3629584cc83bb1c340ee81e105124282548ce9119823e7a541c397077a0c0a38fd07703191ad614e84bb0d6a1c7a535c4ef06fd27fe5b5815693273b7c0d98ee2930f06b46d2497d883a3f9a4b3c5cd0a65252e7a78f59083a36d2486cefb1e0a3b4c06e8ef891bf1734078853882bf057c0b148979dca083c70448119dfe204478a489187320ddc1f48226911b0084045488b8cae0a34113488384fe022243cc09f09fb13f425a463f8002041406383a11f7505c607980f90ac205c22e9c5c70b9a14d21e6c5d3079a18fa336c68b0cd9218e04d810501e507260e381c90605109e21384148e63132439884cc8f8f13ec25a474d87de0d2477b46ed8aaa14ca367c00d1d291a4e1cb8302802b005467d4689802a1d32341c0151951140e00a85028ccb00543764485802a1212305c01520b1182600a8a828c0b00547d24137802a04da2ffc0151a3917de00a8d2e8bcf00546a545cf802a38c22c6c0151965130600a8c8288ff00546474435802a32c220fc0151959102e00a8d1088070054260405f802a017a1fec0150f8d0fe600a869287e7005430543eb802a173a1c0c01508050dfe00a8380860700541bf4261851a12aa11dc31b0561072e0c5818d082a105c32a86410c1e157c35f834d0d9d05de1118291031505d63448b3282e703cc0b8c3450229010651589b6802b0fe4302840b07e6072c1fe84fb0d9e005433285e702e205cc1f581751a9a318c43c8a6b1a8e10d420f858d00820cac675830311c101062058d4d002a18142fb853b02ee05cc1308001099a15a411d8d3b0dea261c4318041088508ee0e5847f047516362058d4d0c0a00542fb853b0bce0fe40b8817307d605d451589ff136e1bd419586111a750ff620583fc87e7102c30280150bee14ec1f984c707fb179c6a68b1b1a690fce2f383f3086a1a0a1f9c40b0c0a00542fb853b0bfe072c87988830c12105c21d8c9707f21c2420f80010b0208a41fe83f3031e076c1308615033e222a1f9c1cb0cca0fe41f9858c9117005420588969107072c591823a8817185c20541cb8bfe182423181ca90a713fc16c86c68397072c69340438086048a0e5c40b0bce001c0e58ca1186d072e43c8435083e179c00381cb183e30bc6148451040e214a0e5c17702ea072c01848798d06179a429c5e702e205d4486423b847630da3efc2070f69199604f894a8bcf005465b4517843e062a23fc17702ea10bc018443582ee05c419c840b99d6005485c433d857e0602190c3750561098e1ba8b6c8477430400ac43501420cf400a8ceb058a003464441d98356060203bc4730fe90056585909f002a0cf462a817507fa0fe44c9817703b2355a00ac3f3161600541f58377067a01dc0ba899307f205dc1fe81d99a7e3594017407783b201dc1198b0b112200520ecc3fd07d60fe41f990a680ef05c40ba8b1900ee03c44c9841f161600541fc83f307fa0fac21a82a10cca429c0bb817100e211b41fe83f903b208ec6648009185108ee0b982070476098c6158c25025206544be426382ee05cc0ba81ab193e214c00e88de847705dc0b9896710f200fc2204077864208ec03b8c8118460cf40048c7a80ef08ec4c98b0b07f205dc0b8817307e60ff41f5826303b2102c66f8c2f199606ac03b888310a20464434440b93262c2c00a835710123352131c23b06420cf42f3423b8476264c19083f902ee0ff40ba8d3f005e10bc0ed833d1a2d08ee4c9841f0c1217fc1fe83eb08c6222c19e8263081611fc28b846d173205dc6808ce51866333c11d87de88ff0ff41fc81d90bfe1824231841f184631dc63d8c7f190a081c0d584511521102e23f8c8508a2102a23fc88b07fa0fac19e82630bfe1824231841f0bee11fc28b488b8bfe18242318993083e0c840bb8cfd1a263334640888b08a22232535cca30252318a4c9c41f031e062c58c8b0b002a05c40ba80f10542068485f4901952a21ec00f890091132a74562805914491f7e03b82071111145e0bb817102e6) (q (ReplayFast.packedGroup 6 0x1b0432c862d0cba0d34181869b09d20b9439244e9894e16841bb800101910e46363839706ae1b0432c862d04da146432e84a7069a190c38984e90b421c8c353855904520a84152837506e20c0c34d8291050e0a4c2f185dd01ee19cc03885e107223da479e8c0d1d0d0e4628c88ef076e037c06c870911e2185c1c845e18a32177411486c10c861c4c2f088e1076e0dfc2d58f050ac61fcc48f8841123a24943b284910a822e422b1c0ad13b90ede29f8563076d19ce2d085c30b01178e2b3816701f2171c1bf45e18452177403880f71d0e3b547b48f3d0482244458680ad131d156632e86c70d82196427485a1072e129c1a682e904ee345423143b7876e037c06c88f711ea23741c988fc876f23841db85b901ae1fcc48d891d124a1d941ecc48d17210ede5228a43149a0e4e2da848d0ece2e4213bc65d0d8e1b0432c862d094e0d343848621031509b632e8659094e1b04363834d0c8609dc27485a104da31ec1fc837f0b8a171c2e08727072e1a9c31687090d96185c30986db0c421b94135828705260e4c0c582e8872701c438982a506ea03e408884eb1e0a0e4c0568a03133227a44db895b076e28ac21e4393922a2484483839183262a42136c65d0cb2129c36086c70e0a09b41f883970d5219cc393426d8d8e1b0432c827709d21b0438185590ac6159c382853f0cba168432c84a70d8e0d3432186ad0e26054439386a707220c0c776848515061aa41df866107262ffc6008afb167a2edc49c89f117ba2ddc53c839504da16741ec439398be2e842cd8a01140627544738983133227a44db895b072609b41ecc48d06620f622cdc16b015a24b449f893d126a1d9439a8c1f10510e461358291050e0a4c2758c5f0b362efc57e893d15a6234c500833b004600f41c880ad15cd166e3b38735104a209c41587ad0eee139c2cd88e7130625d44cc816d07260cec1f683b71405166e056892d121e2124483803d09322232275cbff0b36300457d8ac9167a24e44f8876707260cec1db8b07066d13a61a687250e560f041cb83030d3e1a6c172c6dd0e1217c451f42778cb21b04363834d05ca13a429f82770e4a1cac1e083030d3e1b74384427789d2177c2ec853f0d8e0b94054865d0cb2129c360834d0c861ab438985a106fe17142e385c104ee2ffc53c8c010e6a207c316882d0e121b2c67d4277894e14fc2d0837f0b8217942ef86ad0e2615242a680bf0e6a20943d684eb080a118a05fc34d177e2bf449e8b6b199602fc0148013140209dc46944e98d8e0b9c17280a90cba196425386c1069a190c35687131a2216ac2f88bcf080a1f8420d8b6b0c721b2c3a886170e4a2f142e385c10b861d7c66586db0eea09ac1438293005e25542f085e309d21f9c3bc882d10521cd45408cfb181d178e5bb8b3d17fe2f746008ac915f60ecc3348393065e2a7a2f0c5e30bc2317c5ff8b9113e1344632e8659094e1b0468885a106fe1564689cb870b01317e2cb859514012e86273813f8fce1de441688290e6a2a0409f8c0e86ef1aa41f48c5f06ed054632c81510ce62e82688c6c705ca1964360834d0e4a1cac1e083030d361b743854bcf8bde19747dc865896c3003c7ab44fd813a13f22b0c42f1646306c0ea80c3006d09c621684170ac200c2041c31b0a5e187c29a82290106183c1384ab18b8214ec2fc8584948f098c33285908e2f1c5c26449f9859a0b4c18145dd8b8e17724fbc4570c99278e1a58ed6861b0b3418682ac924f0dcc181463d8a2e18f468d44ad92062d8425684148397075421781ca8e770dd47b990b284c3105432e82610cad01be082803080db01b439d806e824f00043e340498092103c0938e4e91ff06ac0db8eea8fe7249c06f88fe8f1b1e3476d8f5509b63daa3c6c78d1daa13947a847c392962ac23c6c4dd09b23b42290c7f30f190c1e36983b30662036429087c3060d1486369852093bb035c06c8a46936b26d44f886d313f1166e0b7816b10b916662cc859b0b2a165c4f1459b8b3227742ce8bce8b33164c2cc859b13ed34163a887550e120fdc3544d01876a10f25e2c29103b50cb6137801d0659261e6d589871b452df66eb80e11bd92a7e3b28bc48b6f16d42db8ac686a7159c1a98708952719cc385492b95260ecc1d78a9e91a3234485588b291a3008400e892a9147234443980530cd2228c7608d9d03662872468cacf03262df2451c3b50cd210f47608d9d036623ba439c8d110e6211c45183b701aa10f2640c0ad190114861d9852099fb16dc55f47218aea1c8267dc3b90e9133ae1618aec99cf04a416080b699cb339c6de86c899bf157c1388af10559020e5b686f10c26020a66ac4fb0995333e17390a1197a422c36242d185a22ba21c7c4f506fd09de13b838e999b0af47344ccb8c1e10ea664c10501e11c7e16a871e85bf041406582df16fe184430b8c6f0d81330616c82ac996f0b54659c2af0b1a0ab2323c2d50c8d32c616a862e995b027400a4ca986c207aa651c0a5002932860e7818a864f0c9c1f282ec993f3f3c64dcfd7192f22dc7e34c8f8592017a644c1450a3203e22b2c5650ac2321630085f91907105c2314c818662036407f4c7f8bee325239cc73916b2139a242c397090931ee2e1849d06fd31de14183f707d210d2631c2c117d5315612781a48cf341742b08679200516a627985a88eeb) (ReplayFast.packedGroup 6 0x16ec2d0c54906ed077e06a860d017e077c32b8c4b05ca118a2a3cadb0da62aa20efc6c70d820d3406a8c4b0c2218341218657007a2c8c3f0890318d623bc0ef40bf81aa195c07587270e4a02fc5aa8c7c848730cc5cb83bb0649077e06a86110cae00f436086c7069a190c38980f704861c9c39285a10bfa17740ef80711d09077e3568c351e6616dc06c888903be151c3b38489172216aa2eec3bd00bd077e35681df0fc2118a121c0f7006e1b0432b803d0d8e0d3432186ad0e2605440388243170e17f474280d9186a151c2d580050b7d090e36386c1069a00f432b839d04860c0c1e087590e56407c2c0424381aa312c32b83e91f7a17bc2f98c8283bf036461a85471da616ac0ef80ad04862a6a2dfcd7d025236822cdc28921c1035e4f680d717e9040e0b685b506ee28345a58597015a014c1ee40d78f2a1f7419b40598b2e02b402c88b9177a2f045d88b2514ce1d9c1da80d7161501663b58103112622c4437848f076a016445a816d0b6a035c22d410384fa0cec00e8a310936040a1e8c85913b227444ea89db13a6126c2da84ec872724c40568bba83bf16ac0ef887d156e2acc55a8aaf0b3a0f420efc3930b3612643b382171722209c3ec81df15a216d45604393910221fc1c988868b5725c44b7885112e625d44bc85b5091a05bc1bb459b959a2b4c5628ad70b2e0f42191c5b506450f6605688cb1186233c45985b507b1159e43080ad1199135e19b80ad18050f462da83d0887b212441d884510860e4c4264323891a13b206ac6c70d820d3432b80d50e12338c642427f8602294207dc27f01f50a861508ac91546287406f81b285430a043a48831106e05f43d384e915a62aa45128889158a037c0ab428195aa2b6c5638ad912f615043b3848f172107be418883302fa357c2748ad3087a242c1918aa883672b3c50e8a9b1a022af206ac6c70d8200f41ce834d0cae06cc181875303dd01f619d807d13ba29e406a8b7683df41c439241b3807a0a04309828b0512086c11183e90d821c0c30b86cb0cae1b1c35684d7080a117c22e837f0ea21c9c3928c7b0172171c2fe8c6700e20a8416c82a501f2178c0d9843b0026013c76988ef008207bc7398e71035a39ea0f7c0d903de0cec03e404f80e2166c74280d903de013c05685670b7d166e03880410b3615660948e02836701c401b85590366013c74285638082158c49a8a6311ed158e2b180ad17b9013e06c81ef015a255c42d804f132906ce03881b30b563a1406c81ef015a16fe4a6805110a916ae03880410f36166e06c80ad03dd06ce03885671d0a06cc477456781b207bc02c8053015a213a0d9c071008206cc6f080fd01b204a470341b380e206cc6dd88a3035a02b406c8d92836701c407e81b70366036474445599da623bc4c388ff1325135e36084d70dba1c9a276c54106ed135e36086570dc6135a275c549172113a62ca873486ef1d9c2ca837689af00f410d83e90d82319c11483ab0dba1c92269c5f90c02118a1d5c5a10b0217cc23143778f2205f439a43238a823202172c5ef0b4228fa143c0df010909de1978193075e0c120a8c3cb00bd03ee19781930b7d02fe39285a10b8e160205cc5a10b820dfa03fc7250e561d64349403d8cb21b04316865d02a21c942d086c70e4e02e432c84a70d820d3432186ad0e2613a43848c7b06fe1b2c36d86210dca1b8c2d585c704d60a1c1498071007a0b6415286a70bc603e407d80bf1d0a03640f7816d09a6135c056843d0ece1cd440f8825105220b46af87fd00fe213c67d886680ff01fc2488101067625c20f7c1ef04ee29c40278b2e84ef01440298a3483df230c439889881b31f34422883d00b220fa05fc0bf09a6135c02080ad03de24fc49e893510921d9406c41ef8fe61d940f780df07562104248891c83df20f447e88f701b312445c840418082238406f80d911b903ee03889771da502fe27589dd11f2037c48f403d8cba054439285a109d231ec32c84a706fe171c36086c7069a1c2436d8287052601c413583e90b561b8c37286130d961c9c1cb83570566190c356871304ee0ddc174800101520b9407c875f08c603ec50a84050fc2004c20d803d017e15642b3843d0b2e13b43f387f1105a1e842cd832315ca2c0c5168af903de2b8a2b3c59509da2d6439a443d93de28444b1899f137a07be1d9843c817f0dfc2d587130bbe17942a080bf0e6a207c4138829105a1ddc3cc856703de280c56e89b68acf21d467d88d483df0c8c0f78088807b0a746918e3b13ce230c01e8af28ab3156462f85970b2a258c06f89bc8ab313b43f387f10ef220b43d088290e6a15642b3859b0646284456e89bc8b37236c56e88a68acf2b9406f8a2c8ab32bf44698323140113a632e81510e4a02e42f885a1096616021c8cc5f0b3509b6259890c82a3197432c84a70d821b1c13685a10b8a0dfc382870302a109b632e8659094e0d34395839707820c0c34f869b04da1b7451f426d8be2341205cc6590d8218b405c872b0e4e1b740a840b98d821964316826d0a32197425386c707220b645c384e90ace0d4c05c86170dba184c36d86e50e4a0a1c14985a118f60dfc2e3807101f23d5c8128fef1d4e3eac17e8a2e89d309b428c8391170e1b1c36086590c5a1974253834d05ca0fa41e086db0e4a1c242d085f10b010b9636382d9072e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c07e89b500fa16fa07ec5eb015a0f4424b848d01ad022e4688023015a0f4200ec0a9058e0d342ee839d0c861c4c0d8827d035e04cc4078805009644640be828701b20cec04582e902f206f44688023003a13a445d408b86e21c4c321834d0bba02a416381b104fa04cc025828701b217dc7908295054a43cc2f984630116101402080fd00f906c60d8827b04de159c41f4305806631aa143c5c70eb906c60b781b103770ecc4ce41b1865e064c0d889fd13da283c4758669060d06c614388250bea06ec46880ad1276250c49b85b509d505be4918b79015a26ea074c6c70d820d3401e807f0152195c163839d01aa1c14625828103be17741f086110c1a090c3198635015e186c32186ad0e2609dc39280b90b821224299853b098a03440d885f706063c841358295011603a4698804b026605bc143881f0f7e0ecc1828923015a2de2182c32f0726064c18243b3967e02b448b4393875e0ecc5a6416f93da283450789d910c227d44ce88eb0b2a16ec2a4816f00421e14196428789ae085c4a141338ed60f5c0d7816b101a20140be821707d60f741c98551015a165c60f8948811702a403880fb02d602fc056859707720fac2ac83b501b21dac1438c6b1006203440780130f7e09142c783d3065e05ac182819307da2274099808a8b1f2da45c48549183d0ee60b58767072a0cdc40f8827105620b43ec81af07720fb41978b8516e22c442dd90670e950ee61e98b850772292a1e9c3af07620ecc51d41b18bba0dcc1df8071035700ec00140bf87ba0cdc40f88270f461f640d780be81f706ac0d889db10ca28344cf80fb137909de2e58a3c80ff03543068c4b00fe09dc1d5c7250b9628fa13bc07f0d821b1c1a6803d073a195c06a870518960a040ef85dd07c2184430682430c6618d4057861b0c861ab438980b90b821c8c2fe84890a6614ec25984c501a20eac13b83eb07ba165c1e980e90aa2139c3f887ed15761f640d788d716960cb44a145518a9a152449843d380e20f4a1eecbbb18062dec46780fb16810f4e0b586ad0b2e0ed413e8287101a1de42738549164e0f4c45d43b595162f0446b8b4b182e0ed402885490eca2a9213bc0d10c86167419b881f104a209c3d187bf0f5a1f6413b81af017e139c2ec854911722c9469e8a66817f2f7c53e8b79017e233213bc0d10c8603a41df830304d6086c34a8c67052a0f7459f827716f10f76273854d0a9224ba1d5c0d10d5a0eac07483bf1a620c0c025826b07ae27b45068a0f13b221844fa88eb0b761524010859507b90f5e34a8803101a2014416824502fa154427483d707d5154642e88d101110f5e50889bd076616ec331874a87571ab403881ab03620fac4328a0d07a6267a0d8c73509d2175c4fa89e7132e02144ac41ab903e209c3d187d9035606be13e8694835727b44dd895f10c202fe028815680ff1b04363834d007a195c06a8c4b05020f84308860d048618cc31a807f0be628fc05f85fd035616048798b87014600cc50a80411da506ae32b86c101aa1c14625828103be1b1c1a6803d0bba0f84306807f017e01c42f98a3f07ae1d9c31986110c6a02bc22386430e2605ac1ca8337105616041148b871e4200cc2fb8551074a3ba40d881af07d901fe32b807f01aa1b0438283f90c66105c1d5407f8cae1b0406a870518960a040ef86c7069a00f42ee83e106fe123c03886110c1a18cc31a80af088e01fc111846316461f84774855103563b822a8cdad023a36422a3c58f09d2085c4f944eb82d61d9c5c884ed0a862ee2247c60d01d6171c39243e189523ea4591846287af0f5c32186570d8203543828c4b0502077c363803d0c6a02bc319834d0c22183412185dd07d6186c24485f3147e02fc39180710662302c5a58b831516305c06f86d31a010cc613e83770d2a20343dd833107a7199c02983d307c23a4c17381ab1d190fae5da8b751672232407d8bf487af1b0406a8c4b0c66195c1408c8287a7199c0298e7e86ef229c44e81930cce3ec2198cb41168a2c9c2a0802108450b9639585c50e4d0a1e24786948503183417241df893a31ec1f58724815f1b0406a87051896186c32b86c7007a0e741a686430d5a1c4c0ef860d0c2218cc12182e5050e1c9c39285dd0bfa02e42e08489095214ec068828101d20efc181826b06ee0f4c5668adb156e2aa44bc890b0eca15241988ac50b7602ba1e9c4e9042e25ca1bbc825104e357c3ec8695156a24244428551154d0a1e30d86430e2603ac0a885cb06fe14ec24484a901a217f4140c2810bae0a1c402817d0e6a2b142de8a24850f0a1c2de887f0ec62b02143ca230f92284a140c28112e22abc43f8ac1157a2b142ce854907a50a06143828115ae2a740428a24850f287454d808515950a0615084e906ee207c2a487a314322a5469e887c83bf035436086330d8e1b041a680d51896184430682430c36195c01e86430d5a1c4c05f81df091212a4140815105420a1c55f8a1f15662b2456985bd0b410a1e14385b50b72286a143c28709da2b1456b8a9d1112220a143caa3143a2a6c55e828715950a860b4816f10d10a060ef848901aa183405f86c70d820d3462586110486186c32b803d0c861ab438987270bba17f449583d70b6e0a842a3876705021b4c4b58aa109d62a8a140c281159d0f5e55f8ad515662b245698ad107ae) (ReplayFast.packedGroup 6 0xfe429684cc84870bbc37e826307de090a1f5c6fd06ea0fc41ca8d5505ca08e482543e18cb617dc1e183c70d0d0f76297906f09990f6e158839705590f663e783651f810f5e40883d72032137480e43d789b61e021e9cca106050f460068ea0879306fc0e0830287731fbc52743b79ebe13647ab43b585b20aba1d9c417210210521d2c289184909660048dca8497092c12c805f1506301a1cac369073a07e21c9c08d0ba10926124836906050e463a0866c86ef001c6bf434d89ca33aa19dc49d08c50a161b4803918ba0c0a02dc00f1c4100d6082806f006a0a3c02d81db07ce058a02ec035005e01741428570866f003470140fb85b203ea0e3c1c718a90cc621a836f00c50cbe06c87da865b1fdc0634327827a168c79443238d8e19742679096860f00146ef40e981d20ab2182c6f50dad0ba622b885e85a32ba4156830906050b1e06a830305960c2c15642a181423e0a149cf8305030284140428781460a060078f2684ff0d9437f427d80163d5a13dc00f1eb109be0078f6684db15dc2bd900484d700146d6423b80163cea10bc09b00163d3a0f7c0071e9d077e10089f683bb02840dec00f1e9d06ee1048b468367083c4fb41b19e9e02847f341af84a60c0a067c5fd019d064e38b80cc82fb0afc0aa416f8d861b1c2af8af082db000407a416b88ca119c87585a51645059e34c865682af027465b4155836e06020a8cf1d003904fe2828a8c82670d04193411986a20772081c97d1b9903f606889ce81f7142c36340eba0fe18da074c3490b35036604f85a881af0da46a740d5813a0b4205fc0a1047502be31e8414815b1e5c53940958b863752045c3c9078603c2044c207135d0216172837e81030bf417f808080ff083c4d7403f807e3fdc0aa8f8280fb0a4c41c4059812a00c2029c3f104c9014644b820704123852010c5b50041013e7998fb50a463eaa01fc03f057a0afc786403f940e3b8201ec3f9099900862a1848d003f2a143c5401d8d8200f400e828d003e18b4776401f8d8e00f400e828d0d820d341ce830300a212141df8021003e12bc31686db0d520d4c30a911b006a3ea2010c03d0d820074146863919c6184c255401f807a007432a84130d8e0e74360834d051a0c0c02883c10e4a008c32186ad0e2600840388059007e184c30a870906a628a488d85f90be214fc477803701ee344c15087c30d4e16ac2df8901003e3a1461a888900a60c8c43e401f955e21fc00f8904807f1b1c01e839d0d820d3400e828d0606008c010805900e201441e08725074a195432186ad0e261aa402785fb091217cc365861722360a843718d130d4e0c1447780f7036607bc03e803f00fe1d1c3a4866919f901fe56a8adb0b6e13b201fca9712d200fc43d407d9c02003470d40598d8218b400e40518e4e1d4c3ab862d009f1aa4300870880470f2c1de8726804300f400e865508261b1c1ce86c1069a0a3418186430d5a1c4c01186610d2e1d5c393872506e2184c30a870906a628a42fc85f10a7e03dc68986a70b32013c4688051076e008409f839104da139a028c0091e65013e01e86c7073a1b041a6801d051a0c0c01187570e4e0dc434b86131452069c1a9803701ee36d40d386c106a600dc038800b1b3e09fc6ca402380e2069c01e801d0caa104c363839d0d820d3414683030c5a1aa42fd85f30c021c2436587530dc61c9c39285691a261a9c18280f7009e3b4c00584431bfe114473a4021873a1d7c020401d8d8e00f4360834d0c861ab4389865701aa186c62587050502077c31a80af0c1a18443198243003a1cac39382e501d605443bd837f07c20e9424480230f0e14ec25980d10bfa03ec05f816b00a202a4056830501b20164045833707b60cbc4138021108101661f588fd128601fc48c40518b2e01641f5807d09ce1f9c3f687a30fb206bc5458b8302ae014446b407d8bb215245348bc1010a2c9a02cc59702d6022c1ca8337065e1ce440f85d90a921e8c4508a431a7a2c22011c6c70d820d3406a8c4b0c221834121865705021c1400e82e506fe1cac24487270ef60e9401e81df02a20f8407586330c6a02bc30d86430e26008c6898304804701c435685fd00fa05b419d808901160fac1ee8551015a0164198802311ae040c605408b8ece0e5419b882710561f641f681af04de09ec44d4089808203ea03ec0d9011201f413d8021104e13a410b88e481130fac47e8943124a24f448c80df00ff16f4042407d887a21242a08846803b1b1c360834d01aa312c308860d048618cc32b87050502077c01e8635015e186c1ce86430d5a1c4c2ee83e100fe02a416380e9003a03ac1e087230bee0c0c790826b054a03e40b3803700fa022c06c80890fb200840d7884a8113209c2a3894111da046447e40218eee1f6404481af004224ba045c07d02da022c07e813307d6151c41387d9035e035c5ef41339b7604cc0d7816f032606ea099c80d100a09140be8089065a151c0288a3881fb159c0d7880502fa151c1bb83ea80fb17ac2f485e500fa10f41ec808b01fa217203ec499093612445d8401d81d21b1c360834d007a01fc0548657058e03543828c4b0502077c2ee83e10c22183412186330c6a02bc30d86430d5a1c4c3928305006e007424485e506fe123c03880f708c61014027807d01b210f474284910ac501f607b85eb0152)) (q (ReplayFast.packedGroup 6 0x2fc5cb480f901e1d7240fc0091b51203e2bb8db70aee203c78489a30c1e3c3a407c4b321221a5c786475d848620143ae85e9101e20462bb90911fad203e356880d8aee2b0c62d87dc900b0b147e1475d8bd23f1c55c8009088e1d722f4c0390bd1200e3078de88ffb409443c8f0a8fef408c43c8f088fe7409c43c8f0c8fe318dc082841b16e6032a3f7c7e705351fb615e87d1032e0a6a0cac207168606540f447e7832e06023eecfd7003a3f4a3e7c72b20e219723adc01d0eb6195a3bace97013a39da121c2430f9e00343ee8ea9035a003c742809b0ee91f760078e9701423a123e7c2430f9e1f66006800f01463a123e7c243001a00243e78ea71b322d5c74f47cf81c21ce23e4c42708261efe25a84ef07d9090e00482428a1b0074757424d9cee21e474f4243801a3664121824d001a143443c8e9f09f204143e480c88487003412687bf04861f645918e971cee13ec15e8eaf0536065c5f84243849a00343df82430b4239dc754879d1d5d090e0c8860d0356183c12147bf8f7e00343e787d99d2e39dc5028ea88f9f1efc0068e971cee0af430787cd97d63ac23dfc00d1d3e003412687bf0f9a39dc7548eaf09ca33ac0078eb101063a123e6c5e51d5600743e4c4cf026a380a3dfc00d049a1f2474a860f0f7d1f26306860f1d5a08f40f6835711551f0e3d782ac82e305c426441db83b62052175c3f105d63bda3dfc60d0cc91e0605f878100051eee80788a91bc91eb616c816f198118de31b89aa8f430bd4644477798b6007236dc0091b7d093639c824d001a380c755863988ae2ae2126c739066e00343d0824d1d2e18e475782bf0db6183c4c68ea88db73a5c3bb8eae8c7300740a8850b06ae35bc73b424d801a15dc31c86db1d5a1e647578c4f1cee002400780031b323a1401d8105049a10e416346db9d5206b404486db1d2918e63d08ab90c7216ca3cccb510f311e9e07d815106ae0dd48418ef08f431e8439947a385863c7a3ccc1510f3219723d0c00d1d4e15dc8488eaf0976133c00e906b1d5509361ba821b049a07e23cdc375055d1e661b5837511151e560048d808f0f00146e04785801a3662110c2210606173c62e47818636045a1a2ce0508b23ada195c009001a365a06ac0d505b20ed46608ef706e20d14195477b801237823bcc67f1fe11dde00685db1d611dd63e88e768ed71bac1554767801e3d6a3b2c00f17ad1d8e0048762806f350401b47639b8202246c3475d915237023a8c0091b811d2e0068eaa8e9337041238de88e8f00246e945b3801a16ca39cc00d1d4d1cd6006850c8e67003474f46e98dd21c922f6c00d0bd91c8e0078f3a8e2f0034754425d807209740fd47058a16007237fc20112a51b9615f86448dbf136c09a46dd840e1fa236dc3750f5e0aba36bc2331a551b4e11986c78c5e1b7c69546a986ea098c2c881a30566356c0fc467189fe00721f5c1910c31049e43c8a470b22049c1f543ed81460fb2200c241198a303420086708d3b00e48324243948e16440938242815b02942ca860d0c1e007427883ed0be61a7483980ac8d4f15a40d48aec820f1f84285809b05521064252843b0bf2041c0644633857e18ca34fc59f0e511a5e0a8866386ae198a34ac47300f51a4e44a835714d919ce18c83208cd328cc26444f98afa13e2333c20703d617ae2f581828ccb16446198262846b133c11a45e98bd20c82331c01d099e103c2238ca703d50ee610483fb077119361598d628aa7026c16240818aa60202244c50b091210622abc09d20ca33245bf86370aae259a31bc28f0c6d18f60958aff19fd18ae3158b228c73111c454463799922dfc2e680348c67133c576462d8566026c5e8462b899e33fa310c23d17f9181e0828aef00dd17ee05280a3065117862b485e08beb11443f545e5889e17922f5c2b30c0d17a61ba8665055d179620784430bc7133c2b48df48bc3146429a45df8a322dfa2eec4cf0039031e082863f018e032c3fb81f88bb303c468580f48baf0b9c83645c5a0fe17dc6e145bf881a133c31581808b7b05bc15645bb807230aa1cfc2e721421f8401680ce8553041404d850b0832231c065839f21b10a1616a82a9185d033e28580cf083104de09b836f05090e6e16c83b50a1603341cd90d908310a3e0378b17051e0d0c0ed432b820a0caa2dbc37502a116d616a859c8b57171c43145a983861ef42ee81a48b43049c204459d8c3e16345b7459b85ae05bc5d6459985b607422cac57d1e51163e2398b1c892f10b424b4571838e07240018303034a0d2c02e4567897e1cca2b1cea908e640ba2aecd8d08a237620afc361213503ce0af80f28ab313240af81708aab00246e8455181c2374a2a3c64d0ffe2d722a1c41b082914fe10f8c0680a70ef4029837c8a7b0e7417983f7046114ce05182c48a3715742ab82288a2317bc2f8851082e705cc07c44ed8b4a29aa275c3f9098d13a67848f110e5e3c3226bc4d712a23f0a26bc49b06ca3fea262c365205512ae2558f10895f13ec26344ab8252398224ec18f19f227aa24dc36306be3f6a1c7c555071d10d621a81fb19b60fa411844998512244a018c429011e00c224bc42906fd124603680990a360fa45fd442788ba109a247c41b14e91226223812a887b13ec00e437786ee386a213c4290829104e22f853c87df117421343ed86fe) (q (ReplayFast.packedGroup 6 0x66e0d881ad0b2626bc103819b1c75164e12188050b26022412185e90cc2064479d80830c31164e0d881ad01aa0e6c4d782071c7a066e11e87c305ea066a1cdc0d504863fbc2f48fce8363022412181b11fa208f46268e568647065472b41b18bd23fc206ac00f03620c8c06a80011c5e03542bb80e11602091a191c323035a06c406a89fb0fa22c82191c1b101aa022419182bd0c9e3f42191c3230f8a19fc35887c10f3e00742858f06864703847a98fcb013631cc77e41b181aa2c1407081b081ab090c162839b035a0c8c06a85930c9a065406087d10fde002415f8d8f1b1a1c146bd464d8ea2164e06a89fb064603540078f3b0fda3bc415480ad1fad0e6e044839b001237140ca8d8a8737022406a8323001e0a543f6839b0b263cfc0ca8e228b270aa481887791fa10e6e70981951de90cb62388541003d0c8e2c980d5073619340d683230e7a003c06080090fa21fbc07182b3057e080470f8d851c9a383c72881050f9e0cb400e43238c9a06b41cd80d5096602240c8873d0fde003c06087ed00120acc15f80e304020c8c3a48d8d0cc6363a3a4c7f11c4a1a5c71343239c2e0c8c70a46638cc61f3a39ec39b1c6919361cd80891c96003c06a839b0fde0acc3f680890322388c70987f117e5101e26d8d52873706547e3839b032a1cf43a48b0e873706540448fd081ab003c12182c5011203541cd864d080d0e6e7e180890f5e035604480d5080e0e6a3d3c0091b051e665a18e3a87373f0c06ac0d50f4e0e6c04484b30aee313c41281ad1686397c72e80c50f323962412c4b3206640c4062879920590e6e044839b1eb220060d68b431c410e6e0448191032a384472f8e57073606b472e8637801229d46c3841b0c6d1e9e40085771c6a313c7eb87a7211a3f4a3d3c4b30f4d1ffe3ff8a74900302240c88ef11e763f647e8839b035a3f5c0048dc1091f123c31b40d5900203547f3808920163d3c0d6831b0f85035640080d51f8e2c3c26784dd032a394c72880c5003a39323d7cf3b1fa2044c0d687ae9003306406ac0d51f8e022480581ad1686391a06ac0d51f8612de04484079fe221b471d40d581aa101c25b864d832a0224710819502260acc4c68e56896f002479d8dc1020a0c6c07a8cc10aee146425b8fd6880f3bc40ca8e1081ab002432680d503ae02242bb8e3f0976110c84881ad080e16fc72140d583ae15dc044909101aa1eb46f340d58322035472e466f8e7a3f42326c1d71c1615dc2598e19018a12ec70a86971001075e2288ab88113075c044866f0fda1932407d02501463d72326c00f142d075e337808903ae0004326880f01522d5c412480f8c9a02245ab8009001e2642326c66f0112075c000800f1c5e0384123cefb01363d3a0ebc66f0112075c32680a3001e091c413464d81461c8a0ebc0890cde075c326800916ae203a326c0e10c1a19347e3466f90560224007883082eb19bc2238174906320c441bc0a501423d5a418cfef01463d2a415c00f011203840d8800916ae36d40508dcc904b38bc40f47f3800e3d123a4c4cf09b21f722d2c5a50a1d0ffe0078e1c858f003c7a8408984860b14044882b07fe20c41638825198e003c0048db51b9a14bc3a442c7811221e41638b23099e13ec01f87f3211e20ce71d867f1cb91fce77c867f0fe520c643c8fc31de21d4415e8b23099e423c71a43ff811220ac30682c707fe20a43a8482d97de379a1ffc60d16461684267882d07fe1ff472d8857207d0ffe11e800f189a38843e483ff1cb120b659184cf0b4221e471a8ef110ae3f5a415c2c71f9e1eee72a82070c1a26bc812443189f203641f6808f086201ba044c0890f761d1c00485f51b0d2096004880d1b99203e3078748901b19fc6f3480b8012361a3ddc089058e2f52056c2bf0fdd0226056824301120b147e340899c8e022440540ad84860b1405682c703ae1c1c1af867f193a1eec10987b48f77183c8228e5f0c8a19c415e8f0e83af3f3c1af8c9d0c1e40a2056c60d0486003c40681d7015a1e8e7fa80891c7502b62f288031cb2396c71087a3015a3974272840f135e08ae2238ca683af3f0c71a8f3b0f76114409489c503ae3f5c19380ad042608ac2328980901b0b1c7e78fef1eae20948124803826a178c88447bb9f863cec0eb8ef08f4738ec71081d71c211c1e2fa8e348b270b1412142c78b260b1c3838b570012091c40147078b26090c00482c516ae37022c9c2c70b261834326c35f0c9a421482d903e8c9b0d7c82d8c9d208219343f74593858e090c3068593058a326a2c9c5770d5a1e8c38387bb1a4a34a480784450976110c3f6847108de164c86b85410fc91eee5618ab908a23962383c4b302a21c1c1ab8c708f471ab44068fc68ec7133c3ee47078072054436183730e0e08823aec15111221962163c2c70eba0ee60ca8e3a858f18343ae87a3058e00241dc87bb10510ee612181d70ec63792163c243058e003c62c800903ae22dc6f18de713460ee46f442c78aee12cc163800f21221a5c7af42c78966075c848869717ed075e0828439058e075c046802e8f47203c3d187bb087d20a63b1889e904f183c7b047bb801e2d5c7a747a38c1a1d7440787a30f76183c3b19037134641023d1c60d0f7612cc3b18f0b1cb61e8c3cc903e8ec707943b147bb8c1a004c4128b510f75209682d83570562) (ReplayFast.packedGroup 6 0x3c9c77080a51c5204a430b80db099213bc31b803100791dfe30b80a50ae1036e28c8f910f8e18447c78d2d1f121bd407280db12c11a9e05282671f0a2f1c88443819b721fe407e866109d6024c05290c90c2e413c770894706ae1c942b4884885230d240f1838105221962275c85301fa13ac3d0809289d73e4c7bf83651dc238a40b3c57b210503f607e84eb02ce3dea275c0fd012613ac7bf8375128e018c622468d818a3e2a275c0fd1dc23e1c30b8e291f2203147c58577189e3e3c243c15105270d5c84140fd81260a547c980d51ef62cac30e8f7f00720a4c00140d59f0e3e4c04980d50d2a3a2a06acf871f2615d42438f7f0c2e3e443a0812d01aa034407e8539086b1a3403d40d580720a5406a84351e4d121e2ba8365112a0e521c5c4871b71024e049838b1f0a10b67458c371c510e2e0498e8b10a221740498e8b0c223e241ca84731f063b841c580a31e4e0c0442787d716c90e2e3e38f8f007e1a9c66242878ae215a4884409390ba024c7bd8f83130a0a1c7bf42bb89f6105c214842d07f21ba4275409381263e0c42682bb00c609541ab836d06e607240d282f5053d0aee7708f8301260644025801319ae334c7bf8395028b0d7c2c5829f03da0be417d82370efe0a7415d87ca823f028c1c5409381263e146dc88391b7218447c4841d1a1e38a2049c7b71b723b843ea848700c60d5c0498e29028a04a408f47d590ba3dfc42686111f123e0c770885f1f1610f43ea8f8e90bf06cc714485d9f0e21547c2885b83ae38a242cc2410e1e20ec7c5485781c20b1242acb051f0d214e74587491f250a1e01c8287000521460068f7a909f2a3c7c7484d9f0638a47c9857b06c6420c770483d8af620f2425ca870f6521268418e28846b08d467f48479f0e18f47c9484596a2106241cc0091ef51fe60038f268f6f2ca47bd43958c2e3e42134c5e907ca0fc41ca82690ce630ca3d0c0a505891d7627e80a50c5e0c5c5b683db1a6235ac2d082f2812701a419c84a301251b5e26c881c8d1b11b460483cd00d110d621a806304aa04dc695834920ed10d612a8d2b20ee0d2421a45718756133229acdf519ea14d2295c7a10249103608b8946880f27e415642678b4218bc18b83db09fa0bcc1f383f719ba15c4133438b8a5e133215ac6d703d90916295837e842b0074130875d082223a464840ff89de00f2043c4d90269009620e87f9080e06dc206800509a233dc68789a102aa18a4224838b056a1a3410a87b7048a30e40438025000e03fa3eec4dd107108f611e87dc8df30b9c37c484388ae04aa420c5cf096d20fe228812a907b0d8444a483b88e605d65a38175088120e61608aec8bbf0bd42ef4833830a07e2415cbfd03322cd2413cd7502a120960c7821f0075204e2bd8805888a015409241db83b6198c40a47f38fe6371a400c3f90f2d1fc683f83110e991ebe2bd83652105006e37a868b040a006c31247ad8f5a0af43d747dd85fe2f6c0d38be68f9f1d0465547c9857a14923e2c36118191f0e1af8c0c8f830bcc1f3837c84ff15ec13f47af85823df23d6cedf057e3bba33ecc8d0cfa13323cfc18d2112063a3c0c21f015e145c3bdc6590522324237cc0cd031a1be40c7477998660b423a6cd0906060b3c1b48b6e8e9315ec662473d85661672382c1b7083a16fa368c45119ed16261808a570db1146e28d85190b12331235cc6d10d71166e22887b0875b07142cd416b894e05aa1c1c3ad070519e604e87ac8cd302843c04663869e1d32110c0390441193605187c8819f033c850424984a60922168d0c905a118de05286788acf167c2b3439f873e32f22d8c09b1991164e2d1813c88b7027466043b5813a0ed2044c17901110b7e04d82de870716c41c1416982d22a92199c16908b5064e04f819281030ccc040451b87aa30c4606448f8af6297a0b3c1670aee0224714848f09e344247c2448f960a059a150c47313bd090e0448b2a82cf02247c340d585423c9a044c243011203542478167001e40847e882c501463d6205ac52f18da03d426780b4896f00e40ff4167896e02a4247816701aa022433f8009001e238c7ac902109f23784818810509fe032225bc48f02ce02243f68f06891f0024121851b0b2613c425b81ad02ce123c27c82c51b820414064818109fe0afc7eb448f8b26123c25b8243058a3bc228dc593096e003c28d82428b27059c0f38593032a397a2c9c167001e123c2788593052a31b41af81eb040e384427f883283cf06b40f345938fbe3882278c593048612dc06a84f083cf327407181e717cd01ae046806a8a370b1479d44f1858a3f3a25bc00f01aa285c247ca0502cd0e6e28d843a82cf003c0b3419b90da3ff20b3c0d51062066c1cd8167096e20141214167848617a404481671eb2200479d416781120644041848f0c9a06b4436816710a6397431b8e5e82cf123c326886d1016123c326886d0106022472d8e5f1c22059c72387c9018a39620b3c0831cbe179472c8167069a39720b3c0830b2a19a426784f107da425c0b3464d891e022472b8083011240cc401900b0ef61f24062902c891f090c2f48e35048617a40448fd1035a020c7ec81910c9a3bc44298fd70ea2123c7e8464d9fa206b40048dc11ae63f4c3e48fc7138a3f5c3ee84cf19be204c847439b8736164e06a8089036340840d68b431ca9)))) (q (q (ReplayFast.packedGroup 6 0x10c118406b861e03b40358302824b0954031837304420cc43088cc30d860a440d240618c2e0494070815500c106d601c845a82ab049407080bd006e095401c90b300c60d5c30a8155160a3f9c35b8e2f048d05567c18f8d006202a435b88fa824b0b1401bc615006e3f3c01b8f87024a0a540da89d702aa409c5f78e5482ab06d40928155017a185c3088151003a0dac15286c30abe1c241fb8227192906d601b8f87024a1b7472a4155806e3f3c01b90230c2e40a406280bc818327342c9872a8087093c1c94037824a00dc30a80430c2e184407080c1202615dc83a826081832c6c07080a1160a3d3a021c125006e010c7ea8fd30ba203847e3829517ae266c29188ad1312133c7eb84170c22106c1b38fd08087185c01b804301c201865829012808700dc0928043009606443088b1b01423d6c7ac8cb5197208240338a6f0182060c1ad8011036a0cd201bc1250c2e010c05e80611fb200dc58d8f3a80c3185c353806116361b7472f40618dba388201bcb312192251c317836b056600dc0aa8dc0806f0c5c30b81c703920c0c0d2834b1ad603d40ad8061006d1a9e4a382b58c5e0d5c1598181034e0ad2021c125017a010c04e869780622cb2021cf7f0c2a185c71488ab06ae07ac2bb8043157119e630b86110cf118160708b051fcd16e600e8ff68b2f2c147e34541803a0b9430241258c2a185c0928f87017a3f3c72a849390122d0c6268357034e11ae11989e4842b082484c41258c2a049410a8ff7160a3f9c1c0c4d9081e114471d4215824a3f0c23580bd042a1a5c7f34215817a04947e18f8308d6184471d821507023fc2235c125017a3f0c7f989a30c2e3fe21dbc3b71e9d049605e857708d616e4092848b1fae424455c84bb15fe3f1a092c57706be122c0918ab90fea1f9425d85970a820d7c092867f03da352454484928b7315dc2458f8f21222c047c2448b8aee1dda235c57704261ed47e9908d1c6910d67788f09018a3c3a1d8c61120410e061c08dcc82df05bc0d242a7934205f40a7c2071cb9035672b86e5206102f606a83b10c2a02f4235809d086a0954000806303f60a9c100814e88d703547f780d507623e1c05e800108b7095403181fb06ae080457543b18c2a03547e780d507610e5644a8394876340ac1d89024886b00c47cb43b1891e0e5630b902881ab02f407080d5014204b406f8ecf0762185430b8539202a3d3c807839520250ec605e80e101be3e1480a8fc709d6391a1cac5230e8210d206fc3df1601035605e80e101aa3f9c06a80df017a038400083951f0a15d47178efb01363d3c6088602872b1a9c06ac0d5066718f47fd40d581aa02f406f83950aea0d8c14e82bf06660ec422d8c110c2e4114285884488b7026c7af850b0832111c3d843b186c61854053861708b50e5605e80011c5e3c4404d83df1ec63044652433380020af46ba846a81ab185405e80d5015223ec1ef839481bf02f4070804b160a40547e38d291fce2bd42ba906919fe04940918443088a1f942dc83b10b2e122c06f854106651a9e05e80e12029180e30b90128ba3185c7ec445b81a2026c52d8f0b0af222521cacc11072902f616280bd0ba23f3c09dd02b06ca202472a40bd8c2a02f407486170c0604ec3bf845b0af21a9c3d0445b8c0604ec05e861707be412460890911ec6411c18b845a817b1854162860307be135c05e87b68fab166c71a40bd8c2e02f48848e5e8f6f442473047a19fb23f5444a909106ae0ed47eb477f9f223e347c98f7f0af2297a05ec895017a3fd2390c3611011180e301861501d2185c58290151f8e403c24790128d4f185c1b286a71012397a353c4eb091e396a301c2c50c2a180a31bd0c50c7d180e2e886030c6e3f0c30b83630af21a367ea88951fb118de31b861706ca3fe43e78ff48c6f33fc26787b1088e1f7c20c8e468c070b147ed85d11ff60d7c4048e608ba30b1430b8f7f1f260d9475d86151f1a22547c845bd9b8233dc7e8417f82fe069c0d282f5053e3fba1a4c6111fe10cc61a88347034903a601c82550662184403181fb19b60dbc2e8828b06060c2466e80e903490cc601c82551a5641dc1a4833089e31854821413b858a185c30a813b1e0a3e1c8158fcf09e23fbc2de82ad0566191472a45bd8276409472a813b1f0e40ac7e790291e0a13c47f782f50e82081c308902103060c1415985bd204d13c615e8c52827713c431b812d0c2a3f6c2ba8fd91de23f543a08c4f1fae38d4094908306ae0abc15882d3062204ec3018a0a8c6f13c47ed8ef11efe1f247e144f18c2a13c431b83df09d60d9472f88951cb518de31b84f120920f7c6088f630c5e0acc3228e608c6f18dc3468f0b1e1e3be43a083610e411a3631b84f109d61f2471d463789e23c447fd82bd09ae0a72278c61501a901ae127806a89d7081c0bd4381836e2d0a06ac0d51f1909de10487e881fb0af476c40938bee196a018c661012603f40528ee109d600c413185910bd209a47458caf00f204ec7148473025200344ab8f7b028e0c5c79340db9a7237d2018c0fd0cc213ac0188f7b01263dfc59480a51c52003c79380831f22036c1438f8481b71934346403181fa024c27580311d1632bc6218661128e185c4388277178e3312018c4eb0cc2024c07e80a52192185c82783811c521a9c3bf85690afa15fc09e816109e2) (ReplayFast.packedGroup 6 0x377c03b8de48097004402e86110026012c73b8d9913723aa2030c6151d59012e00980050c2a01842b484cd0c2e0eaa009c0130096051e5828ea68097012c72a80770c2a396a025c6110c2a2c14812811d088e115c13090228027004c0c887c7007e0bbc0da804b1916321c7578e03151e42140c18617074e0d64108817d1d61012e0da804b0c2a396c662856903523332025c7c7036a012c0a390632071051e3268c40809706d4094861500f2051c41a9037009611cc2b489a70b4e132a0a3c0790f8e184432684130c2e19f409e8ce5129e269c4d681470ac61bd47b041b59cee384430a8f0b023a002c22b8ed30c9a3c2202ec01100b905be3088ea880bb017472381b500ba05bc72e8e11057a078a101c9b11d4d078e72a8ac3104e39620b7ce030c2a078c72d405d80ba06d40b782031df60af441390632019080e10182bd211e133c26d801d20c6408a101cf050aee12ec267801d183905be01f8f0d2022409c26d908e80bb080c0b78e9f0c2e185402e900e82df088410582b3115e082484784cf003a05ba104c4510411088673b82bd211e22bc267801d1d55082e228820b057a082630a82088417114419386150412423c09484cf134a00742324209823a3c2a101c1b5007e0bbc78690111d5e423c0948451099e132c2be813d134a1acc4d3861508e640fa0dac6ad05de06d473b8e9f138a380a0dac2bf040618543568513036a01e472a8e111c8e396c26d847316bd06d61018615036a01dc61b9008840708241018e77138a3a7a104ce111c8e18443118e56840718540da81e38c2e01720dacf0b138a403a02eccc50ad215c2021c05d034900460088043160a06d206ac2bf0d5a041417580d4836f01dc7ae41b59d4e0c1c753827d020a0aa4175878901ab1c5440a40118086004406a415580ee3f52092c00501fb33146f240d59caa185472d80771c0500962f7851901e5004602186150c2200940928010804b3a7c8048077201d0046021819108a203547538c8b190e3ab47548025081e2e6400884d509a211c4237878a81ab035407e41258016037475340fd986e3d7206ac0d508a2001455c8dde81ab041461b90250aee424425d903f099e0b7c4ae80ca808721e402186170c2a18442fa8e9f2026403c8058cc50ad2054c2658633202102f600587928087185c02140619bca33146cc404b9d56331481b404390f218543088e5f1cb6391c7018e570c92331472c85690ce2132c3198e5c8083185c013c037004e010404f861502fe012c77c80430c2202f47f380d51f86018471d89c51fed035630a84931c7502f67f8809f1df23fe421e86fb1fee00fc6728e3b018203f2021c037004e010402584b310623fe47f980071b9a010c0628fc2809700dc01380410c2a012c30880bd013e05fc06a90331e1e404c15e81250c464112092c09f1e1e0074267908f1cbd035601b80410c2a027c0bf812502a9012e06a8027009601020aac0370082185404f817f014612cc50b82bd036a193c79d41258b161a440da82bd1de103f637a8154817b02f401b80270082185404f817f01aa012c21e803f0d2206d4822867f1fb102f601b80270082185404f817f01aa012c21e80a31ebe19fc0da8f3a809700dc30a809f02fe028c0218435057a02f414d830100963cea076c6910e85035601b80410c2a027c0bf861101aa1d0c01b80410c2a027c0bf861101aa162c0da8c3a81ab028c2598a171b6a26e47ac40bd9fb21ac481d40438002010a025c35f0d6203f414e404384aa07fc66d81fb06e6010a020c2c5006e012c7e180411b9a38ec0318f830f8e3fdc23f81248083012c7e180410691012e30a8037004e012c05e80d5036e38d41188fd90f8e03b47eb864d057e1a4479d41b78026012c0c8835f03da0a7c1d7829d03d6202415c820318ca318472f817d86020be400883f481ab004c0c88f7f1f22335c6698f8d1c520d7c2c581ed053e1ed4008823f046e0be410583f4817b00dc01380bd01aa37040be87071f8d05f601b80ed0c2210f47e8817d1fad03b671a82131fa6115c43c90610869035605e80d51bd21ac40768611202640cc33f841d036e16fc82240d5804e02f401b80c501da05bc30881e301aa0a9c40641e38c2219c42498d871cae26e4708416fa01a17d472c40ed804e00dc1af80ed10f200fc14e40ed90f210f466a8f09172a396205ec0371b723e3430880311f1238a443c86d11f0901a627c83ed011e01ba013c037004e01a430a825500723e0c7fd8ff91fea03b404f857b017a1a4c159803f034e18440b740ed858a01a60138fc31ff63fe42478b5a80c717d47f340419f0606dc3cc4027806e091c051809f044200e412a8615041218440318cdb06ae0dec1f383e9070e0eec1df81e300d20ce42518027103611f42e4833101da12ac02043318442018c12a803919b60dec1df806908da1eca123c2c5044103b60768f78844318541108fd91fb63f5426b87ce846317d47e342218412088426b81ed101239842bd884a8443410c3908e5a841300dc0e382c50c2a3e347c88f93107a3dfa0e3c09f0d2d05fe0188f8c82ab04a44d641259df22fbc71d40ed8d6e0a7415e8edc817b00e412a8c51030501ae0038f6a80c3018c1b9822104aa04946618cdc806f00dc12a8039017a018c0fd80611f0e42cc100835702fd010e0e481a500d6)) (q (ReplayFast.packedGroup 6 0x154c5b042b58c7a0aa60078f6284ff0aa40ab827f1fca24cc80242a98c7a055c7ed89331c8a09b4846427f84fe24cc71b82a788ae1ec213fcfc504fe400213ec36f055d033e8508cbd019e0a24570426991522e045d3856084cf142c3f08cbd05ce2bda124c6151aed091e1518268848341fc3a640cf85ce033a11fc09b118d08ee1c68010808301040084027804e004201bc037002102d605180b4846f028c1ee40c78136031a0aac1551d1508c62ba86b48443117c28484188437084c4d7420b86ea1c9a0edc011020a026c30382eb085e076a0f6c50308560dfa0ddc613028d06de27980c882ab0044428414790f205fa06fc575189d004630a80df1d16037c0a3817f0022027406f800300163c9c18b840c828f037c1c5403180623caa06fc61701be05540a38011014a3a7c0bec5f51c05055630a817d036e05520bec0df02fa21e40aa8147087a39dc75782c30c8a380a0bec15502fa06de0a38eb11d5a123c759417d828e055475880c51d5505560aa81470022037c3ae8e8482ab051c74a801101be18540688147014a05f430881551d623ab47598ea91d5e1f3c3a0835717d20c120bec8790c2a02942c887c704c609a437e415599aa2ac466341478c2a037c00881550016082c00880df02aa002c0a3874903d905560a3801101be0554005817d1eba3f5418b82b516d905f623981b7062e2db41ab86c7046611840dd41558016051c00880df195e05f418b8d6b16da0924363414782aa037c0088caf028e200c108c6171cbd051e00581471006396a0a3c6cb0d52051c4388cc50ad20eaa0a3cf3b0bca051c7ad420b9eba194c82041eda092194c7b141558016004406f8155201e1d747ae41bb981a3f6a0dbcf630a363cea0aac155036e1d2480a41b781be0554008800b0eba05f67b1857b036d055606f8011195e002c0dd861702fa029480981551ec105f6052867302f906ee00880df195e002c05286cb02fa06ec80781551eb906ee06f8011195e01e400586cb02fa07b410581bb028e4032105c24108e6082c5b683571819082e36580a506120c5c30885a11eb2415c7af81a3166d07b60528f3b02aa3f1a0bec0a504c616441ba83170ef2068c7a781f910f21f1c10d853c82ab099c18b88711ad603c443c85290229037e06f8ea701be055410540df83da004430b8eb101be05f475985750c2a3ab444a8c3f21220d5c73b83b51d5d05f610881ed01be03840088e85062e251c190835702fa3a52108c61703da2c6c75841ed8c2a00440058577036e251c1ab8804836f33147ae417d8da607b20bac0051bf5037e06f86150c2e3ab40ba8eb31d623a9c0088575182222544b28e8482eb3a9c758801102ea3a5458d86a71d0905d60088ea706ea251c58d8e84824b1ffc09540df8c2a055406f9015201e1a5480440df82aa049406f81558c2a00440aa81b7204a0904239817502f906de00586a7036d05560aa8fcf06ea251c13e4155801605541ba8947036d04e608289ff0c0d035675c8ec7116e3a8a008c0d500223e4c74587491659035606a8e97002218547fd857b1a42111206ac0d500223acc2bd83630c2a04e475941e3817a3a1209ccead112a078a07ecfd70f8e3f1a06ac01101aa03f411082110e920d8c0059085013e185481f8f5d09fe054c08288c7019204e43af42119cc213c461b8210844308841b1881284433c441108615208608c480a89c51cc108c6662811d088e10642678ccc844313c48238221202a11cc5cc8e6084431f1c0518220842321e480a40fd8422001430a857b01f9035600880d504171854092c2312049035630a823b024a08dc06a86950c2240ba06ac61b0d2a396c78580d5107e403a06ac00b1eba026c08380d5207d049630a801104160c1c2ba812484771f2411bc0110c2a410c118c3df198908860058f62842f3c140708efa835306a481342118022082e0028dea84130d8c2bc888f0a560a7a0a2c0051bf9004630a814500223a5c7fa8d21080106d626784d90b71051e239824102e9051630a81451d16004442c8f8c828b00440a381b504123a9c6438c8b03221ac47558611003a1854338843d0c2e3aa42678ead1cee3a7c7588d530289082630882091d56185400e84cf097615a4395835703da07ac14f823304020bd40d2877b0cb9082606281e2836b051c0da801083c7185c75841b58cfe3aba0bed0250376408a0b7c4512019051e008861502de051c72d416f8c2a185c249414783ca09045a3883b0425004600881470c2a3a5c69087f5001620c20a3c011028e3a5c7f38e3b186e2d6a0a3c011028e3fbc3e38e3b02de3fcc22b8e9708821854690416f9c763a5c20988790c2a00fc1778ef9027a348403c8129134d051e0088e9700ee2d6a008c011028e3a2c30a817f0152002c47d41478022051c74a817d1f8e03840b7417d9d2a2c140b7cfcf014608ea0a3c0110c2e051c0b7809f014605f425981e282df06d40b741e394ca0af40f141b594ca0af40da80e103c7002c50b41b5842e3bea0d4c0e1202105be75380e11d3d051e0088617028e21e4051816f02fb3ac473b898b1d09051e0a3816f94ca0af4005805d960a285a025c005001636d2008c01100963e142168b2c8097012c7c388790d2d012e74580771659004e094887680230044025805d002605f473b8d99137205ba0bec615000a) (q (ReplayFast.packedGroup 6 0x8c60168fe7005a4044122802d201209ec1b0823084f700b40339014848b00b47e3415d984e120a034c2450079019e03385b500ce01a40c882b502ba09cc0068e0308a200246cc81db04f60dcc30c87530d550576034815d001a003c004878504fe3a1215ac06700d200b4139873284ff0754063427b83b60dcc0da4273807233420dac7570e4d01a6033809f005a01a47f385f51c7501a649980691f86019c30686131fb200b40048dc105fe003c14d8f3b056626ac0c78637065d01a60da827300ce00344998e97128a38ec0078d0f1e96106c06c806884e700b4138c9331fcd06d6033802d03223f1c0078f3b036a186408f856904d3442471a41b59e76003474a84310ea1019e0ab81b500ce3fba110c451009106d60ab822100ce09a40da8b0e84d308840338ac31fe508860ab8067005a3f9a083c02d0db5019e0338b6100ce041c2a9873880cf041c033802d044206f4134826f185a1d9a137c00f116e3d7a134c0e1089e016c13490a105ce080402442698dae1f4a110c269032209bc11084cf161d09be2a9800d116e3aba134c02d0aa61cca11ec02d037908d611688408443026c1738bd1199d07b604d81050bb204ba0edca531ee2166418141d386e606c63a987268233294c7b8859905dd041e0d8819100ce074c08c81db005a07b40de827b001e3d840838f5e83db064403381d30232076c49981ec820f0bfc64e8357020d07b614a802d03223f1c7eb800911b2370428c86cf0b32218c5bf8159064904fe2fb8f6d0605046649981d300ce00b40c88fcf1f8e03840f690a1197a0b9c09f82250d860e9408c87530e4e16341df85b101ba3cea0f6c723005a019c7e881d31f8e3f3c7eb84d901c223646a985191b8207b44ae8b7e840717dc0c541ed831e08940828ef683b732f4173801d0d86141458f811883a724cc0168fd31f9e2b0c7e34107a1221204182406780ce041c10f815d170216ca083c06714a6074c08390a1197a086411681d5108216ca083c067005a05743078733019e0bfc14d82b3183616ca067d0451cbe40ec36b902880cf019c65e82e70c6a1b0a061c0091bc6268c6ef406792663f3c7eb802d192d01767e9858f1f8d00b643c806701122154016815700b32c147f7402d815200b40ed800f00ba0b12016c1ed00ce064406185b3019e016401640cf8b6607b40838191019e1cd400680c71d4e3ac474a8eaf1d52321c64e81a716020bfc11e8beb060a08145f382b704e60e0a061c19100ce033c0f681570406294c2d985991ee20c0c1b980c30e69080e0068ea71d623a544d18eaa820f019c0ed815d020d07ee5828fce83db184c0ed81ed185600e42d9802d985600e401641ed83b6184c054800f00ba0b145828e552046080c3fd41db960a06c64998fce82bb294c0e981db0b9e0c0c1b984b6818f3c4c0c5402d844200b202cc599073e055c063402d8c1201640168416818f294c7b8868306060dcc3ab80c3065205741e740c3813604144d5808b018e205438881f880b33dc40a580af084e030c2088058827317dc1e9406f9c063aac1538eb2805b145c01680c880cf21e40378067027200e4615855302f209fc183863d04dd04e6037817904fe019c0c881b1027207b4811413994a6145c1108609043e343422e8663025a19643c081771a321a0c18181e10d0a09c409c83bf07820dfc30985390cea17520f6c06f02f209fc006833483b7086465041b180de041e13485b281f7092c0fd406f80de2c142b98447036101be4238b0501f602a4033806f058a409c7f7851500b901be582806e81f72c14033809d058a01be24a80670aa6064458280fb0bda01bc0ed40fb81f62c140338553032217b403786690c3103ee30680fb0ae6111c08381b18f6240aa083c489001e041c7b140fb8c1a019c0c880fb036207b400781db1ead07b607d8067013a0b1439c41b197aa03ee3068067032203ec0d882b503b7154c0ed89ab0be610a401ac035051e16c20d8c067013a0b140cdc63d193103ee004863d1bd501be2a9842f1152181c254806e80cf03ec11a806681f70b7c07d8847160a0bac0d8882b033638f20d8d04d10da39b207dc0fb1f9e03ec31e8fda824b0a3c2ab40fb83da211c07d8b05024a21b4736861d1ccd03ee0f6884701f606c2092d04d09d6398a07dc1ed108e03ec3098323035a21b47308e5f024a39720f6c2eb1f9e07b43a842eb908e1eec19c82eb16450ce6423860d10510bae26783df0975019e033817904fe0baa033c3391fa6211c03383391fa206b46b98e348673211c03380e7205a21b472c43358c7a3b12033c84700ce0cd41098b4f1b810cd67e781ed8c563f6a033c33511522c8c284851d03da12a42178447108e00cc0d38b5700ce1ec4829406780ce2d0c1b28e6c866b211c0738213169e378a198c2ad1f2a0aba193c0091b9108d611a82b516c108d611a82de86130acc29242df9fb618f47e74235846a0b7a177c30302b216c216fc3df160224cc7f74235846a026c0c882d5031e0bbc16f411d9faa047474a42ef85aa18fc4d5423583962f5417783df04690bbe0e5842485d7055c17782ea860f003c7bb42ef8c7a3f7c4998ffe85d72c14829427f8322003442380cf04fd0b7e175818c84cf0d8440c40cf873e099c067427f84fe2c1415c82de85d7198c3cf42df960a3afc1538e048573) (ReplayFast.packedGroup 6 0x3c348478e5c84c7029425a84cf04c5014e651802500a63f5c8238f0d0f5e3972029c2b90b3a0acc05284b5099e00940c8828700a60ba4184c307211e3c1c5768f0e860f395c5768e5e85d3184c174908f1de23c4430e8f0a85d338d415bce610c3a396a143c2b90b3a0acc05284b5099e328c0128263850e423c35e8e610e5e3962029c1cb00a505ce1ba82630bd232bc105872b078e1bac25f82e902e635c2034c59d05920b3c05284b509de13d46d983030bee05dc32d845d00d109462ce82c9059e029425a84ef09ea094434c845d08f2024c1f082b684a302941bf83f90ba611ec3aa879704a20c0a09cc59d05920b3c05284b509de0fbc400813885e3167416482cf043e343428b865902ee18c4648867706060dbc34240998af6110c2238ca702f5014e2ce82c9059e02941f7860d02720fa46ac809905e2014c5b683c3060d014e029830780e20bba178c4b509ea100c39841cf8432073c6e142e99ee21674164830285730ae4052802505d22f841ba82630bd21644164820b078e0c0c10c81f905061a2434186650106043c2d942e9857202941628733014a0b1419b8451001a1ec475942b9804a0ae46518e351de23f1c7eb873d13810ae61788ca3061240440528ca3004a3c3472e859b208e2f840078f5f05720ba4183903886130bc4184831f004a200c708431f8612139409a84e5063e395c0078e210106397c39e8aec863f2e043068201135e396a184c0a5004a391c184901517c23bec0078f4f05720ba4183900c86130d9401281671df50c1e2ce82c9027d0bc600487471006361a177c03b081109461288b3300e10b9e1b8872a8573029418982b786e20ac206dd01701b50ad67658aed1d850a6633d86ba850f3c3427486bc850b03f40128fe71df21b7c7f7427f81fa38ec07e827f1ff618f47f7427f81fa3f9c7fd883f1fdd09f682882e91e2d07ee0e5827c81fb09fc00784051266022c0128ef11c6a3cec0fd80a301fa0a147e9908d151e15a417f811f1fb10a160128ef10c9a135c0b38fda825b04b417884d7138d09fe00789331e7624cc7e38e3508a22ae47e780a304fe0a147e9881d053241aa142cfc7004a3bc42288ab91f9e028c1428237050d0a1632186131fb2318c3b1840e84ff166c7ed427d83aa2e042178cf10a6e00ca13dcb051ca909ce64e902880cf019c32e4259801a1ce436f8e76848b2ebc0c541b7887a06da11ecff31c7621ac7fd41ed88be141c20c41b789f61f1c5b28417014614742528f1b08ce12bc2fc86c10a761c0421d41178ec21b02045c0091b9a00244fd8dc080cf134c2d24025804a16d408b808b005a3f9c0db8a5300ce00b40129015013e003c7a7810506123bda0dbc02d023324cc7e341178232045a097c1ed1ec504660338025025e022c04f82c5023208f46158825056606da11ec08b025e04640338231801e0aa40f6ce21054e3d6a08cc067004a294c04f82c5020a046477b82b303b700343e641b78a4a0aa2086c10d036d04be499812e836f027c2fc81b6805f062c6788537005d04be03387d51fb5046608f8c6d0a5e16ac3a2408b811600b47f3808b022f019c7fd859b1c75022e04585b304e60092045c0670ea200244158dea80931a9403c84b0804b045c02481db004a0b5404e827c804b00b40458fe70092045c012808b0232019c016812e8233294c04d81050232257477b4025805a022c01283d0825f3d3c17e8aab20290096045811700ce00b4767823d0976026c08284cf097a009406441178092045c01c808b135609fa08bc02d01160caa067c473201d022e045809d025d022e118804903b63dc4045821f18562e0401c8659018e096c34283bb03da045c5b0408b81160914024408b822e08c47f781170092294c0078f570136041477b82b305ce022c14d82ff019d08c60248231048b045c15c42318bda045e0708117025f005416a8049005a063c110821f050a04ba0aec15d1ded088616d86630319045e08b80e1058a0122097c00f076e3d6c40e8e20822f03840248a530b66045c77b81050e69045e15985b30b3201240ed8f7114a604bc10f8c2b0cb22e0406386830d0a0d5c1dd8117053a304a097c06703c1031e6488d0c8117076c082831f0116031c0c2812e83c3003403741078b1a0aba024c231195a0122065c57515590126065802d020e012471e859b1fd1012611890a10402012465481068093032c11890a104020b9c01680a91c6e3f24228800f117e0122083c067019608c4850820105ce00b480d8e6d08a2003c7b7809b0091032e065823121420804083857503c232a48848e3a83c3041c11880cb214208040168ca91fcd041e118806704f6038473090a104020b9c11040cb8462041c15b8575197a428414482e7032209140708cff099e032c1a781e1020a44241ff4107820e08c41738c1b2142080415a8ca904b220fc3d3425984620b9c60d802d2142080408382b51952096215ac23105ce306c03385551266041e11882e718360ad41738c1b020e20fc3ca410785ce306c08342eb97461ec216fc36110410ade0338fda856b019c193427f805a189a118c15704fe3fdc13f823107023fba13fc23100ce0ad415b827f1056415213fc06704fe11440958067208d0ade11882b5056e019c415902a856f019c26c808719fe398215acfd7116e3f3a13fc82b1cdd))))) (q (q (q (ReplayFast.packedGroup 6 0x41ec22082ff001a0664462835700c642347539029058a08e4307880f2042423c237866d09c20ea20e7c0b504f504be0298059016b02d4031800d001e3abc2998f5e816b073c09780b483b700342dd8e9e816b0b0414d82f505fa0bfc0ed89c11e9e02d4809412f839e018c0298025025e074c160829b001e0bd417f829d06ae076c84784cf082e10642528f1b0e55076e71080b51cbd074e10f814b093a33e40fc82ed08d219dc32c412f839e0b040318053004a04bc10f814b093a072c67c82ed08d2184c0ed412f801e04bc05182c503c1073e02984b300c6003c0068831058a3a5a0e5c49d180d026620b8419096a14742528f1b0146119c6a884c68117014c609407f80a62822039c0a31825018e03f80730132072c029808b01fa018c7f78b050509018e259800f1e9620c43268062813301cc02980fd00a602647fd41cb80a603f471d416f88ae05ba039c05301fa01cc7e141099c1a38f472089c31c7101ce02980fd00e6014c08481b1917a3fca084c0531c7501ce039807f80a603f47e1407380a603f411e8ff680a7014c084807300fe053616b86c302a20dc40c683510c15024e181869b012501fe0848073029a06c40e88b810bee077403f81cb04de06f20e5c10900e605340e881b1170217dc0ee828683630094039814d021206c40e583ea836303040d881b4839701cc0848025039d01fe582807f00e606440e982f1039618620e9c10900e6009417881cf8182096c0dac1d1027e17dc1b582cf0745030e1648389055901fe0848073029a183c0e8842700fe030c16782ef05460a9409f87530e5a1bc4874840a8187063c13185f680ff07445f0807f027d01ce084807306ea1c9c0e781b501860b9438540c38212030c03941cf878e0f2c6ae8320836b0dd40e787270d021cec0fc82c9043206d20e7c2cf043a401a0dac1b50605030e1ba80c300021df4859872703a6323c3b540c384161bac190407f86e207ea039c1cf002a0c9c0e78073061201fa039c1cf05ae06340c780730322030c0e882b88187030c08440738212073c16b8113004a014c039862705ae098c0e88d6d031e107c71986c318f21c0c370869f0a1d01ce0c88109039e0b5c1318613031e06341448265002a0004089805304fa07441168c790d8638cc37085070e5216042e385c300e61cd213ec2d704f90ae65c7849907ca108415540c380a6002406142a7834e151a13ec113087d098e1b883150555073e03f8025039e2c142bb832283bb0dc41ac41cf839e22dc78641b186e206c203fc0531f9e07740298e55204a01fc81141dd8c26077212dc371036907760298fcf0212014c01281dd04b622f4811425b837239920eec27d1cd50536004814c839f2c1477d414d85e200940a68daf116e2c146d3414d85e215dc58287371b6e3772061c0c31bd1042608482d7029a306c0ee8263039e0b5c5d682af06de0da46618302829b0774084814d05ae3dc40e8818f043a1b0c18182b906de2e94384414d8322042416b818d0f3e0d44361410983ba04240a6821f1ee207445c0818f059e196409f80c706de096c342414d8b660774084821f0c1214fc09b82c903120d0c15641098212014c0a68025054e003423a8b0e854f003423a8345081d05360ee814d03a23dc401c80d70606173c1ad414d8212014c0a641f585920c2c098414d854e00242028ab915861572088c6010221042617481dd00a60424767802500a607d40a6800d0d3a3a946278e7483eb39248469018829b0b1c25d800f0f1904260128053066a07340ee81d11ee2042437b8231014241940f881f5031e02fc167833906060f0c07c410980a6077401281cd06e60cd40e88f7106ce0004118833901e604241d9814d031633c40f9831306050d9e1b381dc86e707447b88367000232cc167830306de07ea1b3c1d11ee2035c181835b86de07fa19ac1dd0072419411842e985d20cd20a4c14908f90ba600482e886b3028418943499fd604542b28418867335043768416866b014c8118e5506570f7c84642a7801236246f782a71bed0ca6181836f06270c4c1584327852a1d92192c0e11f8d0c8e6db8c4f20210bbe68a87188573157c71941dd85de077415c830981c2005215cc2b905dd09460508b6083bb0bbc12881dd00290bbe1778251004a0c2418f8f0d14fe3c4218fc4db19fe32fc2074309804a3bec80884dd19fe40520e8c2c903a10bc60298bd485df009402982511e0a014c813805320121d3c2288e5484a30a5412882ef0eca0052177c2ef04a200947788fdb01be3f5a177c25100a63f3a128cb0504a10ba66f18d87108637aa15cc01501420a1e0298b6084c7028421f425180a600942628f052056059c72a41fb862a0ac20e6c5110a3a10620b9c81d0bc641aa029c0a5004a064415c84b50b3a13bc167805302e60ae42ce82b3014a12d42678ca3004a0a1c15c80530322073409c80690c32094417741cd804a0ba40e68ef11c223c2403f8f0a839b07ec15c80530b3a0acc05284b5099e009413181cd211e0c1a0e6c59d05920b3c05284b509ea36cc041830320ba073424b857f0e190ba615c81fb0b3a0acc05284b5099e0094309830883f70ae42ce82b3014a12d426784b3004a18340fd82631de238443fb807f0ff9098e847880a80a70ae42ce82b3014a12d42678ca3004a014c1788263050f) (ReplayFast.packedGroup 6 0x5e401380751f4e3ba415e808118323eaa040cfa70d223ccc03fc0a300fd01d603a8179004e3e9c7d5809f00ff17d4716407582f2009c7d88179004e01d47d78ac31f4d01d60bc80271f4e01d403b8e8e80eb00e46e782bf1c5a1144095840f099e01b67d9801d1f6d019e7178ee880b7002c799405180a2065471d802900a2019c070805b0112002418f800f032a38847308d871c2233fc08282d91e31019e0148051001e039c0718195106239641008e5517461faa02dc05b0112038c1038e5d1caa29fc730405b8112199c2f28e611cb2038c10082ea80a3007c01480511f0e007c42d4051803e00a47c1801f014a17d4714402980520034701801f032a0552014c0291fce016c014805101120cca02dc02900b63fba014c02900b602840de8b0504a1014600f8f830052007c140402980520ee400f8f83005300a40288089202a019c30e900e80cf391c436860d2015014600f8f850053016c0148b05011204ea014c01f005a00a402d806700c601442bb8f911c523b8406284871f15014600f802d00a1019e02d801f005a018c2bb8f8f189e3b82031c01f1f0d00a6036806701120c3401681e5003e018c089831b017e0b4c843837d078a10e41df8c6901f20454298802900e2184c0a44029811e00a41fe406d805a079400f80670112018c08980bf072e1f02031c089001e0aa42758e2080b701b402d80630f8e3f9a031c05b0f8e018a02dc07500b638e400f8f81011207941ec880880eb016c031c0630dba391a02dc05b00ea01fc00f80891f2203140078f8b0c9a3c9a03fc02d00fe02040718207056d02060168081029e038a040c0e3040e38443068bf1035a395a03fc01f00a301447c987af1c51014677387b102f6111c100865d00a101d6004802d00ea207c4168d8680eb007c6dc405b803e016c0448f8500e70224033c01f005a184c0bf405b80b6019c7f3405b8c26007c016817f0f4600b4041805b003e05fc103817b055101b6052807280cf020c0de4063803e3e12029c72507821caa015c2dd00e900960708fee803f007c029802b004a02d2029c06d00c5007e01580251e12019c031802b004a01fc7828efb089e009400f805301fa04ac510881f02d63c4203fc0670056009477d844f0966003c50b87ea80cf019c0158025160a3c12033c197003d018e029802500563be2023c4d7104100ae033802b003e014c012807f008e018c07e4047808e019c03f808b004a0204228806d003e103c004825909b605ac6ef404780fe019c01584650116020422880250322011c3f586cb05fe03042fd89b2810339644e18080808f114402980fd003e0024006800f01960b740238735046e3ac2065cdb5046e37a2045c07f00ce0094015801f00a603f4031800d0e8e05ac74f407f8056019c036807f0116114406580fb063e042207dc6090fd5032e221840f0ad2133c1ef84cb014608c2045c31f010339540068e0300a603f400785331c4101fe029901501fa076c723816f0f61019e012802b003e014c71d8fe700ce3fec03f8fc300c63fcc4e1906b102e003c7f78569099e20c4265407f88a2007c02981b10bba103a03ac5f7146e04fa033c45100a604ac7f7808b01461faa031c21f003a019c304821f16a616547dc865c8057007c03184b300ea00ac0a58c2b056600e403f829d06ae05441b18c98805701d4031802b003e014c7f980090e96378c16e8047207a0d8c065407580a603f400f802b00c601d40f684b300a6009471d80091b9a109c09e8577025204b4149854080eb014c07e8ff280c7007c03180750c121f1c08440758056007c81187c701461d9a031c05301fa018a036c05301f9018e00f8053025e3fba023c039031100ae58280810c86007c0158047026a2f52023c7c716ca13ec19f80a30a3a105c59183f3022e12bc380853a805700ac0238063204240941508ea680c7007c3ec87c6808f007c32181cb0e7100ae00f86430102018c0cc8457039e00ac5ea8f7105ba03ec1ef84428057020401c84570c86007c3e38b6509f6028c28e8417094a11f4248806d00ea00ac0c58201008d073e321801f0c2608e41ab82730397184c27d8098833339540cbc7c716ca13ec051851d082e129478d8467095e17e429d86e30d81062607d821918ee062a0b5cf7105ba03ee01c80fb043a08d207dc0fb031d018e031805300b104d67b881d5183622a4591842f0d7e05ac320412f80e61f1a040c05301fa014c0408e3b1f8622f413f408180a603f4031c01f0f8e028c045401f803e0094786801f004a018c04088b71df502065828063803e018c0128080816b16ec5104081801e285c1628a2080430d3c0c4401f8042007c05a90271832404200fc021016a018c040801f0212076c26e8134821316ec39c401f8102008405a80630212003c097801f0e96215c806412fa0462e6c804410980a63fbc7f98be31571020601080b500c602046158039066d02060298025021204bc004800f010104be7328b9b1c91020626e82c1189e262454786bb0b5a0bfc17b85450f1e149c2908100804302d40108b05204d00860298063016a009409782c10042087c0e583371e3e1ce2010c12f016a073c5828198803f13741608c4f1312115c54786bb0ad615bc22082ff0012065c3b48545118a1e3c00f802101021a3c3144199a046003c1608457151e)) (q (ReplayFast.packedGroup 6 0x7c1f1815483db185c00880610b3a0acc05284b5099e076c0f0c2991d5d01860f08e8f03b63abc0108e9f1d663aa40f682f506323ac4182874100c107b60ed8eaf002241fc30f8b6d0b520b546cc8e7709ca354a0edc011014a076c3f88bac83c33a7c05285f5066d076e14a80eb1d1e014474a40eb8022184416b80eb0d85073e0e7801f1d1e028c30b81d580423acc7588e9714aa3a120e7ce97003e3a3c3088021003e3a3c3e38eb306c6149415989bf14b2067a0e5c317175906ae11d82ec807741fc0e189bf0f7a0b540884021832e00840088e8e8043065c74780210356070c3de81cb0476044401d8cd0839700840c441ab804206240f1419f9b323a7c6a98ea88313028c0d540218c2a185c09881e3014606240108879036e12d4001807f03e62e5c393872b079a12fc07c407f831612740cf81f8804304c40f181cf1a12024430886170c2a10dc0e581af043e42f4010807f075601fc29680a30c2234241fc856703aa00740d786c907ce07041878bf906a90756232804880ff028c03f84cc839f028c2f880d90a52156c2ac41cb83c6028c75586491d3d06c615986ad15da133c0f484b50466028c05281330349065e00f8242817b03a410f87bd032e02f20d7cd09026a05b208bd07f0c22045c1014199831a063c11283c882db34240b6868508d206ba065c0cb1f39065e12a8c1483130dd44a3417b81461efa0b6c2570d0905ae07880f9041a00861a5802082a300047f680f08193026c064414f84c211742a041498cba196430a8c90827f0d046b4413d843e324c6864137807204dc0ff824b055d04b60e1812d0dce063412a834119b904ee2ff813586da249a098c12d0476070c68487bd19e607c40f98303034a04be1e38726825b08ec37341258c2a3e9a08dc3f909950446087822f02221dc208bc1bf18fd04561c4831d0bed044e1e485f714ed042624285a881ff03fc26440e9806e010400880a501d1041e05e8f5682030b5c3088a990c2e41f436140fd953217dc0c5818f05c60f2207dc01f0112055407d8039020205fc6688107003e022438980fd009e3e1c08488b71f1d0426044801f09163e1a07ec01f0112055401680fd02fd041e0808089003e3e2c389817f005a013c0bf8ac31f0e027c3244101803e02240aa80fd84720d5c3098c9d1f2103ee38980ca81e735d411c406d8a9e30a40c54035806a2c1430a8fab006a1834036802d00c640845028f0480db00d4202806d00523f3a036cfef001e1ce434e8f56809f007c7c28089202900d601a801f0c1a01b481087391f0e02240d6902b01c6013c7e7406d806a01b4073c9fb00a1030600f80f31f1101b6309803500da030407340f3811240d2073c01f1f220224824883f1cbd03060368035001a007c06081550112380c41f8c98818300d400680c110ae032e00f8f7f01123f6a060c0e10cc215d467f812b00f613542688449097a147c23b87e3058a341c681878a80db00d4006801f0c1a3e148058e9f011206b480a80e31f8e013e5d9825c806b2fb430a8fa7006a1854356857715863ebc0278c5b00d9013e30a859b1c5900d601a8bed0c2a00d47d388b71f6500d602780a90c26183430a801f01823e148059013202206b4007833d1e9e23cc3a38a751356106c01a40c18182032c8134035820a00d414788df02d9032e060801f1f1e0224823857522123972060c8b7009e183406086130c2a032a071c82b00a1032e00f8f87205206b453a898d001e106c38d82bf1eae04947f740c18182183481040c1803e183426c8f89011233fc81a404f8c2a032c00f8ee90c2a032c00f8fb30c2a032c00f8fab0c2a183430980cb01ba007c07088d9009e030400f8fad1f6a038c1598b9281c7041c09840dd803e3e9a065c60d019603747c2900b1df61e7480840dd8196037407188b701c63e1c309860d20421394675902881c7409c7c78089187e411a06ecee1011238442cd8f108197184c30686151ef63e9c7d68fb51f660d3477440c19f463e9c7d68fb51f663ba41608b92817f01d47bd40b595da2c4c53a408b800e36ea03fc57f01e501d603a861700fd02064e58f5e80ff3e8c009cfb100ea004c7d3808f00fe022c799407f8102023a009c07500fe004c38980b51e6631240458fab081e133c26c806c816b01d4624823700cf2ae47d54013816a004c033808f960a3eaa033c0b50026183c7d68faf011e11cc747803919a2019a047c68b0882111433584470ad21cfc5b2872d0b063eca009cf331f4e023c7d38f331f5e002c747803919a23ba40098e2c816b3ebc6748ced0d96034405a8fa701023eac55c87f5161e1f94229844b065902060bc8080816b3ebc3078fad125238b203fc07f00ea02d47db8f33011618f47d540b59f4e3ccc045808f81ba3eaa045c00b1d1e00e46e782b3057a0afc7748fb3184613fc37186c480ff3ec403a807f1f6e15d46628e8f007238bc4d58ee880ff05e403f8fab0103028c297811f10f2331c2b48cc50f5a0204747407f9f5601fc7d3407582f2009c7d18179004e3ed40bc802700ea3ec40458ee9011e3ccc58a8fb310f2142c0278588811f154c7478cc508e615a461087f51f55022e6748ced057a1f440c1829b0d220a7413a8201070a0be417d83570f96357c0458c071d1d022e6628005023602dc058854d0201020601c8dce80eb) (q (ReplayFast.packedGroup 6 0x28604e803101ae00cc7a68f411266028204ec07500e612cc01880d70066064400f8101013a23047a0867f1ee9027603a801f006600c40c8810100023344039809d06be1ac4766907b1e59027603a801f006600c40c8810100e612cc0b280fb1e4a152c7a340758066027406b8f5b00623cec03a80a503723d8203acf570c7a3d8a018c0d71eb600c400f8f330c223d6430a8f5d00022c147ab80731ebe185c0968f61003636d2018cf27006600c4799802d1e961fb47694031806600040c880370c2a01d4668803081af035c79981b10c1203a20d8c03301ae3ccc0d881b782f201020d8cf3b0066035c79981b11266029a0d8c037029706ec01340d7806606440a5810101ae00b400f803101123d747b186211e75052e0198f4b01ae00b400f803114c23b4a083c0330031040679880511e6d035e00080d71856007c01986151e6224cc79740d781ae3ccc01a84b300e629744188f270bb63d7a06bc0330c26009a05dc0730069029e0198f4a814b185c799404b8096078a050c0411e69027601680a680670284019809d01c206f4582809d813a20da019c09d00660284799409d8066003c04e80a51f5502760078033160a01aa02fc60f1f6900ce01980a5000200dc684907f01ae0c0c1b7831104a60e1c155818503ed00ce0198b0500bd00ce05d80a5006e017c07080a100660b5c4df81ef0aa100ce02f80e101423d3c05d861700be0384809805f0a4602ec05280e10c22027425c888f097a15a401982a5020213740d441019e063c0477e8379179100ce08080a5017600dc0c7818d040207ac1ab803282030404192805e82032d9c05d80a5006e185c308907f20fa017c04e8fd91de2148c4c484b91fae133c82f40bb836202ec02f80a50aee052a05dc1b100be01ae0708fa680bf06c40528fab014a0a5401b907f0c2e01ac53d80bb0316063415181a500be097c005802a817700dc0e18b8c80d702940db80a100d600dc16b89bf0f0501ae30880bb039e04040d3806b014a184405090210e361db2080c0a5006e41fc050818b031a0a8c0d2805f04be041a035c0a500d604020e7c0a5006e26fc3de81c303c904060e78b7c8177029401b8611020202ec0f681a7038607820f6c0a5006e062c0c681e584020a8c3d281a483c301ac6f681cf94ea37ca035c0a1014a01ac53a80071ec902ee052803720fe028420d84170176301405080a50f0506de0528fce83630a540288764835f2c147d341039fe238ec7f381031a1d067e0028d871bca30dc6e94199929638846878f4e82db18446a98e5682cf05dc32a8245031d053e1808a8e829b197432c84a71975052e5808faa823b0dc44e681b48167059c71640199f8600640398ff7003e3e8c43c86110f7a070c4df8ff10c2e08040d88ff8803321e4039801f09663e8c77c8dcd1fee18447f880071062185c25a8ff9099e2bb471d82b30252063405981a7003229d2039c4fb0832111c3d880728133336429d40738f8e01cc27d80a50082184454c8617179501ce04c80731f6d02660db82bb0131031677482bd1f4501ce08e801f011201cc21e8f911f1616847c180c501f5047608e85a11ff5047643c8f1109f604740608b230849047600f8a051f25026627d843d0131044e0288fa28213136420740fd911e177c14f40f788e63ec205cc4d9033d02d683f83111e920c0a029d07f01420c5c31785a9056100ae753802b0022055c73b402b80561cdc757403383420aaa015c01105ae18bc4df81e2802f00440158eaf0066005c0298e96802f03dc30a80171d6602e40f280b481ef00ac757801102fa073a05cc011017205f401581f2817300ac75780111d2a2a6461681af02da380c73b83df052502d60f6801080c32eb41d683110b89014e00a80a103c500ce0158eaf0c2a00440e187bd1ada145c30b820100463a5c74a8ca91d6500ae356801100a639dc85e86111d52185c75886cd0dea00ac74b87750e3d00ae00886171d6200ac0f18e85137e0acc348402b8c2a00440198ead01360c7401580211d661b543a0851901f2347c1df8363175500ae753802b04123aca029c6110c2e1854758801100a63a5c0308ea70056137467f8eb280a73aa416087dd15da2e4c75384cf1d3e008420c87811d66111c629811c806742f42fb8113031500ae01a80178c2e3a9c00881e11d3e005c21381c3137e1ef4015823b0ee2088c26781090066106422f82e5092d005e0088ea703c23a7c7588d990c22014c159814b031e06340cc8e95040212b40d381c1219641f474b86c31d523abc37a897f14ea07ac7428017052e0c7445240539d4e3ac400886111d52014c74b81571cee05344178eae80a7078474f861105363aa40088eb105ea0c0474281ff034e070405a907d1d5e175c07e801d04c2053c0298fbf0a02117405c83bf01ed07fe17a80110a2e062c0d28bd31d29078620281ff005618440cf402b802218444df802305660782011c0110056070c4df823b07d2008c08489e483ff133c26c850c83f7014c01541f3839e3aba0f6c2df1d29076e010864300dd05f60be81db1d5e01840f686111d1e007c0aa8e9f1c06093459182c3099e423a0bec0a502f9076e0ed8e8f0042326405287c71d3e166c70141ed83da16cc74741ed8c2201860f981ed1d1e007c0aa8061005a02943e38eaf17e228820f9c1ed1d1e) (ReplayFast.packedGroup 6 0x4d439381f9078e06140d2400b809a055c02680130c22342400580490c2a031c02d4049809a004c30880bf00aa342443c80d900ce13e41f6809f08ca024421b804880cf01ac0378473019e396c2cd904280ab1854009400b80261854026887900261844684800b0d4a087c02a87bd0331002e02d801310f202fc03c861703aa019c0358473019e396c0058f5c80d711040b787b31cc1019e0268a5303ee016c43c84650026184405f8d09026a13e404f8141012210dc0c984b109e6021202dcb530099015605e80128017002c010859b1d6501360748012808b04dc1f383f7059a07d41a38c5b0d89004e0228faf0026201c7d5404580aa3e9c0228013009a111c02d80bb0b6e02bc051405b80263eac7db8003007201ec01a808a80ab3124026c01300cd01160098fab1f6638b404381ae802738b4022804d0b3a0b3c00180391d1e2ea402d8f710025013604c80731f663dec0228ced10f23ba409482c3009a3edc3d8857b089a115422280b1016e048c09080d30a9a0d7402a8168809b21e403981fd013601ac37e4045808a02fc7474045813201cc7d98fa31752016c0228faf10f219340e98fb70a963dea022c09908ae110c2208569009a308402281291dd102667d381e11c590006000809884070004198413f800204fa0b5c00102d507fe00086f8839700040e54137800204da08dc00102350186000806083fb00043cd40ff800203fa061c00101850576000815c83ef00041104171800205c20fac001080d07ce000857083db000413b41e780021de20f2c0010bd1078e00085d883c300042fa41df80020f6a01ec0010079073e00082d0838f00045d64015800200520dec001096906ee000905c8373000483b41b180023bda0d4c001090505960008ae882bf000482b414f8002130209dc0010f7104c60008be0825b0004324410b8002042a093c001219103d600080f48233000426441078002132a07cc001099903c600080f081ef000407c40cd80020332079c001056103b6000909281c3000415740bf80020b12053ce2d08b23eba051c037017d00ee029803a813f04c4008409b824e00d2045c0f71d1d01d619b8e2c80db057c028406b848e00c2031c1e700a1016e006805a805705f40154033852a0142018c0010641000e0008002804b021c7d94013800207d41944001800200cc00980e1160a402a009c01300c600040708fa70c06000401884b3004a148c4bf86910db222b437981a880bf00dc7bd4033804a018c308808b00662c8c26780630c22000401288ad00bd00ce308806300d60002018c0330c0a0002009cb0500030094007809b002600cc0008fa31f0600c47e1807509ae01b46e6807fa0f21ef203ac033004a290401986170c2a1ef410081c300623f0c0f581e906ae11aa018c033004a01d45204001813e00940008ee91dc224cc77886171e1e295434880a71e210006018807f1ef6000461589331f3901fe018807f1266071a03fc1c7000230ac01286171fb20c045478fd7053e0d5c24d84c3003900c604f807f0d2e24cc018407f806224cc7bd4031804a00c4079807f1f5e3e9c0398fb30582041c30780731f660b040008fad01463ed43098fb120f60d5c71681df03f901fe04f80250c2a05fc03a861700fe404c52a80ed202a029e15980a680ff185c012807300fe40ec0a7903880ff185c03986110c2a01d404f803300fe080407682b30582063481f82a7206103ce01880251f3a3f1c0398fd70c2e289c5474031804a03cc15980311f3a3dfc080c9bf187500c604f8025020218540bf80750c2e18440c7818d014e08040d380312076295481e40318062361c72b896d1cb504067bd8faf031e08040188e2c81e7101404f8025000203cc0808faf0232184c7d8860f1f5a1a2c40d8e2d000e04a422c8dbb0d4611944f04119804a041e3488fb48203027c30a817f00ea185c076c0ed004903ce0128f9d018b185c3488fd8802700cc0bc8041002600cc7d140138202026c04f80250066002c74780c51f3a03cc009410181360d7c04f8033018a0a72052cf87003e3eaa04dc09b00c63eaa051c6910049026e30b803700663fbc01290290d220acc4df876e80db001c0124063801e0092018c45920c1009603680310146026c03180250062028c0368faa813701b4012803101463eac04d87ed00da285a04dc83100db038401280310136028c0198b051fce085c7d3801f009e1f247c240258202009401880a3106202947e740258062028c012806d0c2a0404407902b10620d8c1ef839482032c14012406d8002028c01b8c2b0c2a026c30b810107ce070454c830f039a1c2c0d2806d0e4d0406684813a814f00040c7818d0512070409d40258066029c7f380310066028c01280a7814e038401880a3006e184400080a5020230ac03a9021179a408a080c0e10062028c7e740a7814e00c40518119006d029e053803081af1cdc80840a7814600dc0008c2b2012391c0b78ab8814b00c40518933006d01d6000812c806301d40538031014324cc79d403180623d3c0708a1700ea007c79986111eb232d465c80010c2a30ac4078f5b013b113c2c78441102e33dc237847109c6137c5a4407580623d3c053803301c23c9c50b82bd0fde01047994031806600c403a809d0202041c020409d80623cec050809d006624cc35880411e45)))) (q (q (ReplayFast.packedGroup 6 0x2c40e189bf19e6185c0f982ed008615f42bf834b0bce0462058c003137e33cc05880d90355028e051807c81bb024403e86110c1e18340f9801f0ad2315a06cc1c300c9035603e80a30c22040c03e80a3012201f4308802b126638d422885bc8147007c05140d3803e38b2048c0d300fa0244062827100563f1a062c127022d008e00181c30c2e008c03280c481a7037403e4091812201f603e80d50056034c07380fa81ab036403ec07d03c2035203ec07d01123e9a06ac0d51c51036603e8f7a81ab01f40448e2c819f02240678fb280fb185c01381270c22185406a83f100fa03640dc81c9052101f603e828b0cb604ec7d040d9804e049c00880d5049e34ac033861500e233843b985c308fa128419d865681ab185401381270c22073c0f382b303be0c0c165817f1ab63252069c0511efd033e7d1802b0cfe3e72032c18b19e2063408a81a5018e019409f40ab81320a540398003019e062c0c68cf1037a045405581a500ca03c2067c099019b070c0df81c110f206f47df81a118fe056407840c9820e04642bf853a8177050c1d08cee816f01cc30b8879008606f2050c2df1cc1026605d80b7013202842c58210816f078405b40c7849e097c18140c58c2a00ac0e1861105ba32f40dd810f180a00bc03e875a816f026405b8615017a24cc05d40438386000c4df813313c6010a05ec1471f0902ee0158099016e3dfc05080bb0566040205dc02b0132031405040b781320a540db4099816e38b404c80b980e621e40de8fb31dd2133c67340b7801e028605c86cb052a02dc79980270056028205bc02b016e3cea05cc02b1e7631d479980b7803e3c9c04480e31ec502c630881c310f20cba057cf7b005a3e12051cfa3003e24cc04fc02b1f39026e2b481fa8123007c0924031802a01cc30a8031011700ac7e380331f4d00c630a808b006600c47bd408b8056021e0f08e34810b007c0398615013101ee015807982263f0a03bc02b1efd01be0158fd280cf174c0b0404b80563dec7ce80318cce38b2015c00100aa02240158067006200b4037854b1e2100c6033804b00623bea025c0550056012c05680008097000402a808900964044823859b1cb9012e03b84ff0056000403c82ff03c2012c6368e5e8097012c71040799846054c2e084ff0056000402a80890b0a168c5ec80cc80ef054c27f80670096000403580091ba6041411f85a3019101be01680731e1901ae769802d1e9d019e02a802b00930af43f780008057000402a806700563fc40d680491df22fc40358ff6809300ac000802d0091019e033802b80560002035c073009301247f34067800201540448ffb0c1a3fd42bd8cc500b702fc74b40558002007c05f8154805702fc015404d82fa3a5a025c00f000101260f08e3a80630784708402b801a05f2009c001017e2882005c31101e50006035802b009a004c0008a99017e002c68481c319e6062c001811103e201240d2402b809a004c0008a990c22002c6848031043a0c0c129802b009206940c286c318d631bc07a40318056004c0268d0900022a640c782e30606094c005804903f20efc0b5402b817e012a00dc1191562041a000c0550026184405f808500b6000400d802b00622e7c02d800100aa15ec2228473173900c602d802b003601540188077028900c60268067002633cc0184067809a004c03389bf0061019e009804d1a12000c03383030792021a033c00b00260f9c176831106de03ca018c0310056000402a807902e900c60158575189e002c02a805b0d2a09aa015c01b0026184402a80010016185c757802b00de00c475e8e791d323adc75a8ebf0dea0b04547872f0d721b52018c02b0062137406f82b505823a72018ce831cfa18f4095844f1d3d006e000805500261844005809f0c2e00c403380791d5e01ec0458ebd1b363adc00d8eb481172c142bb8b0f211a0f5a03dce050e6e37fa03cc473000a01e43fd8d8680f301dc6f7406780de019c5828b9c80df3abc75c8ec91d363b043ee8e7e80cf019c00280d480cf37c46ed8dad138637e2018c013009a34240f380308003004c30880bf00aa021402d80010402019c00281db1d55019e6f18de11b0e27dc6f24049861e0c7418140018016000402d804d19f2063c1a48013009212740c580bf03f2067403c400180aa000202dc013017e002c02681c30316019c02d4001809a004c30880bf010a01ec4df818f01da063410e86170382012c0378013009a3424181831d0006002c39383cd0eb205c40a8800080f7000c026801300f60704043ccf9068207c40d2407b8566013400986110092002c17683e5043a33cc04382f500f5021e00580bf010e01340b5804a810f058c56f85cd01f10216009804d1a1204f203dc29b020501be0cf806e80f3078c025406b8c2e004a033c00b009a004c02980bf137e33cc0d5405b84760442024c24106220dbc5b6400b817e0134529804d0092004c6b081b10c2e0d4c361804d0092004c0c7821f040218546b0800b00b62c148128e55204627dc810405b80160134009805b009206c408286151ac2067c7578ea701723a7a02dc013009a42f4024804d0026294c4df815c8093000c00580550026013468482db05c20c0c12982d50072012402d82b3009a004c14d82f5053a06941ab883280b7348c13684448093004c129804d1a12) (ReplayFast.packedGroup 6 0x440018029201e40bc81b8e5b08b207b467b8f8d00163792014c011000600a4805900d0366391a014c1e10006179472c4021800a0044028800300f6022c7d68fb100423eba008c02b1c6a00ac0028fc300063f4c0b98fc6800b000c01580051fa604b47e340058006001480681e11cb100160028191005e00a40088e5b04ce410a017c8231cad00a614a80990c2e009c0c880d1036631847238c65013a2f0c7088d87021a070c3ed4005800600ac0028fad1f623ebc7d38f9d00431a2c71680a7041e1942002c003003e001438980fb011203047c6885f1f15001600f80050042008c031804280470a5401580771fb1008604c8295005614bc08f8c6d0b3e135c14f82f501ee056c2c24005800a065c0088021000600ac02e87c300410046001802b1faa40dc7d88617012e4102002c02b00463f548218ead06c200a4008800500fe3792014c06d1f61008e001802b00463f6c58c8fd11d2a30f40158e9500063f4c30b8fd90e820e4402b866a8047008c1b0800318a61f141598e9f1d523aac82d858703d62f0c74781550402061c6cc4023800640f43878eb2802f185c83f8157001606f42ce8fbf059e031c00b85f300461d1429a40239a5610e41e44017837a13d4001839b08ce1052007c1270c2e41fc098859d06060f246198c54801741fc001802b038626fc029802f05aa06ea001c017001e2db41ab861f0566002c019801f00563dfc0118fd10c1a183c3f380028047005c007861f0566002c019801f005626347bf400f8016064400b801f005600cc7bf800f1fa206b401180870115008e00b800b0066007c0158f7f00e621e47eb8bf11de1003e17a8017001600cc015802306363cec007800a8047005c0058033005618347ea8e350322007c7bf80cb1fb2000c1ea83570a322dbc11482b30306133c1008b8b1f8e21e403e4003802e002c019802b1faa064406580031fb2006c2f083d4803700ac3468fda8017008c00580170c3e2dbc001802b06220df41cc83f10491002e01186110046002c1f8839d0291002e1598023002e185c00580610cf200c40bf87150052005c00180eb059a031c30b80731a563a0400d830309ee197432c86a108c500a600b8003005603ac16680c70c2e01848628f99007a089a005c0170c2e000c0158029218a002c0088f99044e093c01ec3e9051a34ac033865700e20254670400b8056431400b907f0bee002c1de8e80805300a430a8c9502ee1962014c615192a196432e83f70d4204ec231887905e5008e71680231ef600ac7ce800309d63eda011c0170b6a3ba40018fb700563e741b280b2802f000c015802300f6005c00f80291f6d005e011807b002e000c015803d1f3a3dfc7e3806900ee183c7ec40778056135c64e4069813200ac7e881ad03020acc15f82bd1fae3bc427f870518da1b146e0810b02bd018e071904900c6030201ec03d0046000c0348f7b01c63e4a034c02300f6000c03480770e4221b4060407780f61c847db40698046000c032403d8c1e00f2032ce2d008f038c730403d804601ec001803d00873dec7c98b631f2100f6001802300f6010c01e8fb68087008c03d8003032a39845b18e5e8047010400b80030056008c7ed87d51f8d008e0118e3b0046000c7fd80170b363f9a011c0030056011a00bc073002e05e4011807b008600b401f87ef0087000c0158fb71f3a00f63908e2c804706dc00bc0230296008c0218003007a184430a80ab002e019400282df1bd5019601587868087008c30b8ff916b6000c7fd802b091e3f0a01ec023007a026405b8f82807b008c03984050162185405e4023800600ac03d80231f6e3dec014c2df1f39008e03d80730006007c0168f9300ee00fc6294003800600a4020802300ee039c7bd40238046000c014804100e6033a014c02300060a54202802b007a010c7bf80291ef5010e034803d804601cc43c8003007a019402183f70056089c124407da11e3bc2034c089004621e4039871300563ecc0658ee917de38b2032c16506d6077c1ce82e50e4e19643758a928087008c0398879000600f417983030c3e0bd402185190dde03bc03286150c22004431781a302fe01a403e85f10b92046c03884cf011a21e4039808101060b0c183802b17de311a041cf0701ca3c3a03ec069071e06f2034c5f30d5d010e011804301fd0196011887900e6000c179803d0606104c101817b008711743508656807b0f941f3812703ba36cc17982028007008c2098879037a02ec277804300ca000c0da8427007901960118139008500f61fc82e68007019401180030086030c09881bd09de1864034803d08ba1a6420a8093093e0dc41f080f280d3008c00180650c32010c0618131037a12fc17385f701260c0c0c5845d09da059c0a782830b961a1a032c02300d2010e0118003003e3e8c05c8e2c8007008c0158615018a000c04c80188007184401186150056062400180cd00c9008e03e8023008618540624043804601f405180830122010c00f80c90ad244241bb40c98dd203e2051c07d0046055c048801f0146032477484510e9e3eca064c07d00460b5c04281c716de07cc66183710bee0532051c0d300f9010e03e80230262055c06d81b5023a04bc079402380fa035406e80a30c2e18540e189bf004602c4021810d0866278c064404380fa035405186150046)) (q (ReplayFast.packedGroup 6 0x2c148488e468013001c0058e3b001202840018007001600342458e548017000c003801f1c5a002c7238013001d002e0018007003e38b430b8e5f1caa002c7088cb10cf238845248e5c8017000c00f80071c5a00546c38e5509b605b2003c0030016001c00880171fde114400a8ddf19ee0ec200bc1d7000d004600180070016002400f8fab0042044a003c003003e001c0478fa6800f002c0088017002a374c0038cb103dd001e00190091df6001c7a781cb01ad005e001801300120f7c58284c5205642340f587b10456408a00ac0170075004e00180150c2e41fc0048157024e04c401a83c90606062c1008223039a1c2c3d5401180223f9c228800315723fba008c00300160162006c003001a408c72c8011160a05ba008c003001a408c0088b0520190046001800d2046042481c840f0006408c00084cf09b607fc784400d8006000400680131fde38ec7f389c30dae207477c80111fed004e00980030012208c72a4013801a000431c8e471386113c70881091cba0fec0ff4011899e07fa006c011001a000c13d40118006003c001832a801b22f4004400b9266002600180011f9e165c0018001080a327c001800100123f4c227801f1f3a3f3c4e18ef1197a070c0e285bc8013000c0008fcf1022000c0008fcf0012133c00e8fdb0aea09a2004c00300023f3c0048fd11aa633fc25d8dc101363f6a004c001003e18447ce40058006017a000c009000a0154000800b001a02240088ffb0c562512002c001001200b40098055000a281405f871700010016002800100aa002c00680891ff63fd434a805a802301540248009000200b4009400d8012002c0008011017e066a005c0030002003405f8ea68013002400d80190002002c71d80111cc2215c01140198006000400c808907be442200cc00b0002007c0aa8f830022006200dc0031caa0024001800103220294044859b2055002e00180010322002c0528d371a663954044902b08a2343c5cc91090fda103c2a485af091a15b43c887a921aa09e427382bf131a0764211400b801600042ba800d221202fc701400b800201540448e6108a2103c3f687ef05521094267862d1e210026000800b0012006a005c001009e002c0114009800602a4804804f06c600246e980fd0cbe01aa00dcefb0002013c00f8f850f92000c8048001009e15d477d8c4f20223f9c01180450036391a011c191001a3a7c2cd8074804300540124017800600dc0e881c3002e014c679810f018e02d40d2400b8006014400580bf1f9d002e05f800a803705bc221401980323fec41f8e3a80330c7c01c90a50025002e00c8051032201e40658c3f001500660288596802f000c01b82d5137d00460f28196801f395431e8e608017003c0058fc70faa032a005c00f160a002a007c00f160a000c01b801520fe3bcc7f0864719620b547f189bf1ac206340c781a91fba069c2fe854314e9003e0018037001e3bcc65882d51e7a26fc4e4400f9de2000c01b86790c8e32c416a89bf1ac21fcc008800f16363ce2007c4d9001d004658d8f42801f22b46d88d531e7d002e0018ef3005a3e7a002c035000700ac007801f00163dfc001802b001e007c109800b000a3f1c039802d1fae441c7784005801600ac71a8011000a1834337400b801e002c00c8089002e019200cc00f003e38a400bc00f00a2208c008c00f003e000c7c5800300de00440018e588023003c0448003207a1c84028400f8016000c7d78011001e005c005804a802f002c0018faf002e004600d80190021006e1af80108033002c0f5820f1c59005e00580170b3a01ea00bc01700160acc43c81bd1c5a133c8478ee8802f002c0018faf001600140428fb30056005c7cd8e2b041e18ec45e8fb6802f003c00581731c590046005809e801f01ec005c615000b001430880030056003c7ea80cb1f3a1c4c00f8f7f00163f64011807b00220bd41ea851901f215a410985eb00350046005800f00563e7400f8f7f01961c4c7ec802300f63f540018fd30e822db430f83570566006c38e85690e5e37d47eb84cf00e6022c0c1864b081d003e002800f1f62007c0288f8d0112410c1b08c9d17c9003e00780031f5e38b41078457167607a2007c01f000600ac10d400b8c1e00160028011003200cc00581570b3a06f415984cf001e3ba48478e2c801f004414a800f009a001400c80730006008400b903f0e1e40e2010c011052a003c0268019000640b4387902e802f0014008800b0b3a0acc30b81bd099e0a54007804d0032000c57690410e1e40ea007c00b002200140078016801700140088019004213f40054021802200640018f8b0cce396200cc003000a01cc0158b191faa3f447eb80191f3a007c0168f7f0f3a3bc200cc07300563f5c0018fd30c2e3f6437a8205034e189420d80211c6a084c4fb401180060014039802b00223f0c58c8fd31faa3f447eb80191f3a185c0138fd90dea081431281a7083600860c586ff08290066015801f005a3dfc5028ef08023000c002807300323fcc81c80111f5e007c0568f8a8033004403d8933000a01cc008807b0032008410a8fb30112411a010c005080a02bc0bf401980f601cc2028c53007e161c0574011800a004430b8933004d004601580190081002e0f6817e800b0044002800300163fcc7f38e3b1fea26a47f8400b8042) (q (ReplayFast.packedGroup 2 0x47ce820703060acc00780e10225003e001800d000e00dc000800b06be3e72006c003000e00dc004800100163e7440480048017001c005800101ce3dfa005c00b032a0022005c0030002001c01b80091f9e032c41f85968013000c00380371c5a000471a8e290112011a003c003000e39540048e5d0aee) (ReplayFast.packedGroup 0 0xc0058007006e00341ab80050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35414 : (runProg 6 (evenMask 217) (s35414,get4 s35414 0) p35414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h13 h35 h37 h50 h51 h53 h57 h66 h70 h77 h99 h101 h115 h126
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s35414 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3764,Z7715,(R u65 Z28 65)⟩,⟨Z1095,(R Z5181 u126 126),Z1095,Z1095⟩,⟨(R u96 Z1657 96),Z5842,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),(R Z6885 u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z365,Z4793,Z365,Z365⟩,⟨(R u96 Z1229 96),(R Z5301 u126 126),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2026 u99 99) u101 101),Z6126,(R (R Z2026 u99 99) u101 101),(R (R Z2026 u99 99) u101 101)⟩,⟨(R u115 Z2831 115),Z7050,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨Z590,Z4938,Z590,Z590⟩,⟨Z1376,Z5505,Z1376,Z1376⟩,⟨Z2176,Z6454,Z2176,Z2176⟩,⟨Z3080,Z7254,Z3080,Z3080⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5093,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1518 u77 77),Z5701,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z6719 u70 70),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3392,Z7512,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z160,Z3874,(R (R Z7776 u35 35) u99 99),Z160⟩,⟨Z1130,Z5203,Z1130,Z1130⟩,⟨(R Z1840 u35 35),(R Z5956 u70 70),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2647,(R (R (R Z6923 u35 35) u70 70) u99 99),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z446 65),Z4839,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1281,Z5353,Z1281,Z1281⟩,⟨(R u112 Z2064 112),Z6196,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2882,Z7130,Z2882,Z2882⟩⟩,⟨⟨(R (R u13 (R (R Z640 u5 5) u9 9) 13) u141 141),Z4996,(R (R u13 (R (R Z640 u5 5) u9 9) 13) u141 141),(R (R u13 (R (R Z640 u5 5) u9 9) 13) u141 141)⟩,⟨Z1406,Z5541,Z1406,Z1406⟩,⟨Z2202,Z6528,Z2202,Z2202⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7287,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u115 Z971 115),Z5114,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u96 Z1559 96),Z5743,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2376 112),Z6748,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3458,Z7578,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z263,Z4739,(R (R Z7792 u35 35) u99 99),Z263⟩,⟨Z1164,Z5247,Z1164,Z1164⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),Z6016,(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R Z2680 u114 114),(R Z6987 u70 70),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z498,Z4875,Z498,Z498⟩,⟨Z1317,Z5393,Z1317,Z1317⟩,⟨Z2113,Z6278,Z2113,Z2113⟩,⟨(R (R (R Z2993 u114 114) u121 121) u126 126),Z7159,(R (R (R Z2993 u114 114) u121 121) u126 126),(R (R (R Z2993 u114 114) u121 121) u126 126)⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R Z5049 u126 126),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1440 96),(R Z5570 u126 126),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),(R (R Z6584 u35 35) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3222,Z7338,Z3222,Z3222⟩⟩,⟨⟨Z1017,Z5138,Z1017,Z1017⟩,⟨(R u96 Z1602 96),(R Z5784 u126 126),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2428 112),(R (R Z6820 u35 35) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3577,Z7633,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z334,Z4764,Z334,Z334⟩,⟨Z1193,Z5267,Z1193,Z1193⟩,⟨(R Z1971 u101 101),(R (R (R Z6065 u35 35) u70 70) u99 99),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2787,(R (R (R Z7008 u35 35) u70 70) u99 99),Z2787,Z2787⟩⟩,⟨⟨(R u3 Z532 3),Z4909,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨Z1350,Z5427,Z1350,Z1350⟩,⟨Z2152,Z6404,Z2152,Z2152⟩,⟨Z3032,(R (R Z7206 u35 35) u99 99),Z3032,Z3032⟩⟩,⟨⟨(R Z773 u77 77),Z5070,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1484,Z5642,Z1484,Z1484⟩,⟨(R u112 Z2281 112),Z6670,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3262,(R (R Z7368 u35 35) u99 99),Z3262,Z3262⟩⟩,⟨⟨Z1040,Z5161,Z1040,Z1040⟩,⟨(R u32 Z1640 32),Z5823,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2462 48),(R (R Z6850 u35 35) u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3677,Z7670,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3829,(R (R Z7734 u35 35) u99 99),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1102,(R Z5185 u126 126),Z1102,Z1102⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5856,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2485 112),(R Z6903 u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z378,Z4799,Z378,Z378⟩,⟨(R u96 Z1238 96),Z5306,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2030,(R (R Z6134 u35 35) u99 99),Z2030,Z2030⟩,⟨Z2840,Z7082,Z2840,Z2840⟩⟩,⟨⟨Z600,Z4948,Z600,Z600⟩,⟨Z1388,Z5522,Z1388,Z1388⟩,⟨Z2180,(R (R Z6460 u35 35) u99 99),Z2180,Z2180⟩,⟨Z3099,(R (R Z7260 u35 35) u99 99),Z3099,Z3099⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z5100 u126 126),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1523 32),(R Z5707 u126 126),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6724 u70 70),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3397,(R (R Z7533 u35 35) u99 99),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z185,Z3878,(R (R Z7780 u35 35) u99 99),Z185⟩,⟨Z1143,Z5213,Z1143,Z1143⟩,⟨Z1857,Z5974,Z1857,Z1857⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z6950 u35 35) u70 70) u99 99),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z459,Z4848,Z459,Z459⟩,⟨(R Z1301 u81 81),(R Z5361 u126 126),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2071 112),Z6205,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2891,(R (R Z7139 u35 35) u99 99),Z2891,Z2891⟩⟩,⟨⟨(R u13 Z676 13),Z5007,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1410,Z5551,Z1410,Z1410⟩,⟨Z2219,(R (R Z6535 u35 35) u99 99),Z2219,Z2219⟩,⟨(R (R Z3155 u117 117) u126 126),Z7315,(R (R Z3155 u117 117) u126 126),(R (R Z3155 u117 117) u126 126)⟩⟩,⟨⟨Z991,Z5122,Z991,Z991⟩,⟨(R u32 Z1574 32),Z5749,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2389 112),(R (R Z6755 u35 35) u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3467,Z7590,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4745,(R (R Z7796 u35 35) u99 99),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1175,Z5253,Z1175,Z1175⟩,⟨(R u37 Z1925 37),Z6026,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2750,(R Z6994 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z507 u66 66),(R Z4881 u126 126),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1335,Z5397,Z1335,Z1335⟩,⟨(R (R Z2133 u97 97) u121 121),Z6350,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R (R Z2998 u114 114) u126 126),Z7168,(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩⟩,⟨⟨(R u13 Z736 13),(R Z5056 u126 126),(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u96 Z1450 96),Z5580,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),(R (R Z6591 u35 35) u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3234,Z7343,Z3234,Z3234⟩⟩,⟨⟨Z1023,Z5144,Z1023,Z1023⟩,⟨(R u96 Z1606 96),Z5791,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2432 112),Z6828,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3615,Z7645,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z342,Z4768,Z342,Z342⟩,⟨Z1199,(R Z5275 u126 126),Z1199,Z1199⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z6080 u70 70),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2807,(R Z7019 u70 70),Z2807,Z2807⟩⟩,⟨⟨Z545,Z4916,Z545,Z545⟩,⟨Z1354,Z5455,Z1354,Z1354⟩,⟨Z2160,(R (R Z6413 u35 35) u99 99),Z2160,Z2160⟩,⟨(R u115 Z3042 115),(R (R Z7218 u35 35) u99 99),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5074,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1497,(R Z5670 u126 126),Z1497,Z1497⟩,⟨Z2295,Z6684,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7379,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5166,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1645 96),Z5827,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2468 48),(R (R Z6854 u35 35) u99 99),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3708,Z7690,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u35 35),Z3858,(R (R Z7738 u35 35) u99 99),(R (R u3 Z113 3) u35 35)⟩,⟨Z1107,(R Z5192 u126 126),Z1107,Z1107⟩,⟨Z1749,Z5865,Z1749,Z1749⟩,⟨(R u115 (R u113 Z2605 113) 115),(R (R (R Z6908 u35 35) u70 70) u99 99),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨(R Z400 u70 70),Z4812,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u96 Z1245 96),Z5318,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),Z6152,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2864,Z7100,Z2864,Z2864⟩⟩,⟨⟨Z614,Z4967,Z614,Z614⟩,⟨Z1397,Z5528,Z1397,Z1397⟩,⟨Z2185,Z6492,Z2185,Z2185⟩,⟨Z3104,(R (R Z7264 u35 35) u99 99),Z3104,Z3104⟩⟩,⟨⟨Z936,Z5104,Z936,Z936⟩,⟨(R u32 Z1533 32),(R Z5723 u126 126),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),Z6731,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3434,(R (R Z7537 u35 35) u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3882,(R (R Z7784 u35 35) u99 99),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1147 u70 70),Z5225,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1863,Z5986,Z1863,Z1863⟩,⟨(R u115 Z2661 115),(R Z6965 u70 70),(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4860,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5375,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2079,Z6224,Z2079,Z2079⟩,⟨Z2959,(R (R Z7143 u35 35) u99 99),Z2959,Z2959⟩⟩,⟨⟨(R u13 Z680 13),(R Z5019 u126 126),(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u32 Z1419 32),Z5560,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2234,Z6560,Z2234,Z2234⟩,⟨Z3175,Z7321,Z3175,Z3175⟩⟩,⟨⟨Z997,Z5127,Z997,Z997⟩,⟨(R u32 Z1578 32),Z5764,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2404 48),Z6767,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3514,(R (R Z7601 u35 35) u99 99),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z309,Z4752,Z7825,Z309⟩,⟨Z1184,Z5259,Z1184,Z1184⟩,⟨(R u37 Z1931 37),(R Z6036 u70 70),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z6998 u70 70),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z512,Z4888,Z512,Z512⟩,⟨Z1339,Z5404,Z1339,Z1339⟩,⟨Z2138,Z6364,Z2138,Z2138⟩,⟨Z3009,Z7178,Z3009,Z3009⟩⟩,⟨⟨(R u13 Z740 13),Z5061,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u96 Z1457 96),(R Z5586 u126 126),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),(R (R Z6598 u35 35) u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3249,Z7355,Z3249,Z3249⟩⟩,⟨⟨Z1029,Z5149,Z1029,Z1029⟩,⟨(R u32 Z1627 32),Z5801,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2436 112),Z6838,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3619,(R (R Z7654 u35 35) u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4775,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1209 32),Z5285,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u37 Z1991 37),(R Z6096 u70 70),(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7039,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z559 u67 67),Z4923,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1358,Z5480,Z1358,Z1358⟩,⟨Z2165,Z6422,Z2165,Z2165⟩,⟨(R Z3048 u121 121),(R (R Z7229 u35 35) u99 99),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5080,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1505,Z5683,Z1505,Z1505⟩,⟨(R u37 (R u13 Z2310 13) 37),Z6698,(R u37 (R u13 Z2310 13) 37),(R u37 (R u13 Z2310 13) 37)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7383,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1071,Z5172,Z1071,Z1071⟩,⟨(R u96 Z1649 96),Z5831,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),Z6865,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3715,(R (R Z7699 u35 35) u99 99),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z3862,Z7749,(R u3 Z150 3)⟩,⟨Z1122,Z5198,Z1122,Z1122⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z5872 u126 126),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u115 (R Z2626 u99 99) 115),(R Z6915 u70 70),(R u115 (R Z2626 u99 99) 115),(R u115 (R Z2626 u99 99) 115)⟩⟩,⟨⟨(R Z405 u70 70),Z4819,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5332,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u48 Z2048 48),Z6168,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2869,Z7121,Z2869,Z2869⟩⟩,⟨⟨(R u13 Z622 13),(R Z4977 u126 126),(R u13 Z622 13),(R u13 Z622 13)⟩,⟨Z1401,Z5537,Z1401,Z1401⟩,⟨Z2189,(R (R Z6500 u35 35) u99 99),Z2189,Z2189⟩,⟨Z3115,Z7278,Z3115,Z3115⟩⟩,⟨⟨(R u3 Z953 3),Z5109,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u96 Z1547 96),(R Z5730 u126 126),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),(R (R Z6739 u35 35) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3452,Z7551,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3886,(R (R Z7788 u35 35) u99 99),(R u65 Z232 65)⟩,⟨Z1159,(R Z5233 u126 126),Z1159,Z1159⟩,⟨(R Z1868 u99 99),(R (R Z5996 u35 35) u99 99),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2671,(R Z6982 u70 70),Z2671,Z2671⟩⟩,⟨⟨Z488,Z4864,Z488,Z488⟩,⟨Z1312,Z5381,Z1312,Z1312⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z6259 u35 35) u99 99),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7154,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z716,Z5036,Z716,Z716⟩,⟨(R u32 Z1426 32),(R Z5564 u126 126),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2239 u99 99),(R (R Z6576 u35 35) u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3181,Z7333,Z3181,Z3181⟩⟩,⟨⟨Z1009,Z5133,Z1009,Z1009⟩,⟨(R u32 Z1582 32),Z5770,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2408 48),(R (R Z6797 u35 35) u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3540,Z7612,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z320,Z4758,Z320,Z320⟩,⟨Z1188,Z5263,Z1188,Z1188⟩,⟨Z1943,(R Z6054 u70 70),Z1943,Z1943⟩,⟨(R (R (R Z2782 u114 114) u117 117) u126 126),(R (R (R Z7004 u35 35) u70 70) u99 99),(R (R (R Z2782 u114 114) u117 117) u126 126),(R (R (R Z2782 u114 114) u117 117) u126 126)⟩⟩,⟨⟨Z522,Z4900,Z522,Z522⟩,⟨Z1343,Z5414,Z1343,Z1343⟩,⟨Z2144,(R (R Z6368 u35 35) u99 99),Z2144,Z2144⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7183,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z767,Z5066,Z767,Z767⟩,⟨(R u13 Z1472 13),Z5597,(R u13 Z1472 13),(R u13 Z1472 13)⟩,⟨(R u112 Z2274 112),Z6644,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3253,(R (R Z7364 u35 35) u99 99),Z3253,Z3253⟩⟩,⟨⟨Z1036,Z5153,Z1036,Z1036⟩,⟨(R u32 Z1633 32),Z5815,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2457 48),Z6843,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3656,(R (R Z7658 u35 35) u99 99),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z356,Z4784,Z356,Z356⟩,⟨(R u32 Z1216 32),Z5292,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2013,Z6116,Z2013,Z2013⟩,⟨Z2821,Z7046,Z2821,Z2821⟩⟩,⟨⟨(R Z564 u67 67),Z4930,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1364,(R Z5486 u126 126),Z1364,Z1364⟩,⟨Z2169,Z6440,Z2169,Z2169⟩,⟨Z3061,(R (R Z7239 u35 35) u99 99),Z3061,Z3061⟩⟩,⟨⟨Z883,(R Z5086 u126 126),Z883,Z883⟩,⟨Z1514,Z5689,Z1514,Z1514⟩,⟨(R u13 Z2314 13),Z6712,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3337,Z7397,Z3337,Z3337⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5177,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u96 Z1653 96),Z5836,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),Z6874,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3760,(R (R Z7703 u35 35) u99 99),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3826,Z7716,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1096,Z5182,Z1096,Z1096⟩,⟨(R u96 Z1658 96),(R Z5848 u126 126),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z6892 u35 35) u70 70) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z374,Z4794,Z374,Z374⟩,⟨(R u96 Z1232 96),Z5303,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2027 u101 101),Z6128,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u115 Z2832 115),Z7052,(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨Z591,Z4940,Z591,Z591⟩,⟨Z1380,(R Z5508 u126 126),Z1380,Z1380⟩,⟨Z2177,(R (R Z6457 u35 35) u99 99),Z2177,Z2177⟩,⟨Z3081,Z7256,Z3081,Z3081⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5096,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1520 32),(R Z5703 u126 126),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2344 u77 77),(R Z6720 u70 70),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3393,(R (R Z7513 u35 35) u99 99),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z161,Z3875,(R (R Z7777 u35 35) u99 99),Z161⟩,⟨Z1134,Z5204,Z1134,Z1134⟩,⟨(R Z1843 u35 35),Z5958,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2648,(R Z6926 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z447 65),Z4842,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1283,Z5356,Z1283,Z1283⟩,⟨(R u112 Z2065 112),(R (R Z6198 u35 35) u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2887,Z7133,Z2887,Z2887⟩⟩,⟨⟨(R (R u13 (R (R Z643 u5 5) u9 9) 13) u141 141),Z4998,(R (R u13 (R (R Z643 u5 5) u9 9) 13) u141 141),(R (R u13 (R (R Z643 u5 5) u9 9) 13) u141 141)⟩,⟨Z1407,Z5543,Z1407,Z1407⟩,⟨Z2205,Z6532,Z2205,Z2205⟩,⟨Z3147,Z7307,Z3147,Z3147⟩⟩,⟨⟨(R u115 Z980 115),Z5116,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R Z1570 u126 126),Z5744,(R Z1570 u126 126),(R Z1570 u126 126)⟩,⟨(R u112 Z2378 112),Z6750,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3460,(R (R Z7579 u35 35) u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z267,Z4741,(R (R Z7793 u35 35) u99 99),Z267⟩,⟨Z1167,Z5248,Z1167,Z1167⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),Z6018,(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2734,(R Z6989 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z501,Z4876,Z501,Z501⟩,⟨Z1327,Z5394,Z1327,Z1327⟩,⟨Z2116,Z6284,Z2116,Z2116⟩,⟨(R (R (R Z2994 u114 114) u121 121) u126 126),Z7162,(R (R (R Z2994 u114 114) u121 121) u126 126),(R (R (R Z2994 u114 114) u121 121) u126 126)⟩⟩,⟨⟨(R Z723 u70 70),(R Z5052 u126 126),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1444 96),Z5574,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),(R (R Z6586 u35 35) u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3228,Z7340,Z3228,Z3228⟩⟩,⟨⟨Z1018,Z5139,Z1018,Z1018⟩,⟨(R u96 Z1603 96),Z5785,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2429 112),Z6822,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3579,(R (R Z7634 u35 35) u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z335,Z4765,Z335,Z335⟩,⟨Z1195,Z5269,Z1195,Z1195⟩,⟨(R (R Z1972 u70 70) u101 101),(R (R (R Z6066 u35 35) u70 70) u99 99),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2795,(R Z7016 u70 70),Z2795,Z2795⟩⟩,⟨⟨Z541,Z4910,Z541,Z541⟩,⟨Z1351,(R Z5429 u126 126),Z1351,Z1351⟩,⟨Z2154,Z6408,Z2154,Z2154⟩,⟨(R u115 Z3033 115),Z7209,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨(R Z774 u77 77),(R Z5071 u126 126),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u13 Z1485 13),Z5649,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u112 Z2285 112),Z6672,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3264,(R (R Z7369 u35 35) u99 99),Z3264,Z3264⟩⟩,⟨⟨Z1041,(R Z5163 u126 126),Z1041,Z1041⟩,⟨(R u32 Z1642 32),Z5824,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2463 48),(R (R Z6851 u35 35) u99 99),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3680,Z7671,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3830,(R (R Z7735 u35 35) u99 99),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1103,Z5186,Z1103,Z1103⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z5858 u126 126),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2487 112),(R Z6905 u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z379,Z4804,Z379,Z379⟩,⟨(R u96 Z1241 96),(R Z5308 u126 126),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),(R (R Z6135 u35 35) u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2841,(R (R Z7086 u35 35) u99 99),Z2841,Z2841⟩⟩,⟨⟨Z605,(R Z4950 u126 126),Z605,Z605⟩,⟨Z1389,Z5524,Z1389,Z1389⟩,⟨Z2182,Z6472,Z2182,Z2182⟩,⟨Z3100,(R (R Z7261 u35 35) u99 99),Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5101,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1530 32),Z5712,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),(R Z6725 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3399,(R (R Z7534 u35 35) u99 99),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z186,Z3879,(R (R Z7781 u35 35) u99 99),Z186⟩,⟨(R Z1144 u70 70),Z5217,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1858,Z5978,Z1858,Z1858⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6961 u70 70),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z471,Z4850,Z471,Z471⟩,⟨(R (R Z1302 u81 81) u121 121),Z5362,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2073 112),Z6208,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2892,(R (R Z7140 u35 35) u99 99),Z2892,Z2892⟩⟩,⟨⟨(R u13 Z677 13),Z5014,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1411,(R Z5557 u126 126),Z1411,Z1411⟩,⟨Z2227,(R (R Z6536 u35 35) u99 99),Z2227,Z2227⟩,⟨(R (R (R Z3156 u117 117) u121 121) u126 126),Z7316,(R (R (R Z3156 u117 117) u121 121) u126 126),(R (R (R Z3156 u117 117) u121 121) u126 126)⟩⟩,⟨⟨Z992,Z5123,Z992,Z992⟩,⟨(R u32 Z1575 32),Z5751,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2401,Z6758,Z2401,Z2401⟩,⟨Z3509,(R (R Z7598 u35 35) u99 99),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z300,Z4747,Z7819,Z300⟩,⟨Z1177,Z5254,Z1177,Z1177⟩,⟨(R u37 Z1927 37),Z6028,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2754,(R Z6995 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R Z509 u66 66),Z4883,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1336,Z5399,Z1336,Z1336⟩,⟨(R (R Z2134 u97 97) u121 121),Z6354,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z2999,Z7172,Z2999,Z2999⟩⟩,⟨⟨(R u13 Z737 13),Z5058,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1451 96),(R Z5582 u126 126),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),(R (R Z6592 u35 35) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3235,(R (R Z7344 u35 35) u99 99),Z3235,Z3235⟩⟩,⟨⟨Z1025,Z5145,Z1025,Z1025⟩,⟨(R u96 Z1607 96),Z5792,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2433 112),Z6829,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3616,Z7646,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4769,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1201,Z5277,Z1201,Z1201⟩,⟨(R Z1976 u70 70),(R Z6084 u70 70),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7020 u70 70),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z548,Z4917,Z548,Z548⟩,⟨Z1355,Z5459,Z1355,Z1355⟩,⟨Z2161,(R (R Z6414 u35 35) u99 99),Z2161,Z2161⟩,⟨(R u115 Z3043 115),Z7221,(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5076,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1499,Z5671,Z1499,Z1499⟩,⟨(R u37 Z2300 37),Z6686,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7380,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5167,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1646 96),Z5828,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2469 48),(R (R Z6855 u35 35) u99 99),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3710,Z7693,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3859,(R (R Z7739 u35 35) u99 99),Z141⟩,⟨Z1114,Z5194,Z1114,Z1114⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z5868 u126 126),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R Z6911 u70 70),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩⟩,⟨⟨(R Z401 u70 70),Z4816,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1247 96),Z5328,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z6156,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2865,Z7103,Z2865,Z2865⟩⟩,⟨⟨Z616,Z4971,Z616,Z616⟩,⟨Z1398,Z5529,Z1398,Z1398⟩,⟨Z2186,Z6494,Z2186,Z2186⟩,⟨Z3105,Z7272,Z3105,Z3105⟩⟩,⟨⟨Z941,Z5106,Z941,Z941⟩,⟨(R u32 Z1534 32),Z5724,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),Z6734,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3436,(R (R Z7538 u35 35) u99 99),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3883,(R (R Z7785 u35 35) u99 99),(R (R Z190 u66 66) u67 67)⟩,⟨Z1148,Z5227,Z1148,Z1148⟩,⟨(R Z1865 u99 99),Z5990,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u115 Z2662 115),(R Z6968 u70 70),(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4861,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1307,Z5376,Z1307,Z1307⟩,⟨Z2083,Z6228,Z2083,Z2083⟩,⟨Z2962,(R (R Z7144 u35 35) u99 99),Z2962,Z2962⟩⟩,⟨⟨Z688,Z5028,Z688,Z688⟩,⟨(R u32 Z1420 32),Z5561,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2236 u99 99),(R (R Z6573 u35 35) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3176,(R (R Z7323 u35 35) u99 99),Z3176,Z3176⟩⟩,⟨⟨Z999,Z5129,Z999,Z999⟩,⟨(R u32 Z1579 32),Z5765,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2405 48),Z6769,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3515,(R (R Z7602 u35 35) u99 99),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z310,Z4753,Z7826,Z310⟩,⟨Z1185,Z5260,Z1185,Z1185⟩,⟨(R u37 Z1932 37),(R Z6040 u70 70),(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z6999 u70 70),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u3 Z517 3),(R Z4892 u126 126),(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1340,(R Z5406 u126 126),Z1340,Z1340⟩,⟨Z2140,(R (R Z6365 u35 35) u99 99),Z2140,Z2140⟩,⟨Z3018,(R (R Z7179 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨Z741,Z5062,Z741,Z741⟩,⟨(R u96 Z1458 96),Z5589,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),(R (R Z6600 u35 35) u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3250,Z7356,Z3250,Z3250⟩⟩,⟨⟨Z1030,Z5150,Z1030,Z1030⟩,⟨(R u32 Z1628 32),Z5807,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),(R (R Z6839 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3620,(R (R Z7655 u35 35) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4777,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1210 32),Z5287,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u37 Z1993 37),(R Z6098 u70 70),(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R u115 Z2818 115),Z7040,(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R Z560 u67 67),Z4926,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1359,Z5481,Z1359,Z1359⟩,⟨Z2166,Z6424,Z2166,Z2166⟩,⟨Z3052,Z7231,Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5081,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1507,Z5684,Z1507,Z1507⟩,⟨(R u13 Z2311 13),Z6700,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3331,Z7385,Z3331,Z3331⟩⟩,⟨⟨Z1076,Z5173,Z1076,Z1076⟩,⟨(R u96 Z1650 96),Z5832,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),Z6866,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3716,(R (R Z7700 u35 35) u99 99),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),Z3863,Z7753,(R u3 Z151 3)⟩,⟨Z1125,Z5200,Z1125,Z1125⟩,⟨Z1818,Z5883,Z1818,Z1818⟩,⟨Z2628,(R Z6919 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z4822,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5333,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2050 48),Z6172,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2870,Z7124,Z2870,Z2870⟩⟩,⟨⟨(R u13 Z628 13),Z4992,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨Z1402,Z5538,Z1402,Z1402⟩,⟨Z2192,Z6512,Z2192,Z2192⟩,⟨Z3121,Z7279,Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5110,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1548 96),Z5731,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),Z6741,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3454,Z7568,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u77 77) u101 101),Z4733,(R (R Z7789 u35 35) u99 99),(R (R (R Z244 u70 70) u77 77) u101 101)⟩,⟨Z1160,Z5234,Z1160,Z1160⟩,⟨(R Z1869 u99 99),Z6008,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2672,(R (R (R Z6983 u35 35) u70 70) u99 99),Z2672,Z2672⟩⟩,⟨⟨Z489,(R Z4866 u126 126),Z489,Z489⟩,⟨Z1313,Z5389,Z1313,Z1313⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z6260 u35 35) u99 99),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7155,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z718 u70 70) u77 77),Z5043,(R (R Z718 u70 70) u77 77),(R (R Z718 u70 70) u77 77)⟩,⟨(R u32 Z1430 32),Z5565,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2240 u99 99),(R (R Z6578 u35 35) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3182,(R (R Z7334 u35 35) u99 99),Z3182,Z3182⟩⟩,⟨⟨Z1014,Z5134,Z1014,Z1014⟩,⟨(R u96 Z1599 96),(R Z5772 u126 126),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2409 48),(R (R Z6809 u35 35) u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3564,Z7614,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z328,Z4760,Z328,Z328⟩,⟨Z1189,Z5264,Z1189,Z1189⟩,⟨Z1950,(R Z6060 u70 70),Z1950,Z1950⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R (R Z7005 u35 35) u70 70) u99 99),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R u3 Z529 3),(R Z4903 u126 126),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1347,(R Z5417 u126 126),Z1347,Z1347⟩,⟨Z2145,Z6380,Z2145,Z2145⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7185,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z768,Z5067,Z768,Z768⟩,⟨(R u13 Z1480 13),Z5603,(R u13 Z1480 13),(R u13 Z1480 13)⟩,⟨(R u112 Z2275 112),Z6656,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3259,(R (R Z7365 u35 35) u99 99),Z3259,Z3259⟩⟩,⟨⟨Z1037,(R Z5155 u126 126),Z1037,Z1037⟩,⟨(R u32 Z1636 32),(R Z5816 u126 126),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2458 48),Z6844,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3658,(R (R Z7659 u35 35) u99 99),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z357,Z4785,Z357,Z357⟩,⟨(R u32 Z1218 32),Z5293,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2023,Z6118,Z2023,Z2023⟩,⟨Z2822,Z7047,Z2822,Z2822⟩⟩,⟨⟨Z565,Z4932,Z565,Z565⟩,⟨Z1373,Z5488,Z1373,Z1373⟩,⟨Z2170,Z6444,Z2170,Z2170⟩,⟨Z3075,(R (R Z7248 u35 35) u99 99),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5087,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R Z1515 u77 77),(R Z5691 u126 126),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u37 (R u13 Z2315 13) 37),(R Z6714 u70 70),(R u37 (R u13 Z2315 13) 37),(R u37 (R u13 Z2315 13) 37)⟩,⟨Z3339,(R (R Z7492 u35 35) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5178,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u96 Z1654 96),(R Z5837 u126 126),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),Z6878,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3761,(R (R Z7704 u35 35) u99 99),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3827,Z7717,(R u3 (R u1 Z89 1) 3)⟩,⟨Z1099,Z5183,Z1099,Z1099⟩,⟨Z1712,Z5849,Z1712,Z1712⟩,⟨(R u112 Z2483 112),(R Z6894 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z375,Z4795,Z375,Z375⟩,⟨(R u96 Z1235 96),Z5304,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2028 u99 99),Z6130,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2833,(R (R Z7059 u35 35) u99 99),Z2833,Z2833⟩⟩,⟨⟨Z593,Z4944,Z593,Z593⟩,⟨Z1381,Z5513,Z1381,Z1381⟩,⟨Z2178,(R (R Z6458 u35 35) u99 99),Z2178,Z2178⟩,⟨Z3092,(R (R Z7258 u35 35) u99 99),Z3092,Z3092⟩⟩,⟨⟨Z920,Z5097,Z920,Z920⟩,⟨(R u32 Z1521 32),Z5704,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6721 u70 70),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3394,(R (R Z7522 u35 35) u99 99),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u132 132),Z3876,(R (R Z7778 u35 35) u99 99),(R (R Z167 u2 2) u132 132)⟩,⟨Z1139,(R Z5206 u126 126),Z1139,Z1139⟩,⟨Z1844,Z5962,Z1844,Z1844⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6927 u70 70),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u65 Z452 65),Z4846,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1286,Z5357,Z1286,Z1286⟩,⟨(R u112 Z2067 112),(R (R Z6199 u35 35) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2888,Z7134,Z2888,Z2888⟩⟩,⟨⟨(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141),(R Z5000 u126 126),(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141),(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141)⟩,⟨Z1408,Z5547,Z1408,Z1408⟩,⟨Z2208,(R (R Z6533 u35 35) u99 99),Z2208,Z2208⟩,⟨(R (R (R Z3152 u117 117) u121 121) u126 126),Z7308,(R (R (R Z3152 u117 117) u121 121) u126 126),(R (R (R Z3152 u117 117) u121 121) u126 126)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5118,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1572,(R Z5745 u126 126),Z1572,Z1572⟩,⟨(R u112 Z2385 112),Z6751,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3462,Z7584,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4743,(R (R Z7794 u35 35) u99 99),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1168,Z5250,Z1168,Z1168⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),Z6020,(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2748,(R Z6991 u70 70),Z2748,Z2748⟩⟩,⟨⟨Z504,Z4878,Z504,Z504⟩,⟨Z1329,(R Z5395 u126 126),Z1329,Z1329⟩,⟨Z2122,Z6288,Z2122,Z2122⟩,⟨(R (R Z2996 u114 114) u121 121),Z7166,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z724,Z5053,Z724,Z724⟩,⟨(R u96 Z1445 96),(R Z5575 u126 126),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),(R (R Z6588 u35 35) u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3229,Z7341,Z3229,Z3229⟩⟩,⟨⟨Z1019,Z5141,Z1019,Z1019⟩,⟨(R u96 Z1604 96),Z5787,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2430 112),Z6823,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3589,Z7636,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z340,(R Z4766 u126 126),Z340,Z340⟩,⟨Z1196,Z5272,Z1196,Z1196⟩,⟨(R (R Z1973 u70 70) u101 101),(R (R (R Z6067 u35 35) u70 70) u99 99),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2796,(R Z7017 u70 70),Z2796,Z2796⟩⟩,⟨⟨Z542,Z4914,Z542,Z542⟩,⟨Z1352,(R Z5452 u126 126),Z1352,Z1352⟩,⟨Z2156,Z6410,Z2156,Z2156⟩,⟨(R u115 Z3034 115),Z7210,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z775,Z5072,Z775,Z775⟩,⟨(R u13 Z1486 13),(R Z5652 u126 126),(R u13 Z1486 13),(R u13 Z1486 13)⟩,⟨(R u112 Z2286 112),Z6676,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7377,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1042,Z5164,Z1042,Z1042⟩,⟨(R u96 Z1643 96),Z5825,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2465 48),(R (R Z6852 u35 35) u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3684,Z7672,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3831,(R (R Z7736 u35 35) u99 99),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1104,(R Z5188 u126 126),Z1104,Z1104⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5859,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z6906 u70 70),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩⟩,⟨⟨Z385,Z4805,Z385,Z385⟩,⟨(R u96 Z1242 96),Z5309,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),(R (R Z6136 u35 35) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2847,Z7091,Z2847,Z2847⟩⟩,⟨⟨Z606,Z4957,Z606,Z606⟩,⟨Z1390,Z5525,Z1390,Z1390⟩,⟨Z2183,Z6476,Z2183,Z2183⟩,⟨Z3101,(R (R Z7262 u35 35) u99 99),Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5102,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1531 32),Z5720,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R Z6726 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3432,(R (R Z7535 u35 35) u99 99),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z187,Z3880,(R (R Z7782 u35 35) u99 99),Z187⟩,⟨(R Z1145 u70 70),(R Z5220 u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1859,Z5980,Z1859,Z1859⟩,⟨(R u115 Z2659 115),(R (R (R Z6962 u35 35) u70 70) u99 99),(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z472,Z4851,Z472,Z472⟩,⟨(R (R Z1304 u81 81) u121 121),Z5368,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2074 112),Z6212,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,(R (R Z7141 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u13 Z678 13),Z5015,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨Z1412,Z5558,Z1412,Z1412⟩,⟨Z2228,Z6548,Z2228,Z2228⟩,⟨(R (R Z3157 u117 117) u121 121),Z7317,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z993,Z5124,Z993,Z993⟩,⟨(R u32 Z1576 32),(R Z5752 u126 126),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),Z6760,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3510,(R (R Z7599 u35 35) u99 99),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),(R Z4749 u126 126),Z7822,(R u3 Z307 3)⟩,⟨Z1178,(R Z5256 u126 126),Z1178,Z1178⟩,⟨(R u37 Z1928 37),(R Z6030 u70 70),(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z6996 u70 70),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z510 u66 66),Z4885,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1337,(R Z5401 u126 126),Z1337,Z1337⟩,⟨(R (R Z2135 u97 97) u121 121),Z6358,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3005,Z7174,Z3005,Z3005⟩⟩,⟨⟨(R u13 Z738 13),Z5059,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u96 Z1452 96),Z5583,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),(R (R Z6594 u35 35) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3236,Z7348,Z3236,Z3236⟩⟩,⟨⟨Z1027,(R Z5146 u126 126),Z1027,Z1027⟩,⟨(R u96 Z1608 96),(R Z5794 u126 126),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2434 112),(R (R Z6830 u35 35) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3617,Z7651,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4773,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1203 32),Z5280,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,(R Z6088 u70 70),Z1977,Z1977⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7021 u70 70),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z550,(R Z4919 u126 126),Z550,Z550⟩,⟨Z1356,Z5473,Z1356,Z1356⟩,⟨Z2162,(R (R Z6415 u35 35) u99 99),Z2162,Z2162⟩,⟨Z3044,Z7223,Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5077,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1501,Z5679,Z1501,Z1501⟩,⟨(R u37 Z2303 37),Z6688,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7381,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5168,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u96 Z1647 96),Z5829,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),Z6863,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3712,Z7696,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3860,(R (R Z7740 u35 35) u99 99),(R u3 Z146 3)⟩,⟨Z1119,Z5196,Z1119,Z1119⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5870,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z6912 u70 70),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨(R Z403 u70 70),Z4817,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1254,Z5330,Z1254,Z1254⟩,⟨(R u48 Z2045 48),Z6160,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2866,(R (R Z7109 u35 35) u99 99),Z2866,Z2866⟩⟩,⟨⟨Z617,Z4973,Z617,Z617⟩,⟨Z1399,Z5531,Z1399,Z1399⟩,⟨Z2187,(R (R Z6497 u35 35) u99 99),Z2187,Z2187⟩,⟨Z3108,Z7273,Z3108,Z3108⟩⟩,⟨⟨(R u3 Z942 3),Z5107,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u32 Z1535 32),Z5727,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),Z6737,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3437,Z7547,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3884,(R (R Z7786 u35 35) u99 99),(R (R Z191 u66 66) u67 67)⟩,⟨Z1149,Z5228,Z1149,Z1149⟩,⟨(R Z1866 u99 99),Z5992,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u115 Z2663 115),(R (R (R Z6973 u35 35) u70 70) u99 99),(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4862,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1309,Z5378,Z1309,Z1309⟩,⟨Z2084,(R (R Z6257 u35 35) u99 99),Z2084,Z2084⟩,⟨Z2965,Z7152,Z2965,Z2965⟩⟩,⟨⟨Z690,Z5030,Z690,Z690⟩,⟨(R u32 Z1424 32),Z5562,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2237 u99 99),(R (R Z6574 u35 35) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3179,Z7327,Z3179,Z3179⟩⟩,⟨⟨Z1002,Z5131,Z1002,Z1002⟩,⟨(R u32 Z1580 32),(R Z5766 u126 126),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2406 48),(R (R Z6770 u35 35) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3528,(R (R Z7603 u35 35) u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4754,Z7831,(R u3 Z318 3)⟩,⟨Z1186,Z5261,Z1186,Z1186⟩,⟨(R u37 Z1933 37),(R Z6050 u70 70),(R u37 Z1933 37),(R u37 Z1933 37)⟩,⟨Z2776,(R (R (R Z7002 u35 35) u70 70) u99 99),Z2776,Z2776⟩⟩,⟨⟨Z518,Z4893,Z518,Z518⟩,⟨Z1341,Z5407,Z1341,Z1341⟩,⟨Z2141,(R (R Z6366 u35 35) u99 99),Z2141,Z2141⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7181,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z742,Z5063,Z742,Z742⟩,⟨Z1463,Z5594,Z1463,Z1463⟩,⟨(R u112 Z2269 112),Z6632,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3251,Z7359,Z3251,Z3251⟩⟩,⟨⟨Z1031,Z5151,Z1031,Z1031⟩,⟨(R u32 Z1629 32),(R Z5809 u126 126),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2453,Z6841,Z2453,Z2453⟩,⟨Z3653,(R (R Z7656 u35 35) u99 99),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z353,Z4778,Z353,Z353⟩,⟨(R u32 Z1212 32),Z5288,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1997,(R Z6100 u70 70),Z1997,Z1997⟩,⟨(R u115 Z2819 115),Z7043,(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨(R Z562 u67 67),Z4927,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1360,Z5482,Z1360,Z1360⟩,⟨Z2167,Z6432,Z2167,Z2167⟩,⟨Z3054,Z7232,Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5082,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1510,(R Z5685 u126 126),Z1510,Z1510⟩,⟨(R u37 Z2312 37),Z6704,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3333,Z7389,Z3333,Z3333⟩⟩,⟨⟨Z1082,Z5174,Z1082,Z1082⟩,⟨(R u96 Z1651 96),(R Z5833 u126 126),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),Z6867,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3758,(R (R Z7701 u35 35) u99 99),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3864,Z7760,Z158⟩,⟨Z1126,Z5201,Z1126,Z1126⟩,⟨Z1834,Z5943,Z1834,Z1834⟩,⟨Z2645,(R Z6920 u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z440 65),(R Z4824 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z5338 u126 126),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2058 112),Z6180,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2878,Z7127,Z2878,Z2878⟩⟩,⟨⟨(R u13 Z634 13),Z4994,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨Z1403,Z5539,Z1403,Z1403⟩,⟨Z2193,Z6516,Z2193,Z2193⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7280,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z967,Z5111,Z967,Z967⟩,⟨(R u96 Z1556 96),Z5733,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),Z6744,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3455,(R (R Z7569 u35 35) u99 99),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z261,Z4734,(R (R Z7790 u35 35) u99 99),Z261⟩,⟨Z1161,Z5236,Z1161,Z1161⟩,⟨Z1870,Z6012,Z1870,Z1870⟩,⟨Z2673,(R Z6985 u70 70),Z2673,Z2673⟩⟩,⟨⟨Z495,Z4868,Z495,Z495⟩,⟨Z1315,Z5390,Z1315,Z1315⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6270,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7156,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z719 u70 70) u77 77),(R Z5045 u126 126),(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,⟨(R u32 Z1431 32),Z5566,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2241 u99 99),(R (R Z6580 u35 35) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3184,Z7336,Z3184,Z3184⟩⟩,⟨⟨Z1015,(R Z5136 u126 126),Z1015,Z1015⟩,⟨(R u96 Z1600 96),Z5775,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2410 48),Z6811,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3566,Z7615,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z329,Z4761,Z329,Z329⟩,⟨Z1190,Z5265,Z1190,Z1190⟩,⟨Z1962,(R Z6062 u70 70),Z1962,Z1962⟩,⟨(R (R (R Z2785 u114 114) u117 117) u126 126),(R (R (R Z7006 u35 35) u70 70) u99 99),(R (R (R Z2785 u114 114) u117 117) u126 126),(R (R (R Z2785 u114 114) u117 117) u126 126)⟩⟩,⟨⟨(R u3 Z530 3),Z4904,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨Z1348,Z5422,Z1348,Z1348⟩,⟨Z2146,Z6384,Z2146,Z2146⟩,⟨(R u115 Z3030 115),Z7187,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨(R Z771 u77 77),Z5068,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u13 Z1482 13),Z5624,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u112 Z2279 112),Z6660,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3260,(R (R Z7366 u35 35) u99 99),Z3260,Z3260⟩⟩,⟨⟨Z1038,Z5158,Z1038,Z1038⟩,⟨(R u32 Z1638 32),Z5817,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2460 48),Z6845,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3660,Z7667,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z359,Z4789,Z359,Z359⟩,⟨(R u32 Z1219 32),Z5294,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2024 u99 99) u101 101),Z6120,(R (R Z2024 u99 99) u101 101),(R (R Z2024 u99 99) u101 101)⟩,⟨Z2823,Z7048,Z2823,Z2823⟩⟩,⟨⟨Z567,(R Z4935 u126 126),Z567,Z567⟩,⟨Z1374,(R Z5497 u126 126),Z1374,Z1374⟩,⟨Z2171,Z6450,Z2171,Z2171⟩,⟨Z3077,Z7251,Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5088,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R Z1516 u77 77),Z5692,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2327,(R Z6715 u70 70),Z2327,Z2327⟩,⟨Z3340,Z7498,Z3340,Z3340⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5179,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u96 Z1655 96),Z5840,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),Z6880,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3762,Z7712,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3828,Z7727,(R u3 (R u1 Z90 1) 3)⟩,⟨Z1101,Z5184,Z1101,Z1101⟩,⟨Z1723,(R Z5852 u126 126),Z1723,Z1723⟩,⟨(R u112 Z2484 112),(R Z6895 u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z377,(R Z4797 u126 126),Z377,Z377⟩,⟨(R u96 Z1236 96),(R Z5305 u126 126),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2029 u99 99) u101 101),(R (R Z6133 u35 35) u99 99),(R (R Z2029 u99 99) u101 101),(R (R Z2029 u99 99) u101 101)⟩,⟨(R Z2837 u117 117),Z7061,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z595,Z4946,Z595,Z595⟩,⟨Z1385,Z5521,Z1385,Z1385⟩,⟨Z2179,(R (R Z6459 u35 35) u99 99),Z2179,Z2179⟩,⟨Z3093,(R (R Z7259 u35 35) u99 99),Z3093,Z3093⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5099,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1522 32),Z5706,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R (R Z6722 u35 35) u70 70) u99 99),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3395,(R (R Z7532 u35 35) u99 99),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z184,Z3877,(R (R Z7779 u35 35) u99 99),Z184⟩,⟨(R Z1142 u70 70),Z5211,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1856,Z5964,Z1856,Z1856⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6929 u70 70),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4847 u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1292,Z5359,Z1292,Z1292⟩,⟨(R u112 Z2070 112),(R (R Z6200 u35 35) u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2890,(R (R Z7138 u35 35) u99 99),Z2890,Z2890⟩⟩,⟨⟨Z671,Z5001,Z671,Z671⟩,⟨Z1409,(R Z5549 u126 126),Z1409,Z1409⟩,⟨(R Z2214 u35 35),(R (R Z6534 u35 35) u99 99),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R (R (R Z3153 u117 117) u121 121) u126 126),(R (R Z7311 u35 35) u99 99),(R (R (R Z3153 u117 117) u121 121) u126 126),(R (R (R Z3153 u117 117) u121 121) u126 126)⟩⟩,⟨⟨Z989,Z5119,Z989,Z989⟩,⟨(R u32 Z1573 32),Z5746,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),Z6754,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3465,(R (R Z7588 u35 35) u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4744,(R (R Z7795 u35 35) u99 99),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1169,Z5251,Z1169,Z1169⟩,⟨Z1924,Z6022,Z1924,Z1924⟩,⟨Z2749,(R (R (R Z6992 u35 35) u70 70) u99 99),Z2749,Z2749⟩⟩,⟨⟨(R Z506 u66 66),Z4879,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1333,Z5396,Z1333,Z1333⟩,⟨(R (R Z2130 u97 97) u121 121),Z6290,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R (R Z2997 u114 114) u121 121) u126 126),Z7167,(R (R (R Z2997 u114 114) u121 121) u126 126),(R (R (R Z2997 u114 114) u121 121) u126 126)⟩⟩,⟨⟨(R u13 Z735 13),Z5055,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u96 Z1446 96),Z5576,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),(R (R Z6590 u35 35) u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3233,Z7342,Z3233,Z3233⟩⟩,⟨⟨Z1021,Z5143,Z1021,Z1021⟩,⟨(R u96 Z1605 96),(R Z5788 u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2431 112),Z6827,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3614,(R (R Z7643 u35 35) u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z341,Z4767,Z341,Z341⟩,⟨Z1198,Z5273,Z1198,Z1198⟩,⟨(R (R Z1974 u70 70) u101 101),(R (R (R Z6068 u35 35) u70 70) u99 99),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2797,(R Z7018 u70 70),Z2797,Z2797⟩⟩,⟨⟨Z544,Z4915,Z544,Z544⟩,⟨Z1353,Z5453,Z1353,Z1353⟩,⟨Z2159,Z6412,Z2159,Z2159⟩,⟨Z3035,Z7214,Z3035,Z3035⟩⟩,⟨⟨Z777,Z5073,Z777,Z777⟩,⟨Z1488,Z5658,Z1488,Z1488⟩,⟨(R u112 Z2287 112),Z6680,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7378,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1044,Z5165,Z1044,Z1044⟩,⟨(R u96 Z1644 96),(R Z5826 u126 126),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),(R (R Z6853 u35 35) u99 99),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3707,(R (R Z7688 u35 35) u99 99),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3832,(R (R Z7737 u35 35) u99 99),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1105,Z5189,Z1105,Z1105⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z5862 u126 126),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z6907 u70 70),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨Z386,Z4808,Z386,Z386⟩,⟨(R u96 Z1244 96),(R Z5312 u126 126),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z6148,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2852,(R (R Z7098 u35 35) u99 99),Z2852,Z2852⟩⟩,⟨⟨Z612,Z4960,Z612,Z612⟩,⟨Z1394,Z5526,Z1394,Z1394⟩,⟨Z2184,Z6480,Z2184,Z2184⟩,⟨Z3103,(R (R Z7263 u35 35) u99 99),Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5103,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1532 32),Z5721,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R Z6728 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3433,(R (R Z7536 u35 35) u99 99),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3881,(R (R Z7783 u35 35) u99 99),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1146 u70 70),Z5223,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1860,Z5982,Z1860,Z1860⟩,⟨(R u115 Z2660 115),(R Z6964 u70 70),(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨Z478,Z4854,Z478,Z478⟩,⟨(R (R Z1305 u81 81) u121 121),Z5374,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2076 112),Z6216,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2958,(R (R Z7142 u35 35) u99 99),Z2958,Z2958⟩⟩,⟨⟨(R u13 Z679 13),Z5017,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u32 Z1418 32),Z5559,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2231,Z6552,Z2231,Z2231⟩,⟨Z3163,Z7320,Z3163,Z3163⟩⟩,⟨⟨Z995,Z5126,Z995,Z995⟩,⟨(R u32 Z1577 32),Z5760,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2403 48),Z6761,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3512,(R (R Z7600 u35 35) u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z308,Z4751,Z7824,Z308⟩,⟨Z1180,Z5258,Z1180,Z1180⟩,⟨(R u37 Z1930 37),(R Z6032 u70 70),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z6997 u70 70),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z511 u66 66),(R Z4887 u126 126),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1338,Z5402,Z1338,Z1338⟩,⟨Z2136,Z6362,Z2136,Z2136⟩,⟨Z3006,Z7176,Z3006,Z3006⟩⟩,⟨⟨(R u13 Z739 13),Z5060,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u96 Z1456 96),Z5585,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),(R (R Z6596 u35 35) u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3248,(R (R Z7353 u35 35) u99 99),Z3248,Z3248⟩⟩,⟨⟨Z1028,Z5147,Z1028,Z1028⟩,⟨Z1624,(R Z5800 u126 126),Z1624,Z1624⟩,⟨(R u112 Z2435 112),Z6832,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3618,(R (R Z7653 u35 35) u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4774,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1206 32),Z5284,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u37 Z1980 37),(R Z6092 u70 70),(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7035 u70 70),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z557,Z4921,Z557,Z557⟩,⟨Z1357,Z5476,Z1357,Z1357⟩,⟨Z2164,(R (R Z6416 u35 35) u99 99),Z2164,Z2164⟩,⟨(R u115 Z3045 115),Z7224,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5078,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1503,Z5681,Z1503,Z1503⟩,⟨(R u37 Z2306 37),Z6696,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7382,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1070,(R Z5170 u126 126),Z1070,Z1070⟩,⟨(R u96 Z1648 96),(R Z5830 u126 126),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),Z6864,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3713,(R (R Z7698 u35 35) u99 99),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),Z3861,Z7748,(R u3 Z148 3)⟩,⟨Z1121,Z5197,Z1121,Z1121⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z5871 u126 126),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z6914 u70 70),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨Z404,Z4818,Z404,Z404⟩,⟨Z1255,Z5331,Z1255,Z1255⟩,⟨(R u48 Z2047 48),Z6164,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2867,(R (R Z7119 u35 35) u99 99),Z2867,Z2867⟩⟩,⟨⟨(R u13 Z621 13),Z4975,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1400,Z5534,Z1400,Z1400⟩,⟨Z2188,(R (R Z6498 u35 35) u99 99),Z2188,Z2188⟩,⟨Z3109,Z7276,Z3109,Z3109⟩⟩,⟨⟨(R u3 Z944 3),Z5108,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1546 96),Z5728,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),Z6738,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3439,Z7548,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3885,(R (R Z7787 u35 35) u99 99),(R Z192 u67 67)⟩,⟨Z1152,Z5230,Z1152,Z1152⟩,⟨(R Z1867 u99 99),(R (R Z5994 u35 35) u99 99),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u115 Z2664 115),(R Z6975 u70 70),(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4863,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1311,(R Z5380 u126 126),Z1311,Z1311⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z6258 u35 35) u99 99),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7153,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z697,Z5032,Z697,Z697⟩,⟨(R u32 Z1425 32),Z5563,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2238,(R (R Z6575 u35 35) u99 99),Z2238,Z2238⟩,⟨Z3180,Z7332,Z3180,Z3180⟩⟩,⟨⟨Z1005,Z5132,Z1005,Z1005⟩,⟨(R u32 Z1581 32),Z5768,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2407 48),Z6772,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3533,(R (R Z7604 u35 35) u99 99),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4757,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1187,Z5262,Z1187,Z1187⟩,⟨(R u37 Z1934 37),(R Z6052 u70 70),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R (R (R Z2781 u114 114) u117 117) u126 126),(R (R (R Z7003 u35 35) u70 70) u99 99),(R (R (R Z2781 u114 114) u117 117) u126 126),(R (R (R Z2781 u114 114) u117 117) u126 126)⟩⟩,⟨⟨Z519,(R Z4899 u126 126),Z519,Z519⟩,⟨Z1342,(R Z5413 u126 126),Z1342,Z1342⟩,⟨Z2143,(R (R Z6367 u35 35) u99 99),Z2143,Z2143⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7182,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z749,Z5065,Z749,Z749⟩,⟨Z1466,(R Z5596 u126 126),Z1466,Z1466⟩,⟨(R u112 Z2273 112),Z6640,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3252,(R (R Z7363 u35 35) u99 99),Z3252,Z3252⟩⟩,⟨⟨Z1034,Z5152,Z1034,Z1034⟩,⟨(R u32 Z1630 32),Z5813,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2456 48),Z6842,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3654,(R (R Z7657 u35 35) u99 99),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z354,Z4779,Z354,Z354⟩,⟨(R u32 Z1215 32),Z5291,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2002 u35 35),Z6114,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u115 Z2820 115),(R (R Z7044 u35 35) u99 99),(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨(R Z563 u67 67),Z4929,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1362,Z5483,Z1362,Z1362⟩,⟨Z2168,Z6436,Z2168,Z2168⟩,⟨Z3060,Z7238,Z3060,Z3060⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5083,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1513 u77 77),Z5687,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u37 (R u13 Z2313 13) 37),Z6710,(R u37 (R u13 Z2313 13) 37),(R u37 (R u13 Z2313 13) 37)⟩,⟨Z3335,Z7391,Z3335,Z3335⟩⟩,⟨⟨(R Z1089 u81 81),(R Z5176 u126 126),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u96 Z1652 96),Z5834,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),Z6868,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3759,(R (R Z7702 u35 35) u99 99),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3873,Z7763,Z159⟩,⟨Z1128,Z5202,Z1128,Z1128⟩,⟨(R Z1839 u35 35),(R Z5954 u70 70),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2646,(R Z6922 u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z441 65),Z4830,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5339,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2061 112),Z6182,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2879,(R (R Z7128 u35 35) u99 99),Z2879,Z2879⟩⟩,⟨⟨(R (R u13 (R (R Z639 u5 5) u9 9) 13) u141 141),Z4995,(R (R u13 (R (R Z639 u5 5) u9 9) 13) u141 141),(R (R u13 (R (R Z639 u5 5) u9 9) 13) u141 141)⟩,⟨Z1405,(R Z5540 u126 126),Z1405,Z1405⟩,⟨Z2201,Z6524,Z2201,Z2201⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7284,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u115 Z969 115),(R Z5113 u126 126),(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u96 Z1557 96),Z5738,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),Z6746,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3456,Z7571,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z262,Z4737,(R (R Z7791 u35 35) u99 99),Z262⟩,⟨Z1163,Z5242,Z1163,Z1163⟩,⟨(R u37 Z1873 37),Z6014,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2674,(R Z6986 u70 70),Z2674,Z2674⟩⟩,⟨⟨Z497,Z4871,Z497,Z497⟩,⟨Z1316,Z5391,Z1316,Z1316⟩,⟨Z2110,Z6274,Z2110,Z2110⟩,⟨Z2988,Z7157,Z2988,Z2988⟩⟩,⟨⟨(R Z720 u77 77),Z5046,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u32 Z1432 32),Z5568,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,(R (R Z6582 u35 35) u99 99),Z2242,Z2242⟩,⟨Z3211,Z7337,Z3211,Z3211⟩⟩,⟨⟨Z1016,Z5137,Z1016,Z1016⟩,⟨(R u96 Z1601 96),(R Z5777 u126 126),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),Z6819,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3572,Z7627,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z330,Z4763,Z330,Z330⟩,⟨Z1191,(R Z5266 u126 126),Z1191,Z1191⟩,⟨Z1967,(R Z6064 u70 70),Z1967,Z1967⟩,⟨(R (R Z2786 u114 114) u126 126),(R (R (R Z7007 u35 35) u70 70) u99 99),(R (R Z2786 u114 114) u126 126),(R (R Z2786 u114 114) u126 126)⟩⟩,⟨⟨Z531,Z4906,Z531,Z531⟩,⟨Z1349,Z5425,Z1349,Z1349⟩,⟨Z2151,Z6402,Z2151,Z2151⟩,⟨Z3031,Z7202,Z3031,Z3031⟩⟩,⟨⟨(R Z772 u77 77),Z5069,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u13 Z1483 13),Z5625,(R u13 Z1483 13),(R u13 Z1483 13)⟩,⟨(R u112 Z2280 112),Z6664,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3261,(R (R Z7367 u35 35) u99 99),Z3261,Z3261⟩⟩,⟨⟨Z1039,Z5160,Z1039,Z1039⟩,⟨(R u32 Z1639 32),Z5819,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2461 48),(R (R Z6849 u35 35) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3672,Z7668,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z360,Z4791,Z360,Z360⟩,⟨(R u32 Z1221 32),Z5298,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2025 u99 99) u101 101),Z6122,(R (R Z2025 u99 99) u101 101),(R (R Z2025 u99 99) u101 101)⟩,⟨(R u115 Z2830 115),Z7049,(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨Z588,Z4936,Z588,Z588⟩,⟨Z1375,(R Z5501 u126 126),Z1375,Z1375⟩,⟨Z2172,Z6452,Z2172,Z2172⟩,⟨Z3078,Z7252,Z3078,Z3078⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5091,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1517 u77 77),Z5697,(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨Z2333,(R Z6718 u70 70),Z2333,Z2333⟩,⟨Z3343,(R (R Z7503 u35 35) u99 99),Z3343,Z3343⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5180,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u96 Z1656 96),(R Z5841 u126 126),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),(R Z6884 u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3763,Z7713,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35414 ok35414)
