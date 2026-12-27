import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s41775 : Store4 := (node (node (node (node (node (node (lf 17314627618) (lf 3440961) (lf 137448081276936) (lf 17314627618)) (node (lf 16174686381) (lf 837769590745808950) (lf 15972810856) (lf 16174686381)) (node (lf 131406606491847) (lf 6863008537417445982238) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826438094895) (lf 882794046778015752) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1252030385236410391) (lf 3211631) (lf 11945787406) (lf 1252030385236410391)) (node (lf 7010591510958326464662) (lf 1135026961187029059) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907539) (lf 9372026945722454507560) (lf 65427317907539) (lf 65427317907539)) (node (lf 1144050661371592886) (lf 97867339808788) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 86441664369572614550798358) (lf 981863889644052496) (lf 9076545764274534137878) (lf 86441664369572614550798358)) (node (lf 16980091037) (lf 7822338300747308433424) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356819) (lf 7896026217641687826484) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889967) (lf 801732003941990438) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 101716168335525) (lf 981871586225709086) (lf 9224263839749136498724) (lf 101716168335525)) (node (lf 116561924391109) (lf 9297915703657241051164) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810641) (lf 9298239987019668127816) (lf 1810641) (lf 1810641)) (node (lf 3473689) (lf 17248698450) (lf 3473689) (lf 3473689)))) (node (node (node (lf 109962438312073) (lf 3457353) (lf 801723200399654924) (lf 109962438312073)) (node (lf 1089973376620331187) (lf 918844280247222307) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436416017) (lf 7600959365160463040542) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991999184976) (lf 90170758299660) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 48929945346057) (lf 3252619) (lf 801723200399654932) (lf 48929945346057)) (node (lf 12416639157) (lf 6198790635077291409424) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 9297969755648862617644) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979451) (lf 88520752578582) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319065) (lf 810731500307120152) (lf 1107967979624923158) (lf 1319065)) (node (lf 12819292335) (lf 7600770210677578252312) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 9371846809433940754486) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 1157560355305472038) (lf 2105585) (lf 2105585))) (node (node (lf 12483674284) (lf 963862685005930536) (lf 8707745999584586399782) (lf 12483674284)) (node (lf 1646665) (lf 6863008536317934354460) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 9298122896727891165262) (lf 15369543845) (lf 15369543845)) (node (lf 3473695) (lf 1108000967859552338) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1216014783430770703) (lf 3391829) (lf 1062947375842476044) (lf 1216014783430770703)) (node (lf 103366442524850) (lf 1135019264605519907) (lf 103366442524850) (lf 103366442524850)) (node (lf 1522266157712302146) (lf 9372026940224896368670) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16309182643) (lf 10804690958) (lf 16309182643) (lf 16309182643))) (node (node (lf 50031738724379) (lf 3441021) (lf 891803990382395412) (lf 50031738724379)) (node (lf 11584834534455804051482) (lf 6346391609265000529936) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401685) (lf 9372080991117006307372) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663513306) (lf 90168610816026) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 125356406538405) (lf 774704900767768604) (lf 11945787418) (lf 125356406538405)) (node (lf 96718788214909369626001440) (lf 7896017195049270280216) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 8043681238323460374586) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 1071954578654478386) (lf 3514795) (lf 3514795))) (node (node (lf 1433647) (lf 1080958476085461027) (lf 107764085456946) (lf 1433647)) (node (lf 114912455614601) (lf 9371864809538799108124) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722712141) (lf 9372062998708729348180) (lf 62129722712141) (lf 62129722712141)) (node (lf 3424553) (lf 9126920200) (lf 3424553) (lf 3424553)))) (node (node (node (lf 114361021759633) (lf 3514795) (lf 738672804676943886) (lf 114361021759633)) (node (lf 93696104730988573316399126) (lf 1080980466318344259) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5704818709) (lf 9150422822457658785832) (lf 5704818709) (lf 5704818709)) (node (lf 1684415537923153974) (lf 115459526115342) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 85837127663781805736230924) (lf 756683904920084496) (lf 15838576660) (lf 85837127663781805736230924)) (node (lf 8389107771) (lf 7895981161854204739600) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 7896134300734210031662) (lf 14564368537) (lf 14564368537)) (node (lf 139104127525053) (lf 747687700647411745) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 22542605918217) (lf 1134992876326379548) (lf 91270471270436) (lf 22542605918217)) (node (lf 9445588753034933305504) (lf 6862900449926877265948) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 9298140900131284402234) (lf 17114587295) (lf 17114587295)) (node (lf 3440913) (lf 13288874054) (lf 3440913) (lf 3440913))) (node (node (lf 1450033) (lf 1135002771931029550) (lf 135253084520516) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 6641602572536254922782) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590605) (lf 9372081028500401651824) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309875) (lf 6567788562548890320904) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 40134926016521) (lf 3547567) (lf 1107960283043528712) (lf 40134926016521)) (node (lf 8855234388183685070992) (lf 981884780365135907) (lf 135255768875116) (lf 8855234388183685070992)) (node (lf 130856783577295) (lf 8855256897381701435422) (lf 130856783577295) (lf 130856783577295)) (node (lf 140203907735759) (lf 945844441561317384) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 100615985504407) (lf 3375473) (lf 1107983372787269646) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 1135039055815114787) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65427317907479) (lf 6641611587432091074604) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121147481) (lf 108862456250388) (lf 8121147481) (lf 8121147481))) (node (node (lf 104464343359638) (lf 1116971880478433296) (lf 8781451902290172985366) (lf 104464343359638)) (node (lf 4228341791) (lf 5829873772398985314328) (lf 4228341791) (lf 4228341791)) (node (lf 137453853442267) (lf 7822338320538517733428) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445881521099734106302) (lf 891803996489564198) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 97318121808009) (lf 1116979577060089886) (lf 130852890460196) (lf 97318121808009)) (node (lf 1630279) (lf 8043555121041219354652) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 9372081006510169096264) (lf 2105561) (lf 2105561)) (node (lf 3244315) (lf 17248911468) (lf 3244315) (lf 3244315)))) (node (node (node (lf 42334217707533) (lf 3391821) (lf 11006148620) (lf 42334217707533)) (node (lf 1482805) (lf 1080973869248479299) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 7896134291938117009438) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107217) (lf 107760797122572) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84628054144109948558278664) (lf 3408249) (lf 90162369609748) (lf 84628054144109948558278664)) (node (lf 12416622761) (lf 9371630615761105649680) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 8043618180232095678508) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243630683) (lf 1157516373765963798) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 417827) (lf 927825091357073432) (lf 1062939679260966938) (lf 417827)) (node (lf 17114325167) (lf 6641584554839210524696) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 9150512902146787754038) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 1157532868319674418) (lf 3219847) (lf 3219847))) (node (node (lf 11068316686594672459788) (lf 1116985074618007587) (lf 891803992664358950) (lf 11068316686594672459788)) (node (lf 48933166964745) (lf 7527109337371195686940) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129453998121) (lf 9298140911126400680014) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195173) (lf 141303082745960) (lf 3195173) (lf 3195173)))) (node (node (node (lf 44531361898509) (lf 3539287) (lf 14093533196) (lf 44531361898509)) (node (lf 1499191) (lf 954876376337989667) (lf 1499191) (lf 1499191)) (node (lf 133605361361107) (lf 6715425583125804515368) (lf 133605361361107) (lf 133605361361107)) (node (lf 8120868917) (lf 90170758299662) (lf 8120868917) (lf 8120868917))) (node (node (lf 1270064576834273307) (lf 3359103) (lf 1062940778772611092) (lf 1270064576834273307)) (node (lf 12685107379) (lf 7895918111459421437968) (lf 12685107379) (lf 12685107379)) (node (lf 5973385289) (lf 7822239238048180518958) (lf 5973385289) (lf 5973385289)) (node (lf 1144052310303523002) (lf 141299189956634) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10846928735012546469922) (lf 837755297094647836) (lf 13153894426) (lf 10846928735012546469922)) (node (lf 1564833) (lf 8855256894083166552088) (lf 1564833) (lf 1564833)) (node (lf 8523604047) (lf 9371846811632964010042) (lf 8523604047) (lf 8523604047)) (node (lf 3227913) (lf 891820489163980868) (lf 3227913) (lf 3227913))) (node (node (lf 11142112670088899641358) (lf 1135001672419401772) (lf 129754318340146) (lf 11142112670088899641358)) (node (lf 972891882211819716) (lf 8855419025868775440412) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 68727060930637) (lf 9371927891819419615318) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391789) (lf 801715503818244104) (lf 3391789) (lf 3391789)))) (node (node (node (lf 46731190542357) (lf 3228003) (lf 97859890528270) (lf 46731190542357)) (node (lf 101717107859607) (lf 1135023662652096579) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573217476) (lf 9371846801737359360040) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775538391) (lf 141303216979982) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 120958896832669) (lf 783705503086960656) (lf 130849266532372) (lf 120958896832669)) (node (lf 4094009373) (lf 6715398548333900709904) (lf 4094009373) (lf 4094009373)) (node (lf 9150562459341049888920) (lf 9298086850338686091310) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445872513899808129212) (lf 891802896977936420) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31338833174537) (lf 783713199668355102) (lf 9076545771971115532324) (lf 31338833174537)) (node (lf 1613893) (lf 7822131141761518780444) (lf 1613893) (lf 1613893)) (node (lf 1056863) (lf 9372026955618059157562) (lf 1056863) (lf 1056863)) (node (lf 3178773) (lf 1157540566243360838) (lf 3178773) (lf 3178773))) (node (node (lf 3288703017) (lf 900818886352986164) (lf 129755660517446) (lf 3288703017)) (node (lf 120960239378628) (lf 6715398556030482104350) (lf 120960239378628) (lf 120960239378628)) (node (lf 1135039063399366828) (lf 17247830049) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3408183) (lf 801715507442368520) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1188989886728962057) (lf 3293509) (lf 97859890429964) (lf 1188989886728962057)) (node (lf 1378131176279400482) (lf 1144014369366499382) (lf 137455463252086) (lf 1378131176279400482)) (node (lf 5436465229) (lf 7600896314765679738910) (lf 5436465229) (lf 5436465229)) (node (lf 139654084813006) (lf 1157554855733985288) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 100066162573463) (lf 3539313) (lf 14093533198) (lf 100066162573463)) (node (lf 3825655849) (lf 1135043453861691427) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151126) (lf 7379508371979579588652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445145505848) (lf 115459526115348) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 999903581619609750) (lf 1143993478645309456) (lf 108861718052886) (lf 999903581619609750)) (node (lf 8523341879) (lf 6862891440528599253016) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 9150539922645040398388) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 11141128230) (lf 2105473) (lf 2105473))) (node (node (lf 792726454291169416) (lf 1144001175226966046) (lf 9076743930354720194596) (lf 792726454291169416)) (node (lf 1468220762355195970) (lf 7600842270470639566876) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9445732885817342951584) (lf 9298239989218691383372) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391773) (lf 16778215457) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1207006484530069517) (lf 3359055) (lf 882796790993436684) (lf 1207006484530069517)) (node (lf 3825639461) (lf 1135017065582231619) (lf 3825639461) (lf 3825639461)) (node (lf 14027432081) (lf 9371873817837565493278) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107209818288) (lf 115459526115340) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 119307280507017) (lf 3506553) (lf 891802890870751252) (lf 119307280507017)) (node (lf 16711622825) (lf 6641530507245635469328) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 8855337969871575646252) (lf 135804116066455) (lf 135804116066455)) (node (lf 13946306041455445885018) (lf 17248206870) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1315079681179164706) (lf 981868287690825752) (lf 801731996492808218) (lf 1315079681179164706)) (node (lf 516153) (lf 7895963151853741735960) (lf 516153) (lf 516153)) (node (lf 14832803997) (lf 8855401025763917086774) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 11946696754) (lf 3285391) (lf 3285391))) (node (node (lf 11879686309) (lf 1144006672785104936) (lf 129753513033766) (lf 11879686309)) (node (lf 57730333745161) (lf 8043618171436002656284) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621357445551554600) (lf 9372026966613175435342) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3326245) (lf 1157560360003092588) (lf 3326245) (lf 3326245)))) (node (node (node (lf 44533509398537) (lf 3490139) (lf 16509747212) (lf 44533509398537)) (node (lf 65425170161715) (lf 1080977167783411747) (lf 65425170161715) (lf 65425170161715)) (node (lf 133055538430163) (lf 7379517376979811090472) (lf 133055538430163) (lf 133055538430163)) (node (lf 204517216518196) (lf 97867339808782) (lf 204517216518196) (lf 204517216518196))) (node (node (lf 51129237069845) (lf 3506559) (lf 11945787412) (lf 51129237069845)) (node (lf 138001528610995) (lf 7822176171160722800656) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973286937) (lf 9297978763947629002798) (lf 5973286937) (lf 5973286937)) (node (lf 8389615677) (lf 1318938) (lf 8389615677) (lf 8389615677))) (node (node (lf 100617059377319) (lf 927827290380328988) (lf 15838576666) (lf 100617059377319)) (node (lf 1548449) (lf 8855401009271242670104) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 9298086856935755857978) (lf 14967070927) (lf 14967070927)) (node (lf 3195149) (lf 17248583748) (lf 3195149) (lf 3195149))) (node (node (lf 11879702695) (lf 918829986596020270) (lf 945853785262669874) (lf 11879702695)) (node (lf 972891882211819656) (lf 9372026939125384740892) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13429788193594314407980) (lf 9372081014206750490710) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359023) (lf 82472499068936) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1243039678521868309) (lf 3178857) (lf 11006148622) (lf 1243039678521868309)) (node (lf 105015642841239) (lf 1135024762163740707) (lf 105015642841239) (lf 105015642841239)) (node (lf 120960574963908) (lf 7896134297435675148328) (lf 120960574963908) (lf 120960574963908)) (node (lf 136905775308983) (lf 141304022384654) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 34636696870935) (lf 837748700024881168) (lf 6125057705276382412822) (lf 34636696870935)) (node (lf 12685107373) (lf 7379517363785671557136) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 8855419035764380090414) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827243728991) (lf 1157540563961659428) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 31338833158153) (lf 837756396002107422) (lf 9076599815166644076580) (lf 31338833158153)) (node (lf 1459208065542299714) (lf 9150296715071022415900) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1056849) (lf 9371864833728054919240) (lf 1056849) (lf 1056849)) (node (lf 3326229) (lf 1071965573770756166) (lf 3326229) (lf 3326229))) (node (node (lf 7583703081) (lf 963869282075697204) (lf 8707809067571555745862) (lf 7583703081)) (node (lf 1062970472298815684) (lf 7895990176750040891422) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1957999) (lf 88519812956168) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 9224173752363426136072) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 110512261243017) (lf 3260743) (lf 97859890479116) (lf 110512261243017)) (node (lf 133602945179827) (lf 1080966172667043898) (lf 1108016358136594536) (lf 133602945179827)) (node (lf 5436448841) (lf 8855274911780210950174) (lf 5436448841) (lf 5436448841)) (node (lf 139654017433774) (lf 10804690956) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 117659959279767) (lf 3309941) (lf 16509747214) (lf 117659959279767)) (node (lf 3825639449) (lf 1144052852273938467) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 7896017206044386557996) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754200232120) (lf 129753177489428) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 270361) (lf 711652306357305368) (lf 130851950936086) (lf 270361)) (node (lf 12819325111) (lf 6420178589958019465240) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 9372062981116543303732) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 91270270484518) (lf 1056881) (lf 1056881))) (node (node (lf 12550791341) (lf 900812289283219496) (lf 8707664934791293583398) (lf 12550791341)) (node (lf 117661570236615) (lf 6862999529118679597084) (lf 117661570236615) (lf 117661570236615)) (node (lf 1990885) (lf 9372081008709192351820) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 115459526295634) (lf 3522845) (lf 3522845)))) (node (node (node (lf 43433863553039) (lf 3195219) (lf 1107976775717404684) (lf 43433863553039)) (node (lf 101716973740197) (lf 1080976068271767587) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 8855419026968287068190) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 141303082745868) (lf 16577880275) (lf 16577880275))) (node (node (lf 7969822190145161576584) (lf 3277179) (lf 1062939679260966932) (lf 7969822190145161576584)) (node (lf 67624059232283) (lf 7822122127965194256400) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076770979996205891734) (lf 9150539918246993887276) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067229371) (lf 1157560354231730198) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 125906229502117) (lf 1134990677303123992) (lf 91266444738586) (lf 125906229502117)) (node (lf 499761) (lf 7822194189957278826520) (lf 499761) (lf 499761)) (node (lf 1826911) (lf 9298239977124063477814) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 1157540564901183538) (lf 3350935) (lf 3350935))) (node (node (lf 15906349229) (lf 918828887084392492) (lf 945847188192903206) (lf 15906349229)) (node (lf 99135754527527676485861384) (lf 9371783744745506291740) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8255299691) (lf 9150566961834990714964) (lf 8255299691) (lf 8255299691)) (node (lf 3260711) (lf 1157562559160598638) (lf 3260711) (lf 3260711)))) (node (node (node (lf 82209907429036952849055752) (lf 3408225) (lf 1126015363751493644) (lf 82209907429036952849055752)) (node (lf 65424633159703) (lf 1135020364117164099) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 9371765736944066543656) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827109511223) (lf 270350) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 51131384569877) (lf 702640709056036880) (lf 1107993268392067092) (lf 51131384569877)) (node (lf 1548349) (lf 6862963493724590800912) (lf 1548349) (lf 1548349)) (node (lf 16711885015) (lf 9371783754641110941742) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 141301337702426) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12215189671) (lf 1080949679992365084) (lf 1062964968028782618) (lf 12215189671)) (node (lf 2105529) (lf 6346391615862070296604) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 9298122885732774887482) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 141300398358596) (lf 3244303) (lf 3244303))) (node (node (lf 16040452263) (lf 963865983540813870) (lf 115461874925636) (lf 16040452263)) (node (lf 59929625468941) (lf 6862945487022662680606) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507057823917) (lf 9372063002007264231514) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506479) (lf 6567779555349635563528) (lf 3506479) (lf 3506479)))) (node (node (node (lf 30238650343447) (lf 3342697) (lf 11140382734) (lf 30238650343447)) (node (lf 135801968418967) (lf 1080983764853276707) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254355) (lf 9298140890235679752232) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204310192311) (lf 90170758299668) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 52231030431771) (lf 927820693310562320) (lf 8781388851895389683734) (lf 52231030431771)) (node (lf 12685058205) (lf 7527172381168909221904) (lf 12685058205) (lf 12685058205)) (node (lf 12765570287955625000986) (lf 9372026949020989390894) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 115457138711704186634747966) (lf 1071946882073083940) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 89464347826477860678582308) (lf 954849988058570782) (lf 9224254832549881741348) (lf 89464347826477860678582308)) (node (lf 125907840344261) (lf 6715371533333206204444) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827025) (lf 9150548940839411433544) (lf 1827025) (lf 1827025)) (node (lf 3326231) (lf 1157562556476244038) (lf 3326231) (lf 3326231))) (node (node (lf 11879702673) (lf 1116991671687995444) (lf 130855977467986) (lf 11879702673)) (node (lf 12322920488879407095878) (lf 7822230222052832739358) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 69826572574799) (lf 88519813054472) (lf 69826572574799) (lf 69826572574799)) (node (lf 3522875) (lf 9127657480) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 1122313) (lf 3473729) (lf 945830695518486536) (lf 1122313)) (node (lf 11879653521) (lf 900819985864613942) (lf 16509747304) (lf 11879653521)) (node (lf 1071978771065200838) (lf 7527091324072197799966) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 13503584177088541573166) (lf 891801246032773128) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1252047977422454807) (lf 3244399) (lf 97863514603534) (lf 1252047977422454807)) (node (lf 9076653869361651925158) (lf 1144034160575987747) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 9298275998224501112872) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050111280234678) (lf 141299189956628) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 86441664369572614550798350) (lf 981863889644314640) (lf 97866601611286) (lf 86441664369572614550798350)) (node (lf 9298010295745849426076) (lf 9371864802941729341456) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1126021967399051474) (lf 9371765743541136310324) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204578824383) (lf 1157522971909570598) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 92919941079177) (lf 1080950779503992862) (lf 115459727441956) (lf 92919941079177)) (node (lf 125358017413317) (lf 6641602571436743295004) (lf 125358017413317) (lf 125358017413317)) (node (lf 2105565) (lf 9372026963314640552008) (lf 2105565) (lf 2105565)) (node (lf 3490073) (lf 852001) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900812294652559497) (lf 3490121) (lf 10066509836) (lf 900812294652559497)) (node (lf 133053122248883) (lf 954873077803057219) (lf 133053122248883) (lf 133053122248883)) (node (lf 7583965201) (lf 8043681222930297585694) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991998988336) (lf 141298250317836) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 31337759285257) (lf 3277175) (lf 882787994900283412) (lf 31337759285257)) (node (lf 12416639145) (lf 6862873421732043227152) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 9371756731943835041836) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732002907) (lf 738678859641421846) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1319057) (lf 837753098071392280) (lf 1125982378402840598) (lf 1319057)) (node (lf 12819292319) (lf 7895918115857467949080) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 9371864823832450269238) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 1125991177113255974) (lf 3162371) (lf 3162371))) (node (node (lf 1417261) (lf 981877083783626787) (lf 9224254833649393369126) (lf 1417261)) (node (lf 57729259987013) (lf 8043600157037493141532) (lf 57729259987013) (lf 57729259987013)) (node (lf 129757741613220) (lf 9371909873022863589454) (lf 129757741613220) (lf 129757741613220)) (node (lf 3490079) (lf 1157560358258262098) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187857) (lf 3359063) (lf 1071954575231434764) (lf 1187857)) (node (lf 101167217918116) (lf 1135019264605519939) (lf 101167217918116) (lf 101167217918116)) (node (lf 1522266157846519874) (lf 9372080983420424912926) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1126035163082014898) (lf 17247141902) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 50031738740763) (lf 3473789) (lf 11140382740) (lf 50031738740763)) (node (lf 11585104751533025091634) (lf 6862900443329807499280) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973401673) (lf 9371756733043346669614) (lf 5973401673) (lf 5973401673)) (node (lf 1144052860663513274) (lf 91270269943834) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 125356406571173) (lf 783712101566103580) (lf 97863514603546) (lf 125356406571173)) (node (lf 1564861) (lf 8855247886883911794712) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 8855337977568157040698) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 1107983375673507890) (lf 3547567) (lf 3547567))) (node (node (lf 26941189316623) (lf 1080958476085649452) (lf 108863597101106) (lf 26941189316623)) (node (lf 119310502125705) (lf 8043708243428550230044) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792478797) (lf 9372081013107238862932) (lf 68726792478797) (lf 68726792478797)) (node (lf 3457321) (lf 1107960283042791432) (lf 3457321) (lf 3457321)))) (node (node (node (lf 936845490254913672) (lf 3539297) (lf 801723200399654926) (lf 936845490254913672)) (node (lf 101717107957927) (lf 1117009263874179107) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 9297996775047603634216) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1684412239320891446) (lf 10805379086) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 12617777309) (lf 756683906732064784) (lf 15972810772) (lf 12617777309)) (node (lf 4094074925) (lf 8043555114444149587984) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 8043708253324154880046) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606910172) (lf 747687708901818404) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 57727112241189) (lf 1144000075715076124) (lf 747687705076613156) (lf 57727112241189)) (node (lf 565315) (lf 7379409283991684235292) (lf 565315) (lf 565315)) (node (lf 778333) (lf 9371927876426256826426) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 13288611910) (lf 3457297) (lf 3457297))) (node (node (lf 3288719401) (lf 1144009971319816227) (lf 137452107808836) (lf 3288719401)) (node (lf 130306155323589) (lf 6862963501421172195358) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 9372081032898448162936) (lf 139104127590573) (lf 139104127590573)) (node (lf 3326259) (lf 91268592222216) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 40134926082057) (lf 3178821) (lf 1125974681821446152) (lf 40134926082057)) (node (lf 1466419) (lf 1080963973643788342) (lf 137454792163436) (lf 1466419)) (node (lf 1071978771065200838) (lf 9150404802561591132190) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 140203907735727) (lf 88519813693448) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118208171548823) (lf 3457393) (lf 1125997771565187086) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 1135039055815114819) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 7527055302971760164908) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147449) (lf 270356) (lf 8121147449) (lf 8121147449))) (node (node (lf 122056529404054) (lf 1116971880478695440) (lf 107762206408726) (lf 122056529404054)) (node (lf 8523341883) (lf 6198808653873847435288) (lf 8523341883) (lf 8523341883)) (node (lf 137453719216338) (lf 8855355988668131672116) (lf 137453719216338) (lf 137453719216338)) (node (lf 9445881521099733975230) (lf 1157533967026012198) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101716168319113) (lf 1134993975837745182) (lf 135250937036836) (lf 101716168319113)) (node (lf 47834058006599) (lf 9297933718055750565916) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777825) (lf 9150539935839179931724) (lf 1777825) (lf 1777825)) (node (lf 3277083) (lf 15973228654) (lf 3277083) (lf 3277083)))) (node (node (node (lf 42334217805837) (lf 3457357) (lf 1062939679260966924) (lf 42334217805837)) (node (lf 29140480991253) (lf 1117002666804314147) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448465) (lf 8043708244528061857822) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107185) (lf 108862456250380) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84628054252200188107210772) (lf 3424633) (lf 213012) (lf 84628054252200188107210772)) (node (lf 12416622745) (lf 5829873768000938803216) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 8855274919476792344620) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827243630651) (lf 1157522970835828758) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1351717) (lf 954846689523949592) (lf 1071946878649925658) (lf 1351717)) (node (lf 17114325151) (lf 6715371531134182948888) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 9371873831031705026614) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 891810593559330866) (lf 3227907) (lf 3227907))) (node (node (lf 11068532865974057410596) (lf 1116985074618228776) (lf 9076689888258703278118) (lf 11068532865974057410596)) (node (lf 57729259986953) (lf 7600896313666168111132) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 9371927887421373104206) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227941) (lf 141303753916520) (lf 3227941) (lf 3227941)))) (node (node (node (lf 26939175854089) (lf 3359067) (lf 851980) (lf 26939175854089)) (node (lf 31339772796967) (lf 963883575726948387) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089990970954121427) (lf 7822230227550390878248) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8389304373) (lf 91270269943822) (lf 8389304373) (lf 8389304373))) (node (node (lf 1270064576834289691) (lf 3383707) (lf 1107976775717404692) (lf 1270064576834289691)) (node (lf 138001394393267) (lf 8043492064049366286352) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901717) (lf 7896026214343152943150) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 108862456250394) (lf 2072701) (lf 2072701))) (node (node (lf 1324083581899038754) (lf 900805692213452828) (lf 13288128538) (lf 1324083581899038754)) (node (lf 2105535) (lf 8043618169236979400728) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 8043699252721969889338) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 13153894433) (lf 3293449) (lf 3293449))) (node (node (lf 11142328850567662002214) (lf 1144008871808172067) (lf 130853829984306) (lf 11142328850567662002214)) (node (lf 7969930299079227113608) (lf 9150566931048665137180) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930605) (lf 9372026971011221946454) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457325) (lf 9126969352) (lf 3457325) (lf 3457325)))) (node (node (node (lf 46732801155093) (lf 3260771) (lf 213006) (lf 46732801155093)) (node (lf 135802102669479) (lf 981902372551442467) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679573217476) (lf 8855355982071061905448) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775538359) (lf 135250735710222) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 120958896832669) (lf 783705504496336912) (lf 135247849914388) (lf 120958896832669)) (node (lf 8389107757) (lf 7379481334988652527632) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 9371900848231422787630) (lf 1794139) (lf 1794139)) (node (lf 1153060608667254972) (lf 11007172644) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 57728185999399) (lf 783713201077731358) (lf 9224119724561060380708) (lf 57728185999399)) (node (lf 46734412161093) (lf 7895918118056491204636) (lf 46734412161093) (lf 46734412161093)) (node (lf 761945) (lf 9298276008120105762874) (lf 761945) (lf 761945)) (node (lf 3195157) (lf 108862456528966) (lf 3195157) (lf 3195157))) (node (node (lf 3288702993) (lf 918833285130780707) (lf 130855172161606) (lf 3288702993)) (node (lf 129756332400836) (lf 6862972508620426952734) (lf 129756332400836) (lf 129756332400836)) (node (lf 1080994217999302828) (lf 137449759055994) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3424567) (lf 8707664918298619166728) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 92919001391241) (lf 3342661) (lf 114700) (lf 92919001391241)) (node (lf 1378133375302656034) (lf 918836583665713187) (lf 1062964968028962898) (lf 1378133375302656034)) (node (lf 5436465225) (lf 7822257243650597011486) (lf 5436465225) (lf 5436465225)) (node (lf 139654084812974) (lf 1071945231127920648) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 117658348617879) (lf 3178869) (lf 851982) (lf 117658348617879)) (node (lf 3825655833) (lf 1135043453861691459) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215052822) (lf 7527082324569524437036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754200477912) (lf 141301337702420) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1318945) (lf 1143993478645571600) (lf 115458787917846) (lf 1318945)) (node (lf 4228243487) (lf 7379400274593406222360) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 9150548929844295155764) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 17248337958) (lf 1056895) (lf 1056895))) (node (node (lf 828755251310133384) (lf 774711499381112872) (lf 9076870031144286797860) (lf 828755251310133384)) (node (lf 1468220762757849154) (lf 8043564128240474112028) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 876611) (lf 9372026965513663807564) (lf 876611) (lf 876611)) (node (lf 3440925) (lf 16778535034) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1207006484530167821) (lf 3457359) (lf 891803990382395404) (lf 1207006484530167821)) (node (lf 4094074917) (lf 1144024264971190339) (lf 4094074917) (lf 4094074917)) (node (lf 16174948553) (lf 8043735266125826129950) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011731607728) (lf 141301337702412) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 828750302635278472) (lf 3187075) (lf 11006148628) (lf 828750302635278472)) (node (lf 16711622809) (lf 6862891436130552741904) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 9150485875051465343020) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13946297033705294348346) (lf 1157540563022135318) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1315079681447600162) (lf 1080947480969109528) (lf 882796790993436698) (lf 1315079681447600162)) (node (lf 516145) (lf 8043537104443686584344) (lf 516145) (lf 516145)) (node (lf 16980353229) (lf 9150548930943806783542) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 11946434610) (lf 3293443) (lf 3293443))) (node (node (lf 15906250925) (lf 810742495423397932) (lf 130853024677926) (lf 15906250925)) (node (lf 99135754527527676485877828) (lf 8855274910680699322396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621361843598065704) (lf 9372062995410194464846) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3162407) (lf 1126029660020228204) (lf 3162407) (lf 3162407)))) (node (node (node (lf 82208726765350394861289480) (lf 3539291) (lf 16778215436) (lf 82208726765350394861289480)) (node (lf 30239992635415) (lf 1080977167783411779) (lf 30239992635415) (lf 30239992635415)) (node (lf 133055538446547) (lf 7600878305864728363048) (lf 133055538446547) (lf 133055538446547)) (node (lf 204517484953652) (lf 141299189956622) (lf 204517484953652) (lf 204517484953652))) (node (node (lf 33537051025421) (lf 3539327) (lf 97863514603540) (lf 33537051025421)) (node (lf 16845889723) (lf 8043537100045640073232) (lf 16845889723) (lf 16845889723)) (node (lf 8120901657) (lf 9371765740242601426990) (lf 8120901657) (lf 8120901657)) (node (lf 68727732019261) (lf 1056794) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 100067236446375) (lf 954848888546943004) (lf 15972810778) (lf 100067236446375)) (node (lf 2105533) (lf 9372026936926361485336) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 9371873833230728282170) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 945863684692525124) (lf 3244301) (lf 3244301))) (node (node (lf 16040468655) (lf 927837185984806947) (lf 8707809056576439468082) (lf 16040468655)) (node (lf 972891882211803272) (lf 9372080982320913285148) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13429734148749316948012) (lf 9298239996915272777818) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3408175) (lf 801715503818293256) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1243039680132481045) (lf 3211625) (lf 945846087204503566) (lf 1243039680132481045)) (node (lf 135802505322675) (lf 1135024762163740739) (lf 135802505322675) (lf 135802505322675)) (node (lf 120960776315076) (lf 8855364989270316662824) (lf 120960776315076) (lf 120960776315076)) (node (lf 140204310421719) (lf 88520752545812) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 52228882915351) (lf 918813493921341456) (lf 7305649325995941199894) (lf 52228882915351)) (node (lf 12685107357) (lf 7896026197850478526480) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195803) (lf 9150566940944269787182) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243663455) (lf 90170758856740) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 57727112224777) (lf 837756396606275614) (lf 107763145932836) (lf 57727112224777)) (node (lf 1459212463588810818) (lf 9297870667660967264284) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 106390194915959185433296928) (lf 8855365006862502707272) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162391) (lf 1157555959406379078) (lf 3162391) (lf 3162391))) (node (node (lf 7583703057) (lf 981883680853491747) (lf 9224317901636362715206) (lf 7583703057)) (node (lf 1695823) (lf 8043564129339985739806) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 88519813005320) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391803) (lf 107761266884616) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 92369178460297) (lf 3293511) (lf 107756703088652) (lf 92369178460297)) (node (lf 133603213615283) (lf 1116994970222878778) (lf 1126035154961088616) (lf 133603213615283)) (node (lf 7583965261) (lf 9150422816960100646942) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 17247141900) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 3342709) (lf 16778215438) (lf 1253401)) (node (lf 3825541145) (lf 1144052852273938499) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 8043591158634331406380) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 135250735710228) (lf 2056315) (lf 2056315))) (node (node (lf 270353) (lf 711652308504789016) (lf 135249997512726) (lf 270353)) (node (lf 12819325103) (lf 6641539518842936737816) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 9372080995515052818484) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 141298385092646) (lf 2105599) (lf 2105599))) (node (node (lf 1433773) (lf 918826688061136936) (lf 7305793449980110340134) (lf 1433773)) (node (lf 13826064583) (lf 7822230220953321111580) (lf 13826064583) (lf 13826064583)) (node (lf 1982692) (lf 8043744299713359953998) (lf 1982692) (lf 1982692)) (node (lf 3359007) (lf 141301337882706) (lf 3359007) (lf 3359007)))) (node (node (node (lf 43433863667727) (lf 3277139) (lf 1125991174495322124) (lf 43433863667727)) (node (lf 103915996995749) (lf 1080976068271767619) (lf 103915996995749) (lf 103915996995749)) (node (lf 50033618231379) (lf 9150566932148176764958) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 135250735710220) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878685320454280) (lf 3375485) (lf 1125990074983677972) (lf 972878685320454280)) (node (lf 34638576115739) (lf 8043483056850111528976) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061472918) (lf 9298113870836938735660) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067032763) (lf 1125988427595989014) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 98967590600869) (lf 1143997876692082712) (lf 1062940778772611098) (lf 98967590600869)) (node (lf 466993) (lf 7600842268271616311320) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 9372026953419035902006) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 97867340251186) (lf 3416479) (lf 3416479))) (node (node (lf 130304007577765) (lf 927836086473162787) (lf 9076743931454231822374) (lf 130304007577765)) (node (lf 114912455614661) (lf 8043681221830785957916) (lf 114912455614661) (lf 114912455614661)) (node (lf 1630370142700273771) (lf 9298239993616737894484) (lf 1630370142700273771) (lf 1630370142700273771)) (node (lf 3309863) (lf 1157562559697469558) (lf 3309863) (lf 3309863)))) (node (node (node (lf 114910844559497) (lf 3440993) (lf 135247849914380) (lf 114910844559497)) (node (lf 93694038668630720082395158) (lf 1144027563506122787) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704933397) (lf 7379535391378320605224) (lf 5704933397) (lf 5704933397)) (node (lf 66528440148023) (lf 1318926) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85835946946058649289785356) (lf 702640711203520528) (lf 13288128532) (lf 85835946946058649289785356)) (node (lf 4094124085) (lf 7379472327789397770256) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 7600959373956556062766) (lf 14564384921) (lf 14564384921)) (node (lf 139105067180253) (lf 10805379098) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12215238823) (lf 1080949679992627228) (lf 1126015363751493658) (lf 12215238823)) (node (lf 1450145) (lf 6420178592157042720796) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 9371909862027747311674) (lf 14967038111) (lf 14967038111)) (node (lf 3293455) (lf 1157560357318737988) (lf 3293455) (lf 3293455))) (node (node (lf 16040583343) (lf 981880382318559267) (lf 13154189380) (lf 16040583343)) (node (lf 12249124504285802504260) (lf 7379454321087469649950) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104396091597) (lf 9372081016405773746266) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162419) (lf 90169080578056) (lf 3162419) (lf 3162419)))) (node (node (node (lf 47830836387863) (lf 3359083) (lf 1062940778772611086) (lf 47830836387863)) (node (lf 105015642742935) (lf 1117012562409111587) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254343) (lf 9371927866530652176424) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050661371822294) (lf 141298250317844) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 34636696838159) (lf 954842291477176336) (lf 7305658333195195957270) (lf 34636696838159)) (node (lf 16980091061) (lf 7600959357463881646096) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961242) (lf 9298276001523035996206) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711704186634616894) (lf 1157560355171254308) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 89464347826477860678582280) (lf 954849988058832926) (lf 108862657576996) (lf 89464347826477860678582280)) (node (lf 125908377215173) (lf 6862945485923151052828) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105567) (lf 9298140907827865796680) (lf 2105567) (lf 2105567)) (node (lf 3375385) (lf 14093533217) (lf 3375385) (lf 3375385))) (node (node (lf 16174686383) (lf 1135006070465789987) (lf 135254024044626) (lf 16174686383)) (node (lf 12322848423588720590862) (lf 7896017198347805163550) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69826572574767) (lf 738678858701897736) (lf 69826572574767) (lf 69826572574767)) (node (lf 3350935) (lf 129751499767816) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 22541666230281) (lf 3506497) (lf 9076743914961557405704) (lf 22541666230281)) (node (lf 16174686377) (lf 918834384642424867) (lf 16778215528) (lf 16174686377)) (node (lf 122059751022790) (lf 7896026205547059920926) (lf 122059751022790) (lf 122059751022790)) (node (lf 13503521126143666798638) (lf 10805641224) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1252047979033067543) (lf 3285391) (lf 1062947375842476046) (lf 1252047979033067543)) (node (lf 9076653869361651925142) (lf 1117024657037197347) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 9372062974519473537064) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 107762944606228) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550765582) (lf 1080943082922598416) (lf 801723204023762966) (lf 86441664369572614550765582)) (node (lf 4228341815) (lf 9372026932528314974224) (lf 4228341815) (lf 4228341815)) (node (lf 122060556427474) (lf 7822257255745224917044) (lf 122060556427474) (lf 122060556427474)) (node (lf 140204310388959) (lf 882796797234806822) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 97318121824393) (lf 1080950779504255006) (lf 11006705700) (lf 97318121824393)) (node (lf 125358554284229) (lf 6862963500321660567580) (lf 125358554284229) (lf 125358554284229)) (node (lf 1810593) (lf 9298276015816687157320) (lf 1810593) (lf 1810593)) (node (lf 3522841) (lf 1319016) (lf 3522841) (lf 3522841)))) (node (node (node (lf 24740957921293) (lf 3539273) (lf 213004) (lf 24740957921293)) (node (lf 133053390684339) (lf 981894675969933347) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027448525) (lf 7600977379558972555294) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279995991730552880) (lf 91270269943820) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 48929945329673) (lf 3309943) (lf 10066509844) (lf 48929945329673)) (node (lf 12416639129) (lf 7895891089861657165840) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 9371765739143089799212) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727732002875) (lf 738672810918182934) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 303139) (lf 900803493190197272) (lf 747687700647411738) (lf 303139)) (node (lf 17114325175) (lf 8043492068447412797464) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 7896134305132256542774) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 1157562554328760358) (lf 3187075) (lf 3187075))) (node (node (lf 26941055082509) (lf 1080956277062172707) (lf 108862791794726) (lf 26941055082509)) (node (lf 40136939708425) (lf 9371765730346996776988) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 8855419053356566134862) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522847) (lf 1157562557281550418) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9346855575561) (lf 3408215) (lf 13153894412) (lf 9346855575561)) (node (lf 103366241173668) (lf 1144026463994478627) (lf 103366241173668) (lf 103366241173668)) (node (lf 120410953392339) (lf 6641602578033813061672) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389599317) (lf 88520752545806) (lf 8389599317) (lf 8389599317))) (node (node (lf 1270046982769180699) (lf 3506557) (lf 945847186716147732) (lf 1270046982769180699)) (node (lf 94905178124558541550665754) (lf 7379409277394614468624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901719) (lf 7379517380278345973806) (lf 8120901719) (lf 8120901719)) (node (lf 1144052860663316666) (lf 141298384551962) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1368103) (lf 810733699330375708) (lf 1062947375842476058) (lf 1368103)) (node (lf 1564857) (lf 9297969744653746339864) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 9150485882748046737466) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 1157560356110778418) (lf 3178761) (lf 3178761))) (node (node (lf 34637770711055) (lf 1116987273641484332) (lf 115460666966066) (lf 34637770711055)) (node (lf 114912455598217) (lf 8043735265026314502172) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478765) (lf 9150566962934502342742) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522857) (lf 738665108095533064) (lf 3522857) (lf 3522857)))) (node (node (node (lf 936845490254913672) (lf 3162467) (lf 10066509838) (lf 936845490254913672)) (node (lf 101717107957911) (lf 1117009263874179139) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530437) (lf 9371783751342576058408) (lf 119311307530437) (lf 119311307530437)) (node (lf 1684415537855774774) (lf 17247830030) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14765260957) (lf 774698303698001936) (lf 16509747220) (lf 14765260957)) (node (lf 4094074909) (lf 8855211853688846254096) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 8855364992568851546158) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606910140) (lf 747687706754334756) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 26940786663433) (lf 756691603313459230) (lf 8707610890496253411364) (lf 26940786663433)) (node (lf 581699) (lf 7526983236581629083676) (lf 581699) (lf 581699)) (node (lf 778329) (lf 9150666026733141884986) (lf 778329) (lf 778329)) (node (lf 3490065) (lf 17248600134) (lf 3490065) (lf 3490065))) (node (node (lf 3288719377) (lf 819754092724666420) (lf 115462009143366) (lf 3288719377)) (node (lf 130306960629957) (lf 7527046288075924013086) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 10805583884) (lf 139104127393965) (lf 139104127393965)) (node (lf 3391797) (lf 7748380183268449107976) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1188972293469110281) (lf 3195205) (lf 90162369511436) (lf 1188972293469110281)) (node (lf 32439284441139) (lf 1116992771199623222) (lf 135255903092846) (lf 32439284441139)) (node (lf 130856783569094) (lf 7379535385880762466334) (lf 130856783569094) (lf 130856783569094)) (node (lf 132507191861423) (lf 141296371826696) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118209782161559) (lf 3482023) (lf 13153894414) (lf 118209782161559)) (node (lf 1515577) (lf 1144046255204073507) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 6715425585324827770924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121032793) (lf 1318932) (lf 8121032793) (lf 8121032793))) (node (node (lf 999903581619609750) (lf 1134986279256350736) (lf 7748515298953851863062) (lf 999903581619609750)) (node (lf 4228309039) (lf 6346382606463792283672) (lf 4228309039) (lf 4228309039)) (node (lf 137453853434066) (lf 9371864822732938641460) (lf 137453853434066) (lf 137453853434066)) (node (lf 9445881521099197104318) (lf 11140382753) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6789194545579406164104) (lf 1134993975838007326) (lf 137449960325156) (lf 6789194545579406164104)) (node (lf 12027664488512367419458) (lf 6862972507520915324956) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2105553) (lf 9371900864724097204300) (lf 2105553) (lf 2105553)) (node (lf 3293467) (lf 17248927854) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1206988891270283277) (lf 3490125) (lf 1125990074983677964) (lf 1206988891270283277)) (node (lf 3557187621) (lf 1117002666804314179) (lf 3557187621) (lf 3557187621)) (node (lf 14027432137) (lf 8855364983772758523934) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011731837136) (lf 1318924) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 84628054252200188107210760) (lf 3449251) (lf 747687700647411732) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 6198808649475800924176) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 7896107278036934131756) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243499579) (lf 1157533965952270358) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 29140078370853) (lf 963853888912908312) (lf 1107975676205760538) (lf 29140078370853)) (node (lf 9371806279240076607646) (lf 6862945483724127797272) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832804045) (lf 8855392018564662329398) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 1157533967831318578) (lf 3252619) (lf 3252619))) (node (node (lf 11068532865974057410572) (lf 1134999473396146216) (lf 115459861659686) (lf 11068532865974057410572)) (node (lf 57729259970569) (lf 7822257242551085383708) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361844068098120) (lf 9150666037728258162766) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3260709) (lf 137449758998632) (lf 3260709) (lf 3260709)))) (node (node (node (lf 26939175837705) (lf 3391835) (lf 15838576652) (lf 26939175837705)) (node (lf 65424767508531) (lf 963883575726948419) (lf 65424767508531) (lf 65424767508531)) (node (lf 119861130461395) (lf 8855247895680004816936) (lf 119861130461395) (lf 119861130461395)) (node (lf 204517485248596) (lf 91268122460174) (lf 204517485248596) (lf 204517485248596))) (node (node (lf 15944730714125) (lf 3408255) (lf 1125991174495322132) (lf 15944730714125)) (node (lf 16845873339) (lf 6715371526736136437776) (lf 16845873339) (lf 16845873339)) (node (lf 5973385241) (lf 8855256906177794457646) (lf 5973385241) (lf 5973385241)) (node (lf 8389615725) (lf 141300532297754) (lf 8389615725) (lf 8389615725))) (node (node (lf 1324087979945549858) (lf 918820090991108124) (lf 14093533210) (lf 1324087979945549858)) (node (lf 1548473) (lf 7896107267041817853976) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 7896134307331279798330) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 13154656324) (lf 3326217) (lf 3326217))) (node (node (lf 11142328850567662002190) (lf 1144008871808360492) (lf 135251876560946) (lf 11142328850567662002190)) (node (lf 936859236700815496) (lf 9298140883638609985564) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129722466349) (lf 9298276023513268551766) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506477) (lf 74773770174472) (lf 3506477) (lf 3506477)))) (node (node (node (lf 46732801187861) (lf 3309923) (lf 747687700647411726) (lf 46732801187861)) (node (lf 135802102669463) (lf 981902372551442499) (lf 135802102669463) (lf 135802102669463)) (node (lf 120960776315090) (lf 9298077839840896450600) (lf 120960776315090) (lf 120960776315090)) (node (lf 140204444672215) (lf 141303753916430) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1302559) (lf 810727102260609040) (lf 137447141605396) (lf 1302559)) (node (lf 8389107741) (lf 7527055287578597376016) (lf 8389107741) (lf 8389107741)) (node (lf 51133398278171) (lf 9150548926545760272430) (lf 51133398278171) (lf 51133398278171)) (node (lf 2089087) (lf 17248321572) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241161) (lf 810734798842003486) (lf 7305712384087305895972) (lf 57727112241161)) (node (lf 11953868503918762827842) (lf 8043492070646436053020) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 761937) (lf 9372062984415078187066) (lf 761937) (lf 761937)) (node (lf 3277077) (lf 141300532576326) (lf 3277077) (lf 3277077))) (node (node (lf 7583703085) (lf 918833285130903604) (lf 135253218738246) (lf 7583703085)) (node (lf 129757137731789) (lf 7379481342685233922078) (lf 129757137731789) (lf 129757137731789)) (node (lf 1135039063399170220) (lf 88519812939784) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3473719) (lf 8781451894593591590920) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 110511187435657) (lf 3162439) (lf 1744994316) (lf 110511187435657)) (node (lf 1378133375436873762) (lf 918836583665786938) (lf 1108000964973756498) (lf 1378133375436873762)) (node (lf 7583965263) (lf 7896044219945569435678) (lf 7583965263) (lf 7583965263)) (node (lf 131957436039342) (lf 10804641804) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 963870386419859607) (lf 3195253) (lf 15838576654) (lf 963870386419859607)) (node (lf 8120639543) (lf 1144050653250650147) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 7600869300864496861228) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754200477880) (lf 10805379092) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 270367) (lf 702645107102547992) (lf 10067181590) (lf 270367)) (node (lf 8523341871) (lf 8043483061248158040088) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 9150666023434607001652) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 945847192018108454) (lf 1056893) (lf 1056893))) (node (node (lf 828759099802173576) (lf 783718698635870248) (lf 7305712385186817523750) (lf 828759099802173576)) (node (lf 118211393167559) (lf 8855220867485170778140) (lf 118211393167559) (lf 118211393167559)) (node (lf 876579) (lf 9298276018015710412876) (lf 876579) (lf 876579)) (node (lf 3473693) (lf 16778272890) (lf 3473693) (lf 3473693)))) (node (node (node (lf 25840603766799) (lf 3490127) (lf 11140382732) (lf 25840603766799)) (node (lf 3557072917) (lf 954875276826345507) (lf 3557072917) (lf 3557072917)) (node (lf 14027399313) (lf 8043744273325080887326) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011597390000) (lf 10805379084) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 972865490711134344) (lf 3219847) (lf 945846087204503572) (lf 972865490711134344)) (node (lf 1531963) (lf 7379400270195359711248) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 9371864818334892130348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204713140467) (lf 141297311350806) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 99517413531813) (lf 1080947480969371672) (lf 891803990382395418) (lf 99517413531813)) (node (lf 1056831) (lf 8855193843688383250456) (lf 1056831) (lf 1056831)) (node (lf 14832738461) (lf 9298140897932261146678) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 17248436274) (lf 3318163) (lf 3318163))) (node (node (lf 12684992677) (lf 837764092583575587) (lf 135251071254566) (lf 12684992677)) (node (lf 99135164195684672269221896) (lf 9150422815860589019164) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 9372081009808703979598) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 1157560360137310318) (lf 3211559) (lf 3211559)))) (node (node (node (lf 82209907429036952849072140) (lf 3318163) (lf 115455700910092) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 1117005965339246659) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 7896026211044618059816) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 107762944606222) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069837) (lf 684626310546522128) (lf 1071954575231434772) (lf 51129237069837)) (node (lf 16845856947) (lf 6420241635954756255760) (lf 16845856947) (lf 16845856947)) (node (lf 14564384981) (lf 8043618181331607306286) (lf 14564384981) (lf 14564384981)) (node (lf 8389501021) (lf 2105370) (lf 8389501021) (lf 8389501021))) (node (node (lf 100067236446375) (lf 981870486713819164) (lf 16509747226) (lf 100067236446375)) (node (lf 1515697) (lf 9372080980121890029592) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 8043735281518988918842) (lf 14967070879) (lf 14967070879)) (node (lf 3293453) (lf 1157540566109143108) (lf 3293453) (lf 3293453))) (node (node (lf 131403519221927) (lf 954858784151855150) (lf 9076743938051301589042) (lf 131403519221927)) (node (lf 1679437) (lf 6641584558137745408030) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845393964) (lf 9372026973210245202010) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3440943) (lf 9127018504) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1243039680132513813) (lf 3260777) (lf 1071946878649925646) (lf 1243039680132513813)) (node (lf 100617327796375) (lf 1144031961552699427) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 9150512894450206359592) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 10804740116) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 34636696870927) (lf 918813493921603600) (lf 90170020102166) (lf 34636696870927)) (node (lf 16980091067) (lf 9371765723749927010320) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 9371927869829187059758) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243663423) (lf 141298250874916) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 57727649128457) (lf 900806791725080606) (lf 7748515306650433257508) (lf 57727649128457)) (node (lf 1459212463857246274) (lf 9371657643955939688476) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1827037) (lf 9150512912042392404040) (lf 1827037) (lf 1827037)) (node (lf 3211543) (lf 1157560357452955718) (lf 3211543) (lf 3211543))) (node (node (lf 11879702701) (lf 981883680853614644) (lf 14093713490) (lf 11879702701)) (node (lf 61028197523471) (lf 6715425577628246376478) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856929871) (lf 141296371138568) (lf 62129856929871) (lf 62129856929871)) (node (lf 3473723) (lf 108860778528776) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 109961364504713) (lf 3342663) (lf 163852) (lf 109961364504713)) (node (lf 133603213631667) (lf 1135009369000722467) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448785) (lf 9297996769550045495326) (lf 5436448785) (lf 5436448785)) (node (lf 62129856946281) (lf 88520752545804) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13745439023113) (lf 3162487) (lf 1071972167417741326) (lf 13745439023113)) (node (lf 8120639529) (lf 5756068777307456864272) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 8855247897879028072492) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827377979499) (lf 141303753916436) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1319071) (lf 756688304778575896) (lf 137449020801046) (lf 1319071)) (node (lf 12819325087) (lf 6862900447727854010392) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 8043618185729653817398) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 1157555957258895398) (lf 2105597) (lf 2105597))) (node (node (lf 1532077) (lf 927833887450095656) (lf 107763280150566) (lf 1532077)) (node (lf 14362935495) (lf 8043591149838238384156) (lf 14362935495) (lf 14362935495)) (node (lf 15906676933) (lf 8855401038958056620110) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 1157554860700041298) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1216014782356914191) (lf 3293523) (lf 11945787404) (lf 1216014782356914191)) (node (lf 846777897163571364) (lf 1117004865827602467) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12470404365078758056002) (lf 9298140884738121613342) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 16846315731) (lf 137449758998540) (lf 16846315731) (lf 16846315731))) (node (node (lf 32437673631771) (lf 3391869) (lf 801731996492808212) (lf 32437673631771)) (node (lf 67624193450011) (lf 9371648630159615164432) (lf 67624193450011) (lf 67624193450011)) (node (lf 9076798001593970114710) (lf 9372026947921477763116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204578857147) (lf 1157562553255018518) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1026919682631073957) (lf 711654505380560924) (lf 1107976775717404698) (lf 1026919682631073957)) (node (lf 1056825) (lf 6715425574329711493144) (lf 1056825) (lf 1056825)) (node (lf 6376087631) (lf 9372062982216054931510) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 141299190399026) (lf 3449251) (lf 3449251))) (node (node (lf 130304812884133) (lf 954857684640038947) (lf 1107976775717945382) (lf 130304812884133)) (node (lf 119310502125765) (lf 7822338307344378200092) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941613) (lf 9372026969911710318676) (lf 1941613) (lf 1941613)) (node (lf 3326247) (lf 801715503818178568) (lf 3326247) (lf 3326247)))) (node (node (node (lf 96767761850504) (lf 3473761) (lf 90162369560590) (lf 96767761850504)) (node (lf 93696104730989123407855654) (lf 1144027563506122819) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241820741) (lf 8043618178033072422952) (lf 6241820741) (lf 6241820741)) (node (lf 69826975031351) (lf 1056782) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663781805736280084) (lf 711647908310794256) (lf 14093533204) (lf 85837127663781805736280084)) (node (lf 4094124077) (lf 7600833256674315042832) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 9298059828740921819182) (lf 14564368585) (lf 14564368585)) (node (lf 139105067180221) (lf 17247830042) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1384489) (lf 1116978477548462108) (lf 7231871364596804927524) (lf 1384489)) (node (lf 2105521) (lf 6641539521041959993372) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 8855419042361449857082) (lf 17114587343) (lf 17114587343)) (node (lf 3375377) (lf 1126007669787672644) (lf 3375377) (lf 3375377))) (node (node (lf 131404458746023) (lf 1080959575597105187) (lf 129755526299716) (lf 131404458746023)) (node (lf 12249052440094493409292) (lf 7895963155152276619294) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 139104396091565) (lf 9298276037806919712880) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195187) (lf 7748371176069194350600) (lf 3195187) (lf 3195187)))) (node (node (node (lf 47832447000599) (lf 3457387) (lf 1071947978161569806) (lf 47832447000599)) (node (lf 135802505322663) (lf 1117012562409111619) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 9150666016837537234984) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050661371822262) (lf 91270269943828) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 52228882882575) (lf 954842291477438480) (lf 91269531746326) (lf 52228882882575)) (node (lf 12684992669) (lf 8855337954478412857360) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844770185242) (lf 9372062977818008420398) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 115457138711704186097745982) (lf 1125990077601628196) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 89464347826477860678565896) (lf 963857187447529502) (lf 8781541981979301953572) (lf 89464347826477860678565896)) (node (lf 125908377247941) (lf 7379454319987958022172) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826977) (lf 9371927884122838220872) (lf 1826977) (lf 1826977)) (node (lf 3408153) (lf 14094180434) (lf 3408153) (lf 3408153))) (node (node (lf 11879686313) (lf 1135006070465912884) (lf 137453047332946) (lf 11879686313)) (node (lf 100949364644900102929432590) (lf 8043591150937750011934) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 747686057956655112) (lf 62129856700463) (lf 62129856700463)) (node (lf 3375425) (lf 130851011411976) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 40133852274697) (lf 3522881) (lf 1071931485487693832) (lf 40133852274697)) (node (lf 16174686353) (lf 954863182198366262) (lf 130857722298476) (lf 16174686353)) (node (lf 130855844044998) (lf 8043600158137004769310) (lf 130855844044998) (lf 130855844044998)) (node (lf 13503584176538449985582) (lf 17248092168) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1252047979033116695) (lf 3309935) (lf 1071954575231434766) (lf 1252047979033116695)) (node (lf 9076626847213796245654) (lf 1117024657037197379) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003799) (lf 9372080988917983051816) (lf 65426781003799) (lf 65426781003799)) (node (lf 8121147497) (lf 141300398063636) (lf 8121147497) (lf 8121147497))) (node (node (lf 122608365592727) (lf 1080943082922860560) (lf 8707664925995200561174) (lf 122608365592727)) (node (lf 4228341807) (lf 9372080975723843518480) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967399051474) (lf 8043618184630142189620) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881521099734106334) (lf 1157532867514368038) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101716168335497) (lf 1116979577059827742) (lf 129753378816036) (lf 101716168335497)) (node (lf 125358554316997) (lf 7822194192156302082076) (lf 125358554316997) (lf 125358554316997)) (node (lf 1777873) (lf 9372062992111659581512) (lf 1777873) (lf 1777873)) (node (lf 3195163) (lf 2105448) (lf 3195163) (lf 3195163)))) (node (node (node (lf 42333143965709) (lf 3375437) (lf 747687700647411724) (lf 42333143965709)) (node (lf 133053390700723) (lf 1080973869248479267) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027448521) (lf 8043699237328807100446) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279994892218925104) (lf 97867339808780) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 48932092846101) (lf 3342711) (lf 945838390622994452) (lf 48932092846101)) (node (lf 16711622839) (lf 8043465042451602014224) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 7379535393577343860780) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727731871803) (lf 747686058896179222) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 319523) (lf 918817891968114712) (lf 11006148634) (lf 319523)) (node (lf 12819226783) (lf 8855148807692109463576) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 8043708257722201391158) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 882803394304573490) (lf 3195139) (lf 3195139))) (node (node (lf 59926403915789) (lf 1080956277062393896) (lf 7748524314949199642662) (lf 59926403915789)) (node (lf 44535120453641) (lf 7379535384781250838556) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642281) (lf 9150566958536455831630) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 129753177489512) (lf 3178789) (lf 3178789)))) (node (node (node (lf 26939175854093) (lf 3424599) (lf 13288128524) (lf 26939175854093)) (node (lf 103366442524836) (lf 1144026463994478659) (lf 103366442524836) (lf 103366442524836)) (node (lf 133605092925651) (lf 9371729708147047514152) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389599285) (lf 10804740110) (lf 8389599285) (lf 8389599285))) (node (node (lf 1270064574955225115) (lf 3539325) (lf 91266444738580) (lf 1270064574955225115)) (node (lf 11585104751533025091610) (lf 7526983229984559317008) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401625) (lf 7600878309163263246382) (lf 5973401625) (lf 5973401625)) (node (lf 1135045111048782010) (lf 97867339808794) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 30239724216359) (lf 837755296490479644) (lf 1071954575231434778) (lf 30239724216359)) (node (lf 1564849) (lf 7379517368183718068248) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 9298059835337991585850) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 1157562555134066738) (lf 3211529) (lf 3211529))) (node (node (lf 61026049777679) (lf 1135001672419213347) (lf 11946229810) (lf 61026049777679)) (node (lf 119310502109321) (lf 8043744272225569259548) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930564993069) (lf 9298140915524447191126) (lf 59930564993069) (lf 59930564993069)) (node (lf 3375405) (lf 747672307484491784) (lf 3375405) (lf 3375405)))) (node (node (node (lf 29139004497941) (lf 3195235) (lf 91262015455246) (lf 29139004497941)) (node (lf 135802102669491) (lf 1135023662652096547) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330785989) (lf 7600959370658021179432) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672243) (lf 129753177489422) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 120958896832669) (lf 774698305241579536) (lf 16778215444) (lf 120958896832669)) (node (lf 8389107765) (lf 9150359758868735950864) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 9150512897748741242926) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606779068) (lf 801730904430362660) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 57727649128487) (lf 774706000279396382) (lf 8781397866791225835556) (lf 57727649128487)) (node (lf 680003) (lf 7600770212876601507868) (lf 680003) (lf 680003)) (node (lf 778321) (lf 9298239979323086733370) (lf 778321) (lf 778321)) (node (lf 3522833) (lf 945864784204152902) (lf 3522833) (lf 3522833))) (node (node (lf 7583703087) (lf 837768491234181172) (lf 13288407110) (lf 7583703087)) (node (lf 1062970472298815684) (lf 8043555122140730982430) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1135039063399366860) (lf 10805583886) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3359031) (lf 97865662087176) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1188989886728896521) (lf 3260741) (lf 91262015356940) (lf 1188989886728896521)) (node (lf 11289668611578937106466) (lf 1135007169977540662) (lf 137454926381166) (lf 11289668611578937106466)) (node (lf 1712209) (lf 7527109338470707314718) (lf 1712209) (lf 1712209)) (node (lf 140203773255855) (lf 1062938031873163272) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118209782210711) (lf 3506545) (lf 13288128526) (lf 118209782210711)) (node (lf 3825655861) (lf 1144046255204073539) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 6862999537914772619308) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121032761) (lf 2105364) (lf 8121032761) (lf 8121032761))) (node (node (lf 122058542678175) (lf 1134986279256612880) (lf 9076680872263355498518) (lf 122058542678175)) (node (lf 4228309023) (lf 6641530511643681980440) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 8043708256622689763380) (lf 1810525) (lf 1810525)) (node (lf 9445881518900173848766) (lf 11141390374) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 828759099802173604) (lf 1144001175226703902) (lf 945846088681275428) (lf 828759099802173604)) (node (lf 1468216364308684866) (lf 7527055294175667142684) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1712289) (lf 9150666036628746534988) (lf 1712289) (lf 1712289)) (node (lf 3375389) (lf 17248993398) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1207006483456327693) (lf 3539277) (lf 801731996492808204) (lf 1207006483456327693)) (node (lf 3557187605) (lf 1135017065582231587) (lf 3557187605) (lf 3557187605)) (node (lf 16174948557) (lf 9298086841542593069086) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731837104) (lf 2105356) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 84628054252200188107194376) (lf 3473785) (lf 882795691481792532) (lf 84628054252200188107194376)) (node (lf 12416524441) (lf 6420169578360718196752) (lf 12416524441) (lf 12416524441)) (node (lf 122609976533143) (lf 8043681230626878980140) (lf 122609976533143) (lf 122609976533143)) (node (lf 67627146502203) (lf 10805755926) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1315075283132653602) (lf 981868287690563608) (lf 1125990074983677978) (lf 1315075283132653602)) (node (lf 516157) (lf 7379454317788934766616) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 9371900852629469298742) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 11945787425) (lf 3260675) (lf 3260675))) (node (node (lf 90673421238059478307602444) (lf 1144006672784883747) (lf 11140923430) (lf 90673421238059478307602444)) (node (lf 57729796874249) (lf 7896044218846057807900) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621361844068098088) (lf 9298239990318203011150) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3309861) (lf 141304022384744) (lf 3309861) (lf 3309861)))) (node (node (node (lf 44531361882121) (lf 3473755) (lf 15972810764) (lf 44531361882121)) (node (lf 34638307680295) (lf 981897974504865827) (lf 34638307680295) (lf 34638307680295)) (node (lf 133055269994707) (lf 9150395800859894513704) (lf 133055269994707) (lf 133055269994707)) (node (lf 204517485248564) (lf 141298384551950) (lf 204517485248564) (lf 204517485248564))) (node (node (lf 33537051025429) (lf 3473791) (lf 891810587452260372) (lf 33537051025429)) (node (lf 12819325107) (lf 6862945479326081286160) (lf 12819325107) (lf 12819325107)) (node (lf 8120901705) (lf 9150404811357684154414) (lf 8120901705) (lf 8120901705)) (node (lf 8389615709) (lf 270362) (lf 8389615709) (lf 8389615709))) (node (node (lf 1324087980348203042) (lf 927827290380066844) (lf 851994) (lf 1324087980348203042)) (node (lf 1548465) (lf 7896134288639582126104) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 8043708259921224646714) (lf 14967070935) (lf 14967070935)) (node (lf 3178765) (lf 13154394180) (lf 3178765) (lf 3178765))) (node (node (lf 91277957943850287122137102) (lf 810743594935025710) (lf 137450899849266) (lf 91277957943850287122137102)) (node (lf 972888033719779464) (lf 9371927859933582409756) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68726792233005) (lf 9372062999808240975958) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522861) (lf 6567716504954852261896) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1243022086335823893) (lf 3342691) (lf 891802890870751246) (lf 1243022086335823893)) (node (lf 105015642841255) (lf 1117010363385823299) (lf 105015642841255) (lf 105015642841255)) (node (lf 118761551708356) (lf 9371864816135868874792) (lf 118761551708356) (lf 118761551708356)) (node (lf 140204444672183) (lf 137449758998542) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 17044242358287) (lf 819734301515366416) (lf 10066542614) (lf 17044242358287)) (node (lf 12685107381) (lf 7822230214356251344912) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978075) (lf 9371909855430677545006) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243729007) (lf 945846092506480676) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 26940786647049) (lf 819741998096760862) (lf 97867541135396) (lf 26940786647049)) (node (lf 11953868503918762827842) (lf 8855148809891132719132) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1056857) (lf 9372080998813587701818) (lf 1056857) (lf 1056857)) (node (lf 3293461) (lf 1062958374515998790) (lf 3293461) (lf 3293461))) (node (node (lf 3288670225) (lf 927840484519862324) (lf 137452242026566) (lf 3288670225)) (node (lf 129757137707204) (lf 7600842271570151194654) (lf 129757137707204) (lf 129757137707204)) (node (lf 1135037413527748780) (lf 141296371073032) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3522871) (lf 9076599799773481287688) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 110512261177481) (lf 3211591) (lf 91262015406092) (lf 110512261177481)) (node (lf 102816619602099) (lf 981886979388424227) (lf 9076870056433054236754) (lf 102816619602099)) (node (lf 5436465169) (lf 8043618172535514284062) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262788145326) (lf 17247092748) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117659959230615) (lf 3277173) (lf 15972810766) (lf 117659959230615)) (node (lf 3825639465) (lf 1144050653250650179) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415315) (lf 7822230229749414133804) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315055288) (lf 17247830036) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 270365) (lf 702645109250031640) (lf 129752439291926) (lf 270365)) (node (lf 8523341855) (lf 6198817661073102192664) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 9372026952319524274228) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 1157540564095877158) (lf 1056889) (lf 1056889))) (node (node (lf 828759099802157192) (lf 810740296400142376) (lf 97867675353126) (lf 828759099802157192)) (node (lf 117661570236615) (lf 9371729701549977747484) (lf 117661570236615) (lf 117661570236615)) (node (lf 194620672196642) (lf 9372062994310682837068) (lf 194620672196642) (lf 194620672196642)) (node (lf 3490077) (lf 17249026170) (lf 3490077) (lf 3490077)))) (node (node (node (lf 43432789811215) (lf 3162451) (lf 91266444738572) (lf 43432789811215)) (node (lf 93089501971846011145191444) (lf 981896874993221667) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174948497) (lf 8855401012569777553438) (lf 16174948497) (lf 16174948497)) (node (lf 16846348531) (lf 17247830028) (lf 16846348531) (lf 16846348531))) (node (node (lf 972878685320454294) (lf 3244411) (lf 90166933094420) (lf 972878685320454294)) (node (lf 33539064487963) (lf 7600761199080276983824) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002144061571222) (lf 7896134299634698403884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204713140443) (lf 1062938032812687382) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 125906229469349) (lf 1116976278525206552) (lf 11140382746) (lf 125906229469349)) (node (lf 499769) (lf 6641602569237720039448) (lf 499769) (lf 499769)) (node (lf 16980353181) (lf 9150666024534118629430) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 945853789087875122) (lf 3326211) (lf 3326211))) (node (node (lf 15906218149) (lf 918828887084204067) (lf 137450094542886) (lf 15906218149)) (node (lf 99135754527527676485877768) (lf 9297996768450533867548) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8255283307) (lf 8855419056655101018196) (lf 8255283307) (lf 8255283307)) (node (lf 3227943) (lf 1126030759531855982) (lf 3227943) (lf 3227943)))) (node (node (node (lf 82209907429036952849072136) (lf 3375457) (lf 1062964968028782604) (lf 82209907429036952849072136)) (node (lf 65424633258007) (lf 1135020364117164067) (lf 65424633258007) (lf 65424633258007)) (node (lf 5704933445) (lf 9150404808059149271080) (lf 5704933445) (lf 5704933445)) (node (lf 69827109511255) (lf 108862456250382) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 33537050976269) (lf 684626312694005776) (lf 13153894420) (lf 33537050976269)) (node (lf 1126004373065261234) (lf 6641602564839673528336) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384969) (lf 8855274920576303972398) (lf 14564384969) (lf 14564384969)) (node (lf 8389500989) (lf 115459526115354) (lf 8389500989) (lf 8389500989))) (node (node (lf 11678318759) (lf 981870486714081308) (lf 16778215450) (lf 11678318759)) (node (lf 1515681) (lf 6198817663272125448220) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 8043744288718243676218) (lf 14967038159) (lf 14967038159)) (node (lf 3211535) (lf 107762944901188) (lf 3211535) (lf 3211535))) (node (node (lf 12819226791) (lf 963865983540641827) (lf 108864805060676) (lf 12819226791)) (node (lf 59928551661581) (lf 6715371534432717832222) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 9298276025712291807322) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457327) (lf 6125057697579801018376) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1237015) (lf 3309929) (lf 1107975676205760526) (lf 1237015)) (node (lf 135801968418983) (lf 1144031961552699459) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587207) (lf 8855392010868080934952) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805995245751) (lf 8657256468) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 52228882915343) (lf 927820693310300176) (lf 7748371183765775745046) (lf 52228882915343)) (node (lf 12685058221) (lf 8043618164838932889616) (lf 12685058221) (lf 12685058221)) (node (lf 12765696389844770185298) (lf 9298239972726016966702) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 115457138711704186634747998) (lf 1062939682818326564) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 89462576903014139050622984) (lf 927828389891694622) (lf 8707745998485074772004) (lf 89462576903014139050622984)) (node (lf 117111747322053) (lf 6641584557038233780252) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 9371873840927309676616) (lf 1827033) (lf 1827033)) (node (lf 3277079) (lf 1126008769299300422) (lf 3277079) (lf 3277079))) (node (node (lf 11879702697) (lf 1080962874132160564) (lf 129756465823826) (lf 11879702697)) (node (lf 61029271330831) (lf 6862999530218191224862) (lf 61029271330831) (lf 61029271330831)) (node (lf 62129856929839) (lf 725162012505718792) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506491) (lf 115457848393736) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 109962438246537) (lf 3424585) (lf 738672804676943884) (lf 109962438246537)) (node (lf 102266796671155) (lf 1144016568389681187) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965257) (lf 9371783745845017919518) (lf 7583965257) (lf 7583965257)) (node (lf 62129722695761) (lf 10804740108) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31337759301653) (lf 3211639) (lf 738672804676943892) (lf 31337759301653)) (node (lf 8120639513) (lf 5829855753602429288464) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415255) (lf 9150395803058917769260) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827377979483) (lf 137449758998548) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319069) (lf 783709902542848024) (lf 1071939182069088278) (lf 1319069)) (node (lf 17114325179) (lf 7379409281792660979736) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 9297996782744185028662) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 1107976778603741222) (lf 2105593) (lf 2105593))) (node (node (lf 1532079) (lf 954855485616971816) (lf 7748515307749944885286) (lf 1532079)) (node (lf 14362984647) (lf 8855247889082935050268) (lf 14362984647) (lf 14362984647)) (node (lf 15906676901) (lf 9150548944137946316878) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 1157555960211685458) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1216014783430656015) (lf 3342675) (lf 97863514603532) (lf 1216014783430656015)) (node (lf 846777897163571364) (lf 1117004865827602499) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1522263958689046594) (lf 9371927861033094037534) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16846315699) (lf 141304022384652) (lf 16846315699) (lf 16846315699))) (node (node (lf 50029859676187) (lf 3416479) (lf 882796790993436692) (lf 50029859676187)) (node (lf 67623924949019) (lf 6198817656675055681552) (lf 67623924949019) (lf 67623924949019)) (node (lf 1777753) (lf 9298276000423524368428) (lf 1777753) (lf 1777753)) (node (lf 140204578660539) (lf 90170758299674) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 125355869667493) (lf 711654507528044572) (lf 1125991174495322138) (lf 125355869667493)) (node (lf 1056817) (lf 7822230218754297856024) (lf 1056817) (lf 1056817)) (node (lf 8523604059) (lf 9372080996614564446262) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 1062947379399721010) (lf 3482023) (lf 3482023))) (node (node (lf 1062952877965025444) (lf 981879282806915107) (lf 9224434977634488516646) (lf 1062952877965025444)) (node (lf 110514274869385) (lf 8043699236229295472668) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930667) (lf 9298276022413756923988) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375401) (lf 9126903816) (lf 3375401) (lf 3375401)))) (node (node (node (lf 114359947894920) (lf 3490145) (lf 163854) (lf 114359947894920)) (node (lf 93696104730989123407757334) (lf 963886874261880867) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820693) (lf 8855274917277769089064) (lf 6241820693) (lf 6241820693)) (node (lf 1684415537923154006) (lf 2105358) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 85837127663781805736280076) (lf 711647910458277904) (lf 851988) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 7822194185559232315408) (lf 4094124061) (lf 4094124061)) (node (lf 16711885013) (lf 9371846805035894243374) (lf 16711885013) (lf 16711885013)) (node (lf 139105067049149) (lf 141304022384666) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 26940786663461) (lf 1134992876326117404) (lf 7305658340891777351716) (lf 26940786663461)) (node (lf 2105505) (lf 6715326497336932417564) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 9150566947541339553850) (lf 14966972575) (lf 14966972575)) (node (lf 3408145) (lf 13288128545) (lf 3408145) (lf 3408145))) (node (node (lf 1071961176731410598) (lf 1116988373153112110) (lf 130855037943876) (lf 1071961176731410598)) (node (lf 12249124504285802504204) (lf 8043537107742221467678) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132507057627309) (lf 9372063014101892137072) (lf 132507057627309) (lf 132507057627309)) (node (lf 3277107) (lf 8781388844198808289288) (lf 3277107) (lf 3277107)))) (node (node (node (lf 47832447049751) (lf 3244397) (lf 1125991174495322126) (lf 47832447049751)) (node (lf 135801968320663) (lf 1135026961187029027) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470535) (lf 9298239969427482083368) (lf 52232641470535) (lf 52232641470535)) (node (lf 1117028513516011702) (lf 141298384551956) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 86441664234464075638292494) (lf 963849490866397200) (lf 7748380190965030502422) (lf 86441664234464075638292494)) (node (lf 16980091053) (lf 7600977371862391160848) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139091) (lf 9372080992216517935150) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711701987074490430) (lf 1157562554194542628) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 97318121824421) (lf 981871586225446942) (lf 9076689887159191650340) (lf 97318121824421)) (node (lf 1026937276964864197) (lf 8043537106642709839900) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810649) (lf 9150666034429723279432) (lf 1810649) (lf 1810649)) (node (lf 3424537) (lf 14093918290) (lf 3424537) (lf 3424537))) (node (node (lf 11879686289) (lf 1144013269854871604) (lf 15838576744) (lf 11879686289)) (node (lf 131405666967751) (lf 8855247890182446678046) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438324303) (lf 801729253485199368) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408193) (lf 135249057988616) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p41775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc362628717052a0c3432d83410d221cf440043cb885a0f2a981c34b0af6043a073c11f01cd4c0638985110d5a4bf62b992fd0df54bfe2b992ab25fb232442b52f9823e14ac97c52e58642054497292dea5f730842824b19807200dc58c43cb86ee0f2a97cc5510b214bc62a892f125cd18d639084330c694bde2bd857d06c14bd61bb852d07d14bce3908634a5e314942938386967739ec73c836096432c8401a8b3aa5df1ffc1a052ed8c3a1812975c2250c8211b2973c42725ce1642610c44d089e18f42844bed984200e401b8bec9843308401a8cdaa5a34b441a052e9826a065a973c3bd08094b96144863b04494b8e26292bea5c31d0c43152df82a20a0239ec73d11554afe2b98791117e216206dd2bf01b54b7645f87c890bf047c29a80e8908322fc42047418e82217c2b952db85d64b5a96cc57708094b5e28f85cf035e0f843e6882d90c220b296ac7cb111a230a969c34125564b463fe88c9919623223c3c7870eeb22d43ba47e5917e1f923c4c8a10f114b3e168826f259b18fc1134eff83fa0bdc09a8e239c4638841b04efd9dfa3bfc1b052cb8c6e166a964c135258f0bdc11f52c585ee07f41b052c38b3e16841f340b3824202ca084c11d02114b061bb83d2a57f1e5c1a08741100939fe73e8e7f06c14af629986eaa57704740908b16a57318fc2cd40b98242139405c52b7824202e295ac11d063a0422959c04125631edc957c8a10eb14ab638086828fe3232c3f846ff8e26152437f52ab8e261bfa954c8bf0f214a9e38c8625254b0d04445888d10054a8e45088b6a52318ec2cd48439196210a946c63b0cfd20c64658830a4ff4a3c0a54ddb90ce165a6b7c7b90eef22143bb4c618b1a0d7c1ae806098bf1c7438d8d6f0d4a1aac3578dda98b71c8438f8c6118b6169462f527d8c7249fa6b7c71d0e3649f46b186a31add49f6354869d1ac11ca638e871b253e1ca27d8c85510353b2693387b28e731ce43de4cd387261cc639c881c8e53051438e871b0b0615ec39486370d8249fc28247298e520514390871d0e36160c2bd835f06b20d2c1418cd30b32184430986c10d860fcc0e084eb056a043c3988fb11d92394c282927d1d564a2e07780cb00821e1c3abc8b50ead1cc61a58cd3028a0d641418f450af60d2c1af810f0e521c7438d85990d860ad436084eb0e42184c0e08611024e48d4945927d1f460d9c398928ca4fb16342bd840524ef12a404c5235824e49f40a74cd39e6a1ca4390871d0e36334c36282b50c2607047c78fb1824e095493b926c9f3b049c91f4ef18fbe1cc63988d398e5e0002669c5830af61414505c63d0b3521ae2c1857b0a0920f61c984430f6b205c45a88388e531c7438d92350d8a1b042cc86370c7a18fc39447a786ea1c9640587250e471c8c0004735901622cc3ed4729856a3e341a5814506b20a0c09387210e361cd479c8fa304aa49b43ed87dd0fbe1c9439487310f4e1ed4435883d1f3a34e45058a110bf6053a41ec7210e3a17a494981a31de208b4099473586ce0ad47c6812719a620ec41e87310e6a21ac3f08d391f623cd4936c12724d93ec67a28fb124c64a4c77d4d398b6a165a669ccd31e6a09547c74cd386ce0ad47c6834b028a0d6414181271f1e334c21f83671e6a1c8438e82150fba1ca444f86650cc6191492f85f31a7134ae2368d2e99a71c8438e871b25464a4432b8d3b1a5634fc2fe8cd3033217a465285cb1f114a8e2c6857b08114a86398926a8f631ce43d8529f8c7e0b54361444186ce110294ed251106d4a4e390871d2525490e000924302651da64598768a537057409f52358b0615ec91a850481930334064524d824e493294cc3670c8e1914109928508814a5e42a883ca52b221441d5293836e17a2948c7210e3e1c6c69e8d370bf234a2947c5970f6a22d4433528d86ce1f7c41d844124c6115c77d85a11eb54a1e1b38443042a4a1641e88550fc149360e3814ea46b051438e871b06b20d2c31e86c3056a0b542cd927f05063cd4942924d25164a1c7c781270e421c6c9418215141628443ee8f8d0bf648d2945c25524dd4a1e093927d250d4a260b1814ca50f049c7c685b51f1205342cf9254a50b049c9148f8d1f1e095494182150b6a1f747c487290b3e1ed492a814ca507049c12a925f8b2e497c10a528187e60e7a93fc71f0e360d641a5867b0cfa12ac140527d8f6a1ca43ee8214a4f706740a15279819a01d293bc14f24eb48b43ee5273833a04fa938c2110fba1ca43da814ca4df094c75c526d84aa0852935c86b0b2d49a63ed926791661e9a932d26324be165a931c22d04251d3e459874ea4c3084c92fc86b24bb22143ef472b91421caa92dc65d19f9496632e92578cb636ca92aceed02c63e1a929c72b00014946459880aa49f1c7c38d84a70cf549362c6857b0952492e204839ea493053c91ed23d0f69491e2cb886d0e671cd43998000a48b0004921c7a711661c8a920c393247f205c91ec7290e4f1c9c000523b8b2e0e4c91cc867246f22d440b472d8e5a21a64348596a46b1ca43da814ea46719ec13c84b4a46312a4229522f914221a2916c8b50f6948ae390871b03b2184a914c3651ec93456390871f0b5616a468a5227824e053a107c129041d48960948210887b0d9c21e5223883e07c42d48624a4430d741ac921f82a2063a90ec3950791) (ReplayFast.packedGroup 6 0x1c7c6ef86471a2e4cdc390871b0086009465e8135003d019607f873b0e3a1c6c3908de10e3e377c3238d1700ca36c438d87211a421ffc6de40658e421c6c6908dbd0b1a0d741af8065160a20a438e8de10a4616242c18359196a02ec2398b5306d20ddc1088027083a0f845818def026a00146404cb58e361c841af83590b1202ec5a980671a2e16341ae8065160a360c65a8cf9026a009465e4db19b061c6c390858d06ba0d7c0328b050b120d6405d8df5000e2d4a690c71b0e421c746f0871f0c8a377a67cc71b0e4216341ae835f00ca2c142c483591bde001c05d8b528fff1c6c390858d06ba0d7c0328b0501fe1cec414871d1bc2148c998836906ee0844013841d07b903fe38e871b0e42378417681170e3e377c2c685890b060d7c1ae877d267a345c07f8b5309a60a7c05680ab000601a40328dbd160a00140038c811b0634840958135197a009423981eb06d20ddc108841d25ad03fe2c4835f06b202dc454871b0e3e1c846ef87110b1a0d7c1ae933f1b9613143ff8b0500ca4ce40098c81053a38dc74b8691019a03fa3ffc71b0e3e1c846ef933f1b961ffc14e934119011ffe38d8721267e372c3ff81170e3a1c6c3908de105da1c4467c834110b24d041af83590b1202ec021801f0e361c7c3908ddf098a1c746f08523022e1c442c6857b268631042a38573083a105c1088db124e20efc20253438e421c6c2bd835f01122bd418293051ad14d061af83590b1202ec38d871f0e42377c26288590e3a378429181170e2200646c184210ae6151c9818c40a67f1c6c39087ff0e3a378417681170e3e377c388808b011a310457a8295061e0d0438d87210b1a0d7c1ae8cf9266d4cf638d87210e3e377c38e86471bc14cee1bb927099f31c8438d81eb03ca32f40cd8cf8a673004c00a8c6881ff21643ce871d0e361c846f08523022e1c7c6ef87110b1a0d7c1ae865b15ea022462085470ae603fc024933780c22c12999c1190a46019c697532d8e3e1c6c13b863b0cf91f0e44687c29b2704646c9532b868202b4400877f915a1dfa994c80106814c96390871b0c254c8639d87c903514c7608c80af00b24c2e3bf88ad0ec11fbe3a187ee8fcf232c3f352bf86be0d642c480b6a5434afc06f52718b1a160c1f4526f90c21e0a930c1e70c4d34362d48d0ca473023495b4d2f85da0382634c7210e3631a42d28d2e98d31c8438d8c691b053bee3cd88569c2315cc6cbc77f115a216a39fc73f0ec51e6e465879a9b2702bc69580e09b1b19946b8c7dd113f22d444f4d3f857e497a69ec71f0e3612c433d4d03824e49c2581c7210e3a1c6c5818d031bc134ee0929245026134be2d58c8098d3169c6344d0d80123832681c5cd19812c0e390871b160532d6390871f0e36377c5a98c811b0616ac0058e0c98c33d149378f20960717242e78cbc86db0d641a9823c842308441b687210e36364c38e8d9906a60d740df8cb518c22c0a5e0c7430ecd2c0e5818d03262e2f02637d2390b2d291631f824084231c6c38f8d970e42364c10885a51ae2169c6378d2f16060db438e8d990b060d7c1a986471a1a04d465a8d03148934be2c6835f06ba005c0324a4581d62f0241dc2550e523eea3efc25515e908461b6871b0e42364c38e8d991f5216fc5228a470e3e365c32386cd0c8a3ebc697863d0c7e18dc7cd8f3d1f564a843ef883b0422196c21f4d2f8e3a1c6c36182b505aa165c9308f3c90cb21942cb436d9a5e08a438e87210bda068c38d8a45148e1c7c6cb8d991b2616342c485830c8a363469d930b0b3216742348d3d0d0e16946b883c9249e3d6c1b68efa9a7b3bd49948f589a771c7439081b70bd934be38e871b0e3e365c6cc86471a1934ae3c888bf0ef9348e39f888a9a430d641a982469a07172c0128e38994b22bc62cc88d10412e96095824695eb2bd438d871f1a7a1c7469f835906a6191c6818d2b048219049964af58e361c8469d871f1a7a2bd469085a51a5e1c7469f8ca50b963ea257ac71b264a348c62c80030b1a0d7c1ae8065174a2bd262ccd2f0e361c7c69e87211a761c7469f835d06b24c842d38c59265638440cb85cb194a04d498e532b8e361c8469d871f1a7a4c842d38c59002e2bd49928d23174b1c6c3908d3b0e3a34fc2e48d2f1c72009c5d253259a5e16342c1932507e12e9698b8ba4a64334bc38d87211a761c7469f858d0b064ccc2e48d2326424cac1f35335a4a22052999cd2f1f514cc62c4858308e54cae697871b0e4234ec38e8d3f06ee348c2e48fa89a5f1c6c38f8d3d0e3a34fc2c485832656167432284731a5d4cbe0f984230c4d34ae38d871f1a7a1c7469f85890b06191469548bd917e22f2996c19d044d4cae38e871b0e3e34f469f835906a6191c6819293048d4ca6994837486db0db4994c8130f6204ca993c7af10232154408532586ee4c8638e871b1a7e1c7c9908d3ca64704d412353218c8a34ba98fc7430f094c763238d029d3b3a743438e96a63703043538ede9017165c40588b310c94c662cf85e8a62f160c1af835301d54c561a9834b0e520b5a989c599044d4c46221872f800220ec442872e8f7b1ecc3a2c8b30e89053e947814e8e631ef43988390a61f12a41cf530d846a04ca985c7210e3a179a984c71b0aba1642983c52b01d14c1618e810e97174c1417082dd17154c165c282eb176d)) (q (ReplayFast.packedGroup 6 0x1892686c1210116044267fc43500c133e60f38622998314bc3734c878e3a0ab434b4c438c76114a620c2ed0db12f4e04682a50e212d562ce8382960f16741c348ab8aea15e41f6488b89ae155c213859090430dac20c83e08f8b15cc77d81048f0b045c16f80c101b91e0e263807b01551d9e08b82e9004a03823b2c22d046a433a3b1c29f09a61cc62b98d9701551c4626d80b688bb18dc36142118e62053207dc381070a16741f640eb8f4a32f206cc0eb01f6036438e871b0e3e378c03285890b060d741ac8353048e084468d85a7190e065c0c783bf003233fc2398b5500d6370a108cef50e3a1c6c1ac83531ac507c62cf929282fb0a740be40fb8e3a1c6c1af858d06ba222c06c80fb01d60efc0f840eb8e3a1c6c1a9858306be03ac5e980650e3e378c6c485a519f107c638e871b0e3e378c2c4858308e6370c0f8835906a6116c45586491eaa3d6468d868704823d6c320924e83e33a1c74e84571d2603f631c924e81f71c6c38e835f06b2162405d8b55025601942c1835301d603f45e9806900ce370c68d847301f600940138cc11b3204d41bb8d0d190d03ee1b4871d0e361c7c6f1806506b20d2c6f780fb000a362464383771dfe084206cc58d0b1203641e8871b0e3a16341ae835f01b2018c583871f1bc601946c485a51cca38340228e3681fb386c6fa80451c8503ee269842303e6046c2d2800700b20ee43b388091049036638e871b0e3e378c032800308ba16942d38d89190e07c400c801716aa2c1c08c829f09a6108c3c18059263a1d943b3876310c22024446880510c61e04056871d0e3615ec1a5835f00ee044462187110b060d4c70b80eb01f603f45e9834101b215ca3c1c71b0e3a019438f8de308ba16946c485a7190e005c583801916aa16342c483c903e2000c1af858306a61f140c188210be21e0c0758bd3004a019c66081351a351e0e03284230e3a1c6c38f8de316aa134c14f81190e2202bc3c18861111e188c98b8bd31882009c6608d99026a0ddc3c247c580ca1c6c38e871f1bc611742d28d890b4e321c00c8b5506ba0d640c787c519ff1c7438d871f1bc60d641a98e9d048e39ec9968d1b045a3a0a3e2c71d0e360d7c2c1835906a603ac1238bd300ce346a22ec45d03e2019438e871b0e220d7c2c6835d1cca3db467f87c50c4a108c445c061160d1f1622e81f100061c7438d871f1bc60d641a9888b1122223440487c51a422d5400c8c87053a05f40958d639d2e091c11a8d1a9a431e044578de91eda1c7438d871f1bc61c442c4857b053e134c34880ad0caa122c03b8d2083e3019438e871b03e207cc6438017160d1176001871d0e361c7c6f180650e22362420f84cf08ba2d547328f6d1d2e22ac1dc882310c2223c67f8625244607cc6438013160d33fe38e871b0b1a15ec2f883f5081636d2455c71d0e3616242c1836908c2358a410c58d0af60d741a58cfe8f0b346c3248dc288bb1c7438d871f1bc61c4414f8d89099e000c4108077023202b4032841f0f0a2024431835f0af60d2c22e85731156043c62148ab9cca03dc76e445d80ca1c7438d8d89083e000c38f8de3099e01dc08c829f015a1e14404882507720da42c4858308ba358a410c71d0e363624001835f0af60d2c0888c43257e2d547328eb501fa045438e871b0e3e378c26780650b4a107c38885890b0615ec14f807b1ba212ec32a8691115622bc45888ad111a218442d88210f0615cc1dc80af08be0da46b1c4731b8533fe20581df0e3a1c6c6da806519fe17f438e871b1b6a1c8467f8617007239a2697c8610ec934ae0f9842300a9348625d8dd09a2f144c1ee4d0d9a1a36223ffc4a901250846390871d0ffe0842620c0650e3a1c6c2e5802517a52f3e1df83828f2f21843cb4bb9877e00825bacc41179e2ee40618b749883310460f80bf1ac533e671b8edd019a3a5a1f8c37707e132f638e871b0d891e9638e871b0b0615ec28485050c7a1b0a3a1c7430f4932d6952862699030efc00f4c6580ca1c7c38d8d6d0b4e3192620c0c1017a30fa5cbc71b172e1c7438d8cff19ea4c6c66c4bd181823b7a5a9cf1b1f56095479e40658e421c6c2c1835f06a601940758bd096070efc00e47ff8bda2c0c71c40658e421c6c6908dbd00ca3b521b6c1170ffd019603280770e421c6c2c4857b06be0d641a5810d188202f405f8d6906da3752582c4cb022e0a7c03487ff815e34ac06e47c9842e0b5a1b6c36d016e2d4a1b6c71b0e420d2c2bd806500ee0d7c0868c410e3a378438f8ddf0b12160c03d80791b962bd422284b70cee166c32384691a2e168410b836c80cb019438e871b0e42378438f8ddf06b20d4c32382471a2d019638e87210f92167c2f387210e361c746f0871f1bbe19146de933b00c91f262c6858307da1f2410887210e361c746f0871f1bbe16242c1835906a6191c68b846d048219043ff8e390d9a2c0c71f819d0d851ffe390871b0b1a0d7c1ae8027266d1f2638e871b0e42378438f8ddf0c8a36f23c8c5a1070d1cee2d0838481ff2c0c10840658e3a1c6c3908de10e3e377c032873b01fe191c68b473b8e421c6c38f8ddf18d238dc0668edc81ff04ac07f873b0f921c6c3908135197a1c7438d87211bc20bb42c6835f06ba0184582802503d606a2032c0650b1a0d741af871b0e421c746f08523022e03fc39d87911a5e) (q (ReplayFast.packedGroup 6 0x32dc2f48dee9a9b16242bd84b30e421c7c7dd8faf1bd233bc6cf8ce11b3a169c0a88c709037301440d4d2982a23532677cd290e3e1c6c6e34ce78e3e1c6c0328db30b4a35da602c69b1cda16342c1857b0806301466c850918bd30166028cee990b04a491d4c0581d230142bd8f130d3616242c18641190a089c13a84bb116d321632085890b0615ec2848453097609d40cf815a980b30146ec4c5b85ae35d2602ccf5180a16242bd84b306be316c64282752606026262dc5830af61a6c281871b1f1e34d43778dc8980b16242bd84b301d23c6c7908df50d0e1a6c38f871d0e36160c2bd8dcd1b9e1a7c2838dc481d303a4394c7291f2d22de28484529037370c7cb40e99eca051445b80e924fa4c546ba414f8b52316a074c58901d2166438f871b116e19ec2bd867d04f212d423a82491cda3564914858d08061a6c09385830a12114471f881b180a39a45ca814e916f339c45b4d598b723e32673d2290b1a39b42bd84030d3603a42cc85830a12339c22884531c7e11d466c881b8b3205140938393103621543dd8f8718ce0574721814d0492088a673ce6d0b061a6c2bd85091a6a33642c4857b096648a42c68e6d08061a6c38e871b1ab236ac6d48e1b1c1a1a746d240e99bc603a4673845d1f2d3696390871f0e3636ac6d38da50b4e17ec6d8445d8e3a1c6c22e4ce799ce4c526f1cce701d2051493e8dd999de35d62c1857b0d36140c2c68e6d0806317c66ccc051cbd317e66c8d5118bd33d67368f8c99df1a6c1a9834b05ad339e94880e898bf1c7438d8cf481d303a445bc7291f2e160c394857b0a1239b40a28ce706ca4c540938c5f0b2e219c45a88171cda05141a5835905064c542c187290af6142468f858d0806339c6778f8f180a35d2074c0e9043b19042cd40e9843a22dc0a28e6d0e5203a467348b79cda1c7c38d85830af6370c2838dd91b860874074c57b0b06141c2c484b31cda1c6c1af835326063e5c0748f8f116e386c24186ef16ea3b6210ec21d262937667b98f751eda3de47668f690dde1a1c27a8dd8843b370c2cd821d1cda05141ae834b03be15ec2c185070b1212cc736871f0b1a100c7cb8d351f1e332c70b8f87172a378c3438dc49cdb1c8438d8cd38b1a15ec2028610842b334c10a4e65a46e1f72729cd1f056a48d21c7d23f071d1d6e42a875a9c870d741ac8137031d38fe2c6858906f60f2271cc63b246619f26d1c0ef1b45370e38e871b253d36b66e18f249a531c7c38d8d2924ae2bd2694c6570cba34a26bac3650e3e1c6c92c83929ae71a1c3314c678e42319c6ba85ab0b4e35ca6bac7210e3e36b42d48d7499d719146754e3786ca0e4c3318819114722144514133824a04ca45cc8851171368e27a8c349b4314143604d4d8e421c7c38e871b1a9a36746d18d9f1b4231c42d386a11f5d371e6e38da29c37378c7da4ac9807200ec5644e178af6160c283858909661c8438f871b0382385c6f48d351b4e36946d586570bf63ed270bcce11ab23ee2633c7210e3e319a6f4cf791bd23eea6facdf51e4120ee41d8f46996f1c8438e8d9d1b42172c65b4e0d9eda3eac2418f9a980b30147c64d598b0615ec2838d589beb3c2c2418f169bdf169c7d44c0587ea3d92579caf3006a30126f4c4831f49378e7b984831f3d378609482149bbf0d941c74d359f0213d476a4c7b8e3e1c6c0328dd90b4e31ea677ccef1ce1347e68f8d510e3a2bd468f86a11a693756390871d00ca374c3508d5c9b371b3430e8a8a98ef191463b4d5b833217a26acc71d0e3636846d1869f1b3522de38e871b116e35446ad869f1ab1374645088829b6b48b440640ff9f1e3e2437780fe916f1c7438d8db51aad1cb639688b69b9704a492f4cd399a61f8a6e1cf4704a63af269fc1291a7d3596350923499cf0d2c1ac82831ee63de47ba8f0b19ce3cb2642cc851b863dd2642cd65190933b62fd8dac99c31c8438d8ced19c1371e69286591b3d370e7b484871d593596241848b1d6531d613a809898c331d47548c6104ae3c0a6a1cc690e421c7c6a986a118b635942d58d429aa71c8438f871d1aa532167d184851d7131a638f871b00ca31a464285a91b0d36f604e8b2e99df0d2c1ac82831cd2393c7368e5319cf1bbc3ef4ce586ca490263acc6104aa09647554c73a51e0532633cc7318ea16946334c858e3e1c6c6348c848c0f1bbc3034ccb8e3e1c6c6654cdb8e421c7c6738ce50b4a336a676cda30bf63672665cced19de196432b8cca99df1c6c38f8ced15ea196c6774881916a22025a9c35906960a0c5a98af49b6b371c3508dc890df21bc2cb4d539bba31fc2d58d809a3f1c7457a8d1d0d3e347a6a8c6ad0d4e036267accd91b561a846d44cd98e3a1c6c6a78d530d3e354266bc71b01b233d43538cd897a317e46784aff95fe2e5630085fd00c92bfe3908b970bf2335c5ca86ad17a12bb65768aff00762b1a6d8c12724fd36663778f8e985b00dc01c8bf297df1c8438d8c31185a17ec5f7475997da2bea395c0ef0082000439587589a23160c2c4847306b20d4c123871f1d1e3e1c7c78f511dda08d423086871a21365e08b8069053602ba6c4c00703d6009498e4d8383fe01826b6c5530e1d33b6667925b19d935a630185a70cc10f3e21b820700c50f361e68587079d358e18086e89a4310942024d1b885a149c2c846258e32) (ReplayFast.packedGroup 6 0x5b40a64f1d89fe14042c84f0b8d8e1bac1a1870e9dff18f42294efb8e4a0dc277acfb107253b7e11492249dbb18742d84ecd88b610fa762c2571d053af61df83849d730a7c4034ead87760e6a755c161025d3aa621283829d3b09649134e978f460d0245fc8bf11493a4e419885898df31bc1c84e8789b21a5a741c22d244939ee1d08455070939c633185ab029939b61d183909cd32bfc37e4e4f87560e4271cc5a103464a6c71c4e43849238fe0ae81589c730f542e68383074216c270dc1830275385e1148e0d8d0e19426fac8bf0b2d37be3da843e9bd3027404287771a71378e3998dd98fc248926e7c2cb0449373611792249b931ad42cd4dc78b32050a6e2c5a1028536ce0c082849b5714dc18080e69b5307540bf81569b4f218c3ed4da5808a00c26cfc3a107213676241848721e536262148d889b2f115c22d90ae9b1308149794d8382e604ba6bbc24902b535d623a92809adb05740ab4d63a52e1eba6a6c2ff0dd534ae1158cf89a53116c117843f250a4892690c3a107e60e6a686c1c10c36185267fc04524a61d4c0184cf9a44a33d69348132988318fc13a82269643227c3314b198f224682582c457087d2bfe3a088d091970d9c00048bfa52e10fa45ac727246e0e42459c623115b348c42c48a189d62bfa06dc11701b5225e1859300912710846c4476382321d8a446c2a325c92216094929890ff1474582487d96322c8243dc4cd1b2d208638c8cf88f0704643c145198a322082430c7151881215638c926090a30aa4962480985464b7a1bac36306e91a4638b869081bf045c06f40dd822e0372070c11701c11bee38986fa8dfb1c4c37e46f78e261bda37cc7130df1014e08d805286df0d8c1b7437386c60dca1b8c36306e104be092812e871b0d941c6439186ca0e42098c1250261016608d805880ab046c02a46218e321882313c7190c4d02be08c80ae8153046405440ab823202aa056c11901591b6638a86d88c471c6431147f990121fe23e7c8090f9d1e664048798906b2184428482390c220d23fdc86110451e8e43087a280031fec00047e38ff61f8a3bcc7fb0ef11dc63fd87708e9b1fec3a6478d90aa1e323b7c8550edd1d5642a87548e9721543a5485b911a216a419c88d106520ae446882a8faf22343eb47cb911a1f2a423c8ad108d207e456881e8fd722b43f5484d917e2132414c8bf10511fce45f87f28b77232c2dd484b9196212a439c885112d1e2e442878a8edb22143b64871914221fa3a9c8a10ea521b645a88728e8f22d43a348639166224a42ec8b310e116ee43d85ba90b721f42dd459790da165a2b9c8630ae5216642e857290af216c2b9480590b215ca401c8570ae50d0640283408e6f200c1a040018e6e000221fc367087d110e1b38442820304540804103822a040a02bc11b00ad33be0949262842704a4109414d824e05320a4c1270291052e093814a87270d941c94105822a0412676c55b1a19339e2a88d2099c31c6c6b64cc18e3a330266dc71d1ac533660918d82996f048c67f471182421c42642c11b1a551e1628b878498e31c649974c67824a4c321e5c4dd0795317e08f930698b704749824c05885a4bd25f7c71d25792f4e15492c880bf048c02f405d82460172031c12300c50186091806081cb047c07240e3823e038a086c11d021918ce39086328c631c84318462f8e4218ba316c7210c5929c638c92228177048405d40b5824202d205bc121016d1bae38e86ea8d331c7c34c470f8e361c3a34bc71f0d2d1a5638f86948d271c7c349410b823a042a087c11d021d1c3638d870c8e171c6c38547098e361c22383c71b0e0d1ba638e86e88dcf1c7437346e58e3a1b92371c71d0dc50f3e09183ce916f04845e9417b82f620061a088010f8322b43e048838d961b1a403c3410ae64b8440347fd8ffa0d02433c3411012201a41ec127251110362cb922f1105101e2068579080d206e0e383f50e55205e2da8f888fa3160c2bd88b68c0f317c7cb445d8b72181a088c36502210d7e46587d0842b48dc3d442118d361ca47894111824e0842074cf65042a206c38f871b0c7219ec23a867d04920d9473680e91b86117415a8cd90726205c45a87dd1bc23cd2074c215103618e40748cf50e3e1c6c41e867a81d3085440d871f0e3618e433d84ab01d239b41af858d0af60d741a5932d1e3a3aa420581df1c9e04441fa8bef01de3b1210ac81b01d21c7c38e871b0b1215ec60282150c6e1174360867d0cf60ad4275824908ea12d413f8f031e2e04a494342159036301467a8215107b11d47cb85b91cda0d9466c8c851e69085640d883d19ea39b438d871f0d0209fc2bd858d081630142c1850319b2085415a8c5f1f4a3af42428d2919c120f640d8c0501d20d4c1a58c5b1e4908561248365107a3e947a38ebd0252121410a483d84920d942dc8dcb06ca1c7438d8f391d56121441e8393102e22d4433859714e21a7c53a4c058e3e1c6c2c4857b1c71206e60280e91cda16342bd84031e2633d440d8c7119b23e5c31e859b1f1e319c23a8f3502523392633c5830af6308471f8f8719de1c8438f8c6719ce05446708cdb0cae33b2638cf8f180a1634736857b080603a47898cf519b2353438d871d0b06141436085990d8a16242598cef18e2120c7c04c718e421c7c38e8d9f19c236740a8819918e2)))) (q (q (ReplayFast.packedGroup 6 0x36da0f8c0e90b3a07c407e8d1090d722844358f8f1b863cd40f88eed1f0e03ac38f835906a608fc6238687045a10f468a8c4e99bb058c0a54c8387421c7c38e8d530b5216946414cd7830604fa631c235026103ae7c381470e421c7c38e871b0b1a160c07581f110d622846318cdd07d2179c2cc867d2442335a66ecc6301d621ac450843d19af31847cb443d83e203a42c6857b06ba0d640c78197245610f2435c0e901fa21aa668d3410425333e0b1812f1d92052a666c14b14571ce443c40eb81d628ac6238f9698f709241148222988f16342c183e9188d03ae5158f9718f603aa665c249244931ee390871d0b3a17a40cc814698f305749174c658d0e3e3a630cc6118c928ae5158147033631e2632cc651aa231ea63cc7210e3a16342c185ed0bd20de41f44c63833e051a630c7210e3e1c746308d510d3e359c6b585a718c5318638e8dd518c2169c63c86a118b9318638f871d1bae1a846af4a2b9996051c390871f0e3a1c6c7a88f8f06c61a1c5158d851b0e1a8434e8d450b2e06644088c610bd9332e2ce81470e421c7466685e90332332a666c59d0d36051c390871d0b0615ec2cd85e90332333428184490709332e6a8871d0e36332a666c71d0e3635046be86a11af5332e6a4869f1a8d33269868622998b37bc1c94cc38d0e197a65ec0ef008131861ea8370988f051c390871d0e3617b42f381990b321b0a450c1470e421c7438d86c1197a16646ad47a58fc23782303c1c70295051e9928f8d0e421c740a3859b0b3a16342c183e90bda4c9438d857b06a6067407386c30f4a10244508606981319145e8c80b06e52e562cf859a96a722f44024a959f3e16ca3efc8a324d5051e07492710b321c74390814702ae17a4992858d0af60d741ac81b7032e10f61df87de828f4c940a3863f0c8210f20a3c0e9264a051c07e8637087b2a5421e8f12952b35647cb443d824e1c8438e85990bd2068c7c08367036e219492a931b1dd9051e39080e9268a10f438f835906960a0c0a385fb1f1e3cd47898f8704aa1a1c69b414786b20d2c141806516a62bd42fb8f8f0e3e1c6c3438a95152e49ac6ed88a310da197c23a839d074216cc0a38f12910b049c434483b8b1a15ec3efc409073510f693880e90b12160c21e839d0cee111c23646778b1a160c07d443da4e203a421e815706ba0d641df9330887b03a438f871b0b12160c21e80d919fa19dc07e87df01d23e1c38f871b19fa01941ae8359110919de38f871b087a33f4032934901d20d741ac86771eb622147d5467784221c7c38d843d19fa01949a480e906ba0d6433b883b16a622162d385a5188e490466f483b8b0615ec32085030e3e1c6c67e80d90c8e1a1c6618faf0436335a33bc71f0e3633f406c85890b0619dc32087df88d233aa33bcf0706b20d2c14187df1e5110f61088f97268a10f431d8d98887b03a421e8677172910f69a280e90e421c7c38e843d17a211d425884a91076333c6668cd10bf222146638395199233125e8c0e9172b4c942c6857b249520ee9a280e90962366441d8f24910b4d145ca83670e42160c2bd86ef0d3e3d14094850308863184678443da68a1c7439080e90e3e1c6c2c1857b17a203f43408c091b5a10f467b869f0a0633c221ecdad08ea1c7c38e85f9087a33ec674839519ba169478d8eb504a63cf221ec71f0b0615ec34f843d0a0633ca21ec69f0c8a221479c8f0306ce10f40938c61a52e4d1a442c69f110a3acc1298f1698131c8438f871d199e333466885f9198e0e5466285a51f5e3e6c79e869f11092f46390871f0e3a16242bd8c61199e33446048ccb096e111c3228bd0981331847dd8f451aca3c825a4cb4900f63022664c5a51f5d2f4669685fb19912e5e40883708cef19dc99f84a90c852e567d186ef1f4922863908b9511422f445cb534986d249c62cc871d0e4249c42f353478be6165a9a2d3251f194d0e2588680a6834a1422048858d42221299fc5890af60d641a582850c8212da99ec12f26771ea4916814ca673376c99bc86d0b654cc60f88196a65f48f40a6531ba4ce04ba98ac74d10394c3669188cea60f060c0ab5305a66a377a37ac1f308460bb42918117118a223c36c86230c4e1a3c37a8340a607183c387530180c2017c1018020a5eb15fc2bb84e109b64bea972c5250a114b860fd8630a5bf0c9c08752d780320abc05d52d189ba13541cb45af8d0e16ba964c1f900c54b160e08d76a57f120c1c94e659cca489295ec7bb02954a962ae8402a53f136c05d529b917a4bba94cc24902b14a4e12a814ca51309640a6528188ea49fe22a844e8fef20d43fb527d869e0d54120526984ae3782931c2f703ea0d82930c6cb24ad38ce36486c30a523d52718ce331c620d8276cced91dae0d8292fc6870b65496e22b8652a4b3095491252578d0e193a927c5a11f6a08141c19245885e4bca920c3bf0329373e31f823b1b9d48ee27080b6a4670804318522f84520502911c255029a0574911522991461ee2911cedf028143ce2418390a19f10a41cd50afa5a21bf27dcc2a903293ed62d08635040a080409f4fa9887e3e7e1d08f7988ea0e727bac47507253dce31e8451089e125478e4f6d87fe3ab27b4d245025d3d9636386c3064a33827acc6c90d820bd43754f5585f61baa145c2a70d2d0a1e1458345050d3d1e0e092269e5b) (q (ReplayFast.packedGroup 6 0x376c4368edc8b1b232437e4589977e309c05e8d4a8b072d645f380c117c515ee2228504887b05742d943e790da227c2d98e430cc50d66092880a86a70a7c26986910c4a0d2e69188ae829f049c63940fd82da052a075c2e1100d03a65eb8c5500f62caa06cc2532449019607480d900ca16342c1814f1ea231a4703835306963e340328f891f0e187407e87210e3e03ac0948a851e6a1a1c9968f8e86a70d2c7c680651f123e1c30e87210e3e319454340eb86963e340328f891f0e187406c80eb19be03f4935886524ba217476e85ad02ba05cc34381591dda3e3c124932d02823b7c79a414f86963e340328f891f0e18740758cdf0e421c7c38e858d0b12160c1b1836907ce053c1e98d7f144230246c0414f86a63bb42c6858300ca0da41f3834b1f1a3e247c3861d19be03f40c1814e86a704941b4836306963e340328f891f0e18740758cdf0b2e2194408885d06e63b742d6864502ba31b21a5d22b01f9051e343861d150d03f67898729028e3cd40748f1306b20d2c21e80fd1f1e0a0c12a8352887b397c0a3843d0e421c6c2bd87d10c2515ee0748e5f028e10f479a8f130b1a15ec1ac834b1f1a10240e3839f0cbe20ee25882828fa303a479a8f130382197c1249235057e3b5232fc5830d3615ec281865f1f1e0954729465f8e3e1c6c9a1443d9e6a1a6c78987210e36160c2bd835906963ac4140825306a6140c68f82b51bc21f74916924d1f1a3d1c309435395ea01947c485b701d2049c390871d0e3603f47c786ef1f1a184c0e09227246a48b43508a0f1bb5051e78980d9043a0d4c2c18dc30af6140c7cb80651f121c741a5810f1daa34d40a393170d9a0d766b080bd17990d4e6e18f971f020d9c0328f890b6e0ad469a86cd0d664a8c442414780ca3e24390871d0b1a160c61c8c3d0b920fb461340d98e421c6c2cc80d90c22184c1f981c106a63e3c1ae8d3d1cbe3ac40a392af197a3b520a3c0d924563c4c093871b0e3a16640a386c31f2e0d4c7c7835d01fa3e041b380651f1216dc434435d8e421c6c66980d886a7036491580d90e361c8438e8599028e1b0c7cb865500ca3e242db861303820d641a58f13024e0d4c79a828304aa2bd4913922d1bb6283c3508a0086a73c4c06c871b0e421c742cc81470d863e5c0328f890b6e184c0e085830af60d4c2818f8106ce36c40ae8c611f0d0d4e38d80e906961c742cc81470d8619541ac9313051212a43e841478e361c8406c819f0c2503fe3ab803e81b310f40a380d901fe3e3432f8e2e81ff10f40a380e910760d4c07e835d1b8603fa1aec0e906a616342bd843d01b20d741ac818f107610241cf80fd028e166438e871b1906056c0cf86c301ff3e3403280ff1f2d0d4e21e835901b20d740cb8019031e0d4c99680e90b1a16242bd834b0812043c1cf84b717a309d40484353887a0d6406c835d032e03a441d8019031e166438f871d0e3616342c485830af60d4c1a584090a0a043c1cf86c105ae06840a8867d012212da41dc35306ba01940df465f80ca3e242d081371ea23e1c1eb861d0e421c7c38e8d911b1e191c68540d99f1a03645e8865e828f01942c6858306f20f9a06cc58d0af61c74390814701b210246d7414798d633dc074865f18d61c8438f8c771dda3e1c09286cd1f2e051c7c7868718fa33ec41d41478e361c742cc86c3056a1b04275871f0cf619f407e847504923e040a392871e6931de32f8f8d17a318747c348178e7a215a06ccf8d07e603a463587210e3a3bb463b80d90bf22a2c63f839b074233ec7a888171b761184747481798d63bb47a8812500ca3e3440b8bd08ba321c42e84cfb877e3e1c0b98e0698ef31ac77683f301d2197c7c687210e3e33ec7c3861d07360dec1df8e0702e631dc63e4cfb98d633de03285a2881b103422e47df88ae0dca0f8c7df03e133ce9358cf1a4ba48924d4c9a9267131ae32f8c6b1f1931b67c38f510e421c7c38e858d0b12160c6ee8d530d0e0f247c780fd1f0211a422b8dba98d716847a88065102e16342c192c31f0e18740a7c14f06c61c8438f8c6d1b1e31ac51c86450b56202c1b74c6d8e421c7c38e8d9118da169c6ca478781de032c3c3808699d7049c947924c983f3054600807d163928be34f8c1e944f1b5c4034a218e421c745178a270b9228825e8c45517a133a622a837281d703ac07441478c7e1c7438d85830af63682075c0eb1f2e051c1d0883a99bf16d47c64c8386b20d2c07e84a9050931961b38f8101fa3192634c3ed179d311e32a86fa90d70bac4034211830600820a3d22b042103ae32f86cd01d61a6c390871d0b0615ec0a3886a9143045c174802b254121ae2818d351ba519de08087430ae5051e38e871f0e4203ac6ee814718c9197e0328f88887b20ec07441f18dde197a0a3c0fd01d103ae2d280650e3e1c742c685831f12051c7a883e701d636540a7c3d71c5d051e07580651f1216dc2d283a10e3e1c745498a9124d621cc33b84550c9903ae03286cd1f110196390871d0b1a160c0a380eb07423e1c4358f9700ca179c2f4819907d210f46348c831a861a840a7406590d63e5c7c380eb0e3e1c7438d85890b0616747a881f11f0211a422b88a100ca16946df869f1b810196390871d00ca1a7c6dd48a18b3a3d440f88f8108ae160c2c4846910d615ec2818f8701d61c8438f8db90b4a) (ReplayFast.packedGroup 6 0x408480c903f0c3a027449942f382523fb484390432212246486a420993763624104815702fe060c02e4209833a26ec6c488d90412167c09f814302fe0bbc122831902b508260ce89bb11b208241798dbb048a18bc18f8d2c85e726ec094834f05e60bd416692f30c5e10a46c388dd2022421451c908a841306744dd8d8911b204a44748319041209144ac91c8841305fc10448e982b626ea46ec8e912ee25a446e48e993a623a401d88f693a700d44b489d29dbf075c1224ed5836e167c2f54a5183f201824f1c6a10d5a29fa4eec9e31daa27743008a509dab17ec2fc89d2951b154c35f870a93c7296c54685fd13c53b2627184df0e753b1e1948ddc9d6b1bac3624eb3909613e2758c55d1d470c943854ea18c223a3e30c8e7d83f64bca739c54f06c2135c26a873a9cbf222c2ab873b09aa0d826d6c54f1b5936160db859f0bdd26d62ad92de92d300e401b896892cf1b34329494182860aa409f490d910a3832472c18b02810fbe26a84ba826f049c09491971b1204dc52b834f00ba36240da813702860bec6a3834f05de2704317812907de472454482f9068622ac472810f121a250401b89830b96262a4a0c1292022420c6c29086921b04a44da894112ce00dc05e906891cb239448685cb1209394e022800e9aa710cc3194a5783062812147c4e30d3104de6c485a10b3e0d3c09481b51376351c0ad8159136e18bc09b819f07d601748e48e5f05b204a41474a398d9a271c4af80251219284e2968360940b04fc17b8140929f12c404b43ef9b120fbc4a789c18b3e06d41a7814305f6354a4a7cd8907de167c0da814305f6253c2f443ef8252049c1f78d47232d26ee0948127232d25660da81a105de0bd40a18a890b420faa4a7cd89036a04a409382ef05f206846a390bd0c1a40bc4a780cd22610fbe1a7862f1b1204a4093895902b646640da83ef05ea06823fac1ab0f961fd24dbc18302b125661a7834303be36240da8959069e362409491cb2102472481e89b70286335c17d82f900ba3f9c729804511c926de09491c91b1216848e383eb0c3a28e24accd89036a04a48e4903d13820f5c17d8dc523810fbe54488ab07de23ce212840887df26ec52885cb14ad0fae1f7858107d50a3e479828f120a256481e48f3825226dc4a088e5004e40f2147c719024a17340f6894d11e6281450989eb022e0094990828e9cbf0c04544853507dd2a264e08a39136e172c52049c1938217342e489c6938327042e78a889ca7394c2e58a4112be295c012842500c22432729ca511472256421280611209390e33e86831c5f136434c4e1d8aba1c32703c7eb265137de1d283709bbb15749814dd7855e02426eac09d0021374e3438dc39ab216ca6e0c4e525ad36fe2a8855708a536ee0e8820502ad34de69b8084900304940938005053620040bb4db9886e36de10380609b5f228c43a4dad89ae2f8a6d0c98b0d42263a484c0051265238647085a71211023e191808f1b33156c0864d958aaa043a6c8c3230abe101c204810d084e023c1ce4d89824a04a48b74d8783b2361c6a38323021d361e2af85610c310bc60fe82f10489361630e89589afb11841b9495992b200944e04b2388822a163b8883e922b04a48428181210e0564841862f04d60a9c30e90890d0e2a1246cc12911b2049c7808b231afe37fc08f81231c4e3a047288d7d1d8d236646c8bd1024a049c48a8d871c8a36146c4491586ae047408f835106b60d2409289151afe39e475f8e491c4603bc066893c91b315f4091811d023e163c09081271cfa392c7618e25019a236449e804501de00dc6fe8ea7129e00740498d8f872a10126c4cea31bee35fe09181211afd361e7128bd11c393616091811f024e011446c8d8117a239cc0668ea09b033b0c0668e7c9afb033402288d8922b048c09089151cea37e47238e1f1233027402288d4922b047c09089191c2a37c472080cd013a245248cc11d023e03bc49e89191bda03346f94919823a048407789191afa027470c4bd1823a04845e84d7f8306006a6bec123023a35ee077804511b935ae16a8506969f4a742204b23825204947734aa5824604740908b4f154a00dc5914d678c82113a6b2c5e90bd60bec29986e69ab710a430681fb0c6535667d888769aa717bc6a8c5e91a9310bc3194d4783b2056a2cac5950b261c9a6a2c4330c59350e2ad810a9a7b021c1c98d378ef2207269ac7010cf534b630986191b12055a68fc09b0492025a68dc031001e1d1c3a84d158c7e0892688d22d246e0e4432d814c9a1718fc1114cfd824e094c9974cfb854e1a6267bc6710515337e26a8445096d334e2558639089d32f61588698851f0c1414792ee99074b740d64c7f811202da63ec559064a19e43854c7789ce0acc05d4c7382da16cc515814c98db135c272809698d7139c05b4c6989620e7a625c4e70d312dde5948c4b00d22dda632c5270a5a1142630c7570eea01046ba808680cb01949314c0980ca3dca5f3c0651e392f8e0328d1a911701944454af580ca4bc2510c06525f1214603288508b230194973436180ca1642122c06506c1090e122834d048528061ae8c3c915f02fc5db4885a52e2262405c373264e04c23e8c15d02811c76343871c8e530d8c92347218a9a0c5c97e471f862e1bf238ec61d15091c6e2a68317100d0d661ac83748cbf))) (q (ReplayFast.packedGroup 6 0x2fc58e8c1f182a131c248c857108e1242028c715023a048404a81230226047c5b08ab317422ebc03c8293061e131c2488eb71092210c369931f0ffa200c02880ac8da3047408f86d0866b4a742c283510d361ba408e811f25ae0cd4368c0c301821a9c5b943358d3615f41a4870d0246047c5da83350da22c7405f8ab30846105c5d9860917551b4658884d3053e16141a8869b0dd222bc38a84f309de048c089811f0b1e0d6c97986d1100e4b9c05f8ab303e62eca973c123023a2b0c0f98c18866b16141a8869b0dd222bc588857d06921c342f892e706692ed608e811f183602fc5da48af823a047c45752e78246047c58e80bf06262acc5c684230c162eca58ec123023a2b0c2118417183218246084b11823a047c0908b11017e2c7219ac333066a13cc277811d0226047c2c7835b09a61d0444792f30d9a188c60c80bf17654b5e34d857d06924a7438685f10b0a0d443748123023a044c2c7835b02424bcc97692e7182e2bdc6b08b4b1abe357438a82ed053e134c0f9842325ae2f0498f886701ea03c4978cc85019a02aa973c123023a044c15c82bd164a02f461d8c3d15964b9c61c52ed8246044c08f812117622f345e58abb162a2f2415c82bd25cf1c5414f81f30846219c96bc8910d9a188a961cbcb017a30ea951c0bd0a4630f2592c11d023e048459280bd1629205e38b829f09a6205c348529d8b0a0d4434d86e90246047408f858f06b62dd4938926315ee4a7495181f325ad4a8e08f8bb10b0a0d4434d86e91ac2148c176811d182e153418b87130226163c1ad92a310ce234c955865525864b5e9798d5ca587044c0908b4b02462bdc2c583570846201c26986971abd4a8e0908b4b0b160a7c14c8d5f2212341a950c58f06b64bca94ec58506a21a6c374811d023e2dd493892630afa163c1ad85f10c6235742fc84091a9d4a1e02b873f0e6d3a5e03c82931d2e0412938c11d023e1ab43508a00a4c7047408f869f115f22bc60e52558afa163c204524b86a20d6c0df4e2f84ee18ec111863b04ee1c0433e82ad04ee18ec380867d1c5e4ab2917c63b044d48ae1508288a443120c766509fa1aa20746ef4f899f12427a8ccc2c9044923a686788e8a28f153c25a40c78f12031a637c365074631ba8a2c2ab2287138405d51318986150c2b95109855a1a62883c1ff00c544161cf8dad073543560938000a19f0e74213839ea17b049463382350b2e42a62e28652a11718dc36450898dce0bd411d8224a10f33b426d808b068a02da842c86d0f51420e69c876d24ba01d4834c0c10425418e1df839ca0bb1584385504388ae3832820c5270e7610b4739503f877a0e12817c5b510c940863b687ac86b30d8c1ac50198a661b8a808c8691ba24bb27f7c1a7025d3fb608f8121166e01a45c1483b86ae04741a48121012220ec0494d318e02184261bc1d90c292d4608e81211a6230dc03c8b509fd308b44054d29890a094c6944fd38246048400d47ff823a04843ff4fcf84a63c227dec6390b353eee3bf93289de3153418b810298a33bc46f04bdba4a2499c1b9806b02612d1e034806710152cbe08e812117b601e45974af1824604846288b47000a2bc27d7c3ad0746380a165c63f05961b0a7d5c1870412008a7d2c42b14a13e8e15482a102b13e6e2cc82f705f617ba7cbc3630e65397e1d6868706e6397c2d9457b8a4a153c2bd4f8f89ea110a7c6c01b004210d466c4f89a0ba03bc8544f8784460bbc1134f818042006c26b843506c13dce1fa83a31bbd3d6e0f984230c4912f614f84d3015a4c2c02b44b9897a15dc25c4f5189ae12ca7a2c0350626041279ec2a303ee05440ca4f398ac2043279ac36323ad3ca63208f29044e3c9695a831d021e12947924f298c820c8c047810f1e4b15542294f2189ea110278ec4dd09aa0e7278dc50b0a121544250839e9e2f1a0c33e849b0d313c4e2ba858108113c1e0de81bb04893c0e19285590cf21c3a776c2fb1981397e40888769b130e5472f83830a5a1cea6bdcd53219e18ca4e9c635219e4bca4ddc1fb1ab6354c1cd49a589b21a4a4b4c745001d256613d815a9267121421f49198ee2204a48ac43500c5242629b80e691ef10a431648e18b420502135c21104130a940ac4137841236240948137036e472209bc1371b1204fc1048d890b3e04a48e44209826e26ec10481d903ae07446c488d90b7a18bc0ac88e1048a0a941358211803632dc108426b937608240e888d903ae362409b81d90b7a18bc470824502b223dc152805d04d5241637286eb0aea14a438786c891ef36244dd820903a223640eb813703b216f431788e1048a0564150814091d30f4c1ce48e1836a16f409f813b0b420bec1f58a88826f26ec10481d703a2362446c818102a204dc12248d5a102472c1fa91c28e3b0cac2b0810e841326ec6c488d902524c1c10481b5036206dc02e815702b60604122832304f60c94696862f0e3a23a447091451fa6451c83488d5228523a6094910720c63f3c88488d52209238609490811af63f9a46ac0450c3a241238ec12920790bce29486e8841306840cf820884d726ec6c481810b3e24540ac862f054e09ac13482f311d2235438e804511c223da46ac129220a3fa402288d5013a434a47bc9051212269238ec1291fd61c747f742099b1226ec104818102ad23a609490411f7a) (q (ReplayFast.packedGroup 6 0x65c1e981950e6616840ad87e10b36092433a8de10e1618fc7984bcda63e2f045e64e6782fa13bc5da811d0292014429d853d182a30445138c191cce3ad47c98baf8e022eba75ac11d072a30342d28f84975f162c2be83510b0a12cc31e8bae9ccf15f41a8858506922eda60ec57d0b1e100c2538f7c976f1c3c3868673175d289e2c7835b0c1218c20e7c11d02920d442c28715039d0fc608e81231586047c5b0858f0b0a009c1f88c0e839f1bac60e41498b0a0d443758149023e05f405f92a11766073c028868b8d8a3ecc7db861d1f590526091811f02fa02fc55992a11766108c08e81cf16ea1c4c0a48541162201442c5835702260d442c285f10dfa23441ae86e9115e14543a084d30d322ed21aec3510b0a3ad20e7c1490246047c0be80bf15661504028858b06ae044c2c7835b039e2ecc3188bd30c123adc5c68bab176e22bc0f28035082e399c73787150e0239ac34b8bb50d121a2c51341cf8292047c0be80bf162201442c58357023a04841ae8c3b039e2ed494e87f11742025403c8ebb0e021a5a0e7c5f10246047c05f8ab3171a00d421181f30e3225242a08b1111b2044c2698bb70e82200c3ec888f0f36073c3128f450b4e01e49974c3b8afa0d2461d435d829205f42be834906ba30ee387870d0c6e0d442c28baf8dd61b1a1aec123023e02fc55984230e32150458881130be2183c5d58037176e0d745da929d0fe22e845d78079098e1f121aec4d306b92ede08f83510b0a14543758bb686bb048c08f8ab3084607cc38c858b0226163c3a088030ae6223c4188bc10c4a0ff402b85a50712000c1e88ba68293048c08f817d017e2acc4a48b1100a2236408e8333062e03d40788313061e2dd45c68ba117a64a745d98bb5084612f4002873316f61eec75b815102923eec791870125ad05f608e811f02fa305c61d8d5d06ba0c5c1898b7517a633521aec11f02fa2ec408e8c170b1e0d6c61d8d5d0c623adc1ae82ed0a4617c40908b4b09de357c269829f25fa048c57b805102264bc45ba854d0dfa2344469874110ce105c0f28d4f0c1a3352978c58f06b618c40918af7023a305c0898bd30c1233546a781e50a96105c403471f8a9a1c7a61dc12102fa2d2c2778d5f25fa047c5d8812315ee047460b811306a2161461d80f983e6134c14f82ed260603e407b80f3068234bc93792f0a6070bb4291842303e6134c14f88070ae603d40788bc1190a03343b152fd82fa047460b811f06a2161438a8c3aa50f047460b811f062e0c3c5ba929d1a3930ee375835c9093162c65e4469a4de34bc2688c4282fb0144091811d0226047c5928469017a0b7c565817d0aca15bc26384d3186a30ec3b087f116ea2f2c6f3884910cd379e2c5811d053632f45ef4bcb8b160d5c4698ba58df6291632a86968fe3162c1ab866d0d2d1d8608e811f060a0c2c603929d16e905f608e8469017a048c56582df164a01441ab8113023e0d443f88bdf000a07bc14d8a4516ea379c61c871908461be41828c07253a30ec2d38bcb263a0164033876117fa1f045d2817c97970a6c0f78005023a047c1a8835b004a03342c180af037e1e0409587c302f91be614d81ef000a0d0437c8d2f1795379e091811d1596044c2c7835b0c6218245e98c2b17e6105c61683071bce4a1a522cb250536048c08e80bd159607bc00282df0226163c1ad871306161be44338341019a234c69780590ace108c37e8c390be218c23f8c11d08d202f40918acb164a0144089811f06a2161452287f106620a4c14f8c0718764a8461c8423253a2dd497c86550ce230d42a286fb11a21d0437592a2a5f3162c145529d8b1619bc14547f188d202f408e8051023e1fc4183830506162fcc6038b7502a23adc7dd929d25af15f41ab83490e160a0c31f86c6a53b1c047c94fbb8afa0d246ab4eb786a216143754d578e1e1b4c3864bd38b1e0d6c30586308fe311a405e8123023a2b2c3f8884983e621223f8c469017a04742c587f1197a30ea3f8c469017a04740898a4505be4a8461c87fd0fe2219c46383510b0a1bac23482df017a014408e811f254630f443086470b962ff42c18bd304160b0a621c00708422f360578bcb819a0162522c11d0e3221269508c3888d3047c1a8858508d21bac5e646f9800a07bc7dd80ae8dab000c1e84469823a047c5b68309164a0b842778bcb053e134c23486cb023e0d5c1a88647173a291436346d38c6e1b1a234c11f023a01442be83491f6611a43858b75023a047c5b6854d0e2a048c55d81130da62f240f984230daa201a369c11d023e2db42a6871502462aec089858f06b618c42f886fd11a2234c43381e50daa2e4c3a0860d082e2f0a234c65500a23ecc38a811f02462aec2c5811d0226163c2c2835b25e63eb45e4861d03e616942d385c90b96219c5dd8b7f0b122e2446986f90c8a191c5ba8bc5173a2f4c1bb846909e718ec1138679188513be2c583570d310cd60918121003901462be811d023e0d442c2834902421a6c374929d0e160cd4337866d012a01443698b2509de02f41ae8bc709e62e8a277c11d024202542c283510d361ba461e8c07186a01f427746d3823a048404a858506a21a6c3748c171ac2355c68e84f380fe13be3668eb680a31a6c2be83490e161954386858506a21ba408e8113024213bc27a84f30da22c44457871500a2) (ReplayFast.packedGroup 6 0x47c2c7873710ce4bbc1a087cb1056348c46392a924de11a461182ed0df203540d788070a42034428e8589015e22cc61941af9da2034c05e811d02462b2c16f80510b7a163c1ad856307ee188c5e48633035e280436c81490c12182c6168c2a835f048c08e8ed101a602f456582df164a01442de811f0bba176c2c18c27004a06bc3b38b4707c10fde08e8ed101a602f42be858f0be20fdc2048c2a81ab044c06982df25de0bb443388c70e6e348c39f8123023a3b4405e8acb00a216f42be811f0692035402a8563004a009c2c185890bca177c5008bc90db21bd434d81490be21c32176c123023a3b4406980bd15960b7c02885bd023e107421185891792177c2c180251905035639b88070e7e035402a40d382422d2c2c580d305260a7c5d080f999f62f4a069c05106a2161407c8d610dce04845a5858b01a601a46aa847308da03862ce8a0a81a7048c57b80e1195207ac069812116963b4408982ed0ade15ac269876717a61e5c943834085db048c57b80e1195200940f5812116963b442c5811d023e163c4498d4105da15b4290851d263a16246aa88b380064b02176c12315ee04845a580e1195200940f580d3023a305c768858b02261d9c6c987930f2e00143bf8c5d015632f40788bd30e2e0d0207cc4ef17a619146aa86471a0e04845a5829f01f2048c57b80e1195200940f580d31da201442de858b06ae0d442c2824708e604ac1bb81af1a8211a43e640f98b160d5c6a582e502462bdc20e80e1195200940f5858b06ae0d442c286470c8a341c6aa824708e604ac1b492da81c3048c57b858b06ae0d440708a0101f207bc62e869917a6191c9918d0681f30384500812315ee047460b80510afa163c07c8d5d0bbe352c20e802705da1cfc02a8035006e33546a7860d08110bb60918af700a2038450080f91aba177c6a5802702422d2c1ab83510f2a4ccc4598d0681f31c540918af702422d2c08e8c171da2162c1ab811301f20b9634c8bd281c3034c0918af702422d2c02885dd0bca35746a580270a420b943ca80e105da019c68342ed80a20d5c1a888b285cb048c57b842300a216f441583de81a73b440918af702422d2c028835706b60cdc19c82e901a60b9406782ed1952341c6b085dd1aba399c001800525d23172733c12315ee108c0908b4b0b164c74269910917a532d60f98423196930e608f812315762ec4768805103d607cc5c485dd179122b621188ad18e12f2608e811f179202f461c4ddd8b160d5c34b4d5f823a047c5bf80bd17bd2f4e7688bd31abd2806768811d023e280268ec30b0df534162c5835706a216140348067048211b46824ca7a4ea053261fc35b0692077c0d04c3b836e0682609d2790ed21c8a600c0bd17392f4e08e811f25852e86768811d023e347460080bf17412ede431865287cf1a1c1f345e18bc237225d7c6c70d8a18dc6ee4a2f8c1e3eea513c475012522ce0db82468def18e425384528deb07cc31146e983e6108c45946a789a63ae2345c6ef0cc9180e66084508b7f001c65343f18a2a1a9c27e438d8c1e49521aec005003637e20e7c1d902ad05f644086028293052435386a1187d05265178c1680a33b442c5835702460474089811f06a21614090805102fa052406180c116122aac9508b6f0e32108c0e783f10be20e345ba835d06161ba437e8b731192145440184d30d322dc21c6c17d0292030c06081cf023e04749508b6f00a20e3408f8123023a2aac2118719127e236408983510b0a1ccc3758b730a2a0b842cb88050b7e22f436c43f1823e05f40a480c3023a03049508b6f00a20d442c286eb18761a2a1c6c11f023a048458484c709a62dac3f88b70839f05f40a480c3023e0474060857d06a216141a4853b0a7e2dac5ba8bb7023e05f40a480c1018604741a88585039e0b843758b72839f05240be80c30182047408f853f16ea14f45b3860f16b60c1c2f88121161214ec5b587f116e20a7c0918aab25422dbc21181f3127e014408992a70b4a2d8c1ca8baf18fa3ddc0ad838d1f3a3c8a0a4c17d00a2048c08e8113023e0d442c7858506b62c440a48b611586073c2778bb5053e0fc42b38423082e30646088631144e183437585f116ea2fac457831503ca0bb485743f1a54205f458884ef176a134c089811d023e05245b08517039e0fc45ba853f0e82223c4688123158625cc02888d918321ccc5e986f50be21a1c37b4bd3a68e3d6a37ac11d02460524561817d1622047c5b084ef176a134c0e7851702260fc45ba853f18321d0402883510b0a1bac08e811f16ea22bc36286f50c3a3eda1f8c17d162213bc5da84d3039e047408f814916c2145c4b9805111b2044c1a8858f0b0a0d6c7338741118a0fc43188c190dd622bc43085bf248d0fc60e7817d162213bc5da84d3023a047c0a48b610a2e044c7338573263e2f0414f812315863aec6088f4517a63adc5f588af03ca00e43228c4300aa304c1f88c0c9e8b04740a48ebb182217c40e7817d162213bc5da84d3023e2d8428b81131cce15cc98f8bc1100620c414f81231586162c2c792e718862f34606800307a20e241fc4ebb8be2073c0be8b1109de2ed4269811d023e05245b085170226399c2b9931f17821d04447829f02462b0c4b988d90b1615f41ab858f06b60d24513860f18324b9c3128c430b4e30345ec8bcd0006))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc768811f1762048c55d81f31792012c61c8a0103d62e242ec81ef16fe07945c9833b023a2db40908b150692134c06a80ad00ee01e45d188090c8e0bb45ce40d580a603cc61c8a01023e048c55d81eb171201447688bb103e62f242ef8bbf0a3e107419c833f023a2db42de81130efa1dfc45e88570db2152c06a8bc2809b03bc07b8e110159012e08f8123157601340258e1481e7047408f805316da048458a812315762ec4768835706a2052407980ef006a00dc5c98bc3071a0af419b82dd05b62e245ce81af17a6134c07c80ad000a4c8c5bf40f980a2047c029814901e604745b68123157600d45c9803717860e345d882bd05b62e740d78bd31da20b745c485dd17922dd41ef80f701f20c242de877b0f022324691851b0c4e169c6af42bd823a047c7688053029203cc5b68123157600d45c9803717860e345ba871307be03dc0778bb10612048458a858b06ae044c25e856f17a60af43fe88c9174915be269829f265512f61ef811f00a604745b68123157603cc01a8b931da203dc0a48bb10612048458a805106ae044c1ad8003000a2dfc4248bd30e2e0a7c3fe88c90796146c25e8b748a37047c1ad83490df61bf432c85f1174605440ef43df82920d442c283de81e705241a8858501e60f7e34d86e681e7047c0298bb102422c540918abb12ae2364079800516fe1ccc3d783df05ba0b6c5c4812f173a04d472443df8242047c0298b150292048c55d80f3000a2dfc4248bd3053e1c5c5d8811d16da000c184805106ae044c1ad83410f460f2c1ef84bd8d6a0fde5ca819687bf047c0298bb1023a2db41848121162a3b441ab811306922dd484586c90a9a18fc0828e9700ee0a145d143cb86a2161437340f38b160d5c07983cb023e048c0298abb01f2015c6978149176204745b6830902422c54028835702260d2438b829f097a0d0403b807905ba0b6c5d18b89173a0a142f182ed8432166a079c11f0246014c55d80f900ae1d744648d2f176204745b6830902422c54768865505da2f4c25e807900f603cc5d18bc70df619e45ba42ed8292047c0298bb1023a2db4184805102260af4176834105ba0b6c5c48b9d0bc606bc198c6670b350bb608f805317623b44028811d0e321c4c6f58bc916ea1ad42eb859a857b048408f8053162a0a4c14c8ba3173a4a740d7414981f2047c0298bb11da204745b6830902462aec50081490ac6147c28d8589178a0af41768b750d8a0cc41fb80570eba0f7c4648c4687ef048408f8b1502462aec4ab88d9000e2eec77d83771eb90f7e08f8053176228041708715023a2db41848121162a162c1ab81131a5e0d0414f83cb8d2e2f4a198c11d023e014c5b68123157615f42c7803717861024029811f023a2db40918abb006e2f0c01a8b931da20bb45ba8149057a03e45d880510b7a17c4306871f19922f22176c11f023a014c5b6812315760bb45e18331006a28bc5c9433180a6047c1768bc31402052428d8bc5023a3b4428f85890ac62ec4170871501f22db41848121162a048c55d81131d2e2e8c94e8bd3053e1cdc1a0873f0f46015c0828003000e01ec5dd8bc7072a0f2a176c11f00a628040a4851b178a0474768851f0b12158c5d882e10e2a03e45b6830902422c540918abb022600dc74b8ba3253a2f4c14f87370e7e015c0038c0517750af63678a008293047c0298bb114020b8438a80f9023a2db41848121162a048c55d8ed1022605243508b7501aa2f0c01b854b1d2e1a9c5d1929d17a5035634d857d0692047408f8ed11402014c5d886a116ea1c342f8858b06ae035434c92ec8293047c0298bb105c21c5408e8b6d0612048458a8ed100a216f42c5835702261b6445d88c71192219c149829f17462f4c94e8b750a9a2e9207cc11f00a62ec408e8b6d0612048458a812315763b4402885bd0b16044c2b8856d083a108c20b858917922f0c2ef85db14022e2c06a86d9118e219c149829f01f22e8a06aced10afa047408f83490d361a84069cb750c121c32029ced100a216f446c8123023a034c59280bd159626040a482ed01aa0cc415e83070ec22f4c26983df14024a8c43088c11186231c3bf873f07ee02bc5e680ad019a105c395805287ef3b4406980bd023a048c5658b2502920bb406a830717e60c143388c0687bf3b440698b25017a052417680d5023a047c1858b75060e2fcc1828c0702462b2c16f80510b7a15bc5e484230df2160c2f285e3184e009c29083f7111e20b41ef43f78246047456584230afa0d2437a85f107ed1be62118025035a1f3469780590ce3000c0028f3d17bd15be2be83490bae182c1fbc70d25961c3a176c123023a3b4406980bd1596014438c8715179230f42ed8c27004e37920a4c123023a3b4406980bd159601442be811f069207ac0f281f30b062fcc5e485dd0292182c6ab41498246047476880d3017a2b2c0f98bc900a2047c0f585830bbe309c01385dd14021b140a48e3c81ab047476880d3017a0b7c5928113023e0d442c280d50aca131c2698c3517a61fc46f38b7510ce2f2c34d86e724e1035608e8ed101a602f459280510b7a047c06a8293053e0a646038bd317fa4a745ba81af14024a8c9388861117623241768545186a19c497c42ed8df619546ee41af8b160d442c28c8721161b9a06ac123023a3b4406980bd15960b7c592858b0226) (q (ReplayFast.packedGroup 6 0x2aac0908b09053e03e42c180d316ea134c02885bd0afa0d2407b8b73029317742f18b6f0dd217c46e4870c81f30b740f5886681ef014c768804b009a030408e8121023e030c584829f09a6048c555871700a216f408982e10db2219c46281f303d61d045b78583083a177c5b240d380a63b44025804d01820474090811f01862c2414f84d302462aac38b80510b7a044c356853f0616034c5b9851505c21b6446288c70e82219c20e842303d62d945b785df0b05034e026830b009614fc35680531da2030408e8121023e030c584829f02462aac38b80510b7a162c089858f01a6144c2888b6516d2176c2f28b6f0b0607cc16e8cb510ce16944698b630dfa1bec1bb85f90cae0f245b3839516d5034e0288ed10096013406080c301e20c2c29f86ad00a60474090811f1612134c38b811301a62d8c40188c910961bf437d86550cae2dac07b843909ed03de08e811f127e23642c5857d09660e545b385ff248d03c608f8123023a2aac20e842316ca176c5b740d3809a0c2c025853f0d5a1bb40298ed101820474090811f01862c2414f84d302462aac38b858b0afa0d5c08983510692001c21088030ae6232498f86fb015a195432c865700ee2d7c5b584b7050a19043648602809b014c768804b16220a7c269871700a2048c089811f01f2150405f8ab301a62ecc0f98423009a2e1407882e50a2a144c45785e5175103c608f804b1da203e405f804d170a048c55980d31766108c2a080531622134c38b80510b7a162c089858f0006001c5d380f1115e17945d4851310b220ac1e9836907b503c60258ed101f202fc08f8b1102462acc0028b7b000601345c280d31766108c0f9854100a60a7c269871706ae044c1ad85150ae603c4433819705ce04d45cc404d823e012c76880f9017e2c4402685130a222eb407b80511da2012c02680f9017e047c2898ba90a222eb40918ab301a62ecc21181f31292014c588829f09a616f446c811d029203bc01a8037015a2e345d58781071a348c5ba86230be6491a07bc11f01ee2ea20a4c123023e2acc21181f30b16161402b8d2f111e31c42d2847306ee2e9a07bc123023e2acc2c5858f0006001c9608ba6809b048c08f804b1da203e405f8ab301a62ecc21181f3129215040298b11053e134c38b80510b7a236408983370dd2200c2b9874116f61f9c5e080f106820b8c02680f7171a17dc923404d809a015a07bc11f00963b4405f894900a62c4414f88d906ae0d6c00181951e7a1ccc0a28ba10fc201e4109825a81e3014c768804b1622134c091811f01f202fc55980d31766108c38b8541022615cc5e0829f066e2dec0f980f506260c3c02b8b8d1742000c79e40d38246047c0258ed101f202fc559854100a62c4414f84d30e2e01442de857d023a044c1a4833901a62dec078857310b21d045e0882b118a06bc5c281eb02922ea42ed80f7115e2e2c34d869f100e2dd4189870d0c162e320d7c11f06ae0d442ee88af0c8e4c8c5cc41498246047c559858b0b1e07ac014805907c2000c003836907a62e9a07bc3390b7a047c2ef85db17161b6445740f180963b4407c80bf023e048c559805316220a7c38b8051023a107420b8ba91756177c5c280f703d62dd418b8149035d034e0288ed1009602fc19c8123023e2acc2a0805316220a7c26987170afa04740898349066e107420b8ba91756176c45780f10d361a7c06940f1817e047c0918ab302262c442a08339066e10745d485db115e177c5c5800503de16f40d786d901e223043bf80ac8673047c28a8513115e176c5d44337800a07bc172c04d0ae62f0402b41af8246047c55985bd022615b420e8ba90bbe176c5c588af10ce231c36c40f99da2012c0288123023a047c5618b6101f22dd40d78149083a108c6078c190bbe176c2c186c5004a38f207cc11d01f22f640918ac300a6012c76880510afa0d24172841d08462c746078c190e1e1c342ed86d285cb2c4408e8123158600140f7811f16c2145c14f84d30e2e16f40898bcd112215cc29e8c11057a03dc60c42bd8b4e31c207cc11d02462b0c7688051023e163c1ad80f925ce07ac0f2858317d6177c607841d035e182c31940f98096047408f8b610a2e048c56180531da22c4414f871700a216f408980f916ea05240d7841d0846105c6078c191822177c2ed8d5b0b0622bc5f582e90db20c5494d41af9da2012c08e811f16ea052429f8b610a2e014c58884d30e2e01442de858b0afa0d5c08983510b0a0d240908741118a218445786e721161b2431f863d1a0a1d8c03b8285096e307a0a4c3510b0a1a6c373926281f3012c08e811f16c2145c0298ed116220a7c269871700a203e408e811f16c2048c561858b0226163c1ad8149183218cc07b85f1163a182c60888030ae62fac4188bc1263e2f3401c83fd1886000c1c483d1181905262de857d06ae044c1ad834908461ba42b985f1179a1c3c38680030c6e0fda07cc11d1da2012c588805300a216f42be83490ace13c429e853b1822305407b8c1901f2307438740f9823a047c5b0812315860a7c269858b0b1e17c475a86f5111e22442348bcd0daa303207bc58f06b6182431940539da2012c02980c1023a02fc2778c1a80a7012c768858b06ae1a6402940f389620e7206ac6ad1a39014e08e811f176a030c5b8404b8b160d5c172805100a6) (ReplayFast.packedGroup 6 0xe946ef43e187c2007a48cc91906e9181660a8c6285cf18141738cdc966b027459a4c5d82c605cc7f24c4b83f20912623c7011d1e34c2621c3ab02e6375261fc485072530f61d083808e4b1c94234472f8e5e24ca61cc45918670e8c616c373266a30ae2428390816702cc05b84e5003d309e2ba857f0969308e12292f70b1612d260fc55125c930767d48372983712a41ce480b875a05cc4054c1984c6055260bc4d508e530563a587ae98230574098471b822a1c6a359c6cd0d65175609985d510e321c43d54c0f848a2dee190856c918f090c12382d5054215b2461c59916f50d661ac88c3118d3036942843e980f3b14600cd711ae52ff618c824497ef0f0400e431b86320c6a5fac343069e0d34142819702b12e662cc8bf496bb2e645fb8b5d01822ff25fbc0c318012e665cc8d07017e2fda18dc31b02b52fee3d881c11ada04c25f9c6bb17e52fd624a8f1d089d2fce17a86e697d7122c83b4bdf913638325ecc2691bae05625e9c5750aee11ca5e6c5810b0e11ca5e5c7010d812f260c38158978f166430885d70d812f164098372967b34045fa807b16792f0e2aa810a977f166430885d70d852d063418cfb0cf52c6e58d8bfb00f22d025ddc2a5016d2c6e03f807d16352ec62278bb108a52ed62da909497670ffc3148614976314942394baf82622eb667887ac975714a43714ba9a5ea02da5d3c4050aa2155c0c94ba590e619425d1c3a107392e864098b9d8f621f8c5b94b93845a2dca5a7cb4f06e52e36933925110c604c41b985ab0ca12e2e6d3865297130bd43724b85a4a211a25bdc7010cf92dd63d787e116e704c40ae9299244905ee182817a96e309dc1114b6f83b20b9224fc59904fe1c0435f81590cfa127c65e4b6d84ea088a5b5c363024a491a5b4c2b50a352d8e1d2837296c31ebc6314b5f8f5e04c25adc16316952d5e0b19092969709640a68b47a45235ca592c22d24b12c763a68878962b4c141b94b1185aa146a57bc373266a0e42565c2d504492b0e1d184ee956714941b04a8d8d0a1ad2238d2670fb633ba06cc22d01b111be238857f08dd28be0988a018c9216ca4d4cdb506e5255e1648244918f0dd4409880f0f6221cc854813286b304941b1926b10de0d6443987b10ca6173c09948c58dea21ba461c5c70b8604cc92d88730f59230684d85b7212922f60b183a3101522ee23a82490d0a19fa459c60f0d0522164428650915f0afc27a8cd0915b20fc79048a1935626a2353c1190d4d1c6e389871a8423060c1084897825233ca449c5b5202122461b38df483e316e40f8486186c63bea424c7191159205e094931090130494932480182362002390c1150e41197e2da865e8fe3148445047cf8a7e225a3dbc59f09791df608c88168ecf104c898476382520002135c18304d51d8632090888ebb16846c4471f824a1cca37cc7170ec50d06212834081a7079c06946f586ca4352374c4111a2d0136269804c8da7108c37a41938c82114a0c8c19306aa0642368c2a518fd1b3e2a78cde8d7f18dc95646b58c6e34d2338c1d90c31188e29188608c070c844044051863e01422fbc4df22111796195905c8bc30cac79c45df86ca3cd22eec4e3197917661598c4a8b13136467b4571856631aa2b7c31f151915b632082268acf16841c1451b8c820892286c53719b5142e68885b289df115c87984831bdd12f60db814288d30eb41b943f782b2056c0c0817f1dbd0f8615780b687bf10ac030438d84ea0e341e5cfa304450e3613a8223044e0bbc12343418b02161c213846d07010ce619081f703bd0cde28685750a150cce0ea815a865f122c1c842e79ba21eda172c27f02b50af631d82790445097e26785a50d2106be29486e682930aac12040f985ea1ae437340f782320a6497740f183ce1892069c5fd0c49014e056825f0fce1dea028c6bf0aa61c32026c29f0d21012e2be811d023e0d2402885bd1da2012c02680c10186034c5ba80f100a6158c2b3853d16ce03dc5b982e10db2230c6918d57023e048c08e8aab0be2182437a8b6e81ef047408f8ed101a62dd4025804d01860304028812315560f2c35a85e10b362d942f18583005238b2078c3510b0a1a6c37386d080a7047408f8ed101a62dd4029804b009a030409080c31612134c0918aab0e2e01442de857d02260d2407b832f060e2d6c15e80f116e61b6446287410846105c5b78b670c162ebc38640f180a2014c38b8ed10096013406080c3023a048408f8b0909a603dc19780d316ea0c145af830716b60af40d787cf0666048c55585bd0afa044c1a480f110b2348c07c8b6505ca05242c142e5805206b207cc0f10b7a047408f85db0bca03e45b742bd823a047c1a885850a2a144c5b98b650bc21b9a07cc11f0246047455582bd0c462d5c2f88151187d03de08e811f1da2034c5ba805300960134060812101862c24269812315561c5c02885bd0afa0d2407b889101f2160c16e81eb035e15b428a851316e62d942ed8b6f0c4617c42f0870c835f231c2de811d0226047c2b986d901e22dca07cc11f02460474555811301f215cc20e842316ca177c5b740f9823a047c0d740f780a63b44025804d01820474090811f01862c2414f812315561c5c028811301f2160c07b81af8a2a144c5b985e516c903de768811f023a012c02680c30226014c38b80c10246))) (q (ReplayFast.packedGroup 6 0x268c1aa834f03c204940738955004a0ba40d487cd1a5e01640018005017624ba1fec575069e039a02ac41703c204940938039062a18040e587d90fae34bc41188cf00aa0ff437f8025090626fc0d89072a6f715dc09385611b0e156c5418a6b236a4de632a86570cba29ec1458a08a11704dc16782c911b236ec8458d46a6ef10dc0305375859e0b54385537383a2055a5edc74502c22f6c0085371864207ec122536f89c61a4a9b6c49d017602429b5c5eb0bce0bfc66053698d6a33ec35f438f87560e3a9b3c52509aa153c1b05365870a0e1c6d68450a6bf15441b04a13870a0e0c26a8a12a58713d4841523d824e48f285ec0ed00811ace1b386b2a153049c961481b824e206a40bc367102d212608d8848a13f0d9484f480183de2002390c7130e4109ae1aa826aa08341043c848cb824e232a5b8c63916e1034e20a80d28e5f226485e408181021cbc1d1935e8e5f0204854872e9a07050c681813ea6c7070461d535b83a60912040d3570101498e93186c2a64308144e950a988b2437a7c6cc7d1a5902069ad8363211e4c448f7863702523e348bd808123d6357c5ca91e881033e348bd836323ce020409481d9260e4c847fa4f8da152479a040c363211e03bc0948727245a1dd48f391a504a633f49248c5101023cb40ae81c1056a026c7fa8f8d034149260949248a6c30eb40b98e52a67b058c99e535f825230aa66fc4f519bd4d7622c90c2a62304a4988535b86c6030c8f64de38252378a9acc457045a2e74808535786c64bf622b92fc9177115c1168651087e22ec91253558b6a47a2790c4571e414bb697690e2a447206440e925d0e72488a606c48318194bb62da90e0982308a46084d719ae2198a606cc0d087e20e441f922d0fc64964114820d25d930362418c0d24d94d4e1028630a6a3120c21f50bb819a42ea9a7c22900e94d361b18000a697095c243930aa6931bd45e2534789ea47ba9a2d18d0b724622892c127024a44929a1c20300c54d062ac8706a67f11847064fed9fda325a99dd2d71b99340e114815d1a050cae195870e8187121c12b81291a72205c3bb925d010e030c934468b8b721a2a39ac7351b994ce6916924ca66b0954926523da47a4932999c4571cbd31860778c60a6630274042532d8a0a012a995d20b0b72481a994c7e3202131460948c50a64f4c8c87353258b72455a991c5b921c54c8622b8724983b115c60e531d9086124a438c4f510e112f612084bca63708bc4575317a23a16e488c45d38ba604ba989c5b5241d2eb65d68d54a61703bc9858d388fef1fdc163531189ea0afc841c0ef210634e2985c777010d1a2e93588a30d1540be16b804a970b0d8c5c2902ea5f335fc97c53058c6e18ec8e7530388b2404297ec76320214be652b93070306335c0ac814103ea0c84978cfa30489259e1178966a5db1f440a6528f9f46019263cc129251e31e218fc31f0e1d31e6129889718f20532973c127248d4b6e2cd863d22ad49261299248a5af1f6c4318e0ca587116423488cb10254996092816324c94b062cc84b10cfd3876194860f1c394ab62af8408979309a45e452a7856a37826f1c2531bc54a8e1778240a543049c3944c5184a6314294ec39d0bba19fa674c3a119d1329665283b6a53708bc44b4ccb845e332a173c5b505cd4a1e2309278a50b02740395271a10a3b72937c1731aa9499691e8606a153115c0928363045a42a25dfcbbf0d861544931c5290a091e363c68de0a4ab12b491fc401073d10362dc840ca26308d45c650a9971a1c8a845c263048924ce1b18932a1130d8c3d350838f16032a45fc8bf1ae541de94b88a4a0bb126c810c3c30739404641f881318393eee40892971839224624388909d27094c92643f99d260fe27dbc6850dda19ea7d9c3ab013a05b40084fa988b611027cec207040a007a7bbc31d02193dd62cc8eb89ed3058c7b44f5d846a4342173c61d05cd3d160cc86129e6b16647ac4efb9df616842ce91869e47116c86b4efba3ba167c8b94cc98252332276fc5b523653aee2da91de9d732f0c95a85e10d913ade6dd862e9d6b01fc0654e97a3fe167c8c24c2b86ca48fc615491987ae246493c4e8f8d0a230a733c5b721cd38f611782129c23033423089529beb11845c64def87e63dd26f5cd0102c61ecc9338d549bcf1c043644c13824a08d4609493387ae1e9a397c12906ca1cba3dacc2b0f6a24ca6f2c7690fb51cb610183de8d6704a427a82bf0b6e1cb43594ddd803632dc0104dd787ae21826e4c20125e536d638081d91a59369e1248d4681b3036493a8d009b271d5c01e478d81961e343f04d8d8fc2084a69ec48b04ae34f26c4d33b1aa9206e1b2881a9adb1eec9134ccd8c3a05b466685b09ac321742d94d5f8b6a491a6aec1251a3b0d9468e4d5784a63cb26aac22b0261352e0b08d41a67604c269fc5b71a7d220e27588830ca534d61b287329a3b341c4374d1782c604c2680c1631a0134460ad82a302ad341e1b280009a0b1c043094d0184a6053266fc48519be30aa67bc09b00e50d6622b822d06b12d3e0ab815b0546065a517c173145d21c622b8b4e8ba721c42e94cf384ae3632678c27f02b1337e3da844299b708d422d8c8299ab08bc0394cc98002420c41f8440996b358c6314c8380e640846314c7f8f62318a616c457185931c626d80b498d7) (q (ReplayFast.packedGroup 6 0x4a44bf8115061205e497787f3020a0b0c4aa869b06021c244f18a8282f33b040778ea482ef03d40d5811b01a6015409b88d9024a04a450481c912fe045418781cb0592066412289bf051a09843f687e90fce1f0c3e587e502ee27cc17187fd035208dc76080cd26fd05de146830f024a049c15582ad055224bc53d89a300f21c5c0bb81790536000c2d38901079e29e20e5c0f5039225fc06981d90356015450b813711b20494113821f0c7618fc3848a831f46091417c82fb12aa278c05e912e839306ac02a813711b204940e48a17044e087c31d863f0bca2a0c7d1824505f20bec4aa89e3205a42ec89741c9826e06ac50480d303b2015446c812505924ad44da92df0e3a091453585790abe2a0c04b8633149e19741598a790d0217e48c940f58356034c02a88d903be17c407a897f039628240e48245136a4b7c38e8a6b0abe2a0c52783110cba1f1c37f87ef11a5072606981c9136a29aa0e4c125024e07244aa9125204e07ae06690ac839706ac069805503be034c09b810925be09e49bd41c981a604dc092812705f2466431d92df0e3a45a42bb9379150503d60d580d300aa077c09b88d9024a049c89280ef01ea43c40e48265048a0b2450b80bd12aa0be417e83011a2a089453f916b0b321a8454186cd0c1617a48b241c9826e449409281271dca3b840d5811b01a6015446c8a0903920b2416a8199048a26fc14682610fce1ff417582e914fe255429b86e68393282409281271dca3b8409b88d90252285c10f92cd017a45ac4aa82b905f209141468e0704b506ae0698137024a049c1a182cf064e0c840eb8329142e25fc8928a83017a2554966890913c645aa08dc11b120207ac4df819b01a5046e069853514f207b40cd89be81a7276c06981e703ca29e429a890081a7276c0d58055026e2364092812701a624040e5897f006a07243ea87c10fd6046c16482cf048a0a341308a0905460a944d1892f000a05da130c28d026e04a4093825b04ba01fc03c865514d624bc1598a7b0cb22a0c2ac93748237276c09381ab01a624040e5897f006a07243e987f306be046c02a88d90252285c0828955062a242453f871505c21ff4146826104890c5617e81a084c304a44ed81ab039625fc09380d3120200d40e487d30fe6285c08289550faa1fac1af811b06860c545048261142e242453f871505c21ff414a829314f615c44974315942e276c0d580d31202072c4bf8035026e01540f08125024e0c941378a8320da419c83f8c3b017a1f344f141cb93b606ac06989010236015418a81270e3a2a0c3ec81cb0be217ec3008a79149e10a495647d98e3a2a0c3898a17026e236409487d50fa60d7c3f587f30f8e1f641918109021e091404482790aee0b6449787fd05860a7c14c89e314f6321c4f947d98faa1fac3e387d7119e1c745418a0904c2042c6a1855f14d6293c32e86010dfd09865048129024e01dc12d8261052a0a4c32a8a7b125e139c34b47c7826e04a40938345051a042403b826510450c560d58055026e2364094812705920b3c95a8245021e01dc14682650abe2824527825b00721fb43eb81c883570c541898a830e3a25fa069c1ab13b6049c06981ca8a6b01549bb41ab80aa06ac4ed41e1826e236431f82d50d9206843638225044e0bfc15083250489034e4ed805506be22241ef8061196e293c2c38437144a29e42fe80d314e216944d18cbd14f506ae0d5937714f1041605e82df0581015609381e1069e1f1c4ed80551202081c0ff85350fb225fc38e8a83062a04123ecc9db024e0c4c082c10503951f3628689548a6b0154480820714f21f1c4ed81ab8be217ec2fe8a83149e10ac2ae8408820b29e44df81250fa64b74082895505d206a40d5802b0b7a172c51b8bef14fd04164df812501ce14d429b8a7f15120bac0d540558f8e276c1a781e1024e04144d181fd040a26fc53c805512fe00d418981c90fb234bc64280250052255442f8a36820b0d1c082810902ba1f1c4ed8125024e25fc01a87cd02ae41b23e6c7c713b6049c0f0897f006a0c4c0e4835f02ba046c1a781b1137e4dcc72687cd14120a449be87fc8f9b26fc3e389db024e07844bf8035062607241af810502ba046c02181371c9a1f3410b89f305c6200614b87fc8f9b26fc3e389db12fe0c4c50b82dd100104160ae87c713b60d3c0f08137024a049c1fe87cd20da06c44df805512fe393408247cd8f8e276c01a805512fd0ff613a8152820b4df408240558f8e276c1a381371e521c740878a830a72157c2ad83fd149e29ac02a8954820b01dc08d8127006a0c4c0e4829b0fb20d7c49787a30ffa041414885471412023453547c7868e04dc0e981fb03f207dc0fa8a79137e1c643e6810f12fe1f1c541870f0e1a18ec16a8a1706120b74113827910011f1e1a387cd03a607d40fc890103ee268c0fd8a790e32043c4bf89bf03a204dc0928127062e067c50b82dd100201dc3e382bd1a2a04ec9c0d16922d61bbc8b347c7869e07843e3937f81c62552400c90113462004497835501651f1e2a68317023604dc092802503521f1c96e879b25de040414880bd1412085c50b537d85d60ba4839ca7f0f7f24244aa429b826e04940948127000a0a6c400817705c60b743df89f3142e1f9c10b882384b628223e6c1f9120207ec53c842303ee07d42bb8575137e) (ReplayFast.packedGroup 6 0x29044f5864714790156156813702520b5416782c900aa236407b82450472098c3e14105826e04a416a82c900aa06bc62f825d061e1f2c3e081050f9a1b3409b812905aa049c8db47cd92be290401589c6820b1f2c3e082ad00aa04dc09482d504ba0c3c16481af1b0a317c16788d90362091411c92e5066e1e440698105054e27ec53386491521041609386cd020a0f5c4a6913f019a43323e5c12720691f1e214860d25c11f061568055026e04a416a825d061e0b240d78d85024e1f049728b188f8304dc09482c900aa317c09382ad05aa097418781af1b0a44ec97287c08f87034c19b47c19c22432229ac19d02750d7e093907f20f628e480742678472099c069430f8a4e1422156c2ad02f10b0e255830e855b097409b8129059e043c156813702520154028856f0573076413b815a855b04a40cf8129055a422c30942ad84ba04dc09482d5059e0b2402a88d902b6098c2848157048a3c4c1028203057109862bf850884bb04dc09482d5059e0b2402a88d9024a15d42a885530aaa153c161835f055a034c12e8f1b0ce231d41608263048a0744130853513ba36e446e906f17d6418229ad0f92326122c8be425d825201542a885530aaa153c161835f0af204dc16a82cf05920ad446c91250a6a1f0412281d304b91f0609480550aa2154c2aa854f05860d7c09b9125055a034c12482b5024a049c1328267054e43c48b4906d0f0e03bc4c78657130d14d609281270a6a41b46db88dc855b04dc16180550a9e04a410b85510aa615541af8125024e0ab415487c102a645823e0c19f02510ab609480550aa2154c2aa854f05860d7c09b82d5059e0b2415a88d9048a0ab43e081d303a2097489247c1824a049c0a98535040e23748364535824a049c30b89dd22cd0ab62aa81f704060814156435f826e19042bb82cf05922364093835f047209145d881b101ee05de2d0813f03ee080c10288dd0c2e05da1afc1370c8215dc16782c911b2049c069819d06be0a8c12281f70406081446e861713ba05fc83e435f827a16845d842c380aa04dc09482d5066d0b0631d82770d050986092897d149629d44eb8601007641d212ec125024e41b48b381370382077c0fd81f904c243c412e82c114b60b0c187c27901310b06092812722ce0fd401b915f122231a4161425d931e09744bb426181de4a2c4c7825d8bf2260a12dc56d2456146a0bcc125024e4582094c05502f20984092812722c204dc0bc81d703a22364094824504c63e8c10f412980aa04dc12d834d02f207640eb8055026e236413a827702a2338429a8065026e0bec17c82d900aa05e412e8261024a0b2c3e087c31f1204a41af895e82530494094830f12c626bc4e58a1f017a07a418482c10d9a1fd2187c1250d42251c18780cd203e0334077900c8f8736844b847c1824a463229ac1370a6a1efe31f91988a6b04dc28d833700a90d7e54c8a1d017a0c3e89686ef22550b86092917522f211bc8bb8d970d9a299a130c13711b20b840eb81d10392098412241c9826e08e413181c885c30c3c09b8237026e08ec0d782e104b50c46188919f08b642fa188c46108ae4312170c137047208ec46c832126e2091403281f7024e04fc2cf85a107d60b82187c13711b2049c31f8d151b9e089c11c832126e2091403281f7027e167c2d081a907d61adc170ca8923610b0e0928127270109760bc805503d7155496f417980aa05e409b88d903d6068412e8851024a049c0ab9160857304dc092812711ba41d483689dd04ee1c3a156c1250aa2154c30b88dd13ba41d20f5c13704b60c8c1a18179026e04940938c5f04b609bc138906d224a409c87880ef03d624f20bcc13704b60ab41918178855b04dc12e823904762364122829b8362068212ec51b1a2a0cda0bcc13704b630ec0bc81a084b715b4113863f066d05e61a38137024e0c941378179035214242bc855100c2237430c907d246627720d4c63f1c6634520bcc5750b0205e430c840513a6184a0bcc1270b023c4c030923311ba05de4ee907c82370c8c1134105a3461b348d040f782fe4dca07ac2db1001034e320822280ab04dc07a80f7035203dc50480f50236034c02a813711b204a40938177142e0c140bc8239048a0c9c194897f15060454389825d125e0a4c03c810504b5097638981151412285c18281370252049c14d8a7b052a196412e81058fd21f9c3f987fd020a0b84839429b89ce48bc34b417981ee07240bbc0f501a6015409b88d9059e0664122823902760604157892f00aa236409b82cf048a03d40698199047204ec0c589f3137e049c02e890101c625540128067202d03de07a80d300aa04dc46c832104c2091411c82a301ee285c0cc813a81ef0154069832111b204dc07a8261048a0a9c53d871704ca05dc4bf8239054a24bc4f9811b02520b6c18480f702f21fcc1604261847608de0cf819b0397371c11241c9843e04da0d5c13703530b2411d821e82f3034c19080f500aa04dc46c824504720a9c4f98a7b0c8e29fc0bc82d50f6e1b920bcc97f142e02f43df41778642042207ac0f5024a41c207ac1ab01a6015409b88d9024a03d40ec817704c609dc12282c9142e05e410c82fb0d8e1c2454189e3231905e609b80550356236407a817704c609140698151134609dc13a81d9023627cc14b8109026e0b2450b82d9024a)))) (q (q (ReplayFast.packedGroup 6 0x154997430f80aa0c3a1c7c055071d27ce02a8dd693d701549a6468b80aa1a2a462c05511891ca602a872893c701545c2489180aa22424eec0552615276e02a8d5e9267015449949d780aa3da24e5c0551a39271e02a9242937f015468349bd80aa30aa3d3c0550f4d26be02a8d348e4b015439248b580aa22d24d1c05518dd263e02a924691270154449465f80aa197a206c055081907c602a81f0931701546f4472780aa1c9a391c0550e45261e02a92529307015469c486f80aa21ba4bfc05524d5219602a886490d30154434459780aa165a4bec0551bb5000602a80008e570154395497980aa33924bbc3f5072525c602a8f9692c701548414861874a21824afc0551c963a9c7618f011e2a4d2c78f49598c6e2f2a4abc17302da3b8a4aac05519fd254e02a92c28eb3048c08e875890c30154430473380aa1cca4a6c0552111251e7d78e0b074a3daa3accbed0eb22bac01d8ac48eb3048c08e8758927b13ac15a804a8d4b0154409880f10221f8c439859704261a94329492f8c76088a488c1fd0329242676485dd22122382480c2af0e2123ee27080b491bb14b423648d98302056245fc45b117d234e1d585b31ab20e420ffc5a1031207fc011431d87462bda08dc641063a046a467c7eb016d21d62a9819290bf1b9437584ff0a5e0412411c4df089d200643988748feb05640fb815a8fe707540ab82050c291fc630984010e151fbe3878ce10ab2064a3f6c2ab01a51fae26d84e1089d1fa626b921c8fcf1354297836086470c8c04b810a8fcb0bec37347d98a921c4c0f985f925a51f568a5934723c91f4e2898805109a13f23e6c5f90c4a4c3437e47cb8b3e04fa3e1c32118951f0621d84fa8c47168409f45378a6e1baa29ac1b105fb062409f41ff83fe04fa071c2fd01c513ce34383ad18e50d7e1529238862b0a845fe430f86ce1cca181c62b1ac90b8622d8b2324f106b622d8c6318ce49e403a865303d20bac0d692d50c450ab644f922d246e120c12a8e7121e5078622d931a835707744ac417996362cf209ec5250aa60d8209bd069088104a60ed935a824f4524092d1d909ea478a02ac055025205e202ac12500aa13ac09b82d50c7e1b240d5813d0d8e236468a8227064a09140d881a103a607dc09f859f120a3d542798f13024a04dc16a81ab025204f431f805509d61b1c36488d9024e1c740718227064a09140d881a103f2074c0fb813f0b3e16844828bef062211bc33c866f137a23ec5318a5f12f2254c51a8a49082e1c5c262853b017e1fc20d5c129024a04dc16a817904723452094c13d026e049431f82d511b204a40eb81d1048a098c113413d826e049431f805509d60b5436382fb233104a609b805509d6049416a81e1034207f40ab4125827a06ac0ad81370356049402a8129039215b416782c901a604f446c81d125e106ae09281290356449a11bcdbb0c2506ae09b812500aa04a40e4864109d6114c63e813d04ea04140d5823721ea41c4077898f0d5a1a7c4b8898b0592330211bc125025246320e4d127231a13d48c141ab827a04dc0d5826f04ea04220d5c137027a06ac2ad85770af215d46c38f290252236409281c903ae07440848097046e16640ac82af048a0b2410f819b05f60be46e0846d01f618cc1f48d6515120b8481591291c2242e211bc13711b22db411382ab12ad07260ad813c8357043c96f8959021505de6c8855f25be056a0a9cd9d090a45fa09ec1790253054c09e813704720154093812911c20a8c069825c8253054c09e8129026e0154275812704ba19042298c17020904f609b82390392060429a4129827a06ac09b815304720154275812702ee1904229810501a631942c484670252072e8d8919d07ae40d20bbc055024e097209ec1ab026e054c11c805509d6049c0db859f1b0a04f4296818102ed06ae09b815304720d3437286e7036e167c0e581810279054e09b88d902a606ac16482cf048a03dc37381cb80aa13ac09b81270a5e05da0d5c137035606d411d81ca835704dc0a9805509d6049c37286e7036e14bc1878177820a09720a9c15302ee0ab409b81ab01ee09bc97b81b5046d06ae46c81ab07ed0ab602a812704ba05dc0a9857900aa13ac09b864108a615b42ab8559055a0c8461d81a1060618649194303824e277430b91b282ef054c02a813711b2049c16482cf048a03dc12e813700aa13ac08282cf11b20b2412280f7036215dc2ba81270606086c22985570ab2156c0bb8472860704dc16788d90592091407b8055024e0c0c320825c860704dc16788d90592091407b805509d6049c111825d055b114c25284a30511054e46c82ad036206d4122819b026e0b3c02a8127060604e409a8153043a09720a9c26f02a50c0e28d821f04de0972156c137055a0b2411bc23b060608dc18a42ad80aa04dc46c8127061e0ab42cf931906be07ec9b88245059e15b412e435f826e23640d082cf048a081409f430f826e236407b8245059e075c0d042ad80aa13ac09b88d9024e09743208453020a0c3c26a8361055a109421880e707d6168409f8f2906be23740cf81f7181d0ab618780e7024e0ab48db430f826e0154275812704ba04143208c650a62119c156903b237e44fc86691a307ae03344a642ad824e46c481a86cd0f9909768d691b709ea44da082c64108a1015602a81048253) (q (ReplayFast.packedGroup 6 0x6341d0883b074a27ea524ce19008a39024fdc121023e0474584891716461c8c01a87691c82395403884550e7520ee3ac8e2b008a395a3acc23d06b62f441ab80030e360634091811f01460e844fd88db0eb23a2471587330e462cf43dd874f0ed220ec01783d5029a159c1248f4901a60dac9a749fb961a1d661b28aed023a0484557814c8e371c6c05181230eb2238c39987bb13f63ba41d58ef293f715f42c2823d0246047455f811f155a02f456782d5017e2b4c28381211542028c1d08b0d074a05341248095088a2b4439d80691d091d66051811d023e04840038b0b162e2c3459180351c2a0334720471b814605841ad823d17a20d5c001812b031a15f4091811d023e16143ac8007155a2afc05e80bf159e1c6c5694759847a15f408e811f0b0a04845858b17017a02fc5968b330e370b5428440a3847a2f4408e81210eb21ffc0498475014639847238e4b119620fc2218f8f09d639bc171c2d50095028e08e8121047a1d6404984750ffe2f440518ec31dae39d4465883f1d99028e11e8121023a1d6404984750ffe028c748844309d613d402582d51d3d028e3ac8e2d13f60474090823d0122024c52787ff0afa048c08f8585008a033446d8aab153a2ad439180a3014a0e543a2874f156e003c016802f082207a4282804b15764dd410b8513157a2a94171871a8eb31d647158e890eb23b2c066823d17a227ec0018759149127ee3ac823d17a2048c08e812113f63c2470180910492006c50b815d00a92d9e27a8442969b360471249fb8242047404987ff0afa048c2c785850a0a27ec025819f1c0a0cd4581839507d2396c51a8e2c967f11546b34b3d949e08f2591c36515da052a11ec23d1e612c7e7658b0d9d1203347154957961a255c78c4b1b9032228c6b94a7f9e1229fc6fe4b0d82c205b47794aed8e661eea56fcb87004e2b7a221c367088528d6091811d023e28d45768b0d191600945c74b0d806a00e46124a1f8e6635b24a3d23712f9110e56a844286bb2e0c586806b170d03260648789130d08f611e835d0ffe3d82205ce571e1215f4091811d0b1e0d6c1a48f7103be102c0e38a1e847b163c2c5823d06ba1ffc1e48335128e1d6258cc7331bb12c4e2be85850a112bde0cf81d91ec92bbe025835106920b5c31e859b06f61142548c22b1759289e1b288b4847b08f41d0875986ca04740908001103a289c1c8423d824604740908093003a11d411e8365000220745488390847b0d7408e812101261ffc0918121003a082c3ac823c95332a646e6423d8246048400e835706b61cec0cb8eeb1c0a3e140b98357023e0d440908e8d047a29e45bb4759888a012c0cf8758958b0d6c1ab818d06a208f408f81211e1e3a347758e0514f205845bb4a7f87563c6225ec35706a2163c2c285a10ace12f41f64817807e4ac40a5435d86ba205c1058a7f158a3c541b2858b06ae047408f83510b0a0d6c1a4812108da0904748822f15de3b5c7188733019a1bd43f08b9b103a373423082491ea6025439d84751b3d2bbe40b820b06ba29fc5628f150b0a162c236835106ae0904748822f15de3bbc57b815d1fa52bde1b28a0918c52bbe7778e0906ae047c1ad8121028a05840c68b7695d7058469d4ae9953233ba40bc35d023a04840488093049211d41b288170e6613ac3f092a700952b1608e812104fe0242558c9af0fc11c8632b8720952337c41d58e6294ff0d741c4883b8b1615f408e81210966024a3a8c57d0b0a14121aeca9106ce082c2c58357023a0d442c2812108da09041ae8e891cea2ac441d809314fe11d474d875125fa3a123a8cd7f1be61e4439d85a107aa0e840a18e9503460f9c7208e190ea23692558c20b06a20d5c1208e79045a2ac422b8e850242048c5818df3045a04740488249175e05cc74a435d84160d441ab82410b0a162c2368a910afa048c0908ac5045e116c5778b3f15d23afc282804b056a084c3ed9267026205741ae4ae982462bbc08f8b9b0b1e161470f8025004e325c68481b707d92b16548822f15892b761b3844115ab000441f4ac584160d441ab82410b0a162c236845b1563047408f8b9b17f202fc05e8cd0952304740908f6715222abe1248090954b048c08f8045019a2ac2548ce91024229fc08e809308ea2a4254cc7330fc12a467d08dcd0fba227c6b98f98951300045e24a4f823a04845274a358246047451a8a89152200ac560803b15a92a46091811d023e2abc01d8aaa9513047408f8029006e009c5ac4a359512009c51a4a898246047c56e802b156d1d6670287591ec12a0e31b8b9494ff047409084b1012529ee58f807f169929e6798822f1d1929d6242848b1f4129062be858f080a047451b8aa51a4a01e461449479482251c7a44a639c8a298c6f84a6b891625e23acc7591f09299e6bf83911c0a0eac7c247598b1615f42c78389075610141e8875894c7262c7204a5f84a609647a14a5b8b16163c1e881211e5637fc79d8e81075605b46de4a4f84f20242525c68718e529262c583570246047c2c7835b024206541e88e03156a2c4c0028b7c9483251c7ab83ab1c0128f66b98a39914625fa51bcf6107ea3e2a51ac11d023e2e4401a8b66944b377c000881c943f331c574803717d1287611a817316ed285e1b28f6094131ccc3d749fb8afa16140ce932c8f4f0d8c23087a680ab) (ReplayFast.packedGroup 6 0x162c0b28281096e04843c481231606163c1ad839f169e076420449578afa028c2c584b702421e240918b0306ae0d6c1a48289031a03a441dc9571c1637ec0b18dfc81d31c6c08e812101d1141e283807f00fa4aea283c71b023a0484598807917b9102e38d811d0242102c5a48b5088171c6c08e812116a201fc03e8b2685030d5c1a882470f1204840918b0302ca028c1ab835b0692146c0698289033e2d3a0b2c2810f120d5c1a88165048e0b8e2d0929082cb0a040b28b1102ca0a042be85850a0a0b8a0b2c28102ca4a421d4c947187d05963c483570b420d6c140863b06a2091c1118277031e09241a4871b0246047c090816516060df420583a91dc639fc6fe8d81046a027458743a986a216143c4859d0dd616841ab811f06b60d241d48ef71d7e3bf459d85b70d9a03344b0898e88171e241ab85a106b6063c1a885850b3a1bac08f8fa71f5a3b6c7058e950d9a255c0668b8087531e242d0835706a2091c2ce871b02424cf40b181a708163a6404e823516510df63c483570b420d6c0c78351048e1c6c090850682cb1e242d0859d06a20d6c0df8357050218ec123822304ee063c1248b130e3604847e9816507520df4283ce191c6a38947108ded046a058c04e8b28875316143c4858b08da163c07d437d80961e24051858f020a064c1be8475142e067c5318ba714690a06283828107511d4638088c302a2184a283c75107530ea41a885850f1220ec2ce86eb0692012c4ac82d685030ea42c5857d0b0a0a049b4850885030a041d4878910760d6c2c7859d25e6129c2be858f080a30da11fc35706b6065c1a8823f023e04846ff8ee71e76287474043a99076141c090878902462c0c1ab85a106a208fc2ce801d00360e841d4837b02ba28dc7738f3f1d02389c11a81a71fd928de3c4859d0b4228dc53f87af14b626bc7b54a7f845a04c252dc7a90f5e21b44d78f711dba3dba51bc35b0b1e4bcc1ab811f06a20d2477b8ebf1de63be459d8e230c3a08bc0668b9e8a0f0d6c2c787890b3a4bcc1a885850dd60d5c2d0823f0e360d2409081970a0e28dc77b8ef31df237ec59d861d045e02745a14a3786b6163c979871b024208b451b8a5b1f4e382c74a809d168a2d0c49085cb138d296e116811d023e05cc6fc8e0f1c2616d430e89f717fe2e7c05e8808946f1c6c08e812116522ebc03c8bd48a0f0d5c1ad81970b1e4bcc38d81211bfe3b9c79d8f3f1e823a040b9861d1669102e6f681a71c1d0a0620580a306ae0d24140883b0b161a641a888c30a0e40ba205c3570f1220ec2d0858b0d3216640518349050219fc52d8789107616841a4858b06ae1a642cc80a305020cd433f8475094e102c51b897894b70d6c1a487890146162c1ab812306a216140908c2308da2c0c562450790761e242c583570d3216640518349050219fc23a85a106b6063c2c7859d25e61c6c2be85851186141c2538a5b1dd23cac78480d91ed5296e38d812302420d94513897907420fcc011861514fe07049248a5a8817028c1ab834905021c6c7958fcf081520ee2be83510b0a0d24965883a95573a543438e9a955302744c18aa78eda01ba552c5b50b2d2a8e2db85968f131e247a6493d8e36260c3c5893c954312144bc4a4f9542293a3c4ced106c638b44c387890e363a3472d80cd127b03bc062893d018d2a86091811d023e2a845b28025158d2a86091811d023e00ac0148aaa92a7396c7be871b12a63e4a54fc5b90e512a762438442949f048c08e811f17ca2d640138ac092e703bc4b94a49874a427a063c0ef018e261a4fdc04b0afa1614283487d890a110a41dc2d70a12012a3ffc15d03822c8a3e5c5a10b351d661d0873a8e37028c75743a98b3a492a19ac0a31c9639147318e5101b2392211ec0a30b1615f411e4169866a255c051858b06ae0d2414083a9165e05a479d8f01075a297c79386370b36167434c8f3f0cfe230c2538f411e6e071c2da83671b6105a6051835706920a044ab858b06a2163c1ad81691e323b8c12b8f1f075a18dc782859b0b3a1a6411f92f3045a31342d28c4e8753048c09083a882d3048c08e825302d22f5c566803718a50ea65788acd000e2caa1d3c1b70f950cd61ab812306b6048400e8194862f08b45d7423da596282c25b416981460d5c091811d06920484105825305022cac5eb8acd00f6001c62a839515e105962c5858f07a1044e12b8f1e81a318fc16a8226819f0b542b640a38146033c70240a381460e8419a40cf814608f45e88123023e048406780d10012002c5a68a9c81a308f45e880cf0006028c7128d8102ca05a2067ced10006028c08e8121019e1ffc048824901a205940b48113000e247402a41698246047c0908aad000e2c2a0b2c23d17a20d5c1ad81948227033c3ff80d1023a048411e80910492000c5e8835702460d6c0898195157d044e11e857d0246161405f80bd029a1eec39988f11ad6240a068c0a3047a15f4091811d023e1614090800900162a7454f80bf017a2a9c6b58aa2819f028c11e857d0246047408f858502421c6c0048169001605b40b28a9d153e02fc05e8aa715460b5428382c326ea2aa42a68317161a1c4c051811307520e9c74a80d1019e201a38dc0a30afa04742c781210eb2001c38d8b0d149203345918e150382101443e471b81461d64003823d06b62f441ab80030e36))) (q (ReplayFast.packedGroup 6 0x2ec6498015004e2b5a446c413082232441bb8c92900f02f40608be11b2a326a08ac2d90e861e6c17f82fb00da1154033834d069e045405d80151922132440385730e3236e464e480785fe0bec1a78419083e0a766498c9d0bb6491208ac58709ce139426d8063193e324464c80130e2e31143b3829d192a1ff47d281e31911011e6478309017a0d341a78101020601dc05b85710e22161c25f84e5193e3264648807f191a2b3438b8c8f061202f408a82d9006a108464488052552037c0238807053a22346224acf8832201495480df004e2b360308ad680cf019c59b8069192d019e036806716712b1e112828283cb00d40f280568f8b045420b80370f892b1605d835b054a155c04c47c58a961f12044c0891e712b06296842d06b52afe32e86fa957b2af455f8b3100fe2caa55fc07900f6315255ecbdd162e01f45eb4abb8232134c3a04ab78cda3a1a51bc423146d2ad603d80ac956718e42518452955f055c0ac88e10c461f9e19087e6955b128491f4aab88ca0d6a53fc42707a129e61b2894721e529d6679926894cf1a4c1e884ad073d298e7f0822d1fad297e87a822d2205296e856816d216d293e0b18fc6948343ec880848321fd1826304842906b6127495247d3928e377a37cc3ff06b50c8e191810e8b7f08bc85945839b2e45d423090b486db08d411690d2867b14f420887d2853312fc2bb8587023211d414c806700d2326c64b8c91193a14ec26f87190ae6215c64f931f0e7a207c14f85a504be1be4056848b076d0a662c3829900060cf40318a4e867b000c25f8587023214ec19e85730f32018c3c285bf15b10cf638c8cab018239da14cc4bf0232160c29d82990ae61c6419e8cab01820db214cc799263e1e140578299191d160e25f85771952326c14c836d017a043c2c14a3783e6015a37cc1190006018c51b8a41149e145c29d8a5b0e2e201495486f900ce32440038ad68df31be403b807b01ba04342c14a5b9966001c5734a4f995e001c5714a41948232c42118ada9483001c20f8ae4946f32b40038ae0946b0e7c867855106b5287674e80ef2565285e2a8852508ca0d6c21e8ea8823f024c04c84e1023d284e10b809893f715542ad819292bf489c6b7808692af16e4675417d8c3a05f44be4187830a061c1224953927a3f641178fc4927b08b411a8fc891730dec3ae839c916b18dc6f3488b8aae0e0c212878890a3113c60f845289671354259436f87460dba025c04b089d20ee113822306360bbc122404b80964d923f3c04b251d1f0e02587c28253012c09447898096284a3aec04b0fcd1c6e0259370827b012c09e46cf80964d9a18ac04b06291ae6025910487ef012c1fb46b180963c1a2c8c04b1f01163e0258dac8b17012c820458580961d72178c04b05e115f60258e7280cb012c03245078096302225ec04b17cd12de0258be28897012c445443d80962bd2205c04b26110df6025885086c3012c2c8435b80960d82122c04b04890d5e025813d16810d46025839f0aa2433c2278b9915650d262db86cd12fe21cc45c864d1f6e1ac219ac4df0bb21a641368096865f09fc0ac867f05620a0626f8698847b229443b8687047a17cc2d785ad02ba0e840ac839d047f092423a8d72847b1a1c45288771986198423a8249073a05641d0843c837709e4917418d83760814311416986ea494443241658096149423584a7219e4d7c1cf41218126047e15280ba82270efc60d40e98e661f8493440a38f22065a025ced101d2285c2be8585022614240b2858b014612ec1a4835100960b5c0c982b512a504762ce838482273b440518789022603a450b81650e360d5c1a4818d0e4e48dc090832f023a047c1d084bd0512033a090ce3b1cd63a6c066893c823f03a450b871b031a1c9c91b848b14ce047638d80e90146044c0b2858b0afa12ec1ab811d06a20d24090824716220a1453c81788227044c22a80e91ec2059438d8a7501d2285c4c19295087e3df2089c0e9142e05942c580a30afa12ec38d83570b1e0d2408f804b024608f431f86bd050a10140898a7502d21ccc52087bb0c3207640e0895f14be489a11ec1650b16028c2be80e90976047c091859b031a16142c787890b3a0fb450b81650e3629d43c48c3d116906360748f60824718f4225411f81d205942c580a30afa12ec2c292fa822703a47658b1f127a395a074c351031a0d24089804b05ae04843c4812316060ad4051816506ae0a141ad80e90b42047c0ca815b1a8e166c505823d073e07040cc8d5b0d72102c1f99319028608a40b4823f04263cfc7a0861d1e7508fe38d835706a20d6c1a487dd0fc21d5c399804106ce03bc76c416982ca1c6c7288e6b1c8e3984061c3670185047e3c485a124e503a6090878902462c0c1ab835b032e0d440c6834900960b5c0518165050a1c6c2c5857d0b1e16140ac883b066a03a425b823d033a1674577837d07da05a452780ef1bf1044e1a480a302ca0d5c0c6828502421e240918b030b1615f408f83510b0a0d6c28485050c7a1a5c2cd82410b42065c0ac883b01d21b3c11f811316f2315c5958c4900ce2aaa089c71b14be044a074c50701d106363c4818d0b42166c0c687890b4218fc32089fb043649ea0c6c1210f12048c58181650146162c2be835706b60a0425b8a1d031a255c41d85078a0e1c6a50ec57d0146) (q (ReplayFast.packedGroup 6 0x15fc32a82ff05ea0bec647830b002a32440818c9f099e015c0f283011706045c1a7863325e617c436e85db0bae166c649863908324bfc29f85031935040e0f282ff05f6005464883011706045c1a6834f02024bcc08185db19461a642ec8695192612fc26f84d9166e019c2cd866b083232646468545052601f439842c79926325c64d84190f9d079617d82ff0e321c4c38b8c9d1946327c081c34f02020d342cd86670d2904062eb92f280ff0d3434c405785fe0bec00a8c9106022e0c17a8c8f05b20d3c3cf805719260404769807e820315dc17f82fb069a133c34c8c9e80ff1e7c29c8117159d015e17d82ff00ae2b5c1a7806080af0bec17f82f5191e0c045c1879f002a324408b834d05b2108403f8101166e134402b8be10aaa15842af855b1936328c64a8c990d5a1c4c18587670ff20b1a02bc5770a7215d41848057006e3254205855719463264389807b0ced015e08187a10f361cfc401833f00ad040618082ff05f62e0c17a8c8f002a32441a6807f084214e408b834f03ca2f8402381010f421cfc51b8c9d03df176c97941e58aee14e42aa85610ab61b4464d8ca31932323435687130616130c57f8abe820310842bb85390aea045c01b8047192a1e6c20585571946326438984c3100501fe2bb80498006001c05d8b36802b0c0417f82fb17060bd4647834d05b200543e28ad70dfe0d6c3cf81ef01ba037c0138c930092000c05d806706ee2f4a024c2d905f60bfc17a8c8f06022e0c08b80150f8a2b5c37f835b0f3e07bc06f80271926012429c834f00fe328c2b0840b17c232541848103082e1e8439f8a3703ca3274644860b0f3901fe16c82fb05fe0bd464783011706045c00a87c515ae1bfc1ad879f03de037c0138c93009214e438981010aaa15442c78be1192a3264778807f082e1e6c64f8803098e0b162ec8b3682030b6417d82ff05ea323c1808b83022e00543e28ad70dfe0d6c3cf81ef01ba037c0138c93009214e464d86ad020213ec602845b192d040617f82f505f6323c185834f10a620d45e088d1146e1bf464e85f10f3901261ad8539136601240808be10aaa15842ad8c9b1946326418586ad083a214c41a87f911a20b1455f8b1882030d6c29c8309006e3254225840b0aa232646518c9b0e261ab420e8853109620d43a1880311a2040423e86fa883b13ec21d8c05192d07be6478b8306b61e7c29c878f11921e6c42581ef083a2f84184803702023254225840b0aa232646518c9b0d5a1bec24384fa883b14e42aa856108d6326a0f7c78f10961e6c4648799191e2e0c3cf8539022e107464c81ef17c215542b0855f1936328c64a871306161ab437d841709f611e42b946ff85f60bfc1808b8305ea323c16c83430aee12fc27184d709ca1bfc64f8c99166e0a7c3c1c80701ba1e4c3bf80ab0f0601dc0868be0908f000c03147c5869e32da3cfc0bd01822f842aa8c9a883b14e4647855b0a9e2f845ae81ef8612040a00ac30105fe0bec5c182f5191e0d3416c834f0afe14cc29785291926326c06087a30f261e543bf873f002a1e7c5c18c97166e018c001801710f6311200acb83192600546478c9b01822b5c0139014802b019c05d8dc1000600546228ad7004e10740f780588f47037c06e802700ce2b5c3cfc01501751bfe26e84e500cd15ae17f82fb096e01fc64a82f5191e0c241808b83017a0d3c287856b0a3a145c64b8c9b0aa21b3c1ad8c9909c2137459b8c9100f60a7c080879f0efe2ad427ec003000e018c56b44b785fe0bd417d8c8f06120c045c180bd068615e42c384fd0a42145c6498c9b096e10c4217842519222b5c64e8c950b4a00dc08187a11a463d6c2f885f919461adc38644fd85fe0bd417d830117061b2c207811508aa26cc399829d9132194a08acc8f017a1c5c08b82d9192e132c402857325521d0c06e804700cd01fe17f82f505f6323c1848301170602f438b811705b20d3c14e8c9900fe04543c792a90f36212c081803715ae018c00184fd192e132c43f8805166e104c00a8c9089fb0bfc17a82fb191e0c045c180bd0d9e1d7464d855908d7328c35684fc80ff0bec17f829d19320c045c1851d00fe135464b411585f60bfc14e8c9905ea323c1848301170602f438b8117069a0b6406e846b192e019c2658711008e01dc08a87c515ad11ae17d82ff053a326417a8c8f06120c045c180bd0e2e0d3416c852f0d9e13543ae8c9b0ab2328c37f84d3166e1c4403b84a508d51bfe17f82f505f6323c356830906022e0c05e8117069e1bfc19e86fd192617c42fc8c9d0f3b176c318429d85fe0bd417d8c8f06120c045c180bd0e2e045c1a6834f098a1e743cd87a310061054208829c8f470d3c1a682fb05fe0c045c182f5191e02f4184879d0f3e211c26283430a3a145c64b8c9b00fe15dc27084dd166e324403d838b0926195432b8ca30d6e1c2a03fc2ff05f60c045c185171936143c03f835a8f3b131438b81170206040401b807700f62b5c59b80630026000c00a8c45192216ac209838b076e316442c851d2476325a37fc11711a21d0420b8acc80ff0bfc17a82fb191e0c241808b83017a153c2a98c991946195c3ce86ff11a21e8c080807700fe01ec6468bbb166d1e7617f82fb069e17c42fc8633193911ae080879d25521e6c38b811701be11ac4468803099e134c6488b3706ee) (ReplayFast.packedGroup 6 0x145c38c8587081e045c17a8c8f069a1e3c95488c9100a133c64f8697156e195406a8ca280ff0bfc17a82fb191e0c045c180571936030428b8015081e0b641a18c9300fe14ec29e8541193232545f0842b084e2b5c648802703e6037c3ca873f19da01640038b3680ff0bfc17d8c9305ea323c1808b8300ae326c06085170e320054207811705b201fc64f84b717c2022456b802701e2037c9718c9881130bec17f82f5191e0c045c18015081e161c38c80571936030428b8581022e10d464884cf1006212c04484f881e31c6408b802701be4aa4402908709a62cda03fc2ff05f601fc6518057002a161c1a68697156e199c2c3858108a611b203fc2ff05ea0bec64783011706015c64d80c10a2e00542c38581069a0c2c356853f00fe327c34b86550df6233442680a989f6022621c846c80ff14fc17f82f505f6323c356830b06022e0c28b8719002a103c08b834d096e2f8403f88d10e822aec2628b37022a326203fc6fb0cae196464c808f1919015e00a85870b020c0417f82fb17060bd46478057193e01fc34d86dd0d6e328c18580a91926148404480af9932111423640a9881e10c4216842515ae324464a81f30b4a15243e6407f85fe0bec02b8c9f002a15e42078581068601fc218842d084a2b5c6488c9503e6133c2d286e30b7a189c2818889087211144218c990716150c24686550cae1c2c6514089898a1c6400a840f0b020c0417f82fb1706045c17a8c8f0616108203fc2ff0c3600542c086e30bd616745e64057802a161c03f401585f60bfc1808b83069a005428e8c9700ae0a0464f405785fe0bec1808b83002a145c64d8563068615ac6ca8be0809b16f45d5401586020bfc17d8b8305ea323c1a68343002a324402b81e5020232740548ca3009a0d6c36f852f0a521c3434c8c9b0be2327c2d280f102063252026c2ff05f602a465180151922040464e841f00ae0c045c182f5191e0b641a78343097e02bc02684d909ce326459b806705321adc385866f191a0a4c3c1404d85fe0bec0578c97097e02a465180151922040464e841f00ae07941808b83022e0d0c64f85a501121d042b988031162223c3cc884b009a32640f3870d0e1617c432a862506761a420f3c30105fe0bec5c182f5191e1a6c35b8c9b01821f02026c30105fe0bec5c182f5191e0b641a184db166e019c3c2804d0d6e326a044c2ff05f602a46518057068602242f8870d0e1e1adc64d853b0a7a326464a849b0805022617f82fb002a32440808c9d193e169405780a91946015c1808b8305ea323c16c834f0686022464c84db166e019c02686b7061101363858c7d21da1954339804d044222a486992a9057e0372044c2ff05f6324464f85a506022e0c08b82d9068611d429d85430a8e13a464d8c9517c21adc386860f1912079c1868089191902be17f82fb0152328c00a8c910202327420f805706861d7426f81ef09c2326464f86b7166e1694386870b0be219541a9877d03ce150c644860f192902a617f82fb0202327402b801519220cfc1ad80a909be327c2d2841c8153015c19f835b097e0bfc17d80151922040464e841f03ca0c045c182f5191e0b641a783430152327c2d280af0b7a1b7423585451932136c59b806721da1bc4379804d06961882235c5bd022e1d04424888f15ae188442a85f919123e9464a40a9897e045c26c84e719322cdc033854510ae15cc3bf879901ba02f45f0810d00ee13f405442c78ae61e64163433f83ca0bfc17d801519220c045c182f5191e0b641a785330a5e14a46498c971936132419f40af85fe0bec00a8c91099e015c0f2830117060bd464782d9069e02bc1ad85330a52324c19f8c9a815f0bfc17d841d05ea323c18580151922133c0808c9d083e07941808b83022e0b641a783430afe108464c84db166e019c057854d17c2023c6468659009a10ee45492a9058f201c06e40af853e045c42b86a70efe07cc16380ae8843151432b874111a21bec34d86e2883b0bfc17d80151922040464e841f00ae14bc3ae835b193213842a286570efa2cda078c5f105fe0bec00a8c910202327420f805703ca0c045c182f5191e0d3416c834f06b614cc2978c93192e0dac264833f1946183c64480f1111e1e5c3fd87850772019c00180ba8613325c6478b83193603046488c9d083e2cdc03382990f0a32643ca84d91a46327c7ad887f058f211c56b41ef85fe0bec00a8c910202327420f805706022e0c17a82d9069e0d0c3ae8c9909c20a6459b4103992e132420f81170a7a1d042b9888f0f3229c47ad8785188a2b5c03380132685040602b82ff05f60bd40808ca30206182c0d0411581161c42081c34f06861c3436e863082030bfc17d834f020207bc649410180ae0c241ad82c705fe0bec0818c9f002a32441808b83069e0f5408a854d0a8a2f8464c875d09b6325c033836b011e323432c90d902020dfa08ac2ff05f60054648841900ae0bd4647830b0206327c26781e506022e0c08b8803119210742f892ab0cae196464c8c8d0eba04540478be0883b0d3c319433f822e030429f8ace86130bfc17a82fb191e0c2c00a8c910206327c26781e506022e0c08b834f0a661b842948c930c62326c20c85f10d5a14fc73442c785fe0bec00a8c910206327c267805706022e0c08b82f5191e1954184835b0a6614bc29482c68613)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c11147318af2161c25a470d846a38340b18c7f11351bfe3b8889a8dfb0e8c6be46fba6de1a4c23283848df3058c6a046f389be17dc14582228da31ad42cd86d10d7d1ba61b388648cdf31a4258863919a608849188a170cdd0ea61b383a88dc3034c36fc6770ad91b4e1b285968da316642c4882319f519de177831b0fea19da35bc45308a21ab6250869188ce0d6a0f9c1f31c1919de7d182448ce72a941fa8ef4852b0e8c14a8e6c8cdf3c74474466b8a4a0d6a334c4990162025a333c15d11c118c620086f8801b1d1c006462788564b22312c7270eea020a310c7450ee517d62418e37072633143248e648baf35cc043856b8ef2229a2b4c59902b205040ab87e7027d15960ee8d2d064a056a2b1c3a30fa5152613b928c8a8f09644af451984c62362281c23900c913f62c392d889f701146c9872689d303b423a809889a7129c268c453089e132e1cf90cf0aa2149478e835a898316e42cb44bf8c72129c5d844b789ca13842c3857f01f60fa218ac2ef062912be2718696891f0d9c39344798aae1e22178c3190286050415182f088d7168497c443b89be1ad2210cad5087d107611792d724b10f769128de525090f2646784e117761fb21dcc5a1028604fc114815d250a37541dac4550eb10e461eb8df6871710ac1ad436b8d0e4cdc4be4219842e08647b241038206052a101c20300b90d4e12a8f2c86a31a1c92b88010b650d2e1cd839f077a12bc1ad433f982a003a19dc39b073a10942c2432f84060182194cf9b02850c362fa85b0861309fc17292df01310a660b68f2d053216ca008d31500210a66124868505310b7e010801b086a0f2216cc3ad02e604c4163d0850b650b1612a8a4a85331664255867e852b11d493f83728503127481040af85be02ba055c173075604c43d492370e8e21b41c88ddf0022003c2d885b3098a0a7c05585f50da6348c3c0425f89560cbc6694221895204020f9c86310c907be2db89a283cf079488d84a923d9079625384ab222104660ec8f8d1a8d04560148d82820700e400741018b320d4422940f1873e433c20540df9e520b0a06ec27502b5036e0fc891481ab08141518244817b0bbc18c87c8815f02f406e40a9823214740348730814f135c1ca8a7e811f0b443648325044d02261df839a80ff1544204405986521c2a026c467009a0e1a02bc3470e150136233859908a101261698244808f08146a940158b4a329412f401385fe0bec17a8301069a0b646478b83022e005420785870092325c28e8057008e2b5c21b8435085610c464e8c91192a324c38c836b009a019c05b80bb00fe000c0098859188a31642d483b8809b0bfc17d8015008e2b5c0248c97086e327438c834305b20d3417a8c8f06022e0c02b851d081e045c16382ff05f600540238ad70856325421a8c91086e32741808b830092325c28e857905ea323c1a682d9068615242a1853d1946326464d86b7156e31f43858c9f191a195414a843b04bd011e024801505f60bfc1808b8305ea323c1a682d90686011c02c8569009a324421684270866324c64a8c9d004e15242a1853d03e6328c64c8c9b0d6e2adc63e8c9f191a0a54403830501b501361a182d9069a0c0417d82ff05ea323c00a8049008e01645c18c970a3a103c40380dd0f261e5439e882b009a32740448c95084a324c013836b07b9022600a857905f60bfc1a683430a92150c29e854b1946326464d8be10d6e2adc047870b193e323432a829504bd013616c830105fe0bec5c18049192e147417a8015008e0d0c647880701ba1e54415834d00b210a42178c951926152429e80271946326c28c86b7009901665c180571706325c28e840f022e016464e8719058d016664b8b83086610bc648838119260dac013901a808f0d0c16c834d191e2e0c02b8c970a3a161c207811700ce02dc0238c9d086610a42178c9107023254649836b00fe009c71480890ae5011e033834d0b0e02ec00180b700ee0d0c16c8c8f00ae325c28e840f022e1c6402c8027192610b42128c91192a01fc40188590f36210c62c804717c2022c64c838b076a1164247407f8a86152c64c808b17c101660f98c970a3a103c02c875f255201fa02bcc970a3a161c2b284c9099613342608c91193e2cdc64c842d084e10cc55b8c93192a3274651830b0bf2015c3d180bd022a2f8202bc78f119229149554049802a0bfc17d8057193a10cc6488049099e13441628c9e80930c0417f82fb1706005402b8c9d085e324c290843715ae009c2148c95086632442c3840f0b020bd4647834d05b20d0c0248089105e029c4128369076a1ba41c580af1935029e5e6801481131e6403fc80701bd015e00a8587081e0c0417f82fb1706045c1a6871900ae326c28b807f086210b42128ad71922325429e80891932130c1c58857103e01241da83691799022617f82fb00ae326c00a807f084a325429e842d192210c456b82f5191e0c045c180c10a2e1c642c38579081e160408b83430112327c26785a50e82200c447884b1eb617c42fc8ca30e1a1a6c054408985fe0bd417d8c8f06022e0c02b8c9b01121e1400a807f084a325429e843115ae145c38c8587081e160408b834d05b21a5c55b846d0caa19a465184ab061617e446787d925fe029c59b408985fe0bec02b8c9b002a01fc2128c950a7a10b464883011706) (q (ReplayFast.packedGroup 6 0x1154025405793a6015c7504bcb9fe216dc7f5400d888601f4006430386063ee233ac6751d452f1e07e8d0d17792f1675080590e1618541a39244927b096449e8e9c97830964944893da45219923acc75912792ef60b685b0975b05fc0c082448b13162415384af07392c061b58f9f147923761c288dd07052ae60fb921e805707ec305862e804b009455c802917790096012802b16012e9e1678244973f18fc7194b9b8c7e0b442b6851b064a38ca5c8c22109524c3c5058850971f16d48274b8ba2de449c8c1808121e9039e0738301037217b25c3d32b0b6e4c4a5c2c36723b12e0e36d85a2970316646df4b7985922de25bec5991d464dd411342178aba1c2a100c2170fe20684100861296f30bdc0d0413b836204ea5bbcaf515df16641648aee963f0744442c2c9048905f6377817c8f87115c4428b0481670f2c13185730b324c1c0c18b1f16ee08ec3e180b296ef386c0cc822496cb15cc2cc8183163e05643f58bba96b308a4111824916592c6e58d8e6c96a711d418e4b5182c620f45a6cc7b02612d261b18a88968b00041d088130fbd2d0e22d870c945f217493383ad02e628bc72f4b3f9b5e16ca59ec36310ca21bc9338b3b8e7204c40a68b3984522cde12480d2966b0894113825b05420d0c1234215899a08547274b3386e62cc623a8b3e91a705cc46942c1888a0b0415c8050965f08a469d4b2d960a41dc6b94b2b8dda20ea594c457164f27ac8084b1fa60e060c00d47f38fd62ec20fcc94f0bb24b0200dc021003607e465b47bf90be0bec3df46d389061b4c94b8f8e8fe331f458f41d5848a1fcc0ea815701aa1fc258fceb1073d2c5e241845b0841021e0778485010d2c4e2538100961f08b458c4a098da21c046988497178e18a425e48c98cd22ec238ac7150e2e19323ccca091d5515ce13a83ca89b708a4930821889932324111423f879608fc08040af8a3a02ba08bc4db0f3902be08b84c900da15cc3cc80ae961b0e6c3984b0b855602ea584c2a30552034a57fc43100bd12d626b84b488e311c44684af5830e055a578c3ad1ca52bbe0d0837d0449287e6dd92f287270d941c980870eee260a1c9c3650dea20741c9803b143d2b9638085bd188e16042bc85bd0a0a3cd2571cc470b0e4da251cc277079520ee3438a390cc10f2e3fa8599079620ea459c15b11660e7a570c7bf1a16098c1224adb8c7e089c363822505f60a841224ad988b62b3a56bc2b511052b561de849507391896077809d0c492b4623a90631fb5197e0ac815b02ba070432f4acf86ce3322565d06308ea2b2a566c76f2509191e56686471972192c65f46478c92191c65d4acd9942327c3228c9694c72af40bc817302c6298a565c45b046a3b34560883702ba1da467b8bb89583318c6b18ecc84130abc104417d8b6a05f2449c4f5239d197e4498d210cbd2afe0ad8d11169e0d1c1424abb8d0e121c12b8d711d89220e2cc8883088114de1808536956b351447bc8f707352a560fd862e94ff0d9c4c74a1d84aa2872520c1631481230e22d86bf118611d434288851d9929065208d5494e30d9c4ed4a5b996a3ea2527c5b51df5291616a891494831c7c3d74a3786ce116c4a349158b322452512c25502c628766538e829377075c1224137826e01d24d9c1a7138d268e11783dc928f260c3b69284922b49543809263116923660b6860691a308b426648cd8d0e2a546b948c98cee089a462d36d0131142e1d5816d10da142a198c37b06624dba458c4dd027922a62128479108f155c6c7479b8aa2211c3cd85271841223613f809891130894178892e90ff418c1df887b08f20e6a43dc3411d5913360b981308153133405448558b320d5a3cbc3651449014e14980528ce70d943cb43c986ca19ca1aec6410791019e033835c8c13116c20e441f8aba182200ac41f0029054e03b8152909b0d9c988472586c61c92417c82f1b89023e31f808e90930d94552475f85521d7a11bc1d1046d1fa621387e88d770bd435d484789ba2b022b0c52917e50cae2b0832a8e5f1ebc397484586ca231200bc435002e4d0a41ac9bb02ad20be2d08b071dda17ba008c3ab02da0044727482b84ea025a3bec77d0acd10861b38420904b05747f74823886a017a403c19703220a8c0ad48018aae156430c47fb87ea481a3fcc4290c311cfe677822d0e7e1f6a00ac4cf00291f6624d835a8ecb1f343b2916c8db32134422451f8a3e1c642e48b530db11f4e52087d3235612148dd47d3890e122c8d347cf846a42823e6c22d045e42c23e4c4bd1dfd1f1698e8802863f156418f47c18d8e154c36147a384323d9418c82828ebf07f497447138e261d7c52d47a1840218ca3cfc5270a0a15e41f4479d8a4e153c1ad479b8a4e1544282479787ea16e44a383928f2b2e2c1094793845a069c67a8cee8f1f0f1c39d84e100391e1613c81bb0956014425d46df96e209dc36f44bb8c821a0a130c54f04c212ea3c1c1c714391e06408929718391dfe31c84528277062409d477d874e011c76a47678c7e2b2a1c7c365071d127e24f92ca864f0c9c6cc475f82c205cc86347438e86429c230910c8eb305cc1b6474388b6115c8514741840a063a389cfcd149e3f12273c713215d0ace27382b30d2d1cfe431864e8b1b46b48fa911301b2471207ac7130616163407a46bb8d760bca39ec64104ea) (ReplayFast.packedGroup 6 0x261450c89f7015e256a054c7171466249451189751296280c2a6829f00f202a2033d1ff230a412c86f81a700cd176e543898914362a5c53289f912ba28b438c80af8a9a02ba2e9c36323b6477c8f0814723b915ae7ac831f1e15156e25687d88a7f277c54a8a86805700ac28b863d09fe0d8c1b291d708ce1142015c5170c7a00ac0278f590a2e00ac027836306ca11148eb858b22f60d948f485390c7a411c29f80130d860ad416a8793238514fe1b28229045a2c448e1453986ca069c823451786ce0d948f244f7878a0d6a015c36706ca479427b86ed009e0d8c1b2847523ae47b428b85a123ce26948bd8cc3113a499c43190db06ca479c34391e9046a318c633925702ba058c2e591a5150e00ac0ab451786ca0d8c8eb90db09ee47b48a5851709aa119c82380e5019a479c3498be48a2f0d9431e83630096475a288c3652296436c82380e5019a24fa27bc7010cf218dc32a804f06ce0d948f281e709ee166a009c0130dd513de1b290db06c6475c2d0917b046a47ac8f491e70c3a0d9c8f280cf2386090c6f589f71d6e469205bc593034e058c2e9408b97761fb405b404f809e0d8c0458b85094e4784254910b08ea476c1fd908d0bae133e0779148883f1bbc3438693152d104e04e90d6800b0d8c1d091e1086a476c9b786871ae6104c485889d000a35821fdc363170a092412c8257233a1b848e0411592261bbc8ef404f81162f9c1b38365022a0f941f1879d06b614e425685570ab2156c5f184a120920e6c1df8c0523ea4dbc7fb868714aa29f454b8989083e2994267851113be13dc964884f121620cc027803707f5107e1b38a7d152e1a7c3778a9323f2176c30844119fb63ffc7fc82350d0e299449b89f900d2090c4ae852b02090f6e1ed8fdb1ffe10447fc43db87b6461487a918b0d0e027449b43db87b6045c88a8411858e318a1edc36503ce045e3028dd4822b16741c3808b0b3a0e0c1dd86cf022e2f3c5f385bd06ce0454484841f06b6143c233853121ba41247fb91f507b61a1c8fd84b11506444c47d882f013a441c48b8517124d0f6e1b1836714fa295451f895d0a7a10441ed80cd1d66209a20fc08b0b7a0d8c1b383650a7212b42ac8be3094241247fb91f50d0e29f454b8a55147e144c20884cf07b6277c41392c91062242c02283fa822b022c2ce838307760e8408b8bcf17ce0d9c1b28593083e12b45f184a114ce41248c18ff723ea05cc34385b3147e228443c93430f62045448544cf86ce070430c860123f1107e1b3835b08ce460c7fb90dd23ea05cc631835f8f521d1c060800e86570334861428da03a40a482590350e1a414208bc08b072a2d52060c36720923fdc022909081170d9c1b2808b23c9009e50a88f1004e2522045cbe706c60d948eb859d0182045c20783e30cb20d7c1c383651fea026c7af8f6306c6475c22a844511f645148a190db18ee01dc04580d3051a0abc0f391c311c23354117917b0eda1dbc4fa89e5132e25b44fc89ed0f5a2264128816f0a821a242898c6710d6194a08bc0c106c60d948eb8be706ce11d408b846706b6128c5f184a506ba0caa08bc36506c6475c2ce838701820d8c1b291d717ce0d9c23a83e5022e0d6c08284a317c61294195c4cf238503061b290db0ad603041b1836523ae16745f3832b083e0d6c1f28386883f0d8c1b291d70b3a0f8c32c837f0f223fd41d0917b013a479c0b98235099a079c163c687058d0cae1b2856b01820d8c8eb8be708ce11141ad840f07c619647fa809d014a079c88881e506ca3d7c7b18be70b7a0d8c8f386870d2629f451f851307b620b4414888f100a14fc2a0853d152e262452a8ec7083e0cac4ef8a870be2208232cc3e3078a2d522b5c0c106ca2f9c1b384750aea128c2a785590ab62f8c25291110ad6111c26791c30cc601e44c886590de62622331c36306ca475c86d84550b3a479c37986871ae6283444e88630ca208a411a92eb05e245ea267c36521b6444412b84ce8ad70d9408291c304ae436c267d1e708f330046e640c186ca030486d43b392721a7c49d40c186c60d948eb8be706ce11d41d9868501820f941f1835b0f3a128c5f184a52222104c12b91c30c821bcc0824413810a15ac33140c186c60d948eb859d070e249c1b2836323ae119c23c84110b7a0d8c1b38467088a111c49885130a7a0f6c413884b09f203040728916818302fc060891b1e4a248a1d9c3651ebe3d8c1b191d70b7a0d9c49b8be908aa119c22289310766249c28984cf0ed624a429e841108260f6c3b988270ed2212c66a84f9238602fc794891a8ed70d945f3855706b6411c2158517804e235a267c927088a24c423384550b7a01c43b58775082611e6494844b16a9104e289836306ce0d9423a853d08220f6c41388291062212c40283fb09f21a240f380ef01050ece49b8be9088a24c422a836506c6475c2ce8f5f1ec60d9c23a83e306ee1e2423c89250a72128c2ac8be3094a24a4267893b0d0e444420986590766021462c877310b21da428b807097d30d9449586451272411c6d58917019a452a5f3c4d709aa04741b183670bbe12548ec4be58d0e25725f1d1fb094247b25f0c487046a116c4868ecc97bb38344d7889896570b5411382251c6609245954bd7836e37125eac63d06b612f42528452918f090c31e88c7019e0d3417d87a297a3))) (q (ReplayFast.packedGroup 6 0x3ec193453da40a1b348ff449b92722a4c4878a311516001c2d28ff881f70e141c0859918ca0e6c21280fa86a30efc2a68ebd070203ec2cc8c64864f00540ae836523da0c9c24d91e70a1a04344d2868707420064532893706a201ac86d450d86ca013c8f481470d9a47ba24dc32706ca411c847804f23d2051c8f78ff50406011424d86cd121d126e47e8147009e0d9428688db21b601b403488ed11ae0aa494f4327802a0c9a1afc045121d0c9e1b2804f23d2051c8f780790d9a119c371810d013f0d948f6936f06bd005603c8147009e0d9432a84a7094612ac24b81e523de47a484790470936119c231835b0dc6436c48080030d9a0f1449c8a31013e00541c188a908622964487803700720c9c4c6401582ba0d942c985a1197a45ec54981a71fde00542e887aa89370d9403c84a7208e013c8f4814723de125c31c8cbd0d9a126c2d0845122f62eac0d38a9314d2272432481fd037e0bdc4fe449b8c72012a193c32713c1118e1b28ff523d247bc366836323ae119c47d86e305ce436a1afc31f23cd04361b291e723da013c8f4836323ae051c08691ee863f1a1c54942e7813a24e2158d3310c42375205cc36723f6013c8fb8147017247f2051c36720923fdc0ae918306be3fba03cc36506ce47941b18b8505620efc03c91fb23ea013c8fb814723fa2694366868715261b8c29786e50a660d3c1a680a285630d9c03c91fb23ea0d8c5c2804f23ee051c8fe810d934a1b343438a930dc614bc18f40b9a3f24d0430e86ef151d01e6027814706ca0d9c8f284b1095a126c65e807923ee47f436691f5017247e455a861d150e2a2c37186e50b020bec15889f68173013c0a3836506ce479425884ad00f20d8c5c28f6d0172287c927874081730d941b391e506c62e147b6855b093632f402791f7028e47f436680b9150e2a4c29986e5147e0bfc2e689c481730d941b391e506c62e147b6855b009e051c25884ad00f247dc8fe86cd222647d47bf8f7b0d1a0ac429f8395077e02e47fb82e708aa0432173c50f08c614cc372879105cd118e1b18367151629a452c89fd1272187c3af809d1392118c2e688411486201435c853d150114fe1b2836723ca0d8c5c28f6d009e47dc0a391fd0d9a47d40ae839b0b0a460c09887ad10e6194c22a831f15161694518431f8a660e02173c34f032d0ac61b2836723ca156c02791f7028e47f4366864905620b9c2d28a8b0a5e2982173ca310a5e288a158c36506ce47942589113095a0d8c5c283bf01723fdc086c2b112561d7449c407986ce47dc8fe86cd22260d141a682a3055e1b94507893900f204344c642b1813a43720a3c04f06c600ac0028b8505ce051c7b68a1f0a7e0c7c25886371c5e1c049658d050ea2180c1588f16863f0d9c002804f00560b9c1b18b85028e3db450f90dd0a7e057423a858d0b0a460c63187ad10e61ea443682350aca47d48fb91fb134a1a1c92b85af063e27e22c6d1f51d4234c41cd86ed23f60e846618687167d14fe17381cf028d0c7e2e5837d1389051e002802b06c62e1443d800506ce47d402791f723f2187401582e7156a0d8c5c28147063e168451c9183238a08b412189f6863f00ac0a384b1000a0d8c5c2887f06ce00147fb911323ea013c8fb91f90c3a00ac55a90dd18e2027449a40af8b02161c05742e786ce001429f91fb00560c7c17391ad06c62e1402791f723ea26942c685850b423a8495c8559238a1e241d083bf058a3fda2c6c36723ea1a1c8c18367229a41240d390dd138a0334071895c8a7f00ac18f82e7000a0d9c8d68363170a013c8fb84b1259616848fa91830b1a14fc0e08d051b920b540d0453f86ce333c0d39048863f0b9c18f814786ce00148fd91f9009e47dc8fa89a50c5a051a18fc367000a47e417391ad06c62e1402791f70056156c7899091073647d41d083bf0c3a3fdc46c8a2b17790b9e0028367235a013c8fb802b063e14fc8fc806705cd14fe96583ff15c90b9e1b3800523f200ac18f84b106c600145c283bb009e0d9c8fb8b0d07e610942b3918305ce47d218fc363000a2e140158f6d063e14fa057c46d015d14fe1b3800523f247ec02791f723ea269430e86870a7d0c7e1b3800500560d8c5c28f6d23f2019e0e39090800b00ac23a8495095212842538067063e00141ad45ab9eda0d6a2d4c5ab150e28b42d489aa8b5716ac4cc85a5134d16ae2d585a71451176e077896e800b0ffc1b1839b1eda0f048f0910b07f6001218fc63d0056129c25084a9092a0d8c23a858109fe141c35b852f23c2442c36086c70dda0ad453a93752381019e01584a70c7a019c2c084ff063e14bc283431f8d8e0c7c360456b921619144874445931219144c64005800a3fca057c3bb0709019e01580670942129c3878345156e0d1c027863d0ad6111424a835b0c5e15342e94067809e18f401584a1094e15ac27584a908ea019c057844500561254250835b0a9b0eec1c084251d590a7e323829f0a6e1a1c904918b034e414229bd1ff230a069c825429f94ca27e43258a92815f18f436182b506c645248f0910b07f61e1c84640a9941e281c32589e480cf013c31e802b0942129c2b5849506b612a47aa8d4d0dd61efc1a1834f069a0434142802b094e125434b804f0d7614dc222840f095218bc2e983bb0b161c442ed871700ce02a42d28a61151e) (q (ReplayFast.packedGroup 6 0x3db40049093014e159c1ce907108ea013c25384a9143e42648328b5b20f1029e8498ad51eda00241df8fc103da1004053835b08ce1e446b385d520e2420484d906b057e11c20f6d0931eda0e7c9878475009e129c8328a1f1f6a426483c8b5b20e102fe1b391f906ce47d430d8f6d017e013c3159063073a018c7fb83a105d2057406081ec85d30d9c28840bf9eda0d9c8fa8dc913a6287c10282070c4632048c18c5d007902de1b38ff7230646b40b0803d8182238a004c0b706ce00241b291e50ba2418c1b380091fee47d405b836523ca2bfc06080bf02ba00f430d8ba303db16c458e800e817f0d9c004842d0ba100f657f80b7001203042e8860106ee23f41bc83a1120e0d9c8248ff723ea42447bf8f7b06ca47941ea815d001e346c3a4874b03da1d4c9578877005e16cc28e82e9073e0fcc21e803d007e240c2a08313017e13e4429868f10cd18060048367016e0d941ce91e4816f0d9c1b2800923ca174400a80b7086232042fcd1f50a233fdc060842d8172238a212d1cf0d9a472205bc0b70ba10b9e1248098807718f4227400980120d94173914b21b600ec0c991c3089a11542128eff23dd10961178365057e084c3f0810d8ede49e4823403b8ba2002408682e7084a1554673852706ca436c8a5908f208e039428880cd12a200dc01d88db14a2250a212c5270bf24bea086c2e706ca411c21884250af216048a5908f21b60394066895111b600dc01c851125be250a004c36505ce17440278015085a04342c08431001210be00f8ff4885b10b42e842e78ba21804173842d885a02da173c5d10c0618046a184a7002a051c027810d0b0210bc4d286e30b52424c8a791150a7a0b9a331c3610739135688d864509a918061cf86010ba1177e32385df0c971a1c31045df8bbe29ba323cff9013a437a322d11b0d0e4452310cfff013a439230fc07d00f625ba308c6cd040518169008ffd23960b148d94603a61e12a4300c39d06ee1e6c22645d186c6180421285d08c03180c1b185d18c020d9c8ec85d107d1180e1b1860106ca475c21683988c03013c1f545f98a5a2aaa2c6d1191ffa483c2c690e2883f1874904841f2415177e03d89888bab12f409145d18a4e14b4226449b8b52126a2d2c09d123900261b2814723de00548f486e30d9a002224dc53d093500264878a31001226b226cc35b09b2137c61045938c0217f4547448d86ce0d942a1848c8b1f1db403a458d813a0eca2b5cbd30899156e49a893b0bf6247a1d9c3b31261153637784d514ee196c508454b808a05b440b44d5952e29bc32e8a0c88c72a5c4ef85fb150d11166e2894125450b9e077898c8407080c54540b7821a135c05b836706ca479417384a30c7231941ad42e7828e013c2869019013d02de08683770b1e0de426b8015028e013c75e80b70942129c254810506b614cc37d8c7107b211147fc853d222a0b9c86f444598e200540a3804f063e05cc0b683f9155e46d414390fd232e1a1c12b8a0c87b3267c4d68645135502de086837706f23af400a8147009e0d9c05b855b0a663fdc8fa91fd23ee02e436689ac817305cc0b69183155e46b205bc10d072a0f540a3804f06ce22ac8fa80b7178a02e205bca1f1f6a02da086c10d0a5a013c1f6410d87b20e6c08640b786ce460c8fb91f5235a412405b81a70c36187466791f90827070430a410d86ca0d9c8f2804f07da319431c810c87b30f641b3804f23ee051c8fe873b23061b341ea83670b2641240d385d5046a43721ecc55707b231942cc878887f3463487a8fdb2166027449c86cd230d0f662ab835b092a0cbe24b810c864f13543484203953617e452c40fb8b92270a050c98d0d3e2642042c44512f501e61b284632221005603c815d009e0d8c23a80150bbe477482284950952129c88591e10142026c15792b707f602143b9877724ce1ee47f7928922e6060c8ce40a181420cbc03c80150bbe0d8c254910b208a423407d8395040600747f9420386c6011420988d681f7028400a836300f2177c25391e1028e478c02791dd01f64d048ef93530dde2a3c30e91da81f711d40278147002a01e42ef84a1094e0d8c254910b01f61bb4990861081f7177c1b191e102ba2f048ce932107f6185402c81511421028600a836300f2177c25391e10952442c822804f07d642340a391e323ba3d2c7a7840f01f63fcc101804511ae23d405083d9022a17c41ff88f9064e1bc42a589130bca237a193c36507f104561b191e1028e478c9a0811481f7177c1e080fb08562fda07dc39b0bbd005603c8327092a12a407d86ad12020054581842b011100561938079092a03ec35683bb09522404027814708ce1b8c00a820306be153418f856b07b602744d2853d126e1a1c90886cd241115ae49c800714610c7e0a39001009e3fec3668fff134a0c7c7fc454d921e235c1ed809d20021b347fd43dba22e1b3488e40fb80f20c9c25084a9092a00540ae8147009e11d41a8820301f60e841dd835b26de0f6c2c78533020a14fc1af854d0b1a3fe22a6c56b204641442a6903c8b1b3ffc7e88fe704ae11e22b5c04521324194840854d84ae0ac229fc56b11f90d7e87090e7203a3f2c82f86cd06bd0f6e00a832701f601e424a936f009e4c841a880a7074212a40ae81470f22064461b890126820f6c87390df21ca107c87140fb80f2) (ReplayFast.packedGroup 6 0x804233834f0bde1f24373420181420d9c2fc419d804e038c1b291a5038e423a071c0e3033906fe5838d44833b07040ab40e3804e17c4102862f0142002401385f1008e2d52050c02703820d8c050801501c502861b1802703820284071c15701c502861b180270142038e8ce81c7211902861b1836723b20d948eb839d0202166c01385f1008e0d8c1b291d70382056c688836723b218e431e91e10fe212bc231868723b5015e32084d0804f0d8c02b908d06c6015c8ef836523ae0d9c8ec81c10142470401380e3002a128425384a902ae4784143910b1eee467412a84cf12dd038e1b180a12382009c15a836323820d948eb836723b200240ce839f0202452482284010b36282c62d863923c2038c16b82ef05ea49ec2f791730f264772071c36306ce47641b291d706320c6c93b919d221609642ed402786c60d9c8ec836523ae06848a48027057e478c002c005016f0404505402786c641141b291d7001202dc8678cd9004d02de1b1914906ce47641b291d70952442c6a1897281430d8c1b291d706ce4764320859b014215b428d81a102722de40808b13009e051c10081be81430d8c1b291d706ce4764320859b16260d8c16a91e3059245241b391d906ca475c3208b91221603bc794859b016e13ac0c9804f09421b945be80a0816f0d8c8f082b5229203bc1b391d9130215bc30c885108ea0fec3c340a789ba135c6b3409f8aea15dc236402781c6009a02bc057038200241b3836523ca47ac05391e70516119423380b722f616842b3809f02ba23842fb8a0b23de1f9419791e91f6a1b3454585a71525027e0048567078a0d6c2d0836506ce479450591ef065e47a414f86e30d9a128c04f432f86ca0d9c8f285a114160024158c1b7105d0a7e1b291e9078a0d6c1b391e523de1b8c366809f135a18e43828cbd0cf502de1b2836723ca0a2c86d846708ca11548f38235016e0a7c63187ad10e63834329865123da1a1431c867b0d6a1c148f7835b0d9a19648f4429f86ca057414f40b786ca013c0a3801523d247bc37180b6853f058c0ab91a485170d941b391e50012479c3c88381070e2c1c8bd83c7078a16648f48451089e12f400a91ef175602de0ab86cd234a058c4d640a780ae0d940e080091fea029c2b3917b23ce0e040b9836706ca479422a90db046a318c3d787ad0ede21cc9428e0d0ca244448f681e70d0a18e433f82e504921be48d240a780ae0d947fa80a707a20d9405b91ea81af00e484740b78866109c20940a786ce0d948f2800908ca1e448bd80a70742135c2718d6723ce470c0b988d1045a1ea45d7886d049216cc34391ed0c7219fa053c36706ca4794232800906fe1664197844e80af002402b80a3877a3c741c04057814e0a7c831839d00ae16742d083a106ce47dc05181c102ae02da02bc0a7053e070402b839d0742002483180a906ce47e47fb9091051646b40b681c3038a185430980f101ae0ac42978791016f208c05b42b18012266c4d38367135a179c2e491f681af0d9c86e850f0012064400b8dc10f2210f4298833101ad0a2e1b3800920c63fdc1cf815702b63444200815d049202ec86e828b238a2a448c1879108aa08bc6e683dd0fba444c436889f05ca23348fd428b82b609241b392b901ba09dc751911323f60a2c04e82b1126e195c49d40d786ce3dfc0049049018223d447f890711ae240c46d890b083614ec06b86a6853f029c0548057002a0a7c17fc3bf177217642d4429f8382029c02b801502ae051c02780a900120d9c8fb91ad1fee05b44d3899b0b9217344d6899305fe1b92054c36723e9029e02b81c10012021405383bb077e02a42cc859d0b420dec110844f08a2141c00a84a1094e0e545d5815706b61a4c30a8379240102a605383bf07760e84004808500ae07041bb80a90f221154233835b08e228d40c9877f09f20e7c0ad840104923ff487191191346472a054c0090382029c1dd83bf06ee144404280570152201c0c88347069e0d540fe839f02b60a7c0268193089a0d6c2058471050a18e433d429f8012021425e84cb035e359c17485ed04860a7a054c0090382029c1dd83bf06ee1444042805702ae10b48d79201230a3fe40b089ab13421854505859b0c26100431c8641081619d4901824308ce0134294865b01511446042936f0d3218e415383870d06119c078442d82ae00241d083bb077e0ddc042842d08ce144431c80f10cf51446233835b08aa13e409e8a170c2e462490690e30e1a46ca27cc1930822100430a4471823e157c987442d80120e1a208c60524190de605a83f907b21c4c0b9841086ef00242508327070d029e00480a7070507b600a839c814f015c0e080a6817f1ab43e48851072d029e110859d0b320024042839d1626051c00a84a1134a055c2d49115235e4804901853d1eda184c12c86b706b631f42948a0e810b11941de838080af02fc0e08057010a48040048475009e005425384a91a8a055c90691190ace46cc5ad9188810b480455a8d7b073e418c8678205031a01fc7fe9189032605cc8e5927d045a265a02bcaad1eda07b41df83cf014e2b54004835b08ce015c226852905d202140908d9506270c8c1a280ba8243048404c408597860212174cb13070d02169b7853f006a021202bcf6d03da013c0a38395094e015a0f6cad500120e743568380814f)))) (q (q (ReplayFast.packedGroup 6 0x5e01b803d0146011c00b808881470d9c1b281ed23c902261b3836523ca0d8c5c2803d002a418c060836700120d948f28363170a00f400a91f520c63fdc0ae803723f2241c0ce859d0efa17ac8c181ed03460e8419f8d82807b00dc1b18b8506ce004c00480891fee028c2ce877d230647d40b98995007a17ac0fa80c100ba238a01ec36701123fdc0048363170a028c8fa80370efa460c0b983cf0079028e1b380891fee00dc1b391f901460d8c5c2801323ea18bc05c81fb1329028e1b18b8506ce47d40ce8200811300dc1b18b8506ce0d948f280090112418c0518c811e26155c1c5403786c62e141b3836523ca004c004803708020ffc0548bcf077e418c1c0859d1172051c00a91f723fa32043668fa513c102a601b83f306ce42440098ff70152035c8d6854b2091035e06d836706ca479400981d901ae030447540db86ce3fdc1b18b8501b602e405440db806e004c4ca8627007900de1b3836523ca0d8c5c280891fee4244009839b073e3db40278147002a02a475080b90ab226544ce80db00b2238c63480370bc22592071cfe52006058c7ee40d7802a005c1ce40a18962026201ac00900ce00d42e585cf147500d60048a430b9a2a2a013c2bf0425004e06b80fb006a038c050836522f6081c145846721b608d401385bd0012004a013c03506ca03ec050828b08ca119c10385bd01c6009c0048f5505520e0c17b81af06b6051c22585590c2247ba17bc3a1006a035c1b2917b0142436c11a8207004e0f147fa91e702e649c426642a9814203ec1458467040e16f47aa80d7006a038c013800906ca0dec8f385f70c3a16a451d8a8b0552173c12382f700cd0a2e17f82070b7a00d406b836522f603ec05081c10516359c0828ff5028e00548f78bab0d9a479c0b989ac85ff00d406b836523860c6412182fe863300d406b83650f990bfe103803501c6009c1b289f70c3a479a009c9ed13ee17242e6801313f9081e01a80d706ca45ec0508027001247a402790db046a06bc10385fd05fe090c4f7842716a90bfe01a836523d2028402781af0cb203ec3208d6705fe469418c88fb228a2db218cc03506ca0bfc8d291e9009e009c10385fd014206bc32c8ff521b617c44159111013a101c49442ff806a0d948f4804f01f6359c05081af0cb23fd406b917b0012436c11a859d01c6352c12480cf26d5081e01a836523d2028402781af0cb23fd406b917b001203ec86d82350b3a038c01385f113ee090c0c98d67228a24d404e91110f0a20ac463936a835f00d406b836522f6028407d90db046a038c01381af13ee090c0c98d6708ce11941ad813d0aa2164c52941af806a035c1b2917b014203ec86d8235004e17f42fd81af13de297412181931ace119409e41af806a035c1b2917b01f6436c11a80270be24a9420189ff0aa2064c12140d7806a038c004836501ae3b548f440d7814200242b3803501c6009c1b281af084e10d48f3861d14a6035c48341af806a06bc01580fb014200242b3879109ba1f220d7c5bd006a0d9407d80a100121e44233856701c6009c2f891ef0dc61b3454585fd0bf6296454d8427254903ee01a851680cf00244e480fb137100d60d780350382055c013836700cd06be05082070b3a038c00485e701420bfc1dd8009010a081c02787c900120284103804f20c6167404282ff07760e1c233835b08e2070401a81570a2206bc3bf8193050e02d401385f10dce0d0c5028709065e0bd20d7c0090142081c0279063010a167407182ff07760e1c233835b08e202d401a85110382055c01384bd0892285c09e8555035e15843f2859308c619ec2ad8343069a2b1c526861f0c890bfe00480a116aa081e050800905fe0e0c01a81c102ae009c10391af038e424a103c00901420bfc1c382070632190431c800901420bfc01a81c1053e0eec1bb8511010a055c233835b08e202d414380f1065d0c6605082ff040e0eec1bb844f0632114a197c0e3004e07042ad84630c96135218cc2ff00120284103808501c6009c50b813d0b2629742fd8a5285ff00240508035040e0a7c04281c102ae16642d08221016a0bd417f83bb06f61adc2278507094e12845d5936f06f20d6a17fc0350382055c05080e30012081c14f85a10442021405a82f50b522c4c34942f5a35e437c8c28ff9222a05842d2429f810a2f3c04483bf003e166421580bf0701081e05080e3006a0d9c10382ff23e9081e05080e3006a009c1b3819d23ea3fdc100c0b9134d06761b391f50c3a47da01ac19d0382056c00a839d073e433c05083bd006a418c07180270be20d9c03f8f13081242447e0840b089a3704238905f0ab602748324035804e17c46c880171e26102c10085fb122600d44c8420181c6241c01a8984837f3f8c87e91af2362430c76e8b1d1ba906760138367033a019e03391ac833b0284004801520c606442b383bd07761e4407180270382119c3e48dc106b611c40ce8fe3218643f404e80f10ab5067607180a1004e17c400481c70efa4254371909b1b36424a071c0a1004e17c400480e3037e00540238567033a418c0c841bf81c6028401385f1001206fc2b38b550c5e0d3c1aa820106ca46948f3917b02c6436c1238235132d08060508009037e2d5401385f111ed06fe05080270be2002421981bf06f613740ce83bf1a8a354c3d0804f040e) (q (ReplayFast.packedGroup 6 0x1c22a80170d9a194c44d87b1001645ec44a886d08ce16f434d86e3148638e48f3400b806e14e40994007802e008c0058d67020a013c003802b05f60bca015c007006e0d9400b800b1ace013c8f4802323de00ec015856d05420c8403280350e360be486d88b70d9a24e4534806912c100ee01b80170016359c009850d13c100ae01b8365002e002c6b3804f23d204142a780230332142401a85811cf9001e00380170016359c02781050c8200dc11286bb0a1a27f2003c03706ca005c0058d67009e47a40828641004647bc0098229044a1aec00386cd13c1001e00b800b020a359c02786410452089435d80d3005600dc1b280090f2245ec09691e90046001c164819904c2019c132871a805700dc1b280170016359c02781050a9e0054320802323de00243c8917b000e47b4009899500b226c437791eb005608a411286bb0a1a26b2015c01306ca04c43d4922d03b2052c8d2400b804600dc1b280090f2245ec00391ed238608b4005815d002a2ebc12b8243222227c4173865d0bca27fa005c365006e470c004879122f608b41218997001601348d2400b80122c1c0054023806e005c015803a801700dc1b291e9238600243c8917b006e08b494c853919f1001e01b801700260d94003814703ca47bc00591a5007a470c1298023246900f601b836500164694003814723de013c8f48015002e1b3401e89ad009a005c00384a3095600540a3804f006e119c03c835d0b21013601b800906ca1e448bd816323cd00f63718bab08ce0412005c0170dbe0d9401b90db006e0d94003814723de470c0058023857e452a005c03706ca470c117804f23d2051c8f786cd00121e5422a8791048627f45c489e6800f001c00b86390efe113c2328356800f005c31c844f08aa161c207803706ca479c0038427078a3fd4011800b0d3217dc15388e1125e45ec3b28173132d002e01b83650012436c32a8f631ebe004c00591a502da03f44cd89ab134226743dd87b30d1a150c246876f24ce210c631880322f614849a788e080470e841b291e70b0e436c009815d197a370400591a501fa1eec3dc874b24ba37548888097049209e46e691c28017005c31c83650a92470c33f822f049209fc1ee9110800f00dc1b291e708aa161c004801721b618e4009856722f608d4005800702ba318c3d487ad245a497466e91a50a92470c665867e800f00dc1b280090ace45ec2d48437000e026c039876d0f5a1334217400786ca008c7fa817311c62664003891c80170d948f384550caa1a1465e86990bb217dc1538651125e24844f889e9132e279444d91c3098e002c0b1807d0fc6084c1828052806f005c01b84a70152005c01b8639094e0024042803d0dee2154227403d802e00dc2538009070e0e0c28880a2806f002400b808500f602e435683870012005c042807b01721ab43c884a106b601340a39341009e00dc01e829f00d602d42cc86b70d2618b4294831f07b20fe40b992010a7a080a05cc0371d5902265bd850280f70e7c01bc04d1e26002400b8085007a0a7c03580b5006e013c0a384a1072a1b8c1ad842b08521a4c24d40378012005c042803d053e01ac05a804d0d2602a41ad840b00fe2e042af819300f62abc41a815717ea090c3138089006e282c37385df124e24d449b891b11ae24ec1d9892d0a26108c262872080f7002400b80850d2600f414f806b016a0134009828709aa02e44708a0524fa09041a281df13b2247c03d896a81732af412182f50e26298c0bc822f22dd02a61dd839c80d701340048017007a0a7c04284a901ae4c3c2af8663002e3c4c987404d8012005c042804d0c620e7c0048017010a013425085aa809b02a4004801708ce1e442c0803d053e0214035804d097a14a451080b90c1a07ac06080d705ea1a4c1bc859d0bcd035e2548120818302ec05a82a524ed02e60048791002e00f414f8085002626544ea89430e2601b403489cf1616247a035c0a90012005c2338791007a0a7c0428013261e02d405c8995123e2754389806900d6250c4e7852b020a090a05cc39f0aea051c02c804f0b023a82054c1cf007b002400b801503da0e7c080803d08020d842338386807b02e401e8009002e0054831819100ae090c080839f03da37041dd83a102ba021402380a900ee2fd455f8f3d0c4e03041ad8a350abe11340bc8a0b0dce254c03b800926d60fe408b835e81830054789839e8173002400a81ed0776005c0428cbd01460ba2054c009002a418c01e81ed002e015c121839f1b82021465e8089012e3644090408994be19144fc403d802e002404280150ace1e441dd846706b648fc00b8009010a005465e85670f220eec23380a3007a418c1ad84710742004c3be8089222e446487e9115199a3f42051c6390cf622c43bf40898012159c1d0801520c6005c01e877d0f220eec042846706b611c46e0815d01461f243718088814700f400485670776005c042879108ce0d6c6e08015197a418c0098b0913f649042ef81f7123d02261438411037e0224539893900fa283a044c01302961ee492e87b310ba14f42128edd04a63734870403d8012005c042801520c6159c2d083bb0f22119c1ad84711b8232f40bf839f099648fc6bd80f10abe1dfc505877d0dc6163401e85df126a24e420f853c807b19141ed8a92806f2604536807b1261) (ReplayFast.packedGroup 6 0x455456a86410dc2092451e8d73113a166c431859d02f245447b685b70d6e12f48ab412d800a454c6b3807b08aa119411481f3264a16d43e4915107c61df203cd14d00c6452489b8079229e418c7ea812d0b4206648a081bf03d73ef48aa41bf84aa0d4c3dc925d1b9a42aa0ccc5a1043904b68a7914d00c6452489b8079224e04b40cc9140825b4534031914900ae01e62539155095243bc23a914f025a2d2c893816d0b423f542cd84471d79018e8a6836900c601e40df839d02024be4474857f0aee137461041bf80f2018c8a7914d08ea12a425390ef22aa06fc0f2d14104ae02e20dfc005094e455423a914f0c821464370824904de28f46b9889d172a218c8a881790b6e36a48ab80fd9b9e091203cc063229a44dc03c80fc833b001491e40fda29e015c8a0819d21de094c0808d0301fa4b6c0d7c5b7036e45420cec057033a455466984cb0ded06768a090ab028f118420e4079a29a44dc03180792282453425490ef094e455412c8475229e02e623c90aa80f3129c8aa864100f22e548a8406380c64504893914f229a3b3c0a3819d073a0e8405c90ef01e2001411682570d0e3b1467c88970fba1f843ed886d113e0f9c40888630b5a198423e848906e2495c20d869d05d6147a05cd14f224e06741168147073e0fcc1ce806b09a2455431e868722ae0b6405c8fd522a606ac91f810f012600640e7419da29e449c23a84a9094e43bc8aa8257180d051e89b81470333058c11680d9026243bc3d48221073a21b41d085b30b361a1c31c9154828f001489b8163095233f48774063800a45343209127229e051c02b84d308ea125425086e122aa09241378263147a35cc44e8863145e3f540bc8063033207540ec8b79233106662c0850708aa44c48554179a2aa454c99284db162103ee3bb80fa828f453408b90ef0c82453c89b859b020204b623a84a716b6455208bc641172104565e992e481b708bc06d410d836e340a07ec00504a64a6c85540fba66242aa078c06b22a9036e23083dc817300142dc840d17f621ba054cd892155028e12980670fc23732042c00515d901ee06982f10a3501e6855914f000a118434387a7131e260c2e1807390e61932035c63909a501a62ce8ae280cf00143994065874627ca031c35b0c620f041cd405987e62f1a029c3c709ed013e38086b509be2d0201fc677044500f60a683a3135100ee1158c82806f0f8400e4023a126480400bc3f523cd005612a82532235004e0028db080170c8c04940098aba19d2003c98f000b008c1b18365000e475c00b8009006e00148f1800b233a004c0278015094e128425491dd02ae05640e791e10e0e075c8ef82850dde0d3452386e50075004e1b18007006e470400291e3001646741b291d7002e0e7c1ce84d107e618e48f080130492351c0ac815b23be177470e854c80270d8c003908d0046004c0049149208a0afc6f087dd0eae220401f845d0052477c0ec89d0800b0d8c1b2800723ae001400b400b8026002c1b18007006e470491a82bf229100de1b18365000e475c00b803d233a00dc02b403d802e1904011836306ca001c8eb800900ae1b7c370804f028e00548f08c7d04c609bc8ee91e302ae073c58f81d123be089412286ef05f6291c01dc5cf1535008e1b18365000e475c00b803b233a008c32080570dbe1b840a3801523c231f4131826f23c6055c0e78b1f23be089437787e71399008e1b1800723820d8c003802322e60d948eb803b233a005c86b8d2b0492351c0ac8015073e433c204807f0ad5008e011836306ca001c8eb803b233a005c01e92f916ca060c983826b162601360ac81d7050900f61b18007208a00ec8ce80f706ca475c00b8ff3007a005425381cf211a01740228114807b0d8c0038ff3208a008c885803b233a03dc1b291d7002e004c1cf90cf09a2018c31c91e1211a0fec02288ef11ce23ac2c481b703b21f1c2e9402386c6001c01d919d01ee0d948eb8017002612a4110839d073e282c97c802307e6478c7f991e1211a00f48228045007e23ac3ad81d9110e11748ef403d996e0f7c1cc403b86c6001c8a48363000e002c00992270f72497401d91c11bc20d948eb8037002e0afc05b91e2807700dc0098363000e002c91387bb0ede005c6b3845500762c448a48229208a49e486b403b86c6001c00b80370c820d948eb8851073d00de0098363000e0d948eb801708ea129c25491e12216151c8a480ef2119002e1b18365000e475c00b800b094e12a48f082592215002e124836306ca001c8eb80170016478412c82552216470493b8d67019e064c015c9fb25c9002e1248363000e005c31c86830016008c88582532382359c06781930aa64b92011c01706c60d9400391d70cde334c63486f7219e0f0c2a8866a80170d8c1b28007073a475a003c03706ca002c8f4859d0056005c00390db08ce0024011803b0bde1b9c1808eed128a452c0669046807700dc1b28009001647a401182b122f600ac0d1803b0265008e01b8365002e002c07091e8801700f401b8365004645ec015800a807b00dc1b2803b8056452c00390db08aa04343d74023806e0d9400b802b004647bc01ac5a1141500ae01b8365002e436c114822f046a470c8bd864101a608942d082f08047005c00384670b7a1a6c37180130d9a2784011819b1391008e004803706ca))) (q (ReplayFast.packedGroup 6 0x452c8a4914f074645340188cd308aa4d2201ed14d006218e401d87cb229a0044018803d008643bc7ea86390056018c8a59149074a0f34855809d01b6092433f86830ae2178453d40438c72097a01ecfd50056018c8a59137215600f48778253229e3ecc3de8f2c807b00c401d8fd5007a45348559137005600448a780430492373493a8f2c8087334c232877f008623846e281fd197a06543408345055e154c0878094808702a4669403da15644dc01e90ef014600aa01ed149229a00c4669845500c6452c1d2863906e62034916886d229e0a642cd40318056082c01d801100c6452c8aa803d00861684018818314ae453c470807921de095c24580b880f309040a482a1012d010e0029149007600f400880632296453401881830ad2453c22783a308aa2a22018c005005645540189136807b4554002806322963f540158ecf1da6453c1d58687215608bc3cb80011306289c58c854310f2226c92e847b049a094492f85ad1c1a495c1098175082a117c075403184aa2a64855402b807600448a69141005600c4133805104e600f42d0807b047614d4122403da1564504018914d0022453c6b381930a4a018c8a5914917a62f3437e92e509b2203435a923703ca454a018c03b0056455401e913708d64554031914b006243bc245914d2282453c0088d6708aa0c748a4403d80c6452c01890ef0916453c8a0825900f100c60159141007600c489b8275136d00c601d914d228200ac8a786870022359c22a803d0b4204b403d8229047608e47068895113248b44368755006205740c4814d048a092408d8098806300ec015914d2282168403d8011229e359c0c98525027e00c41d083c500a622c42d685510aaa186c50980890c2d00c601d85a1005604fc0d18567003e0f540218031204900f68a68011228200ac8a78d670326149422a864100c6452c8a480fb08e6029c01e815d02f100ae8a680112282359c0c9806322963f54045802b00a207d48778249226e453c79687bb0e963ecc855408b802245348a08d670c8245548a786f30d0e022c89b806322963f548a783ab229a00446b386410e7a43bc2458d79079a0dec2cd408b80c6452c7ea83ab01a6292a01dc0050076022c8a681ed0c72449c008806322961dfc2278455229e42ac11580a5229211945a0813d0cb245444d7872e814b22f41d1913717420dca01dc06322963f548a783ab224e05cc045914d03da18e432a80111d9e3b4c2278455215608ac6aa803b042a1ea43d787ad013a029491b87470ede21cc6ef800f00ea150c20b84910a46194a045c1ed224e00448a691411ace064c0fa913700a209248a78163011620f2028c1931ace15b425d855300a21c04972402b8326359c3c2827905861afc01541f584ee0b042b641eda24e018c8a5915503da453c0fa90ef04ae122c60341f5800a449c8aa81ed03ea453c343822d041600448a682431632092433480990d26344c32e871d1a3107d689381ed22aa08b4031914b1faa453c0b984cd07560b1a0f7c1b9034107b68aa91270022018c8a5914d2282359c22a914f215608d45ee41e59ee641aa0bcc02125ea2ec207dc011229a092412c88c921dd022e3d992670115034e008914d0492096412a90ef2282359c06980a9a28a025a008c0632296453423a801103ca05e405484ab092e43bc8a780fb1faa060c23582df2292026c69b8e6c81f7453c031914b229a02a425590ef03ca11d472780fb103102a60f2847500c6452c8aa914f1ae622947d88e4f1faa02a405c914082f30794008806322964534893817903da1b7c8a08ab1244907b6114822d16e245020bcd127229e079423a8063229645546b98687114e234c3f18fd501523a0c8a040a9800a004423a81e522aa35cc44e8863147a453432080a904de05e42cd81d916ee073a0f5c005112d0796008824903ca26dc00281e50492004423a8063229645347ea914f1c9e0eac40a923724a221744be81eb22aa18e42cd8b950b4245448a481ef1bee16d48ab85c122a63a3c2d641eb849238fc92f41e5849202a4008815902ba001489381bfa28208b469d4199a4be421409840a9a29a15b4320803f002311d48a69137229e00440df91410332452405491270b4202e40f540a982c602a20ccd14f00c6452c23a8198837f00448a78063229644dc23a914d00f2455425590ef072641aa045cc63215501e68a6864100c6452c03c9127163635cc8a4889d0b42218c025807b08aa385a03ccb47107900468a78063229644dc23a914d049201e48a0864101a63e1c2b68199229206fc2d08239009642ac233846503ca455425584a321de022c0088fd500a607fc5d34011813a00420f2c005229e453489b8079228209240df864100c6452c23a80d3033245242d0804b0af611541148f8704b238340f990ef112a129444f850b064e330c7ea86590dda454442f85b70d82455a0dfc005229a092489b80792282034c8a7912702c62cba0ccce6d102a494437e90aa81e30014587407984aa094c8aa84ab21dd018e002914d229e018c8a4807903320e741cf805720c604041d09141037e449c557815d03ca0dac07841e595aa166c31e9157264a16dc8a991510c620f9415841bf9faa23440b987a90e8e21b492f91550cde42ac6ea90ee833301e40319149229e453423a84a9094e43bc8aa81e5000a) (q (ReplayFast.packedGroup 6 0x144e342d9800a304a163c0050ec50b0e002872e8583001420641f1800a07c215ec0050e3d0aae002898a8553001439342a7800a1c8a152c005130d0a7e0028982853300144374293800a25fa145c00510c909e6002886884cf00144be425f800a255212dc0050e5509460028dca849b001494142158c6e28220a7c14f01a1081e5898a0a84070aac6ee420182da00ea0ffc483088507ee2ce8b55073a22a41cd41f5a0c60efc445839a83db00145754063800a21bc3d88161169a018a0f2c0050c7e2caa0dfc59d0b3506be0d181a082ff001440440ad941618f45c880ad050d053e124863f05aa089411486f8827f068c9168f47034102b616a8599172202b412d8f650642178c0d0413d84522da2056c2d5141618f45c88b9904b6076c0478bb309790226143807d85aa2e6c12d406382c200ea008c089015a04f4031813f00fa02b409e806304fe43bc008814f2296453c61c90aa829f022403e8007015a04f40318a8322a216d48a980f703b2274c682413d8112001c03e9157264a16dc8a991510b3e06dc0ec80bd987602f40a14063a2aa02b412480890022018c2d0859b0c7e45048a790ab0173116c117933a815b022405680b9027a04fe8a485a1259504f609e914b011201f400380b9015a18dc8a780110746115c61690ef19e205740c181811faa390c2348b150e0220348a9886d061904f6044807d017202b431b81590b362a0c3fa8181253a274c0a78e430cda1d448a940b9811201f40089155027a45242358fd5027e452c8a78e3f017104fe044807d155e05fc09f814f80fa022405680070be216d46bd9151036e0fdc36e9318827b45548a7808900fa00440ac815d03064ccc7ea4089811200140d78249224e01f413b8b0f22810226044914b002245540d78249229e120c6b9813d1149022604481bf228105262ce814e8113453c8aa81af04920224893822d244a1f743ed889f24ce35cc4688148837f01f48a79155035e449c008827521de2f8485541af800a449c056807d02b205740df816987964ae20a7c1d910fe1fc406dc157046e201a056c00703ca01f2044d1490022115c893808901b6452c03e914f074630cc8778cf1029e05747f49140811300448a4912722aa02b412480890492455403e8011229e1e045968899090e410c877822d02d102b68a49127002206bc0ae80ad229613bc1d1914e815b001c03e8011015a45041e5859b0c7e0792048c091136a025a0f2d325027d06be0ac807c814331a425880a10abe0c220bcc3ab14f105d619d856682d309d48a0414f8c760e320a4c47520c63f5209fcd4722a504f694b92212155036e06d815d00fa00440569141025b18ec13b84c881b7004403e81590f0209dc3d787e117264502056c457045a3eec5af4095800a055c0ac81c1049210346ba868a811705740ab8159038209246b4407d800a001c00890ab011601f42d080951306497494a92cb25223ea48ab91410d5e38f2000c0050001028e0ae83a680fb44dc00891270146000c8a7816300fa450406c822d2156116c5608c6319b6296c54884c70f5a0a4c056853b24ba21cc3bd82130ca6212c1f8407da26e449c8a781630022036c87790ab1582336c11a807d1a8103ee1df80fa81b7001404a9137224e453c0b180da81d7008405888dc8147449c04a913700223f540b080eb21de453c08d9141025a028c8a583ab090a1ed446986490429028e04a808b002210e4948859d014504b6002816110de00ec3d88249099a08a4497411b800a33f207dc39d10f612b43c440eb800a03ac8a09127215608ac7ea8aeb226d03ae00291271faa44dc0b0809501b72cbc15e4095a2aa44dc008809521de121c12c90ab117e453a053c58707d9025604580a7012a00448aa84392156116c069914b09061082069c5a1077e3af446e849d0f1e13841cc81ff07bd029e893914f22aa44dc0088b43215502560089155226e022c7678ed31faa02542d080a722820954681914f06a605b416286870f761ecc3dc803b07420ebc1d8929710ba218c92e88a3035e1cec2d7926d1ae6198422a85f306161204220864d0a2a39a2052c5a12446029205cc4830756374c72740a7a29e022c2d09137014e02a64708dc503fa0654151927b043d029e0028011045242ac22d90d517bd02962d08c0d076a43ca04ad1371faa4554008912702c242ac22d823518c62b046a087ad0cb62e92045d13700223b3c769914900c642ac22c808b228202948a5822f1a5243bc8a786fd063a204c23a84770ee2025468f8cd4814b001400880012605022e8a490ab011602948a586f510261bf48a740a5800a004431d84390f02165c5ca9291014745442db85b522ae29148a94095800a115c1d18897244a1f743f087db246e204494b88631bbe0dbc220925b0d460cf2045c0112292449c045914b08ae42ac11a88bd229d022e8a4801121561e043d782351a2e453a044d14b09062cb48a74079800a2c62031d155229200448a780631586452a031d149000a00445a2801108ae3de4210403d8f5e3fba01dc005029d00c698c853307d100ae00283d702d10046018803b002216847de914c8023001401d803d229a00c431c8011005644dc97c859f0efe113c8a884eb08aa0d248ab804f13b6454a015c063229645248a783a3005601e4877825321561cd46be407980c6) (ReplayFast.packedGroup 6 0x6be58880d105aa0aa491681ae82cb1bdc253905d02ca113a21ac4750829106e5cf851a881f03bc69e4381944a4452034d2cb26d213f4034437b8e0218dc45a836d8d8614a437542ad9f3a274a061c16306f501be061909100de030c8fa8163055a47ec0a791c505520104174c38b03850ab68fa81630552053c9169293238907ee8fb822d06ae4122061c0c301c7424c0a7908106ca417a061c06f018626fc41f89af0552038c02080f503f6070c1c58163045a14dc16f42338456437a0fdc63711321f8415481c3071606fc0b188bb23b5070e900836521c503d68e391cb02c60e2a020c2a90eae0fd40e3881b05ee06744bc804101d64452071c9af0f5e1a6c07a81c303f6038c901920902c63fbc82840e385520ab47c180e283f71ebc8e491c702c63fbc81e41c38d3616f40e1415fa39a2c5c86840f585521d5c4df881d07ea071c40d819d12f24afc020911b01d7092427440e3935e22943f087bb090607fc27880f4818726bc234406f818601bc07180eb20920ba48fa40eba3a6484c0b1822d06c5038e31f80e302be103c82a40e38c7e103c90940c380de030c809830f0f5e425421a9092818701bc18787bb018603ac071904b207a07ec0b18d012526413c811823320a1038e18787bb0f5e038a119c1f92595038e0fd80e30466069c7f782df02c60db2119c69b038647248ff92cb03f2340488b41fb85ee0bc48ff40eb861e1eec0758381209503ae075815f834e117c16f40eb829e47fa071d207086a4802061c06f208e0c3c3d791e9086a479a037c0c300de47940af82310b3a019c3d787bb01d607d40719293242a234480240e3828a058407140eb90ee47548e8816324be0e840fd40c380de08cc20d82310b3a426495c9081018641941168a1d03da05740758fc08837423c119c06f08c608c403387bb0b3a16f434d92b90836070a118c637037d070e03387e103862c941168441240507160b192928387019c3dd80011e663cbc8e3816319ba0a641b181c50386216c11882330e6d106e17b841b08ee03ec7fc447785ee471c99a92028703058c1c0814c88c7167423144698f7618fc16a80d1044a06be1248229244e0b7c0e081ae801f0e84007446380ce1f8496591ed25722c948e1413787020672037c137208a04dc03791d68883058c1b1441982520682037c0670fc210648e090d7054e1da4066822b00de0c2403c92590136442c124894f23c110660a791da881f0b54068840f04490ede0d782de82bf053c8fa40f584aa4cd4949926d24b219940af80f485c308d41704137826e412420e90dc826f04dc14f929508ae110209bc29f252a0a9c3b480670fc20edc20c901d207a11641158136883313b4278829f252a0a9c928806711321f8422b837506e6106416c8b050e2a3a2c86884c301022c943e243b7853e4a540338899076e407422c82d5257208d444143b7853e4a54153925100ce22643d7845706ea0dcc20c84ed09e20b6458287151d16130c42b881f076e117e114876683670b540d981d303410ede0f68d17076d117612982f4889b25a4153444b87562ef2224c16d15e1111e1a2810e887b2a342d9443784aa01e221ac1631fdd10c69a88e7b21e510be22a82d8885b122c20a4425893a02c400542e9834e0ba2211c1a304520b7a210c22d08ae202a20fc2550339107623082d88837058420bc0850c0d105612c82f4882706bc09740eb877e03aa1fecb6d18220ff2208c4312601103e11482490df1103623c92810839102e12a8403845601e216bc34f03fa0b5c0d0411983ea418c2ce811882ab065c0aa421783b206ac5a78dbb046e085c61b43fb87f60f1a06bcad5261e044c06b8d8702ed05261e381491a8d1006104819687ff019c18f43fb83b216740fa8abe871b0e341af434d846a0d321fcc641037d0fde34381730b650fb6033884887d31b8456a83bf17760e6c00e872d00410f8631e8b90876b18fc16a80d1259e345413183b487bb0b3457a425f8346097a050c27f01410f6e03387e087b308ac1d9427784ee034201fc63f04ea00fc62043c7839e351c0ec93210fe2184a0eac26f04c607640e78aef03a90f0e1248250877b08b41ddc06716e90ed61da815706fb0df40d043b583a22bdc36e824487670a2c149926724ba2dca1d8c23506c50ebe590826687331efc5888219019d0e4e12b8078871b09240f5438ba45a48dc380814d029609240e086bf1bde18621c0c24901a1013e253804f07010e0e46887b105310e0625386390dee113c232837925c90dfe2538ad5219e12f437b437b838e004a1bcc5531681013e31d804f1acd0dde0338d8c86e31154669428fa4a20a2a136c001102507e625880f303f21ad4136828e800b001458041f3800a07ca1b7c0050ac50dae002879882fb00140be4367800a18921b2c00514810d8e0028d3a86c3001441d435f800a197a1abc00513650d3600289468693001451e433f800a2aa219ec00509810cee0028aa48663001427d40e9800a03a2197c00506d50c9e0028956819300140644323800a0d2218fc0051545031e00280c6863b00145744319800a1a9202ac00500a90c360028962861700149244309800a378a180c0050d150bfe0028c5085f3001463c42f7800a499217ac00513b90bce00292e685e300144ed42eb800a4a6a174c00513ad0b9e0028d3e85bf))))) (q (q (q (ReplayFast.packedGroup 6 0x40458984750246462a078c01101e214c425f806b07264842078c06b01e2019c3d7824904ae46d40ac815d1aaa439229ec1c70b72004a29cc2bf01d114c615f82fe894316e45b5441f845e35f4230831887b308ac155c2bf06ed020e1558083231245bc838916100d6107c8c540838556020c1ec82ab0106128483c909b212e16e403582e3213112861558083094214c48d9806b241a14de12a8011057e14ce03387a48a6316e4295c01109ef0afc0bf44a1a36e483c035841f2421125684d8491212d11ce27082fe87b3465c8e791cb2102071c03591cd05820f0c1f9930f22050f0e12c832683d716e419381eb0456430a155c083055646248b7918d0b7201ac8c58011057e03a487a930f09ee0f0c93b439380ce1f841c9926904560afc87342ab81060ef48e784912395096e98b83d92149020e31e808304b60d4425492310a02002c3f5863d0952113c91884ff08e5096e03582098082019c3dd852b038745bc8b08e932311020e31e806b09a22e4423a808320ca4204838909904ae082482f82ab15223f040ae801b02ad020e31e8b910022020c8119103221643d4852822b16ea1dbc94340838c7a1344250849508ea01ac17a825b01de000412483f3055221e40ac815b07361dd40ae81d7033e0e84041870f0d9212f41e0864724be070a295c4bf236a465c20190c2808341e4020907086a343d402090fc84b70bd4962825a8413082438840bf877e0d447b68ad5017d02ce05992f88a53190459a4115832604546b344eda19e13b44744523845a42b2290c0c1016901360c1826b009a4c1a171c011057e0932002c25700090306254923f0181013e171804e8a3b0e64144cb1101a20b5411c8289064230ea086c59f0219139608d851d061105060a08911028510460db877d074e4c641028d4887a70efc5e78411160502d608984a9219e4c3c0608ad51e26157c05a80928033002c27283a700320f4a28fc4372526147611486668a2f02140514303836e167c5eb81f50606188a051c0a32511145618482290282057408d45138fa24a22288c4a7095d143e25f8011016e11d422e841522e10e5e42883968a1b3ca432084a90fe6024a22fc2590c82004422f82f48a0f09640ce444788ea0c02060c4a902262b5400580c1088e02ea281c1c70581098e32084c904de098c27d44c584c609bc262824505f6086227dc0f7048a08ec164851a89f32e1c00340fd9b5203f2056c641099201ac0ea404f809e1904119406f80de02b406843979ace33a41cb44718952359c320923125ca044c23844f782ee157c0d5810e89e31594277cd471b66073a265ca0b1eda040426585068247095c17a407f873e433c204807f17a6048a13cc4e9078d022e13c8dd10d0e1bbc0f8808b08ea2e8c92f40d784424be498784a9219e035c27488e9078e13b62bb840887bf4c3c25490cf042e102403f80d70ad5016e56a9063077e12841cd80370812016c1ef400f955e003c0ba44e981ee167c05e81b71af617a42f5853313821b9a007c15d001d02f62cf81b703b202f46a344e787aa3612271c113029d138615f801089bf0e840ae832e89b70ad49b144d980ae1b8423a84d784920bd226aca0b04ae040423a82f4888b168422243b584ee0ed2238c4a908e1023e0478ada89a708d46fa44cf8c76222224ec57509390ce61a18aee82a3054419c44cd83ae2c7a265c4650d5913169678ae089870a8c55c44c1884e211a25fc12b008102d656280b489770a843d143238b320c8a257c6390da10fee03583fa895b08b45ba4217a47e0e740e782170032002a251cd470fe219c2201c257080507560ea859a893b14a43ae81048937126c24e83012246402c15590ec893b448487582ab2011126e88f9007055643a2248c06706791236124819c82cf15140b384e689130b540d44215842a3ef2240c745054d11f696590e488f708ac1bb443ba59647ea212d2090b6a4832205c06725790d967fe85b51ff50ba62418485221d071632a81c480830104008420790c60a2a071c3a50002289c409847524fe2d8a020c04101c5037e06f8398829f18f491884a90a02113c005811f22860d146ca413f82c604c6042928881eb18f491884a90a0210945d8407d96ae2eba037c20700f9013e027838a808304fc037813101ea0aa402081c506ca058417440f580de04fc09882a90082053c9168161029a092406891c701ea142c8e6413182620aa403381c5245a1ebc1b281611aaa436c86f866f1a0242921b2cff906ca3f2a098c0670f5e053c0b0813104522c447ae414f9ff2053c7f3438b8c7a129c25f843b089d08ce25386f7097e113c2c3807f25a1083e0b08c62838711d42538621010506be0b083b082cb1c043fc8d04827f06bc037829f055249749168165008207140e182330716058c86f91150456094c09f820e84674464680920083870cd40e141c5855248b40e2816325260d9487241c5a1be102c901413f856a04fa0b2c2a9245a18f40e2823302ca444468091e684670aa4916847b0612340411941c5838a0cd41f091eb05ee479a0e2c2a9245a0f848f681c523cd11ee852840b22350cd62558cd3066a1ad20d7c1af08ef434403387af238e058c63141af835e01ba09fc2a9027e0b7a234c48b04b2175a231c4eb061905961bf816488bf11d4268418f831e3772220c2212571) (q (ReplayFast.packedGroup 6 0x1c9423090c280433ae460582b326de1a540c5802080a301fc23a80110246001c03391cb047a471a002c05b20e201448498005008241e403581632132015c060906504b2036401d908107f2230202bc05b000a010484d805100d64264838909320f2058c84b85b905321ce494480b520c9001602d830100b601442909093000a425c26580ad07f50016343805b00a214848328063213602542dc81f102ba001423a80572101018e343805b20e2014431e81bf20be425411a835f0b6a0ecc0f98249075e2cc4840405b80c60e2c02d806300a2461405f8641027e46340899189018206fc87a918704b216dc01d834902da2b42089c3c30a7a43d40b681131fb504fe05f865500b605140ea40bf80c6461402d805122de095405f918d0d0e0c9c8c480c121ea030e008825501de0afc936824d0f1a1f74354889f0cc102fe02d8063230a051402884e306a21a1c265916f04aa05148c481c30f7248b445182670cc200442ff878280c7016c028806b018604fc8e68641097e484490181630a7a48340df92090b6e018c05f8ffe827f12fc03592112406058c29e920d0182036488d40c3827e190402d84bf00a201ac06180c1037e066488e9115222e058c2db829918fe4292061c05100b612fc035813f08e212fc0cc9119222a4c5c0614199828a004429482b5086a118c0c9413f80b6014409f80c103320e04881419984b2066483181c5083d066623a81c516b6471a09fc05b00a202d425f8145027e440c88c911d04aa07aa09fc5070411016e028805b027e458439e83e91fb643d402b847500220d9c859413f80b60e2409f806b236a015c0cc81e6827f04fc1bf91b700b6190402891af037e46c434386cd0b6e0a4c439864f046a430a1bfc13f0caa016c0eac05109c601ba09fc05b00a204fc37086550c82075402886e104921cf41f4805708ea195400884d909364c5c1a4413f8caa19040df84cb0731016e02d838b00b601448b79161027e14848c2918d22de43d412b83fb231208fe377817f8b720d8209fc0510c7a06fc26591852166461c8c4822f02fd016e09f823f00d646d4028806b2422473402d920d01820fea02dd2030be216e405a838300b63ffa11fc051047e465c8d791b5094e08c4288906323623f8c76f8382847f18f41bf81bf0996473490190e524124834115817f8b6a0e3209fc23f0022014409f83df01820fec8cb91b7235e43f415f80ef04ae1a1c0bf878d0d461cfa1efd1cb077a46ca09fc051099604fa11fc5f1002204fc11f9197236e16e427b423f8be2195402883df00b62afc0e0823f239e096e15e833c847f17c412d825718c20aa209fc65500a2138c09f84e30c7a134402d8475077a440c86883671fcd08268e590e30806446209fc20906a101f69a088750e0d014603e8051027e41c411f838b80d6462a11fc23f015a458408b845f21e908fe08b90f503320e2c08b806e83331364008413f80fa01440cc823f022e02b483c9065212604fc180c06b213108fe0cc807d00821b7c84c92b9211a424c11f889d09a6417a0ccc07d06020664320806b236a480c1cbc2a700ce499c3dd8b5086370ffc8d84199860201f402881990636045c008841b235e44540008415102611d41cb441b822e106c24681630262408c20e90a4891b045c87e800116d6204c453839708ea330c35586a90619106e88e91b7027e481218dc1172216117c8ce430180fa01440568199897e0664180838b23690c0608b831a8333004426c81170dbe446c88586410992092402b8475222a35cc44e84d32149014603e811700fa00440cc918920e243d426c91610602462c253848d00a10c0687a84d90a0e45820ccc01100fa0664180841b212e423484c8041094e426c1cb85b9051d106e20d8001102615041cb84a7241a46d417b9202872f19041cb4541897e14e603591b4883701ac8f0430183320c0484b908d0082128484d4301833201f4180831b083614e487e9317167a058c88a453980ce1eec19e91b304b220f4900441ba41e447428391b6863719540374301a3be442c8ce84bf0786478a0ccc07d07121b7c02b8199213213640f3419980fa015c32084c91e06092423a8199212e0c04041909a833301f402b864109923c0c124847505ea4464180911d01070ed416a841a80fb01f4041831b09520e7403591cd0742465c8b791c702c63d740cc431b80fa020c18d441f9fce3d746a5431ba20645bc8cb831b00d6473218dc0670f76096441e91c68107020c03e806b239a4204008831b07c20f7a18dd103000221e418d86551a8e07640e787f10c2605748e3861b0b5d0c6e505810101e311d46d382f480fb03c4838831b20f201ac84c8255045a01f218dc083002203c4838841f07c20c6a20fc08301e241c420f831ba1360afc18d441fa0ca282c589909904ae073c0ae8a9120bd03c6078853921ea45cc254839d07c20e848c6841f216514e60088539063b0afc18e453f87b649b218dcd4703b2073c0358249054605746f087db24ce04bc0d181a106360f7c142453981e2020c18b8539236e08b40358437242114e61f08350862f351c0e7824902ba0c5a287d10b07c2478a1c9c5b7053103c6041801101e20e4c8b0850f0a624632287c08301e200441c9916100d6143a1c9c393231a0afc03385390fc2462c6f084a70c72092445943939416) (ReplayFast.packedGroup 6 0x46cc2dc91b6802b08bc2914005800a005400c8641007614842d0806b009601ec832905f213211541ae8229212638341e98899159a3f0201dc019002a00ec2869064807700540278019009a426401d90792126423412c811513d611d4031404f802a423400c8005009e110458890650452004482f9013019a118419f89191f8242540598288809b005484d80190c82001425386f72522359c5ca84eb08aa0c8c84a403b816a006600a8301002a42040028655003214842d0906504ae014401d907900ae0be201dc00504f2022200cc015007641941f0909b0952001402688c10b72425c1ce923f219e0062026c0152102195401d906507c2013483c82e32135013606b8004807700548469081000a095c01d804d20f2001c02bc10d1181013600a908d0076426c840825700ee1954002804d04f2425c22380ac8077005484082571cb23974002803b20f210dc185813105fe0b6c14b830703c61cdc08680070fae42542da81cc807718f400a80770caa0014026859b21263f0408083ad08ea0f9c1544015800a005429085a10076015c10e910280af00ec00a852100ae01ac88d40578076001400a85a10a42445403f805721fa095404a830303ea03d41008fd0812b00ec00a8521223a445498b91190dde0d8202bc03b000a00542908655222a2abc0ba827902ba0e8498b832e8077001400a85a1043a001400a807f00d6015c01d91cd04f213948da403b802a01fc035800500ae16840fa8279060602548e791c71fce465c8e4816d04b216dc01d4095802a01fc035800500ae09e418184e5063646da02bc01500fe01ac00285a100ae484490691cd0b720be414c91b50e9a2abc0ba846b02ba43941d08dd51ffd015e00a807f000a025412c8057239e472c11f91c680af168402b82f8812b00140519197238e2abc0ba809509bd028e12b8089236e46cc11f91ae8113001404a825109c202fa03fc01500a300d40024021857e14fa00ac06b00a20e2401081e7002a446c908807f0922483203fd1e1000a0e7491f90cf0742414400c80c32411008600a80510042001403f8641172a01ac90491e1242216dc950407f80420054028806b239a11cc908406fa41a1244908401580a200540518051002a03f403f4015802218f40288021028a001403b80ef016e14445058b95011201bc8f08f752412473400a905107d60f5c60140b780ee01440108145000a03f428e80b681fb18f411940b7a39a483400a819c8147144403fc3e122350146010800500a2190408b8b9500fe004408a8475082a03d4179407f80a2045c0108655028a01ba028c051000a01fc05180b72382473c88184a9073a433c91f83a1003240f48e480c3863e0f5c5cb40b780a2001403f80a30042030c06080b709520e74867923f0742006407480fd0b6e47fc0a390e081fb27cc90540f5a23a16dc88b40c384aa00148f1910b09520e74867923f003247742db82eb21ad028e03f80510042001412c80c301ea471c8e784f31fce028c2db85172391028e12c829906920d8439c84750dda028c74e8101073a070429a86350c2503d600280f50b32019c18487bb0452144a07ac59b020210d400840e9a0a616dc82640c3a382476c8f18687018503662db91dc80ff008434d83e100fe143c88180b7a22a051c852407f8042004421a80b680a3014403f80e901b2143498b40d981d201fc32080d905320a2c39c886301ea092411182290a1a445499f90a481eb0084926850d223103a6028802100fe004421a811481b3008403f91df0a1a141c885407f80a20084002807f2396471c8e781c70a7a05f40ae83a7239101fe010805104aa01fc00240c1858e0a6203fc00700af04345c34051804219540a2800500a2110428e405180a2015c1f0910280e70bc48e4405780a2008412a819d00ae4462028c02100a2141c8e5405b971e4132028c4d5002100860108539000a016c035827900a1016e0288021000a18f42888b9507c246d42b280c109dd0146010805100d64784906806b153e4842028c0210a72016c002863d172a0f8403f84a723c2480c8e6920d241201342da861d1ffe099c1d689e3071a21b432485ac8043001402880210c822e5406c80e9233a46bc8db91b1218616dc23082930d0e1b3403940e9800a19045ca8655078d03660288005004219045ca81170caa2e6c03780c18a3203f2010c051000a0084060919d235e46dc06c90fd09520e74867923f074200640e591b1172e0c7a06cc687236e465c12b80d9055203a444f86ab0cc1036617590c28183195413c8004817f0bac8734063914e35ca010c0510caa0f84031919d050e465c01090fc80c700141f0863d172a1954278405180a2018c05a91b3092246da05ac2630009018e028800500c612a411080b5233a46cc8d791b70dde0cf42dc876f06c2092425480970136465c861846119a902d697c80ac80c7014403191b321fa46bc8cb91b70dde095c0bf40638caa001402680ad08ea018c88c911d0c8a07c2056c4ed073d018e0318010812b13a45c34063824647048e58a9f239d014632a800500ae014428e805b800a146496784fa80af03d40a7405180a2015c87e40518c7a1954002807f009a01445ca84752232442c88a8fd1222e0eb42da83e704cd015e32a919d050e465c010c257235e1a1c31e8655000a004407780211fc6))) (q (ReplayFast.packedGroup 6 0x11e023809b00a2033c1248275055241c499c916080a304848c6811720e2458402890f510360042028c1c7008e026c02881008247045c16a82771882048a090c09b025a048408b8123a31629ac87a41218136011c0288121231a458408b90710a06462a090c64116da09d42b68f871e4a2f64123409ba312026c08b81210f2d0406160918a81ff0a7c3b69286813703fc04d89af06763bec965409b808e004431e918b22de045c838840f020243d414f84750eda3bfc227850108aa42cc005809b19a904166e690b2808f46248c18117020a011c58a812187464612089c5770aae157c0904105a312044c8c18071020a04b48b74113a306048c08981472596121409f4147822e4d141d441238226048c87a8147022e458483881c702020674154847504921d5c85e8098828f18dc965827f02322f24721871d111a11d409fd07107923bea091d0f5022e0e24203801103920cdc091918d057e353c0cf8ce322c2071c8384123841609fc1728d27033e353c121820d1a1d046613f82e519e21fd42008090822f0fd48384113a30604168c58483020303ec83840ffa68a001a07ec10507de064a07dc3f512f103e6255877e81cf011407f82a881af116c4b340bf89ea21f205bc3f5257d02568bd8071a2de46148b0807122e602548c183a3216611649a440a38dea204a04ad185012a45ca038d16f014602dc0389183017e463416a92b90b3a06a438080c3a316030658b90b2817f028c8b780b700e2460c1b485b71df64a448c5848316ce0042038d161230a190403882d5019e2c440df82491c66024e376870123161a1c3308067114901c61b49185231a16dc8c38efb2522462c81480112166190414f80cd05521db42858fdb0cb2012c8388f2908aa119c23280ad00e20d6c87a809b094a024a05bd189268a16d431f81bf230d02d623287c8816720fc218405987560162056c0ef08d1016602c8dde81470bcc8b040a187ea1e5a04ac3a300fd02261d58a2680ff0a9c51392511665014632084ab0f0a114a018c1d9039e2d3c0fe82370d7a068200ec01100a20074018807f22dd00c60288089232e12fc8e7801d00a200c483181f508ea16747c791c9252e0c7a044c01d00a200c4235916f15964342028c051003a0efc1b48005012a03ec07990630b42167423a800701423bec2da85b7231202248c640a1897e230422e80f4812b014400e803103ea16848318475012a462c8c2825508f242ca04ac4bf058e20fc0e28f8f2421014600e803100a207d42d091611596430a03fc5a103e901461df800500a201fa00ec031003a023659491c0803b00c49ab801c81032ed484b401d803a00c404092cb23c6078486b4081810200c405191da81030074018808d012a020405680a101664b2c07991b7074221c2059c01d011a025401880a1236a46bc22b8781113202cc70640a1803a02340188095010202b497c80a12316115c3c09185113216fc706408d811a02d401880b7236e4d740958015115d02de34d8457045a0d643c090110f5e22643b881ad218502d69ac8030811b0074018919d211a023405092cb221621348f1408da33a00c48f091db045a2e7444d808c816708bc86140ada1fa4be487a4095a33a4be48b9401d80624d5c00e404f88ae24ca00ec031003a001c02791731df602542cf85b723b6478c04480a3a3c2182486b40898b32001482e89150e02067c30c8b410c260e54156404f9652013a035c5b72409013e25f831d23c500760188005000e00748ce808121fa0a0402791610b3e46bc8d884571dbe16dc8db81f9236a1a4c1f581cb0d0e11bc6c5404fa33a46bc22b822d0f022e3445787e1113220dc8db8ad719dd007601883bd014602b4040806b0142022400e804f0b4501ae03590f4815b01ac8b940a3877a00c40028095011246148c48b8b0142462c3c0823c812b293c8ef408d9e463832044d3070306066c0ac8e1b049208a491284572651011e22c90b2806300c40fa8005006247142d0859d03f6460a018c005238a3dec01885f1008e02548d68089011a460c8fa80670f761f8405191fb259647f42db802700c647da051c2c7114e095429f80210d0e4a4c6b982bb056e19840b58166811b001404a808d2359025600292f9062e460a023c005238a476402391ad012a460c2cf91f7209224cc23090dc812b0014046c4bf063a47f2044c005008e0bcc8d64047800a47140188005062e01ac8c14031800a47648e291f9011202341e08095235a028c8fe84bf230603042da91f7074e06dc02380310bd5028e2dc80c0812b00148fa91c525f2460c00385b90b3647f431b91fb209208f4116876f250e4372046c089000a47e48ec87290b7216d48fe91f7011a46b425f9183074e057420b9090811b00148e292f9073a0e6c2cd91830aae3c4c0bb840911e608b42828429085617ac2f380e71f564b1c07c8b5c811300148fc91c523b21ca42dc85b523fa47dc2cf9183097e08b41dd91ac80a307d42ce83bf1eda0e7408c8d47039e159450f8db505460144142407f873a0e6c2ab8341081101ae0ec930680c708a43db401d9a8e076403187f10c2636e410b808d0039018e25184c1042d015e16981d907b901466a381cf186e023439684c10039013e0ec81ab15ea0b340f7404d9ffa16e4800403ba31646148b783531fb5004e0b680128033) (q (ReplayFast.packedGroup 6 0x6e46968ea3001215e450f8c3680df022c018812d02d213e42ce804300dd005e018812d01160e240188017044612e40088089044608644df883f103a3ffc0bc8e4f1f1e486a044c2230432008c8498fc1213641941d58cde8047120c0ec8d8703fe25e427a83f3223a30dc0778db901a9005e0458023011242640188fff0712073423a817918ea03b4075905b2432005c19840eb81d641420bcc48522350226045808900e6424c0bc8fc08113120c0e6402380620b5462080890712446c2428aa1137a05cc01183ab1f85022624181cd1f82022484941cd81f6289c0e68ffc81ab2b245f8408b8116035484741f1825a00c20b4c63f037e07c206ac08b01aa42340a4c031025a052410c803081ab022c24a81fd02d200c2045c0d523ca022c01882b901aa022c10b8031043a088e13a8d46843b1f548f68a9d22210356045821700620ae40ec81cf1a8e09bc3f8861301aa0b240d081b9078d022e045821d23c908868f780dd000d0876045821723de29fc06ec5b923d5022e018812d042e03748ec91e123be478c2dc86e904ce21748ed889f0115037610b80dd01cf05d400340dd842e01bc06e821701ce44642438a9d091e000444f8299241e1aa4661920081cf001c2dc80e72409037601880dd04ea15cc0e8809102b221fc20042178062085c10cd2cf03b20b540e7837d0ecd085e0fe803123b200fc885827723c20344243820d89ae0042104c3b503e108163b38423034108060cc800683fb00c431f81bf025a07c631f82d501a23d94137890505f63452018c03d006245ba06dc7010c7a036c22841c38c7a0b1c8c281a79026207414a4031806200f40238d47049226bc3f0810482ff46342db9186824308bc56c4073a13616e484b403d824200c4039803d0002204c4d78877039e05741b191c7074628041b9403d824200f48e04073824200c401e838911aa47043cb83a3238d015e75d91dc807b048401e908080870004059403d824200c401e804300ae16745058fbd1a8e073c0ec815d0386186c4d78877238e16bc8e640578086048401881cf02ba26bc3d7812f2392069c81e4043807a0484021803107122354039805703e6272a02bc79712f20e8423a811d08ca19643e4403d807a05fc0088043037e048401891c5039e05746a3824903b20c3c15483630f5e1dd409780870346068402b864316de1f3a01ec17f0242073c0ae91c5239240f4187803c82ff0484018817f0b3a47148e580fb000e120c0f881f282ff04840bf91c483f7073c8fb8825209107ce8e585b9239d02ce40e80b283e34b2c8e641ef84da2d8a0f5c3ab23b507361d5920082bf03ec90740f1891603ea06dc9590a5e3cd205cd0512596414a021c011039a00c41de80b901b6057c4df8813054e3f9c8e591c116c611540f580430c72440c078844e83d7473451791c682bf26fc40e815f1fcd036e05c83bd006226fc4d788791fce036c8e581eb0c7206fc8e48db5063e473a0f5d1cd238e079e1d583f681b7079c01840b9877a00c405c8fe7238a26fc41f81eb01b6120c24291cd23962dbc88141eb937e20740afc1e3238102e61de91c500620ef47f3838903ce057c8e58b6f0172224c43e9102817308c405c41e787ea0e3c8e341e5937e204a075c3ab01d5078e1fa8c6a838f0fd41c74121824200c20b9c0fb241904864d784ac806300c40b9917a806305cc8b7800502e600c4090417382e6071c8e140cb8f16497406541c782e6436c0e381e187b200420ead33f0dfe4a1a0b9c173039b0ef4840417380620ef40e381cd238e07540b983ad011a40f20eac01d1fcd073612d91c1003a00148e5814903b2351c0e7827d05ae2d3a0e3c3bd0062473a065d295057e13d47c780cb1bc103ae0b9808c819703ac06541198c620d2a05cc7010c6e127c034859b184e1cc479a8c4709fa451a046c045089900c605c91c3017200c4002808d238901ce03991ca81b710fc22b91c0806302e48b79081000a471400e811903b2036c7b68d47039e00c45a7805f0b1207f40df91c7239a3f9c8e4903d0d0e069c0228ae682330464118817fa39629c48e4417d82fe05f208cd1c7239a472c073c2bd047a001a05cc3bd22f642cc0029183003a02e407380db023208bc7ef8a3721f102e6002918301ce462c8c291891b4e02e20e2cff523ce12049b040db8e02076406d41c3837e184c00486148353039c8c4419da3f216d48fb4199a6aa47aa0bfc2bd0f5d05f60978759026505de137824482eb47f42dc91f882d716042c3846c829f0e8c1d28ff8826f0344112809b0542091a073c5f101ce053c0b58145026e01020b5c5f101ce053c0b5916102d318fc16a859b02d204b47b28b83044a0ed47aa416b829e17c4073863f06d205ac2da8efb0b3505ae0a785f101ce18fc8b09185025a06fc0f2918a82cf0004456414f892246320a3c4591121039e02380e7024700148bd40e781ce007408040e7a2de0404073858322e62c9c8c140e78202048c0a380411fb645840739028828f001c2da9185230e08c48c58067047904fe41a82051af5048e0918047000a12448c04123a2de04868c1918d022f00440f090b28203011c8bd40e7838e067418580e704aa43d41f98c692315026e1a1834f16f20bec0ef82770431011e023918880a30b240f7404781360144008804720e2048c8b0881b06a1) (ReplayFast.packedGroup 6 0x59a06dc70301b503b60a584db042503ae31b83a30e0203ac12486bf0cfa11d43428dc31cd903ae0a681110f6611d442e843c81cf1c0431b81650c3213f420285571681036e1b686c881ab0aa4916851e8187041c196406b80d647fa060c59d252102fe90885b7241102be8f485b723dd024e7b681191e3a40fa041c005015d01c6108800880bf160424e404784d6002201ec12b0079010611a81ac804700240204017a0e2005c8c180090046458201dc45902cd008e011917b00762ca48b9403b8352011c02f916f003a3f6c03387bb00764b2c0fc91851aae43d202fc63f01a206fc124918501261222028c8cb107e3ea2023c051035240a48c6802322f60da400b800900ce0c7c77d81f51fb601148c2819102da3db40e4833700be2b4a018c3d504bd008e018800900e2008c14f925d008e03048598105231608bc12488c3259501a6066829f045e163a011d18d0062045c0114031802e460a011c02302fe272a011c017004600c48c18051a2e6463422b8167002100c62ce929122dd008e00b80c32305005e002917b008e005c00280090062008c8b080510c72166c422817f00d2004406d84750956125c87a84bd04a603bc0b281c112bd01468b0918b00a218f48c29161010642ca045c3ab05890146028918a8107095420640238012005c2ce8fbd006245848c5825507b6041200bc00522f645cc00b81c30061005e00b817f0045005e8b980170c72166c2de8001034e3a5a00bd18b002e00c429b918c806300c48b7407d8002069a028d18d04aa461c173801080630024002820b0129008e3949172802f4584004c0230062005c0968008802f005c002810100620ae403e40238046005c8c18051002e048a028c1f10046005c018804700a201f48ba4051802e011c0f8802300620144041822321ed020e03e804680a3005c02381f1006201f400b81f1004646442458a270746463a011c031025a005c8c584390046005c0188051044643d2028c0170116072454e4009802e41c400b918300460144004803080df370446e40518062005c011805121ea09d4199815902b6065c157809080a3008c01880090116014403b84b9002e054c01180310022072419b80ef186a04241a2834704de01ba028c149004706a400bc1f1002e008c018805100fa1252028c21900a101f610c807c80df07740aa40238062008c15c8031002e008c037807d8e7a190400281d90106098403e8d66810700140c9880101f901f642880be80df00c410c8023806204b4018801700de008c39e9118804700c400b802300de3ca4028807d18ea11d44bb881524ce020a03ed317139501be00b80310dbe005c002840700de008c0188f29002201440b984751ace064c275807d01de0c3415a851b1dda484490683f518621a84617406f804600c400b864100de122c00080fb034e4802037c023091601bc0758017006201bc03e800501aa101c01186411e52004407781bf0ff6481c90586ef186101be037802281ab005c06a85bd170e357401140d58b7a0e6401840bf8a4a14242a98670804700c400b8023017e190400281d90b36035482381c502ae0f2c0c2833902ed03565848c18817f00c400b80230432190400291ef23ae06fc1ff91e88107190413a8bd907fa13342b64051a59e0142011c0830046005a041c031002e0014041827723d9020e967865500a31fbc0414023800a088200bc023212200c4011801700a20ae48fd40518046014405f8175139502fe00b8023006209dc8fd4017804600c405f80170446444a00bc0510916008c00b8a27074647d205fc051002e008c05f817523f20fd41b791f4817f00c401180510caa0352037c48b00dd0146018802300a204b48fd40518116195401180170062039c8f281d91a8e344413787f112e208dc3d7824500a207ea045c0ed0061008e0978023006203c484d80bf20ca04b484c8031044601cc04540bf825e008c078909b017e0042078c023006203c413b909881e31954078412f802e00c4011812f211e419413a815902ba1e045b0905e825f008c00b8031211e04b484c848701da426c09781d9039e351c688801102ba09bc3f88f8f046e20dc12292670592104a097c073028e417a076c12d04320822011c1f101da008c00b803101e24844097911b04461284906412fa4220e2403b8485097219cc9068d8700220cdc6d140f18062086409740ed8046005c01880ed05722ca48f640238caa00c4078838902be086411184b90045057e0788655025e00442418b6702bd04be018863f01a20b5411284c5045207441db402380460042078c017006203b40ec8223002203c488882230432076432a836902ae056c3f88d1102ba09bc11b8245059206840d1812f0f621d0c80840f1890e35dc17a40ed802e00c45948221076a080206ec0dd23dd01be018820d01a1005e00b91d9002e42340f8806e81171b4c008406f8116005c037812703fe4782075d1df0ce6478a037c031043200c416a8c4105d203ec8ef40178116005c03780310012039c018812d2122035616a8c41222647e407891fa80df005c045806f00620ae400088791fee47ec0f391f4811300048fe839323ed01be00b808b212200c409680e705aa310488981cd0916485c90a81c72009005e018801700de00266a381cf025a076410c826f030e0b245bc81a1044a)))) (q (q (ReplayFast.packedGroup 6 0x9c019800b002601f48e18b292389004e013803300fa004c2cf8035036e167c230800b015240f2009c0270066002c03e84610026020c11780b1209a035c1178acf015d020e81e89332391004e0058027238a08bc009407d8016470482291d9045e02ca01ac1b7022d00ce019800b010500ce01a803300fa009c04285a10a2a116c117807f053e0ddc06a8add0eda4a544398cd51d9a194c263853b07e21b642494085a3ee168404b800680fb08bc2d080272092116c042904b0c124b2c82840338016009c2d091c508b647240038101259600ca01ac027006a002c2d0807d045e021c05680b323ed02b611780ad0167116c058c07f002102be22d822f0dea01e41bb8add107e226c1278ecd0ca611fc36b87f707e102b62d08845012f035421d8108810f002c2d0807d2092413405280d7017101f68e291c9162e21148e685b7260a166a01ac00b012d009e0438027002200d403e822f061201fc21b845508c24784669910a80fb18f40029047208a01f48254035806a009e0438011015a009c057822f00fe0ddc23082bf23c502be117904520a6118415f8795063202c2013c22f004e036407f80e8804f08bc175829904a609543b887e3015e4a1c01391e2815b021c11780a70b4208bc05640b18d96139c1ba40af810a408c1b89050815b001c21b8fbd017d029e1d3815d01d9021e043800b014e167c0db903d23821184054c01100fe08a40a140a7810e002c8e4903d23820f5c3d34097836e0e9c22287ff0341021e2d08a0b010d022631e804a806740f48e68011238e019c066868711320a9432687530b86171401940878016021c041c1b7074e11140ae8082810f002c08082f280c73ee41aa927d0281017e31e8b9480a3079437e400b80160b5431f92b901a20894124813900bd009631f802505aa4ae4112823902721062012c23b2331006e16882712599004e00891f721ba051c824400b8036002c028801306d211bc0db80630022115c06f894d07aa361476a8dab079e009456f406380220a9c3a280df1fee47d4224909080a3167c0db85350246050c11d8d65019203f416781db1875004e00d800b00c6051402881270025020e04b8c3a80c7006c0a291d900a3167c0db8bd70c4635940c68fb88027014486b400b8016006c044801108ae037c49981672415002e00585a101b20bca005c0130106006c04380cf024614d400592df00c6066c0cf8dc5037608ec054824506420262031c01b00c6021e1df8bcf1d7a237429680a680c7006c94880868017006c0678063024602b406980a9001602c446e83c51f6a101430a84f8815b021c75e923b07a5021e056800701ea02fc46080af016609643bc8087002102b60038109020e03d405f88c1015e02b49094063824614d431d84cf047604bc12240138026018c041c0d9000d018e0318dc5028a03ea031c01b0b42051404188e10282493c1a282a300c5025e0e0840a80c7033c03184f8810706d411c81110b4208e405d81b1036a091400d80cf010609c40a680968107168417684f9020616840da81b104720914167929102920174041832d1b921bb430a80070b0a03d405f88c104b2121c0a741038036168406781b5036208e41228103059e4a44085805d065a1bb400380af01ea02fc460848504b2053e579893c822304a427c4097836206d412282cf0b4206ec13880a9012d02ee8a280bb096e0e1a054cf5109660e12009c01b23b216840a280a9028a004c07dc6231f7207dc2d081108027006c11d80fb0472004c0d8824504e247940a6c8c509f2052609489d30e3a184a07dc4f9047208ec2d0812901f604460d0821b0b3503ee00d8239047604a400981b11fee03ec4e9861507e6001c46080f50222041c077833080c74a443858f45043d004e00d8063170e004a081c731096a1e22009cff723ea099c91b828b10ba0a6439c874d075605b4009844b1bbe040c2fe909c80c7006c7fb91f500c604248fb406385320a2c133873910ba018a09ec4f50021048e11c88e481f747cc1ff91f081bf4124829901d09ea0142067c09f11560e1a064c59f0191021682680cf20a5006e00d801080f703ec559401b8036168495c801b0246168403d82290c82012c22a808501bd048e3208b94810b19040258455010a033e36685b7019d037e873807f20a5033e5db828a810b4134870807f82460a7a031d23700b1006e00880050036475c002904721b61184002829f12661db48f48063250d017e0d081c10109006e320807f00be373c16a80cf162208e408a8489064a09140d881890342006c09480df119d04561d38c3b0252054202fc149027a05242308641022a05343d3893300fa0f548ff805f1b090526033800710ee476c06c81b70b3e1edc1d38d652522057430d85af23c101fe0a4814f00fd053608a8b532095052682290d700ea07ac7f9413d8c8201f486f40c9848a1ac417e4075853e289c3b68475019a359c0c9845509d601d409e80c8828f118448c412f84e60b3c1134085810a489a02fc05f0ec1035e2db820701ad04b6147839082471db493c40f981f2334c07d92e4822f0e9c0a1815d045203b206cc0d923c5044682c85b720ad04262db91fc820f456c2db9158820b0b3c4424101a39216dc8e740fd8c6635242c087e51b0903ee2bb854f06f103b6154829f245a497407640f188ae) (q (ReplayFast.packedGroup 6 0x17c00b801d206a004400a8005235a097417090c280c7465c0f090c280bf007400a800b036e167c3db8019128208a402f8c3b025208ec03180110556465a031c01d002a46da02fc00b00a21edc177859f036e250406482cf056a08a400e8377232d01467f1801d802a002402881b70b3e335c05e801c80a3002400a8b8703b24c1c0e785651a8e2eb412481b503420ad41648533179501266a88d8480831ebc22d82c30081009600a80090032005c01285b901064812012c0170092005401281f300120064008805102ea19041cb920080a30054907804d88b6059a024c015264d009600b802503c24c8a012c017002a002400c8073241e0bdc902401f9cce438200ec04d002b007400f80150092062c1aa802504062382012c00b03160e9c8ce81cb0f4e430a00ec01f002a002c02880631fc6002c02f907900ca04a403880110e06009400e91a5232e036c1bd863d236a186430991ad07e610a42fa840f080a092406190fc80cb002c0da801100f6373c6e2801d233a469481a91b100ca46ba03dc00b045240d4861807f08aa116c23091ad233a18f4227858b08a101c612281290535017e00581b70b3e30ec0a192cb03b604a411d86dd003a0a0c6c293190c52182c02f86c51b2a1e7c293857d01321f4c0484063802a014400f800b012e3f8c0db859f1876270417e814303be0c84068824080a30054166804705aa0124120813a8093005400f800b1fc5007e00a801f009206041d381cf06c9012600a801f01ee011c02481a1187606d41b285650489012607b81d703b209144e08364808f0b34024401f81ee060c2b481cf008e01c4983815903ae066c0cf82451c360bec7b286c719e22ea200ac01500fa007a01bc03d22c1007e00b803d05aa18fc09b401580fa028400f801d00124694004808f002a16749658037009e46d4004801700c646b2027c009218500de04780e1002b0284047801f003a005401b8009233a013c8d78051218500de31e8335042a12bc03d87e9092e10142158036802b005400f801d0e0218dc2cd80e7033e2efc45a40158012007c00e804f06220052047c0a10012458400f8061a362465c861822b00a70d5c81a401f85aa005c00480a3259a18fc11282a10452004405281d3098604a4047818f05f60b2c45b87c10e02183c95c839f0b4640d4029801f00c2160497d845500fe0d5c864405389d6014c8d284ff236a07fc8d640a585aa081400b40a385aa4b3431f8225054200240d9818f05aa06cc04792f50c7e4b3411282a1048e22dc0dc8b790dba0b2c30581bf0bda2ec43cf40a180123f8a04bcedf236100ce3208032803718fc00d8c4116da0bbc5d64095883a437a048d1ad21fa46d48d78687012200748cb8287234a12e412b8abb158634cc8b0919d1d921a4a048c6870c7e06fc8ce8b590f85022e31e80b5089d021e005807c810b021c04290e6810f002c8c68163240902161d8806e81070bdc84d4063a35e116c031407d897e005a037c00b002d018e11a890d2441005600a9031010e457200ac015218a431c56190ca802b018c1d183731026203c3b88873002a4cfc0379038802b005411a809480df4cfc943913c80c744e48dc903722c646f49108235150a4a1a027d195226a466c8d491ab218240cc11781d4807b00f48cb807d009e018c00e808304620064037408380fa020c042919d084246ba042c01d1fc5018e8d9807d003a46c47f185b500c5020e00291ac80fb46cc02780830c6e02148d2808b218608ac03e91ad08b6004403f903480fb430c2ce801100fa40d2045d19d235e0e8c0509078810f44cc16c90be810b46941f691b08107006429591b680fb2f4416c404f825600248cb812b0012013c8618005235a0484008404f825600248d991b5234a430c02791ad244220e491b80b720f1013e0958009009e3b7c8d880190c7a06fc0958009009e006431e90c31e224694786919d045626fc1b182df06ee01e407181a703d20a4416e817a809f04ac004804f003a01be7f18063a1860a643d8926f235d013e09580091396469201ac05518f60d8a019c163034e1ec459d402783da2ce402a40138c560652005c00b004e013c01a801300660074870810d0492094c12a90a521ca03cc2588c6d11d1013e01a80270026002c0a2802b21c100d6009803500c6407402790d680c7004c2d08033000e399c06a847c806b009c002801321b900ce005801321a100ae0db859f003a2f5c0318622804f004c01390db0b3e168400990d7203a438403290de804f004c019802721b6004c00590d721a2115c6068035203a435c015847d1ccd009e00990db006610e4013801300de01f4870406f8016004c8688535036e19641d3810d088a0184124825303421e3c852806f012101f6009800b21a2029423e90e70d660042019c0130016437486880350066001a013c01321b6004c013859f0b42002c86b90d1203a3f2c87090df025a022c0b68e6721ca03ac03e40278106004c86d8013004e435c7e583a501461f7a013c01300164344052847d004e00d601a90e08107004c86d8013001643748688fcb1f7a439404590de80fb435c80e8fcb25da04b2019ca0b1ccd009e0098e671395004e041822f014e009c019807d08c2020c11780b1004e002c009803300fa11840429047003a3efc854904a810b47dc49990488107) (ReplayFast.packedGroup 6 0x6400780310057002407b8d4700720c543db40138032003c01580310026088c5b786430b3500c60018011233a46dc01d90c280570044001802b21ae0104873402b802a002c00b816100060044594812514b5008e8d6800b097e460a00dc1ef00290066011802b0032006c01980368037008c015801b0032430c008800f0b3e00bc95c9196805f1184034903480570024015803f006100ae0018015005616e487391e300e61654000923703c647bc002930302e900ae0088003002a438c8ef920f00560374016c3a508c22d22015c005007605d2011c015001606a425f8161004616e41d890e68047002c0d4801502c20ec4871401b80064672009c59f0011000e00d800f00260f941f18003005e00ac2ce90db21ba4b2c02190e4803700b402480230006003c1d3801b0046000c018c00f036e00c2016c0230092003c001859d005a4ae40de844500710126026801500260f5400880492069008e026801300060f5400a8023002100be5ea84990115008e0049035019a0a9c3a7802f008a008a026c087000701349938003009a00ac029401f801642cc03b800f0b7a005486f90e521b602ac1d5801e80a700541538067000221743dd881d21be016486d404d802a01340014051802a013600580670f5e083c00b40038006004c1ea90352186004400a8049819a0a9c3a7802f008a41e2001c009001e1674001802d037a050c177803983b230ea001c02b001e004c1f1801500060e9c2088bd71dda0bec39d8bad07a209ec636402b801e004c1f2859d012600ac01c8019001204fc0db8d6517ad00e6007859d00260f94049802b000a05d419b8015000605140058085268a0394991813d02c207b456e806d03222dfa015c0870072003c2ce801307ca024c024802b00122abc5eb8135006100ae8b0802b001d01260098039001e16741f280930ece034416a8017013608e408a4039801e167400983e5012604ac01e80338ece034404d8265048d004e007859d070e004c01c8455006600240248039006600248b0801108aa003c2ce8fbd21860b641464049a35a097456e403380260ac400740138092004c007859d25722d5426e800f16aa00cc0d18015000605f400b4033801e167400a80030bd617bc31486db02320f42009c00f0092167400a8003006606dc76a83a71282004a024c03908aa01240049161007a1d9c068863f05aa06ec11484bb0d960af414e40498efa003a01cc00f16aa16742cd8039086605ac31e936a8073003c5aa84dd002a000c1e88039001e002c2ce8005073e027c3ae85ef0346005c1b580148073003c5aa84dd002a000c0898039072a047c189810e8073109c36a80148067167c0168b95037a0ca2016cda903560914134802c8063003c2cf8941028649f412086dd009100b60d58bad02b1009600a83ad074a479a00fc229166e292a007c01f0066003c01c8025206a004400a8031008a00948d882a70e9e00b42e3804c805b0a9c3a78045065600b2026c32b005d00c60129079003e00cc01c800f810200c4026800f080e06640198025012e03dc00a800300a206743178053079a016c02e83eb008a2bf457d8af90b821fea029c01f002200cc2d088e100b608a4044845500fe4bb2028c04d001e066401280970f2e289c4de83f5090644646788424806301340078199006600541d083a500ae159c311803100b501360078199002a057402d808d075648042da91fe801f009404b8033002a00140ce808100b60114594859500ae1d1c007403983b203dc6888565008e09140da81a0806700240128033001200948d89161003e1d9c1148052806701848b04025810e007e00a801f0066009400581af02fd00ce5c381d9001203dc6a38d110aca092412281b503420ad41648533020100968db85b7236100761d28a49089a00e45914015802a009400e80330b6e46dc0058017003e08d41b1816300d500ce012803323ee005400f920b009a0042019c025003a46c40058017002a00cc320839700d500ce0128015020200cc00e91b72416002c00b801f04560d5c0744033802a009400e85b72362002c00b81e1003d0096012805100be004400a900100663f9c15f8021053e0ddc7ff80630a62297a031d0010196012c7fb4033804a01447df805f002e004401983971ff100ce00a90010c823fdc27a82e11f95009602f801700c600cc0128476809718e407c4025804a017c008831d002d00ce02f80170022018c032864100660e5c82591db0b3a012c21790de806701c40198095209501c6320800500e10196031805f002e01ec03a805f004a018c008801709ea01f4078806480fb16740fa90db05c2411a032c4f5002e475c033816710ee110c23a839d00ca476a03ac05f004a018c008801700ea01ec27a800103fe20fc7d490d70182439203dd0dd046a0d8c0b191f480eb017c00b80250022000441f80411e421074824404181e24372012c06300be004400b8015004a47f418782a711321da402090e6804b005402f8025002e004482985f10b7a16ec03a91cf0c820e5c90240759f223e5403387af0fc208b47418cef0266092c12782b7034a1ff2038c39723cd01961d081630b6619241b14063803a00548db805f002e0074031801d206a004402f8017002a01948d290c300e246b412e82e080e301d41d091af07464674217811c80cb))) (q (ReplayFast.packedGroup 4 0x2c01e85f1002a04ac004800f0b7a3c3478891970456078423d836300f20b7c2dd830505ba05bc0b887fc801704ac00490c30007000400a805100de0584852800302364342001c051000601bc00090a5001e167400a8161252204c4872400380a20004001800b214a00540378161023600444b8813100aa0dac14f87bb03461e2c0a581c103420ad4009800d1d6a110a009c013238600148e2401380de00540f6822902c201541248027125e47ea006c011002a01bc0b084bf027a224c90893050069002e001801500de058425f800123ae442c0029045211a476409380550b2a01140064003802a01bc0b080010006442c08d8011211a470421680350c764782001c015074a01bc0b0801d10c211341b58029202500060008013010e012c00880050006439c8728021003e4342001c013002a002c00b81610002000c15392671aaa006401391c08033004c00a800b002e0a9c0008005004a2f6a009c001000a00640018015233a430c01691a4800300640008087004600640018311233a006c59491a48003000400c80132359006600c802b001d004e000800b230600540d790dc8003000c00a80110062002c00b81610002049452d90d6800300c400a800b002e0584009800108b2436c00e905e8003004c00a800115ba204c5b187d48063) (q (ReplayFast.packedGroup 3 0x2c00180010022002487e91b7206a0a7c06690790f16031c07786af0189004e002800b0006003c86180098a32004c07b8104800b000c02780030002005400490fd22c2005c8d28005235a116c1a64017800646bc000800321fa00542408c42801b0034004800d0016003c28c82d500250036000800321fa0054861809d001640d40088767053e03341148aa680170054005800d0006003c8b081b7232e000487e82a9054e1d1c3b48019002e467200cc003002200bc86140178772430a006c00f001206dc2cf81431282004c15a800c802703dc01c8c3b138226ea006c229001203dc18a80471a8e0ddc0f9400b8006) (ReplayFast.packedGroup 0 0xe004c0078005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41775 : (runProg 6 (evenMask 217) (s41775,get4 s41775 0) p41775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h58 h69 h74 h85 h115 h116 h117 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41775 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3616,(R (R Z6862 u37 37) u101 101),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨(R u96 Z1242 96),Z4471,(R (R (R Z7804 u37 37) u101 101) u116 116),(R u96 Z1242 96)⟩,⟨Z2020,Z5247,Z2020,Z2020⟩,⟨Z2807,Z5990,Z2807,Z2807⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3820,(R (R (R Z7120 u37 37) u71 71) u101 101),(R (R Z533 u3 3) u9 9)⟩,⟨Z1407,Z4703,Z1407,Z1407⟩,⟨Z2201,Z5414,Z2201,Z2201⟩,⟨(R Z3050 u115 115),(R Z6190 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z747,Z4029,Z7330,Z747⟩,⟨(R u96 Z1561 96),Z4869,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2333,Z5592,Z2333,Z2333⟩,⟨Z3248,Z6406,Z3248,Z3248⟩⟩,⟨⟨Z1017,Z4235,Z7538,Z1017⟩,⟨(R (R Z1760 u66 66) u97 97),Z5086,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2478 112),Z5784,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3436,(R (R Z6604 u37 37) u101 101),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3656,(R Z6921 u70 70),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1302 u81 81),Z4553,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2048 48),Z5269,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2861,(R Z6046 u70 70),Z2861,Z2861⟩⟩,⟨⟨Z574,Z3854,(R Z7177 u74 74),Z574⟩,⟨(R u96 Z1440 96),Z4735,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,Z5441,Z2226,Z2226⟩,⟨Z3109,(R Z6234 u77 77),Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4071,(R Z7386 u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1603 96),Z4929,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),Z5671,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6444,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4291,Z7592,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1818,Z5127,Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z5826,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3464,Z6646,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3708,(R Z6987 u70 70),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1356 u74 74) u122 122),Z4613,(R (R Z1356 u74 74) u122 122),(R (R Z1356 u74 74) u122 122)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5309,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u113 Z2939 113),(R (R Z6102 u71 71) u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z628,Z3876,(R Z7218 u74 74),Z628⟩,⟨(R Z1487 u21 21),Z4769,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2243 48),Z5508,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3152 u117 117),(R Z6295 u77 77),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4129,(R (R (R Z7436 u37 37) u77 77) u101 101),(R (R Z933 u66 66) u81 81)⟩,⟨(R u32 Z1642 32),Z4985,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),Z5712,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,Z6518,Z3337,Z3337⟩⟩,⟨⟨Z1148,Z4353,(R (R Z7689 u37 37) u101 101),Z1148⟩,⟨Z1851,Z5164,Z1851,Z1851⟩,⟨Z2737,Z5851,Z2737,Z2737⟩,⟨Z3510,(R (R (R Z6740 u37 37) u71 71) u101 101),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3763,(R Z7054 u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨Z1386,Z4659,Z1386,Z1386⟩,⟨(R u58 Z2156 58),Z5370,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6142 u71 71),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z697,Z3985,(R (R (R Z7267 u37 37) u74 74) u101 101),Z697⟩,⟨(R u32 Z1523 32),Z4807,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),Z5560,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3204,Z6349,Z3204,Z3204⟩⟩,⟨⟨Z992,Z4183,(R (R Z7493 u37 37) u101 101),Z992⟩,⟨(R u96 Z1658 96),Z5062,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),Z5745,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3394,(R (R Z6570 u37 37) u101 101),Z3394,Z3394⟩⟩,⟨⟨Z1201,Z4415,(R (R Z7746 u37 37) u101 101),Z1201⟩,⟨Z1950,Z5209,Z1950,Z1950⟩,⟨Z2777,Z5871,Z2777,Z2777⟩,⟨Z3560,Z6807,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3620,(R Z6872 u116 116),Z160⟩,⟨Z1250,Z4493,(R (R Z7810 u37 37) u101 101),Z1250⟩,⟨(R (R Z2027 u71 71) u101 101),Z5254,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2821,Z6002,Z2821,Z2821⟩⟩,⟨⟨Z544,Z3826,(R Z7126 u71 71),Z544⟩,⟨Z1411,Z4713,Z1411,Z1411⟩,⟨Z2208,Z5418,Z2208,Z2208⟩,⟨(R u58 Z3055 58),(R Z6198 u74 74),(R u58 Z3055 58),(R u58 Z3055 58)⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4037,Z7349,(R (R Z771 u71 71) u77 77)⟩,⟨(R u32 Z1575 32),Z4904,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z5618,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3259,Z6414,Z3259,Z3259⟩⟩,⟨⟨Z1027,Z4243,(R (R Z7542 u37 37) u101 101),Z1027⟩,⟨Z1765,Z5097,Z1765,Z1765⟩,⟨(R u112 Z2482 112),Z5788,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3445,(R (R Z6612 u37 37) u101 101),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z263,Z3672,(R (R (R Z6951 u37 37) u70 70) u101 101),Z263⟩,⟨Z1307,Z4575,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z5286,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2869,(R Z6063 u70 70),Z2869,Z2869⟩⟩,⟨⟨Z587,Z3859,(R (R Z7188 u74 74) u77 77),Z587⟩,⟨(R u96 Z1450 96),Z4750,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2230,Z5459,Z2230,Z2230⟩,⟨Z3119,Z6244,Z3119,Z3119⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4091,(R Z7406 u77 77),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1607 96),Z4939,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),Z5684,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,Z6496,Z3320,Z3320⟩⟩,⟨⟨(R Z1116 u21 21),Z4301,(R Z7599 u116 116),(R Z1116 u21 21)⟩,⟨Z1827,Z5139,Z1827,Z1827⟩,⟨Z2647,Z5830,Z2647,Z2647⟩,⟨Z3489,(R Z6656 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z357,Z3724,(R (R (R Z7009 u37 37) u70 70) u101 101),Z357⟩,⟨Z1360,Z4621,Z1360,Z1360⟩,⟨Z2115,Z5340,Z2115,Z2115⟩,⟨(R u58 Z2962 58),(R Z6114 u71 71),(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3880,(R Z7222 u74 74),(R (R Z643 u5 5) u9 9)⟩,⟨(R u85 Z1497 85),Z4778,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2253 48),Z5525,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3157 u117 117),(R Z6308 u77 77),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z958 u51 51),Z4147,(R (R (R Z7445 u37 37) u77 77) u101 101),(R Z958 u51 51)⟩,⟨(R u96 Z1646 96),Z4998,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2409 48),Z5716,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3353,Z6534,Z3353,Z3353⟩⟩,⟨⟨(R Z1169 u21 21),Z4363,(R (R Z7707 u37 37) u101 101),(R Z1169 u21 21)⟩,⟨(R Z1865 u116 116),Z5183,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2748,Z5856,Z2748,Z2748⟩,⟨Z3528,(R Z6753 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z472,Z3769,(R (R Z7071 u71 71) u77 77),Z472⟩,⟨Z1394,Z4667,Z1394,Z1394⟩,⟨(R Z2183 u122 122),Z5381,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3028,(R Z6156 u71 71),Z3028,Z3028⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z3993,(R (R Z7279 u74 74) u116 116),(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1533 32),Z4814,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2292,Z5564,Z2292,Z2292⟩,⟨Z3208,Z6366,Z3208,Z3208⟩⟩,⟨⟨Z997,Z4197,Z7499,Z997⟩,⟨Z1712,Z5066,Z1712,Z1712⟩,⟨(R u48 Z2459 48),Z5749,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3412,Z6576,Z3412,Z3412⟩⟩,⟨⟨(R u32 Z1212 32),Z4431,(R (R Z7771 u37 37) u101 101),(R u32 Z1212 32)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5223,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R Z2782 u117 117),(R Z5930 u116 116),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3574,(R Z6833 u116 116),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3639,(R (R Z6890 u70 70) u71 71),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4511,(R (R Z7817 u37 37) u101 101),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2032 48),Z5260,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2834 u115 115) u117 117),Z6012,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3832,(R (R (R Z7145 u37 37) u71 71) u101 101),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1418 32),Z4721,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2212,Z5433,Z2212,Z2212⟩,⟨Z3077,(R Z6206 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R Z775 u71 71),Z4045,(R (R Z7362 u37 37) u101 101),(R Z775 u71 71)⟩,⟨(R u32 Z1579 32),Z4910,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),Z5635,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,(R (R Z6419 u37 37) u101 101),Z3264,Z3264⟩⟩,⟨⟨(R Z1038 u116 116),Z4251,Z7550,(R Z1038 u116 116)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5107,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2487 112),Z5812,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3452,(R (R Z6625 u37 37) u101 101),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3680,(R Z6961 u70 70),(R (R Z270 u2 2) u5 5)⟩,⟨(R u58 Z1322 58),Z4583,(R u58 Z1322 58),(R u58 Z1322 58)⟩,⟨(R u112 Z2071 112),Z5291,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2890,(R Z6074 u70 70),Z2890,Z2890⟩⟩,⟨⟨Z600,Z3863,(R Z7206 u74 74),Z600⟩,⟨(R u96 Z1457 96),Z4755,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2235,Z5469,Z2235,Z2235⟩,⟨(R Z3126 u57 57),(R (R Z6264 u37 37) u101 101),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4103,(R Z7412 u77 77),(R (R Z907 u2 2) u50 50)⟩,⟨(R u32 Z1628 32),Z4946,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2387 112),Z5694,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,(R (R Z6502 u37 37) u101 101),Z3324,Z3324⟩⟩,⟨⟨(R u85 Z1122 85),Z4311,(R (R Z7607 u37 37) u101 101),(R u85 Z1122 85)⟩,⟨Z1838,Z5143,Z1838,Z1838⟩,⟨(R (R Z2651 u50 50) u51 51),Z5834,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3496,Z6684,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z372,Z3739,(R (R (R Z7014 u37 37) u70 70) u101 101),Z372⟩,⟨Z1373,Z4633,Z1373,Z1373⟩,⟨(R (R Z2134 u73 73) u97 97),Z5353,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),(R Z6126 u71 71),(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩⟩,⟨⟨Z678,Z3885,(R (R (R Z7240 u37 37) u74 74) u101 101),Z678⟩,⟨Z1505,Z4792,Z1505,Z1505⟩,⟨(R u48 Z2260 48),Z5530,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u58 Z3165 58),(R (R (R Z6318 u37 37) u77 77) u101 101),(R u58 Z3165 58),(R u58 Z3165 58)⟩⟩,⟨⟨Z967,Z4159,(R (R (R Z7463 u37 37) u77 77) u101 101),Z967⟩,⟨(R u96 Z1650 96),Z5043,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),Z5730,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3373,(R (R Z6540 u37 37) u101 101),Z3373,Z3373⟩⟩,⟨⟨(R u85 Z1175 85),Z4387,(R Z7712 u116 116),(R u85 Z1175 85)⟩,⟨(R Z1869 u116 116),Z5189,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2756 u50 50),Z5862,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3536,(R (R Z6771 u37 37) u101 101),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z3793,(R (R (R Z7087 u37 37) u71 71) u101 101),(R (R Z481 u2 2) u9 9)⟩,⟨Z1398,Z4685,Z1398,Z1398⟩,⟨(R (R Z2187 u74 74) u122 122),Z5391,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3035,(R Z6168 u71 71),Z3035,Z3035⟩⟩,⟨⟨Z736,Z4007,Z7307,Z736⟩,⟨(R u96 Z1547 96),Z4839,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2308,Z5577,Z2308,Z2308⟩,⟨Z3223,Z6376,Z3223,Z3223⟩⟩,⟨⟨Z1003,Z4209,Z7520,Z1003⟩,⟨(R (R Z1735 u2 2) u50 50),Z5070,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2468 48),Z5760,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3420,Z6586,Z3420,Z3420⟩⟩,⟨⟨(R u32 Z1219 32),Z4447,Z7777,(R u32 Z1219 32)⟩,⟨(R Z1976 u70 70),Z5229,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2787,(R Z5958 u71 71),Z2787,Z2787⟩,⟨Z3589,Z6838,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3647,(R (R Z6906 u70 70) u74 74),Z187⟩,⟨Z1284,Z4539,(R Z7838 u116 116),Z1284⟩,⟨(R u48 Z2041 48),Z5264,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z6034 u70 70) u74 74),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3848,(R (R (R Z7150 u37 37) u71 71) u101 101),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1425 32),Z4729,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2219,Z5437,Z2219,Z2219⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z6214 u74 74),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4053,(R (R Z7373 u37 37) u101 101),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1599 96),Z4923,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),Z5651,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6426 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u85 Z1070 85),Z4275,Z7583,(R u85 Z1070 85)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5116,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2508 113),Z5816,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,(R Z6630 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z310,Z3699,(R Z6969 u70 70),Z310⟩,⟨Z1335,Z4605,Z1335,Z1335⟩,⟨Z2083,Z5303,Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R Z6084 u70 70),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z616,Z3870,(R Z7210 u74 74),Z616⟩,⟨Z1476,Z4761,Z1476,Z1476⟩,⟨Z2239,Z5491,Z2239,Z2239⟩,⟨Z3138,Z6288,Z3138,Z3138⟩⟩,⟨⟨Z927,Z4115,(R (R Z7417 u77 77) u116 116),Z927⟩,⟨(R u32 Z1633 32),Z4959,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2401,Z5703,Z2401,Z2401⟩,⟨Z3328,Z6508,Z3328,Z3328⟩⟩,⟨⟨(R u85 Z1130 85),Z4335,(R Z7612 u116 116),(R u85 Z1130 85)⟩,⟨Z1844,Z5147,Z1844,Z1844⟩,⟨(R u49 Z2692 49),Z5844,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3503,Z6700,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z379,Z3759,(R Z7021 u70 70),Z379⟩,⟨Z1380,Z4643,Z1380,Z1380⟩,⟨Z2145,Z5362,Z2145,Z2145⟩,⟨Z3006,(R (R (R Z6137 u37 37) u71 71) u101 101),Z3006,Z3006⟩⟩,⟨⟨Z690,Z3977,(R Z7255 u74 74),Z690⟩,⟨Z1519,Z4802,Z1519,Z1519⟩,⟨(R u112 Z2274 112),Z5541,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3182,(R Z6324 u77 77),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4173,(R Z7469 u77 77),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1654 96),Z5058,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),Z5741,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3385,(R Z6548 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u85 Z1187 85),Z4399,(R (R Z7741 u37 37) u101 101),(R u85 Z1187 85)⟩,⟨Z1944,Z5197,Z1944,Z1944⟩,⟨Z2773,Z5867,Z2773,Z2773⟩,⟨Z3542,Z6795,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z518,Z3800,(R (R (R Z7099 u37 37) u71 71) u101 101),Z518⟩,⟨Z1402,Z4693,Z1402,Z1402⟩,⟨Z2192,Z5410,Z2192,Z2192⟩,⟨Z3044,(R Z6178 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z740,Z4019,Z7316,Z740⟩,⟨(R u96 Z1557 96),Z4859,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2317 u37 37),Z5583,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3233,Z6386,Z3233,Z3233⟩⟩,⟨⟨Z1011,Z4225,Z7530,Z1011⟩,⟨Z1750,Z5076,Z1750,Z1750⟩,⟨(R u112 Z2474 112),Z5776,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3430,Z6600,Z3430,Z3430⟩⟩,⟨⟨(R u96 Z1235 96),Z4459,(R (R Z7799 u37 37) u101 101),(R u96 Z1235 96)⟩,⟨(R Z1998 u37 37),Z5240,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2795,(R Z5970 u77 77),Z2795,Z2795⟩,⟨Z3596,(R (R (R Z6857 u37 37) u101 101) u116 116),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3617,(R Z6863 u116 116),Z141⟩,⟨(R u96 Z1244 96),Z4475,(R (R (R Z7806 u37 37) u101 101) u116 116),(R u96 Z1244 96)⟩,⟨(R Z2024 u101 101),Z5249,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R Z2809 u51 51),Z5994,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3821,(R (R Z7122 u71 71) u116 116),(R (R Z534 u3 3) u9 9)⟩,⟨Z1408,Z4705,Z1408,Z1408⟩,⟨Z2203,Z5415,Z2203,Z2203⟩,⟨(R Z3051 u115 115),(R Z6192 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z748,Z4031,(R (R Z7345 u37 37) u101 101),Z748⟩,⟨Z1570,Z4875,Z1570,Z1570⟩,⟨(R Z2342 u101 101),Z5597,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3252,Z6408,Z3252,Z3252⟩⟩,⟨⟨Z1018,Z4237,(R (R Z7539 u37 37) u101 101),Z1018⟩,⟨(R (R Z1761 u66 66) u97 97),Z5089,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2479 112),Z5785,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3437,(R (R (R Z6605 u37 37) u101 101) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3658,(R (R (R Z6924 u37 37) u70 70) u101 101),(R Z193 u66 66)⟩,⟨(R (R Z1304 u73 73) u81 81),Z4563,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),Z5272,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2864,(R Z6048 u70 70),Z2864,Z2864⟩⟩,⟨⟨Z579,Z3855,(R Z7178 u74 74),Z579⟩,⟨(R u96 Z1444 96),Z4740,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,Z5442,Z2227,Z2227⟩,⟨Z3113,Z6238,Z3113,Z3113⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4079,(R Z7387 u116 116),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1604 96),Z4931,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),Z5679,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,Z6446,Z3317,Z3317⟩⟩,⟨⟨Z1095,Z4293,Z7596,Z1095⟩,⟨Z1821,Z5133,Z1821,Z1821⟩,⟨(R (R Z2574 u116 116) u122 122),Z5827,(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,⟨Z3465,Z6648,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z353,Z3716,(R Z6988 u70 70),Z353⟩,⟨(R (R Z1357 u74 74) u122 122),Z4615,(R (R Z1357 u74 74) u122 122),(R (R Z1357 u74 74) u122 122)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5312,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z2942 u122 122),(R (R Z6104 u71 71) u74 74),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨Z634,Z3877,(R (R (R Z7219 u37 37) u74 74) u101 101),Z634⟩,⟨(R Z1488 u21 21),Z4773,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2247 48),Z5520,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3153 u117 117),(R Z6298 u77 77),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4135,(R (R Z7438 u77 77) u116 116),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),Z4987,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2406 48),Z5713,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,Z6526,Z3339,Z3339⟩⟩,⟨⟨Z1154,Z4355,(R (R Z7697 u37 37) u101 101),Z1154⟩,⟨Z1853,Z5167,Z1853,Z1853⟩,⟨Z2742,Z5852,Z2742,Z2742⟩,⟨Z3512,(R Z6746 u71 71),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3764,(R Z7057 u71 71),(R Z404 u71 71)⟩,⟨Z1388,Z4661,Z1388,Z1388⟩,⟨Z2158,Z5371,Z2158,Z2158⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6146 u71 71) u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u77 77),Z3987,(R (R (R Z7268 u37 37) u74 74) u101 101),(R (R (R Z718 u70 70) u74 74) u77 77)⟩,⟨(R u32 Z1530 32),Z4808,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),Z5561,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3205 u122 122),Z6350,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z993,Z4185,(R Z7495 u116 116),Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5063,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2456 48),Z5746,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3395,(R (R Z6571 u37 37) u101 101),Z3395,Z3395⟩⟩,⟨⟨(R u32 Z1206 32),Z4417,(R (R Z7747 u37 37) u101 101),(R u32 Z1206 32)⟩,⟨Z1962,Z5211,Z1962,Z1962⟩,⟨Z2778,Z5872,Z2778,Z2778⟩,⟨Z3561,(R (R Z6810 u37 37) u101 101),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3632,(R Z6873 u116 116),Z161⟩,⟨Z1254,Z4499,(R (R Z7811 u37 37) u101 101),Z1254⟩,⟨(R Z2028 u71 71),Z5255,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2822,(R Z6006 u116 116),Z2822,Z2822⟩⟩,⟨⟨Z545,Z3829,(R Z7127 u71 71),Z545⟩,⟨Z1412,Z4715,Z1412,Z1412⟩,⟨Z2209,Z5422,Z2209,Z2209⟩,⟨(R u58 Z3056 58),(R (R (R Z6201 u37 37) u74 74) u101 101),(R u58 Z3056 58),(R u58 Z3056 58)⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4039,(R (R Z7354 u37 37) u101 101),(R (R Z772 u71 71) u77 77)⟩,⟨(R u32 Z1576 32),Z4905,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2346 u77 77) u101 101),Z5621,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3260,Z6416,Z3260,Z3260⟩⟩,⟨⟨Z1029,Z4245,(R (R Z7544 u37 37) u101 101),Z1029⟩,⟨Z1770,Z5100,Z1770,Z1770⟩,⟨(R u112 Z2483 112),Z5799,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3446,(R (R Z6614 u37 37) u101 101),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z267,Z3675,(R Z6954 u70 70),Z267⟩,⟨Z1315,Z4577,Z1315,Z1315⟩,⟨(R u112 Z2065 112),Z5287,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2870,(R Z6066 u70 70),Z2870,Z2870⟩⟩,⟨⟨Z588,Z3860,(R (R (R (R Z7194 u37 37) u74 74) u77 77) u101 101),Z588⟩,⟨(R u96 Z1451 96),Z4751,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2231,Z5460,Z2231,Z2231⟩,⟨Z3120,Z6252,Z3120,Z3120⟩⟩,⟨⟨Z883,Z4095,(R Z7407 u77 77),Z883⟩,⟨(R u96 Z1608 96),Z4940,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),Z5686,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,Z6498,Z3321,Z3321⟩⟩,⟨⟨(R Z1117 u21 21),Z4303,Z7603,(R Z1117 u21 21)⟩,⟨Z1828,Z5140,Z1828,Z1828⟩,⟨Z2648,Z5831,Z2648,Z2648⟩,⟨Z3491,(R Z6668 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z359,Z3733,(R (R (R (R Z7010 u37 37) u70 70) u101 101) u116 116),Z359⟩,⟨Z1362,Z4625,Z1362,Z1362⟩,⟨(R Z2130 u97 97),Z5345,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u58 Z2965 58),(R Z6118 u71 71),(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3881,(R Z7225 u74 74),(R (R Z644 u5 5) u9 9)⟩,⟨Z1499,Z4779,Z1499,Z1499⟩,⟨(R u48 Z2254 48),Z5526,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,(R Z6314 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4151,(R (R (R Z7453 u37 37) u77 77) u101 101),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1647 96),Z5007,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),Z5720,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3357,(R (R Z6537 u37 37) u101 101),Z3357,Z3357⟩⟩,⟨⟨(R Z1170 u21 21),Z4365,(R (R Z7708 u37 37) u101 101),(R Z1170 u21 21)⟩,⟨Z1866,Z5184,Z1866,Z1866⟩,⟨Z2749,Z5859,Z2749,Z2749⟩,⟨Z3531,(R (R (R Z6756 u37 37) u74 74) u101 101),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z475,Z3771,(R (R (R (R Z7074 u37 37) u71 71) u77 77) u101 101),Z475⟩,⟨Z1395,Z4673,Z1395,Z1395⟩,⟨(R Z2184 u74 74),Z5386,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3029,(R Z6162 u71 71),Z3029,Z3029⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z3995,(R (R Z7281 u74 74) u116 116),(R (R Z723 u70 70) u74 74)⟩,⟨(R u32 Z1534 32),Z4816,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z5571,Z2295,Z2295⟩,⟨(R Z3210 u122 122),(R (R Z6370 u37 37) u101 101),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z998,Z4199,Z7500,Z998⟩,⟨Z1723,Z5067,Z1723,Z1723⟩,⟨(R u48 Z2461 48),Z5750,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3413,(R Z6578 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u32 Z1215 32),Z4433,(R (R Z7772 u37 37) u101 101),(R u32 Z1215 32)⟩,⟨(R (R Z1973 u70 70) u101 101),Z5224,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R Z2783 u117 117),Z5951,(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3575,Z6834,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3641,(R (R (R (R Z6893 u37 37) u70 70) u71 71) u101 101),Z184⟩,⟨(R (R Z1279 u9 9) u57 57),Z4517,(R Z7818 u116 116),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2035 48),Z5261,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2835 u115 115) u117 117),Z6014,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3842,(R (R (R (R Z7146 u37 37) u71 71) u101 101) u116 116),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1419 32),Z4723,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2214,Z5434,Z2214,Z2214⟩,⟨(R (R Z3099 u116 116) u122 122),(R Z6208 u74 74),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨Z777,Z4047,(R (R Z7370 u37 37) u101 101),Z777⟩,⟨(R u32 Z1580 32),Z4911,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),Z5640,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6420 u37 37) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1039 u116 116),Z4255,Z7562,(R Z1039 u116 116)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5110,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u49 Z2500 49),Z5813,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3454,(R (R Z6626 u37 37) u101 101),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3684,(R Z6962 u70 70),(R (R Z272 u2 2) u5 5)⟩,⟨(R u58 Z1325 58),Z4587,(R u58 Z1325 58),(R u58 Z1325 58)⟩,⟨(R u112 Z2073 112),Z5293,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2891 u116 116),(R Z6076 u70 70),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R Z612 u74 74),Z3866,(R (R (R Z7207 u37 37) u74 74) u101 101),(R Z612 u74 74)⟩,⟨(R u96 Z1458 96),Z4757,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2236,Z5470,Z2236,Z2236⟩,⟨(R Z3130 u57 57),Z6268,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4105,(R Z7413 u77 77),(R (R Z908 u2 2) u50 50)⟩,⟨(R u32 Z1629 32),Z4947,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2388 112),Z5695,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,(R (R Z6503 u37 37) u101 101),Z3325,Z3325⟩⟩,⟨⟨(R u85 Z1125 85),Z4319,(R (R Z7608 u37 37) u101 101),(R u85 Z1125 85)⟩,⟨Z1839,Z5144,Z1839,Z1839⟩,⟨(R (R Z2652 u50 50) u51 51),Z5836,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3498,Z6686,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z374,Z3741,(R (R (R Z7015 u37 37) u70 70) u101 101),Z374⟩,⟨Z1374,Z4635,Z1374,Z1374⟩,⟨(R (R Z2135 u73 73) u97 97),Z5355,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),(R Z6128 u71 71),(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩⟩,⟨⟨Z679,Z3886,(R (R Z7242 u74 74) u116 116),Z679⟩,⟨(R u85 Z1507 85),Z4794,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2261 48),Z5531,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3167,(R (R (R Z6319 u37 37) u77 77) u101 101),Z3167,Z3167⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4161,(R (R (R Z7464 u37 37) u77 77) u101 101),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1651 96),Z5053,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),Z5731,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3375,Z6542,Z3375,Z3375⟩⟩,⟨⟨(R u85 Z1178 85),Z4389,Z7713,(R u85 Z1178 85)⟩,⟨(R Z1870 u116 116),Z5192,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2757 u50 50),Z5864,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3538,(R Z6782 u77 77),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z3794,(R Z7088 u71 71),(R (R Z483 u2 2) u9 9)⟩,⟨Z1399,Z4687,Z1399,Z1399⟩,⟨(R (R Z2188 u74 74) u122 122),Z5393,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3037,(R Z6170 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z737,Z4013,Z7311,Z737⟩,⟨(R u96 Z1548 96),Z4843,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2311,Z5578,Z2311,Z2311⟩,⟨Z3225,(R Z6378 u116 116),Z3225,Z3225⟩⟩,⟨⟨Z1005,Z4211,(R (R Z7523 u37 37) u101 101),Z1005⟩,⟨(R (R Z1736 u2 2) u50 50),Z5071,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2471 48),Z5764,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3422,Z6588,Z3422,Z3422⟩⟩,⟨⟨(R u32 Z1221 32),Z4449,Z7781,(R u32 Z1221 32)⟩,⟨Z1977,Z5230,Z1977,Z1977⟩,⟨Z2789,(R Z5962 u74 74),Z2789,Z2789⟩,⟨Z3591,(R (R Z6840 u37 37) u101 101),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3649,(R (R Z6907 u70 70) u74 74),(R (R Z188 u66 66) u67 67)⟩,⟨Z1287,Z4543,(R Z7842 u116 116),Z1287⟩,⟨(R u48 Z2044 48),Z5265,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2840,(R (R Z6036 u70 70) u74 74),Z2840,Z2840⟩⟩,⟨⟨Z565,Z3849,(R (R (R Z7151 u37 37) u71 71) u101 101),Z565⟩,⟨(R u32 Z1430 32),Z4731,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,Z5438,Z2223,Z2223⟩,⟨Z3105,(R Z6226 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4055,(R (R Z7375 u37 37) u101 101),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1600 96),Z4924,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),Z5652,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6428 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z4279,Z7588,(R u85 (R u69 Z1071 69) 85)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5120,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z5823,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3460,(R Z6632 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z320,Z3703,(R Z6970 u70 70),Z320⟩,⟨Z1338,Z4607,Z1338,Z1338⟩,⟨Z2084,Z5304,Z2084,Z2084⟩,⟨(R u113 Z2934 113),(R Z6094 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z617 u74 74),Z3873,(R Z7214 u74 74),(R Z617 u74 74)⟩,⟨Z1478,Z4763,Z1478,Z1478⟩,⟨Z2240,Z5492,Z2240,Z2240⟩,⟨Z3141,Z6290,Z3141,Z3141⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4119,(R Z7418 u77 77),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1636 32),Z4971,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),Z5704,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R Z6510 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z1134,Z4337,Z7616,Z1134⟩,⟨Z1845,Z5152,Z1845,Z1845⟩,⟨(R (R Z2705 u21 21) u37 37),Z5848,(R (R Z2705 u21 21) u37 37),(R (R Z2705 u21 21) u37 37)⟩,⟨Z3505,Z6712,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z398,Z3760,(R (R Z7025 u70 70) u116 116),Z398⟩,⟨Z1381,Z4645,Z1381,Z1381⟩,⟨(R u58 Z2146 58),Z5363,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3009,(R (R (R Z6138 u37 37) u71 71) u101 101),Z3009,Z3009⟩⟩,⟨⟨Z692,Z3979,(R (R (R Z7257 u37 37) u74 74) u101 101),Z692⟩,⟨(R u32 Z1520 32),Z4803,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2275 112),Z5543,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3192,(R (R Z6326 u77 77) u116 116),Z3192,Z3192⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4175,(R Z7473 u77 77),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1655 96),Z5059,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),Z5742,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3388,Z6564,Z3388,Z3388⟩⟩,⟨⟨(R u85 Z1189 85),Z4401,(R (R (R Z7742 u37 37) u101 101) u116 116),(R u85 Z1189 85)⟩,⟨(R Z1945 u37 37),Z5198,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2774,Z5868,Z2774,Z2774⟩,⟨Z3553,(R (R Z6798 u37 37) u101 101),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z519,Z3801,(R Z7102 u71 71),Z519⟩,⟨Z1403,Z4697,Z1403,Z1403⟩,⟨Z2197,Z5411,Z2197,Z2197⟩,⟨(R Z3046 u115 115),(R Z6180 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z741,Z4021,Z7323,Z741⟩,⟨(R u96 Z1558 96),Z4860,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2318,Z5584,Z2318,Z2318⟩,⟨Z3234,Z6396,Z3234,Z3234⟩⟩,⟨⟨Z1014,Z4227,(R (R Z7531 u37 37) u101 101),Z1014⟩,⟨Z1752,Z5077,Z1752,Z1752⟩,⟨(R u112 Z2475 112),Z5781,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3432,(R (R Z6601 u37 37) u101 101),Z3432,Z3432⟩⟩,⟨⟨(R u96 Z1236 96),Z4461,(R (R Z7801 u37 37) u101 101),(R u96 Z1236 96)⟩,⟨(R Z1999 u37 37),Z5241,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2796,Z5974,Z2796,Z2796⟩,⟨Z3613,(R (R Z6858 u37 37) u101 101),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3618,Z6867,Z158⟩,⟨(R u96 Z1245 96),Z4477,(R (R (R Z7807 u37 37) u101 101) u116 116),(R u96 Z1245 96)⟩,⟨(R (R Z2025 u71 71) u101 101),Z5252,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R Z2810 u51 51),(R (R Z5998 u37 37) u101 101),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3823,(R Z7123 u71 71),(R (R Z536 u3 3) u9 9)⟩,⟨Z1409,Z4709,Z1409,Z1409⟩,⟨Z2204,Z5416,Z2204,Z2204⟩,⟨Z3052,(R Z6194 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z749,Z4033,(R Z7347 u116 116),Z749⟩,⟨(R u32 Z1573 32),Z4900,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2343 u77 77) u101 101),Z5601,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3254,Z6410,Z3254,Z3254⟩⟩,⟨⟨Z1021,Z4239,(R (R (R Z7540 u37 37) u101 101) u116 116),Z1021⟩,⟨(R (R Z1762 u66 66) u97 97),Z5091,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2480 112),Z5786,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3439,(R (R (R Z6606 u37 37) u101 101) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z261,Z3660,(R (R (R (R Z6938 u37 37) u70 70) u77 77) u101 101),Z261⟩,⟨(R (R Z1305 u73 73) u81 81),Z4569,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2058 112),Z5277,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2865,(R Z6050 u70 70),Z2865,Z2865⟩⟩,⟨⟨Z580,Z3856,(R (R (R Z7180 u37 37) u74 74) u101 101),Z580⟩,⟨(R u96 Z1445 96),Z4745,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,Z5453,Z2228,Z2228⟩,⟨Z3114,Z6239,Z3114,Z3114⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4083,(R Z7398 u77 77),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1605 96),Z4932,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),Z5681,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,Z6448,Z3318,Z3318⟩⟩,⟨⟨Z1107,Z4297,(R (R Z7597 u37 37) u101 101),Z1107⟩,⟨Z1822,Z5137,Z1822,Z1822⟩,⟨Z2645,Z5828,Z2645,Z2645⟩,⟨Z3467,Z6652,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z354,Z3718,(R (R (R Z6993 u37 37) u70 70) u101 101),Z354⟩,⟨(R (R Z1358 u74 74) u122 122),Z4617,(R (R Z1358 u74 74) u122 122),(R (R Z1358 u74 74) u122 122)⟩,⟨Z2110,Z5314,Z2110,Z2110⟩,⟨(R u58 Z2958 58),(R Z6106 u71 71),(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3878,(R Z7220 u74 74),(R (R Z639 u5 5) u9 9)⟩,⟨Z1489,Z4774,Z1489,Z1489⟩,⟨(R u48 Z2248 48),Z5522,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3155 u117 117),(R Z6300 u77 77),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z936,Z4139,(R Z7439 u77 77),Z936⟩,⟨(R u96 Z1644 96),Z4989,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),Z5714,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3351,Z6528,Z3351,Z3351⟩⟩,⟨⟨Z1165,Z4359,(R (R Z7705 u37 37) u101 101),Z1165⟩,⟨Z1857,Z5173,Z1857,Z1857⟩,⟨Z2743,Z5854,Z2743,Z2743⟩,⟨Z3515,(R Z6750 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3765,(R (R (R Z7060 u37 37) u71 71) u101 101),(R Z405 u70 70)⟩,⟨Z1389,Z4663,Z1389,Z1389⟩,⟨Z2164,Z5372,Z2164,Z2164⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6148 u71 71) u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),Z3989,(R (R (R Z7270 u37 37) u74 74) u101 101),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨(R u32 Z1531 32),Z4809,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),Z5562,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3206 u122 122),Z6351,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z995,Z4191,Z7496,Z995⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5064,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2457 48),Z5747,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3397,(R (R Z6572 u37 37) u101 101),Z3397,Z3397⟩⟩,⟨⟨(R u32 Z1209 32),Z4423,(R (R Z7769 u37 37) u101 101),(R u32 Z1209 32)⟩,⟨Z1967,Z5213,Z1967,Z1967⟩,⟨Z2780,(R Z5879 u70 70),Z2780,Z2780⟩,⟨Z3564,Z6811,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3633,(R (R Z6887 u70 70) u71 71),(R (R Z162 u2 2) u3 3)⟩,⟨Z1255,Z4503,(R (R Z7813 u37 37) u101 101),Z1255⟩,⟨(R (R Z2029 u71 71) u101 101),Z5258,(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨Z2823,(R Z6008 u116 116),Z2823,Z2823⟩⟩,⟨⟨Z548,Z3830,(R (R (R Z7129 u37 37) u71 71) u101 101),Z548⟩,⟨Z1413,Z4717,Z1413,Z1413⟩,⟨Z2210,Z5431,Z2210,Z2210⟩,⟨(R u58 Z3066 58),(R (R (R Z6202 u37 37) u74 74) u101 101),(R u58 Z3066 58),(R u58 Z3066 58)⟩⟩,⟨⟨(R Z773 u77 77),Z4041,Z7355,(R Z773 u77 77)⟩,⟨(R u32 Z1577 32),Z4906,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2347 u77 77) u101 101),Z5624,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3261,(R (R Z6417 u37 37) u101 101),Z3261,Z3261⟩⟩,⟨⟨Z1036,Z4247,(R (R Z7545 u37 37) u101 101),Z1036⟩,⟨(R Z1787 u3 3),Z5104,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2484 112),Z5801,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3447,(R (R Z6616 u37 37) u101 101),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3677,(R Z6958 u70 70),(R (R Z268 u2 2) u5 5)⟩,⟨(R u58 Z1316 58),Z4579,(R u58 Z1316 58),(R u58 Z1316 58)⟩,⟨(R u112 Z2067 112),Z5288,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2887 u116 116),(R (R (R Z6070 u37 37) u70 70) u101 101),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z590,Z3861,(R Z7202 u74 74),Z590⟩,⟨(R u96 Z1452 96),Z4752,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2232,Z5467,Z2232,Z2232⟩,⟨Z3121,Z6260,Z3121,Z3121⟩⟩,⟨⟨Z894,Z4099,(R Z7409 u77 77),Z894⟩,⟨Z1624,Z4941,Z1624,Z1624⟩,⟨(R u112 Z2385 112),Z5689,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3322,Z6500,Z3322,Z3322⟩⟩,⟨⟨(R Z1119 u21 21),Z4307,(R (R Z7605 u37 37) u101 101),(R Z1119 u21 21)⟩,⟨Z1834,Z5141,Z1834,Z1834⟩,⟨(R (R Z2649 u50 50) u51 51),Z5832,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3493,(R Z6670 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z365,Z3735,(R (R (R Z7011 u37 37) u70 70) u101 101),Z365⟩,⟨Z1364,Z4627,Z1364,Z1364⟩,⟨(R (R Z2131 u73 73) u97 97),Z5348,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),(R Z6119 u71 71),(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩⟩,⟨⟨Z676,Z3882,(R Z7226 u74 74),Z676⟩,⟨(R u85 Z1501 85),Z4787,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2255 48),Z5528,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u58 Z3163 58),(R Z6316 u77 77),(R u58 Z3163 58),(R u58 Z3163 58)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4153,(R (R (R Z7461 u37 37) u77 77) u101 101),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1648 96),Z5015,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),Z5726,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3359,(R (R Z6538 u37 37) u101 101),Z3359,Z3359⟩⟩,⟨⟨(R Z1172 u21 21),Z4367,(R (R Z7710 u37 37) u101 101),(R Z1172 u21 21)⟩,⟨(R Z1867 u116 116),Z5185,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2750,Z5860,Z2750,Z2750⟩,⟨Z3533,(R (R Z6758 u74 74) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z478,Z3773,(R Z7082 u71 71),Z478⟩,⟨Z1396,Z4675,Z1396,Z1396⟩,⟨(R (R Z2185 u74 74) u122 122),Z5388,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3031,(R Z6164 u71 71),Z3031,Z3031⟩⟩,⟨⟨Z724,Z3999,(R (R Z7282 u74 74) u116 116),Z724⟩,⟨(R u32 Z1535 32),Z4817,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2302,Z5574,Z2302,Z2302⟩,⟨Z3211,(R (R Z6372 u37 37) u101 101),Z3211,Z3211⟩⟩,⟨⟨Z999,Z4203,Z7513,Z999⟩,⟨(R Z1733 u50 50),Z5068,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2462 48),Z5751,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3417,(R Z6580 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u32 Z1216 32),Z4435,(R (R Z7774 u37 37) u101 101),(R u32 Z1216 32)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5225,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R Z2784 u117 117),(R Z5954 u70 70),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3577,Z6835,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3642,(R (R (R Z6902 u70 70) u74 74) u77 77),Z185⟩,⟨(R (R Z1280 u9 9) u57 57),Z4519,(R Z7821 u116 116),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2038 48),Z5262,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z6030 u70 70) u71 71),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R Z561 u73 73),Z3843,(R (R (R Z7147 u37 37) u71 71) u101 101),(R Z561 u73 73)⟩,⟨(R u32 Z1420 32),Z4725,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,Z5435,Z2217,Z2217⟩,⟨(R (R Z3100 u116 116) u122 122),(R (R Z6210 u74 74) u116 116),(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4049,(R (R (R Z7371 u37 37) u101 101) u116 116),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1581 32),Z4916,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),Z5647,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6422,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1040 u116 116),Z4259,Z7579,(R Z1040 u116 116)⟩,⟨Z1796,Z5111,Z1796,Z1796⟩,⟨(R u49 Z2501 49),Z5814,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3455,(R (R Z6627 u37 37) u101 101),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z308,Z3686,(R (R (R Z6963 u37 37) u70 70) u101 101),Z308⟩,⟨(R u58 Z1327 58),Z4593,(R u58 Z1327 58),(R u58 Z1327 58)⟩,⟨(R u112 Z2074 112),Z5298,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2892 u116 116),(R (R Z6078 u70 70) u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R Z613 u74 74),Z3868,(R Z7208 u74 74),(R Z613 u74 74)⟩,⟨Z1466,Z4758,Z1466,Z1466⟩,⟨Z2237,Z5480,Z2237,Z2237⟩,⟨Z3132,(R Z6272 u116 116),Z3132,Z3132⟩⟩,⟨⟨Z920,Z4107,(R Z7414 u77 77),Z920⟩,⟨(R u32 Z1631 32),Z4948,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2389 112),Z5700,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,(R (R Z6504 u37 37) u101 101),Z3326,Z3326⟩⟩,⟨⟨(R u85 Z1126 85),Z4325,(R (R Z7610 u37 37) u101 101),(R u85 Z1126 85)⟩,⟨Z1840,Z5145,Z1840,Z1840⟩,⟨(R u49 Z2682 49),Z5837,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3500,Z6696,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z377,Z3756,(R (R Z7016 u70 70) u116 116),Z377⟩,⟨Z1375,Z4639,Z1375,Z1375⟩,⟨Z2136,Z5357,Z2136,Z2136⟩,⟨Z2999,(R Z6130 u71 71),Z2999,Z2999⟩⟩,⟨⟨Z680,Z3973,(R Z7244 u74 74),Z680⟩,⟨(R u85 Z1510 85),Z4799,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2269 112),Z5537,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u58 Z3175 58),(R (R (R Z6320 u37 37) u77 77) u101 101),(R u58 Z3175 58),(R u58 Z3175 58)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4169,(R (R (R Z7466 u37 37) u77 77) u101 101),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1652 96),Z5056,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z5733,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3378,Z6544,Z3378,Z3378⟩⟩,⟨⟨Z1181,Z4395,Z7716,Z1181⟩,⟨Z1924,Z5195,Z1924,Z1924⟩,⟨(R Z2759 u50 50),Z5865,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3539,(R (R (R Z6785 u37 37) u77 77) u101 101),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z3797,(R Z7091 u71 71),(R (R Z484 u2 2) u9 9)⟩,⟨Z1400,Z4689,Z1400,Z1400⟩,⟨Z2189,Z5394,Z2189,Z2189⟩,⟨Z3038,(R (R Z6174 u74 74) u77 77),Z3038,Z3038⟩⟩,⟨⟨Z738,Z4015,(R (R Z7312 u37 37) u101 101),Z738⟩,⟨(R u96 Z1549 96),Z4848,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,Z5580,Z2314,Z2314⟩,⟨Z3226,(R Z6380 u116 116),Z3226,Z3226⟩⟩,⟨⟨Z1008,Z4215,Z7524,Z1008⟩,⟨(R (R Z1737 u2 2) u50 50),Z5072,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2472 112),Z5765,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3424,Z6596,Z3424,Z3424⟩⟩,⟨⟨(R u96 Z1229 96),Z4451,(R (R (R Z7797 u37 37) u101 101) u116 116),(R u96 Z1229 96)⟩,⟨Z1996,Z5235,Z1996,Z1996⟩,⟨Z2790,(R Z5964 u74 74),Z2790,Z2790⟩,⟨Z3594,(R (R Z6848 u37 37) u101 101),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3651,(R (R (R (R Z6909 u37 37) u70 70) u74 74) u101 101),(R (R Z189 u66 66) u67 67)⟩,⟨Z1293,Z4545,Z1293,Z1293⟩,⟨(R u48 Z2045 48),Z5266,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2841,(R Z6038 u70 70),Z2841,Z2841⟩⟩,⟨⟨Z567,Z3850,(R Z7154 u71 71),Z567⟩,⟨(R u32 Z1431 32),Z4733,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2224,Z5439,Z2224,Z2224⟩,⟨Z3107,(R Z6228 u74 74),Z3107,Z3107⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4059,(R (R Z7376 u37 37) u101 101),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1601 96),Z4926,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),Z5658,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6436,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z4283,(R (R Z7589 u37 37) u101 101),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5122,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2554 113),Z5824,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3462,Z6636,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3704,(R (R (R Z6984 u37 37) u70 70) u101 101),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1354 u74 74),Z4609,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2105 u9 9),Z5305,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u113 Z2936 113),(R Z6098 u70 70),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z621,Z3874,(R Z7216 u74 74),Z621⟩,⟨Z1482,Z4767,Z1482,Z1482⟩,⟨Z2241,Z5505,Z2241,Z2241⟩,⟨Z3144,Z6292,Z3144,Z3144⟩⟩,⟨⟨(R Z931 u81 81),Z4121,(R Z7421 u77 77),(R Z931 u81 81)⟩,⟨(R u32 Z1638 32),Z4979,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2403 48),Z5706,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,(R Z6512 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z1139,Z4341,(R Z7621 u116 116),Z1139⟩,⟨Z1846,Z5158,Z1846,Z1846⟩,⟨Z2734,Z5849,Z2734,Z2734⟩,⟨Z3506,(R Z6720 u70 70),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3761,(R (R Z7039 u71 71) u74 74),(R (R Z400 u70 70) u71 71)⟩,⟨Z1382,Z4647,Z1382,Z1382⟩,⟨(R u58 Z2153 58),Z5368,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨Z3018,(R (R (R Z6139 u37 37) u71 71) u101 101),Z3018,Z3018⟩⟩,⟨⟨Z694,Z3981,(R (R (R Z7265 u37 37) u74 74) u101 101),Z694⟩,⟨(R u32 Z1521 32),Z4805,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2279 112),Z5549,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3193,(R (R Z6328 u77 77) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z989,Z4179,Z7491,Z989⟩,⟨(R u96 Z1656 96),Z5060,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),Z5743,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3392,Z6566,Z3392,Z3392⟩⟩,⟨⟨Z1192,Z4405,(R (R Z7743 u37 37) u101 101),Z1192⟩,⟨(R Z1946 u37 37),Z5202,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2775,Z5869,Z2775,Z2775⟩,⟨Z3555,Z6799,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z522,Z3806,(R Z7103 u71 71),Z522⟩,⟨Z1404,Z4699,Z1404,Z1404⟩,⟨Z2199,Z5412,Z2199,Z2199⟩,⟨(R Z3047 u115 115),(R Z6182 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z742,Z4023,(R (R Z7324 u37 37) u101 101),Z742⟩,⟨(R u96 Z1559 96),Z4864,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2319 u37 37),Z5585,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3235,Z6398,Z3235,Z3235⟩⟩,⟨⟨Z1015,Z4229,Z7535,Z1015⟩,⟨Z1755,Z5078,Z1755,Z1755⟩,⟨(R u112 Z2476 112),Z5782,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3433,(R (R Z6602 u37 37) u101 101),Z3433,Z3433⟩⟩,⟨⟨(R u96 Z1238 96),Z4463,(R (R Z7802 u37 37) u101 101),(R u96 Z1238 96)⟩,⟨Z2002,Z5242,Z2002,Z2002⟩,⟨Z2797,Z5978,Z2797,Z2797⟩,⟨Z3614,(R (R Z6859 u37 37) u101 101),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3619,(R Z6870 u116 116),Z159⟩,⟨(R u96 Z1247 96),Z4487,(R (R Z7808 u37 37) u101 101),(R u96 Z1247 96)⟩,⟨(R (R Z2026 u71 71) u101 101),Z5253,(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨(R Z2813 u51 51),(R (R Z6000 u37 37) u101 101),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3824,(R Z7124 u71 71),(R (R Z538 u3 3) u9 9)⟩,⟨Z1410,Z4711,Z1410,Z1410⟩,⟨Z2205,Z5417,Z2205,Z2205⟩,⟨(R u58 Z3054 58),(R Z6196 u74 74),(R u58 Z3054 58),(R u58 Z3054 58)⟩⟩,⟨⟨Z769,Z4035,Z7348,Z769⟩,⟨(R u32 Z1574 32),Z4903,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2344 u77 77),Z5603,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3258,Z6412,Z3258,Z3258⟩⟩,⟨⟨Z1023,Z4241,(R (R Z7541 u37 37) u101 101),Z1023⟩,⟨(R (R Z1763 u66 66) u97 97),Z5095,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2481 112),Z5787,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3443,(R (R (R Z6608 u37 37) u101 101) u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z262,Z3671,(R Z6946 u70 70),Z262⟩,⟨(R (R Z1306 u73 73) u81 81),Z4573,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),Z5280,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2866,(R Z6058 u70 70),Z2866,Z2866⟩⟩,⟨⟨Z581,Z3857,(R Z7181 u74 74),Z581⟩,⟨(R u96 Z1446 96),Z4746,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,Z5454,Z2229,Z2229⟩,⟨Z3115,Z6242,Z3115,Z3115⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4087,(R (R (R Z7403 u37 37) u77 77) u101 101),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1606 96),Z4933,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),Z5682,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,Z6494,Z3319,Z3319⟩⟩,⟨⟨Z1114,Z4299,Z7598,Z1114⟩,⟨Z1825,Z5138,Z1825,Z1825⟩,⟨Z2646,Z5829,Z2646,Z2646⟩,⟨Z3488,(R Z6654 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z356,Z3719,(R (R (R Z7001 u37 37) u70 70) u101 101),Z356⟩,⟨(R (R Z1359 u74 74) u122 122),Z4619,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2112,Z5339,Z2112,Z2112⟩,⟨(R u58 Z2959 58),(R (R Z6110 u71 71) u77 77),(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3879,(R (R Z7221 u74 74) u116 116),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1490 u21 21),Z4775,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2249 48),Z5524,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3156 u117 117),(R Z6306 u77 77),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z941,Z4145,(R Z7440 u77 77),Z941⟩,⟨(R u96 Z1645 96),Z4992,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),Z5715,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3352,Z6532,Z3352,Z3352⟩⟩,⟨⟨Z1167,Z4361,(R (R (R Z7706 u37 37) u101 101) u116 116),Z1167⟩,⟨Z1859,Z5178,Z1859,Z1859⟩,⟨Z2744,Z5855,Z2744,Z2744⟩,⟨Z3527,(R Z6751 u74 74),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z471,Z3767,(R (R Z7069 u71 71) u77 77),Z471⟩,⟨Z1390,Z4665,Z1390,Z1390⟩,⟨Z2167,Z5374,Z2167,Z2167⟩,⟨Z3026,(R Z6150 u71 71),Z3026,Z3026⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z3991,(R (R (R Z7271 u37 37) u74 74) u101 101),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1532 32),Z4810,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),Z5563,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3207 u122 122),Z6358,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z996,Z4193,Z7497,Z996⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5065,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2458 48),Z5748,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3399,Z6574,Z3399,Z3399⟩⟩,⟨⟨(R u32 Z1210 32),Z4427,(R (R (R Z7770 u37 37) u101 101) u116 116),(R u32 Z1210 32)⟩,⟨(R Z1971 u101 101),Z5217,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R Z2781 u117 117),(R Z5883 u71 71),(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3572,(R (R Z6831 u37 37) u101 101),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3637,(R (R Z6888 u70 70) u71 71),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1275 u9 9),Z4507,(R (R Z7814 u37 37) u101 101),(R Z1275 u9 9)⟩,⟨Z2030,Z5259,Z2030,Z2030⟩,⟨Z2833,Z6010,Z2833,Z2833⟩⟩,⟨⟨Z557,Z3831,(R (R (R Z7137 u37 37) u71 71) u101 101),Z557⟩,⟨(R u32 Z1414 32),Z4719,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2211,Z5432,Z2211,Z2211⟩,⟨(R u58 Z3067 58),(R (R (R Z6204 u37 37) u74 74) u101 101),(R u58 Z3067 58),(R u58 Z3067 58)⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4043,Z7360,(R (R Z774 u71 71) u77 77)⟩,⟨(R u32 Z1578 32),Z4908,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2348,Z5627,Z2348,Z2348⟩,⟨Z3262,(R (R Z6418 u37 37) u101 101),Z3262,Z3262⟩⟩,⟨⟨(R Z1037 u116 116),Z4249,(R Z7546 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5106,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2485 112),Z5811,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3451,(R (R Z6624 u37 37) u101 101),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3679,(R Z6960 u70 70),(R (R Z269 u2 2) u5 5)⟩,⟨(R u58 Z1317 58),Z4581,(R u58 Z1317 58),(R u58 Z1317 58)⟩,⟨(R u112 Z2070 112),Z5290,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2888 u116 116),(R (R (R Z6072 u37 37) u70 70) u101 101),(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z591,Z3862,(R Z7205 u74 74),Z591⟩,⟨(R u96 Z1456 96),Z4754,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2233,Z5468,Z2233,Z2233⟩,⟨Z3125,(R (R Z6262 u37 37) u101 101),Z3125,Z3125⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4101,(R Z7410 u77 77),(R (R Z906 u2 2) u50 50)⟩,⟨(R u32 Z1627 32),Z4942,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2386 112),Z5692,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,(R (R Z6501 u37 37) u101 101),Z3323,Z3323⟩⟩,⟨⟨Z1121,Z4309,(R (R (R Z7606 u37 37) u101 101) u116 116),Z1121⟩,⟨Z1837,Z5142,Z1837,Z1837⟩,⟨(R (R Z2650 u50 50) u51 51),Z5833,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3495,(R Z6672 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z366,Z3738,(R (R (R Z7012 u37 37) u70 70) u101 101),Z366⟩,⟨Z1371,Z4629,Z1371,Z1371⟩,⟨(R (R Z2133 u73 73) u97 97),Z5349,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u58 (R (R Z2968 u50 50) u57 57) 58),(R Z6120 u71 71),(R u58 (R (R Z2968 u50 50) u57 57) 58),(R u58 (R (R Z2968 u50 50) u57 57) 58)⟩⟩,⟨⟨Z677,Z3884,(R Z7239 u74 74),Z677⟩,⟨(R u85 Z1503 85),Z4788,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2259 48),Z5529,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u58 Z3164 58),(R (R (R Z6317 u37 37) u77 77) u101 101),(R u58 Z3164 58),(R u58 Z3164 58)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4157,(R (R (R (R Z7462 u37 37) u77 77) u101 101) u116 116),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1649 96),Z5030,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),Z5727,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3372,(R (R Z6539 u37 37) u101 101),Z3372,Z3372⟩⟩,⟨⟨Z1173,Z4371,(R (R Z7711 u37 37) u101 101),Z1173⟩,⟨(R Z1868 u116 116),Z5186,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2754,Z5861,Z2754,Z2754⟩,⟨Z3534,Z6768,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z3774,(R Z7086 u71 71),(R (R Z480 u2 2) u9 9)⟩,⟨Z1397,Z4683,Z1397,Z1397⟩,⟨(R (R Z2186 u74 74) u122 122),Z5389,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3032,(R Z6166 u71 71),Z3032,Z3032⟩⟩,⟨⟨Z735,Z4003,(R (R (R Z7299 u37 37) u77 77) u101 101),Z735⟩,⟨(R u96 Z1546 96),Z4831,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2305,Z5576,Z2305,Z2305⟩,⟨Z3222,Z6374,Z3222,Z3222⟩⟩,⟨⟨Z1001,Z4207,(R (R Z7514 u37 37) u101 101),Z1001⟩,⟨(R Z1734 u2 2),Z5069,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2466 48),Z5752,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3418,Z6582,Z3418,Z3418⟩⟩,⟨⟨(R u32 Z1218 32),Z4439,(R (R Z7775 u37 37) u101 101),(R u32 Z1218 32)⟩,⟨(R (R Z1975 u70 70) u101 101),Z5227,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R Z2785 u117 117),(R Z5956 u70 70),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3579,Z6837,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3644,(R (R Z6904 u70 70) u74 74),Z186⟩,⟨Z1281,Z4533,Z7828,Z1281⟩,⟨(R u48 Z2039 48),Z5263,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2837 u117 117),(R (R Z6032 u70 70) u71 71),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3847,(R (R (R Z7148 u37 37) u71 71) u101 101),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1424 32),Z4727,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2218,Z5436,Z2218,Z2218⟩,⟨(R Z3101 u122 122),(R (R Z6212 u74 74) u116 116),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4051,(R (R Z7372 u37 37) u101 101),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1582 32),Z4921,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),Z5649,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6424,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1041 u116 116),Z4263,(R (R Z7580 u37 37) u101 101),(R Z1041 u116 116)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5114,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z5815,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3456,(R (R Z6628 u37 37) u101 101),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z309,Z3697,(R (R Z6965 u70 70) u116 116),Z309⟩,⟨Z1328,Z4601,Z1328,Z1328⟩,⟨(R u112 Z2076 112),Z5299,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2930 113),(R (R Z6080 u70 70) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z614 u74 74),Z3869,(R (R Z7209 u74 74) u116 116),(R Z614 u74 74)⟩,⟨Z1472,Z4760,Z1472,Z1472⟩,⟨Z2238,Z5482,Z2238,Z2238⟩,⟨Z3134,Z6274,Z3134,Z3134⟩⟩,⟨⟨Z924,Z4111,(R (R (R Z7415 u37 37) u77 77) u101 101),Z924⟩,⟨(R u32 Z1632 32),Z4953,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2390 112),Z5702,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,Z6506,Z3327,Z3327⟩⟩,⟨⟨(R u85 Z1128 85),Z4333,(R (R Z7611 u37 37) u101 101),(R u85 Z1128 85)⟩,⟨Z1843,Z5146,Z1843,Z1843⟩,⟨(R u49 Z2686 49),Z5843,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3501,Z6698,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z378,Z3758,(R Z7017 u70 70),Z378⟩,⟨Z1376,Z4641,Z1376,Z1376⟩,⟨(R u58 Z2144 58),Z5360,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨Z3005,(R Z6134 u71 71),Z3005,Z3005⟩⟩,⟨⟨Z688,Z3975,(R (R (R Z7249 u37 37) u74 74) u101 101),Z688⟩,⟨(R Z1515 u77 77),Z4800,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2273 112),Z5538,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u58 Z3176 58),(R Z6322 u77 77),(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4171,(R (R (R Z7467 u37 37) u77 77) u101 101),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1653 96),Z5057,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),Z5738,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3384,(R Z6546 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u85 Z1185 85),Z4397,(R (R Z7733 u37 37) u101 101),(R u85 Z1185 85)⟩,⟨Z1943,Z5196,Z1943,Z1943⟩,⟨Z2771,Z5866,Z2771,Z2771⟩,⟨Z3540,Z6793,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z512,Z3799,(R Z7093 u71 71),Z512⟩,⟨Z1401,Z4691,Z1401,Z1401⟩,⟨Z2191,Z5399,Z2191,Z2191⟩,⟨Z3041,(R (R Z6175 u74 74) u77 77),Z3041,Z3041⟩⟩,⟨⟨Z739,Z4017,Z7313,Z739⟩,⟨(R u96 Z1556 96),Z4854,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2316 u37 37),Z5582,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3232,Z6382,Z3232,Z3232⟩⟩,⟨⟨Z1010,Z4221,Z7526,Z1010⟩,⟨Z1749,Z5075,Z1749,Z1749⟩,⟨(R u112 Z2473 112),Z5767,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3427,Z6598,Z3427,Z3427⟩⟩,⟨⟨(R u96 Z1232 96),Z4455,(R (R Z7798 u37 37) u101 101),(R u96 Z1232 96)⟩,⟨Z1997,Z5236,Z1997,Z1997⟩,⟨Z2791,Z5966,Z2791,Z2791⟩,⟨Z3595,(R (R Z6856 u37 37) u101 101),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3654,(R Z6918 u70 70),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4549,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2047 48),Z5267,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2852,(R (R Z6042 u70 70) u77 77),Z2852,Z2852⟩⟩,⟨⟨Z568,Z3852,(R Z7174 u74 74),Z568⟩,⟨(R u32 Z1432 32),Z4734,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2225,Z5440,Z2225,Z2225⟩,⟨Z3108,(R Z6230 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4067,(R Z7384 u116 116),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1602 96),Z4927,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),Z5661,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6442,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z4287,Z7590,(R u85 (R u69 Z1082 69) 85)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5123,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2555 113),Z5825,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3463,Z6640,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3706,(R (R Z6986 u70 70) u116 116),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1355 u122 122),Z4611,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5306,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u113 Z2937 113),(R Z6100 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z622,Z3875,(R Z7217 u74 74),Z622⟩,⟨Z1485,Z4768,Z1485,Z1485⟩,⟨Z2242,Z5506,Z2242,Z2242⟩,⟨Z3147,(R Z6294 u77 77),Z3147,Z3147⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4123,(R Z7422 u77 77),(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1640 32),Z4984,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2404 48),Z5707,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,Z6514,Z3335,Z3335⟩⟩,⟨⟨(R Z1147 u70 70),Z4349,Z7626,(R Z1147 u70 70)⟩,⟨Z1848,Z5160,Z1848,Z1848⟩,⟨Z2736,Z5850,Z2736,Z2736⟩,⟨Z3508,(R (R (R Z6723 u37 37) u70 70) u101 101),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3762,(R (R (R (R Z7045 u37 37) u71 71) u74 74) u101 101),(R (R Z401 u70 70) u71 71)⟩,⟨Z1385,Z4649,Z1385,Z1385⟩,⟨(R u58 Z2155 58),Z5369,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z6140 u37 37) u71 71) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z695,Z3983,(R (R (R (R Z7266 u37 37) u74 74) u101 101) u116 116),Z695⟩,⟨(R u32 Z1522 32),Z4806,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2280 112),Z5550,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3194,(R Z6348 u77 77),Z3194,Z3194⟩⟩,⟨⟨Z990,Z4181,Z7492,Z990⟩,⟨(R u96 Z1657 96),Z5061,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),Z5744,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3393,(R (R Z6569 u37 37) u101 101),Z3393,Z3393⟩⟩,⟨⟨(R Z1199 u71 71),Z4411,(R (R Z7744 u37 37) u101 101),(R Z1199 u71 71)⟩,⟨(R Z1948 u37 37),Z5203,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2776,Z5870,Z2776,Z2776⟩,⟨Z3559,Z6802,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z531,Z3813,(R Z7106 u71 71),Z531⟩,⟨Z1406,Z4701,Z1406,Z1406⟩,⟨Z2200,Z5413,Z2200,Z2200⟩,⟨(R Z3049 u115 115),(R Z6184 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z746,Z4027,Z7325,Z746⟩,⟨(R u96 Z1560 96),Z4868,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2327,Z5586,Z2327,Z2327⟩,⟨Z3236,Z6400,Z3236,Z3236⟩⟩,⟨⟨Z1016,Z4233,Z7537,Z1016⟩,⟨(R Z1759 u97 97),Z5083,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2477 112),Z5783,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3434,(R (R Z6603 u37 37) u101 101),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z1241 96),Z4467,(R (R (R Z7803 u37 37) u101 101) u116 116),(R u96 Z1241 96)⟩,⟨Z2009,Z5243,Z2009,Z2009⟩,⟨Z2801,Z5986,Z2801,Z2801⟩,⟨Z3615,(R (R Z6861 u37 37) u101 101),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41775 ok41775)
