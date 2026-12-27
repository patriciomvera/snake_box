import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s39113 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3457325) (lf 8560181056392919564330) (lf 1106053)) (node (lf 1384489) (lf 8855419025868775440412) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 9371927891819419615318) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827025) (lf 9076491713382424199176) (lf 1827025) (lf 1827025))) (node (node (lf 42333143965709) (lf 3285391) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460010125) (lf 9297996775047603634216) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314800843) (lf 882794047046451212) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517069) (lf 882782498282045452) (lf 16980517069) (lf 16980517069))) (node (node (lf 114910844559503) (lf 1144052856904466556) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424767508519) (lf 8855274920576303972398) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027448465) (lf 1157533966220705818) (lf 14027448465) (lf 14027448465)) (node (lf 136905775308983) (lf 891797393312530452) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 85837127663781805736280076) (lf 9371900831738748370960) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 9298140900131284402234) (lf 12685058221) (lf 12685058221)) (node (lf 6241869907) (lf 1157560355573907498) (lf 6241869907) (lf 6241869907)) (node (lf 2105593) (lf 7305676349792728727578) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 1107993268392181828) (lf 11208302727)) (node (lf 128104447402121) (lf 7600842271570151194654) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023044231) (lf 88520082333708) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876163) (lf 9076680864566774104072) (lf 1876163) (lf 1876163))) (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524510351) (lf 9150539916047970631720) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432139) (lf 1157515273717448718) (lf 14027432139) (lf 14027432139)) (node (lf 201219084517422) (lf 747675606019375118) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 46732801155093) (lf 6198817656675055681552) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322663) (lf 9371873826633658515502) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135158341) (lf 1157518573728776228) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950943288) (lf 891803990382395412) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14966579355) (lf 7822194189957278826520) (lf 14966579355) (lf 14966579355)) (node (lf 12819325087) (lf 9150539933640156676168) (lf 12819325087) (lf 12819325087)) (node (lf 122060556427418) (lf 1157559257941311558) (lf 122060556427418) (lf 122060556427418)) (node (lf 3293453) (lf 1098962979259039770) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92918464454791) (lf 3195211) (lf 92918464454791) (lf 92918464454791)) (node (lf 1342104577880981547) (lf 8855364983772758523934) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 57729259970569) (lf 738678858701897736) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 9076437672385918910476) (lf 15638257863) (lf 15638257863))) (node (node (lf 1215997190170869775) (lf 900827137522073616) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3288702993) (lf 6862972516317008347180) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 1157559254183215118) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 6125057700878335901710) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028833030774804) (lf 7600833256674315042832) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12416622745) (lf 9371927873127721943092) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254343) (lf 1157518573862993958) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523849787) (lf 1044942872669356052) (lf 8523849787) (lf 8523849787))) (node (node (lf 160531650773029) (lf 9371657643955939688476) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564833) (lf 9371873843126332932172) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 6051162634893771505672) (lf 14832853149) (lf 14832853149)) (node (lf 3473689) (lf 891802891676336164) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7379454317793297612932) (lf 3490145) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 7822203205952626606120) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 1157552656710696968) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 7231862344203410636812) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7600842271574581174410) (lf 981891933633462330) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12483739828) (lf 9371873825534146887724) (lf 12483739828) (lf 12483739828)) (node (lf 999913480378728590) (lf 8657715220) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1117027413064843444) (lf 8560172033800502018062) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 6107389979) (lf 7527109330774125920272) (lf 6107389979) (lf 6107389979)) (node (lf 855787295844155546) (lf 8855337977568157040698) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120901717) (lf 1107976776456257574) (lf 8120901717) (lf 8120901717)) (node (lf 16980549853) (lf 1108019656671526932) (lf 16980549853) (lf 16980549853))) (node (node (lf 1324087980348211239) (lf 7600842270470639566876) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1613893) (lf 9372026966613175435342) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 747672307484491784) (lf 17114587355) (lf 17114587355)) (node (lf 3211559) (lf 9076680881059448520742) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 9076707904856236048426) (lf 1597575)) (node (lf 57727112224777) (lf 9372026939125384740892) (lf 57727112224777) (lf 57727112224777)) (node (lf 179225630408775) (lf 9372062999808240975958) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810641) (lf 9076536749378697986056) (lf 1810641) (lf 1810641))) (node (node (lf 1207006484530069517) (lf 3441009) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 6936768500368374268044) (lf 8043681228427855724584) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634004080183119200394) (lf 1157536164304470028) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980222125) (lf 7453376395475658784780) (lf 16980222125) (lf 16980222125))) (node (node (lf 7674566190327676371080) (lf 7895891089861657165840) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639143) (lf 8855337970971087274030) (lf 12416639143) (lf 12416639143)) (node (lf 16174948553) (lf 88521021472794) (lf 16174948553) (lf 16174948553)) (node (lf 1144050661371592886) (lf 1098962979258581012) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 121508719730843) (lf 9372062961325334003728) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091053) (lf 9372026955618059157562) (lf 16980091053) (lf 16980091053)) (node (lf 6376087635) (lf 107762944720964) (lf 6376087635) (lf 6376087635)) (node (lf 3318163) (lf 7305793443383040573466) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 1044943972181098566) (lf 13355835527)) (node (lf 128105521160357) (lf 9371729702649489375262) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466154191170060422) (lf 141303619682337) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128658297356482) (lf 909801897023062024) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 112711552966797) (lf 3506553) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105904783) (lf 9150548923247225389096) (lf 105015105904783) (lf 105015105904783)) (node (lf 13758980237) (lf 1157518572252381198) (lf 13758980237) (lf 13758980237)) (node (lf 7584161873) (lf 909805195020632078) (lf 7584161873) (lf 7584161873))) (node (node (lf 14429659271) (lf 7526983229984559317008) (lf 14429659271) (lf 14429659271)) (node (lf 8120639543) (lf 9150548926545760272430) (lf 8120639543) (lf 8120639543)) (node (lf 51132995510293) (lf 1157533966891794468) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554793) (lf 1098969576328445972) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8191210140627843104910) (lf 9371765728147973521432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325175) (lf 9298122893429356281928) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 1157552661139882058) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 6272640672762163413028) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92918464454789) (lf 3391821) (lf 92918464454789) (lf 92918464454789)) (node (lf 102816082665643) (lf 8855419026968287068190) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125765) (lf 765700456466169864) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 882782497342128140) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431691) (lf 954870333855924252) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703057) (lf 7895990184446622285868) (lf 7583703057) (lf 7583703057)) (node (lf 5302181903) (lf 90170758299668) (lf 5302181903) (lf 5302181903)) (node (lf 68727597867061) (lf 738668409717555214) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14563877001) (lf 6862972500923845558288) (lf 14563877001) (lf 14563877001)) (node (lf 16711622809) (lf 8855337975369133785142) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415303) (lf 1157533967026012198) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523767899) (lf 108857154650132) (lf 8523767899) (lf 8523767899))) (node (node (lf 95119098552453) (lf 9150341751067296202780) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548449) (lf 9372062994310682837068) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 9002641686692668473352) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 1098968476817178660) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10403029131) (lf 3195235) (lf 10403029131) (lf 10403029131)) (node (lf 11068316686594672508940) (lf 9150368779262130241576) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8560262142083443753096) (lf 725157614727577612) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150634525732254580904) (lf 9002749775282748817420) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9346855575561) (lf 1144024269602144328) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 9372062976718496792620) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 141303619682324) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511255) (lf 8560181040999756775438) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102815008776331) (lf 9297996761853464100880) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094124061) (lf 7896134307331279798330) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 891806195512819754) (lf 8120901657) (lf 8120901657)) (node (lf 1040503) (lf 7305649328194964455450) (lf 1040503) (lf 1040503))) (node (node (lf 100617059377319) (lf 9371765730346996776988) (lf 100617059377319) (lf 100617059377319)) (node (lf 178126521434181) (lf 8855419056655101018196) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967038111) (lf 909801896485748744) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 909818389697478694) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 11074084997) (lf 3408193) (lf 9076897056040585953322) (lf 11074084997)) (node (lf 97318121824421) (lf 7379454321087469649950) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007486189767) (lf 9372026973210245202010) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105561) (lf 747672310437429256) (lf 2105561) (lf 2105561))) (node (node (lf 95118293049483) (lf 3539313) (lf 95118293049483) (lf 95118293049483)) (node (lf 34637770743847) (lf 9371846801737359360040) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388921925) (lf 1157552656979132428) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135039063197843628) (lf 909804096046317580) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 221205) (lf 6198808649475800924176) (lf 221205) (lf 221205)) (node (lf 135802102669479) (lf 9150503890549486485550) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167571) (lf 1157552657918656538) (lf 5839167571) (lf 5839167571)) (node (lf 66528440393833) (lf 882795691481792532) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302559) (lf 9371648634557661675544) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 8855355999663247949896) (lf 4228341791) (lf 4228341791)) (node (lf 6107586635) (lf 1157559257807093828) (lf 6107586635) (lf 6107586635)) (node (lf 3482023) (lf 7453376403172240179226) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3293511) (lf 1044946171204354122) (lf 1122313)) (node (lf 8560118009301034123428) (lf 9371765731446508404766) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 48933166964805) (lf 1157502079175065608) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 1107960283043348488) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046286980976582794) (lf 3277179) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 792729753094504590) (lf 9298140890235679752232) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14832738501) (lf 1157533965415399438) (lf 14832738501) (lf 14832738501)) (node (lf 16175145137) (lf 1107963581577723918) (lf 16175145137) (lf 16175145137))) (node (node (lf 14429905031) (lf 6420223621556246741008) (lf 14429905031) (lf 14429905031)) (node (lf 3825541145) (lf 9371927869829187059758) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206597) (lf 90170758676516) (lf 134705007206597) (lf 134705007206597)) (node (lf 136904835801273) (lf 909820588183601172) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 270361) (lf 9371873814539030609944) (lf 270361) (lf 270361)) (node (lf 516153) (lf 9298140907827865796680) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 141303619682386) (lf 8389369941) (lf 8389369941)) (node (lf 3440913) (lf 747687703600218148) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110512261111941) (lf 3293523) (lf 110512261111941) (lf 110512261111941)) (node (lf 129204227498123) (lf 9372026940224896368670) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107668906183) (lf 882780302412906504) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 1044912086343385100) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198713999) (lf 954870334661230632) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686383) (lf 9371765739143089799212) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 93469293232148) (lf 114912858267791) (lf 114912858267791)) (node (lf 13724936101522781667380) (lf 747675608972312590) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 2080612379) (lf 7822203192758487072784) (lf 2080612379) (lf 2080612379)) (node (lf 3959775259) (lf 9371873831031705026614) (lf 3959775259) (lf 3959775259)) (node (lf 14967038151) (lf 91270270304294) (lf 14967038151) (lf 14967038151)) (node (lf 1702429936701030490) (lf 111056177938452) (lf 1702429936701030490) (lf 1702429936701030490))) (node (node (lf 125906229502117) (lf 6862963500321660567580) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105529) (lf 9298122896727891165262) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 7231763262812585050120) (lf 6376087583) (lf 6376087583)) (node (lf 3473695) (lf 7453250308979743342630) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11476787339) (lf 3342691) (lf 11476787339) (lf 11476787339)) (node (lf 11879686315) (lf 7379517376979811090472) (lf 11879686315) (lf 11879686315)) (node (lf 181424653697099) (lf 725164211797442572) (lf 181424653697099) (lf 181424653697099)) (node (lf 1925291) (lf 747674509460684812) (lf 1925291) (lf 1925291))) (node (node (lf 82208726765350394861289480) (lf 954876383787122766) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16443187381) (lf 9371756733043346669614) (lf 16443187381) (lf 16443187381)) (node (lf 7583965261) (lf 1157515274522755098) (lf 7583965261) (lf 7583965261)) (node (lf 69826975031351) (lf 9076707889463073259534) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 837756402579759242) (lf 9371846788543219826704) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107765) (lf 9371873833230728282170) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 93463991631905) (lf 14564384921) (lf 14564384921)) (node (lf 1153061708849987774) (lf 9076536759274302636058) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 127004935774343) (lf 9297996768450533867548) (lf 127004935774343) (lf 127004935774343)) (node (lf 112713432342661) (lf 9150666041026793046100) (lf 112713432342661) (lf 112713432342661)) (node (lf 778333) (lf 1107960283042840584) (lf 778333) (lf 778333)) (node (lf 3522857) (lf 1107976775717765158) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 13221798021) (lf 3522881) (lf 909834882371895364) (lf 13221798021)) (node (lf 97318121824393) (lf 8043555122140730982430) (lf 97318121824393) (lf 97318121824393)) (node (lf 127007083520135) (lf 9298276037806919712880) (lf 127007083520135) (lf 127007083520135)) (node (lf 9445732885817342951584) (lf 8560054936911655288840) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 95117487743109) (lf 3252619) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154468879) (lf 8855364989270316662824) (lf 3154468879) (lf 3154468879)) (node (lf 100344237589254090412032012) (lf 141296773791758) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523751471) (lf 1107962482066604044) (lf 8523751471) (lf 8523751471))) (node (node (lf 1946361877) (lf 7600761199080276983824) (lf 1946361877) (lf 1946361877)) (node (lf 1499303) (lf 8043708253324154880046) (lf 1499303) (lf 1499303)) (node (lf 7718232147) (lf 1157560354500165658) (lf 7718232147) (lf 7718232147)) (node (lf 66528440295481) (lf 1044925280483049492) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86441664369572614550798350) (lf 6420223625954293252120) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228243487) (lf 9298086864632337252424) (lf 4228243487) (lf 4228243487)) (node (lf 121510733373595) (lf 108862456348742) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 9076689881661633511450) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 1099005860212703314) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 8043681222930297585694) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57730333745223) (lf 88519813005320) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 7305550241306580729868) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 3416479) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719405) (lf 9372026945722454507560) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 141296774299662) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 7305604285601620901902) (lf 7852679251) (lf 7852679251))) (node (node (lf 117659959230598) (lf 9371702673355143708688) (lf 117659959230598) (lf 117659959230598)) (node (lf 12416639145) (lf 9372062977818008420398) (lf 12416639145) (lf 12416639145)) (node (lf 134154915848388) (lf 1157552658589745188) (lf 134154915848388) (lf 134154915848388)) (node (lf 9445854497302006923448) (lf 1107978974740693012) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319065) (lf 6346391615862070296604) (lf 1319065) (lf 1319065)) (node (lf 96718788214909369626001440) (lf 9298276015816687157320) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 1157560359734657128) (lf 8389369885) (lf 8389369885)) (node (lf 3358995) (lf 7453367401470543560740) (lf 3358995) (lf 3358995)))) (node (node (node (lf 110512261243017) (lf 3375457) (lf 110512261243017) (lf 110512261243017)) (node (lf 837765199746654346) (lf 8043555127638289121320) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912455598217) (lf 909815644542287880) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621357445551554600) (lf 7305604284502109274124) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113811198828687) (lf 981891932828155950) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879653521) (lf 8043681230626878980140) (lf 11879653521) (lf 11879653521)) (node (lf 122609439662223) (lf 141300532297748) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104664330421) (lf 765690007481827342) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50031738724379) (lf 9371729694952907980816) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325099) (lf 9372026953419035902006) (lf 12819325099) (lf 12819325099)) (node (lf 5973401685) (lf 1157552658723962918) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 127550328815636) (lf 2072701) (lf 2072701))) (node (node (lf 1026919682362613892) (lf 9297933718055750565916) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 9445588753034933305504) (lf 9298140911126400680014) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 8559928836122088685576) (lf 6375989279) (lf 6375989279)) (node (lf 3227941) (lf 7305793449980110340134) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13624500363) (lf 3342697) (lf 13624500363) (lf 13624500363)) (node (lf 11611234445) (lf 7379535391378320605224) (lf 11611234445) (lf 11611234445)) (node (lf 113813212455051) (lf 747686058225090572) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175161517) (lf 7305676342096147333132) (lf 16175161517) (lf 16175161517))) (node (node (lf 82209907429036952849055752) (lf 981902379597906006) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702591025317) (lf 9150404811357684154414) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965201) (lf 1157518573057687578) (lf 7583965201) (lf 7583965201)) (node (lf 13798732086116386258998) (lf 738675003700232212) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 981886983952621706) (lf 7896134284241535614992) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685107381) (lf 9298122885732774887482) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 1044928582843695146) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 747682206042079258) (lf 1056889) (lf 1056889))) (node (node (lf 1035927981531660455) (lf 8043699236229295472668) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8412670172896167502018) (lf 9372062998708729348180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 729169) (lf 7305604282303086018568) (lf 729169) (lf 729169)) (node (lf 3260715) (lf 9002893906963499352106) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 1138821) (lf 3506477) (lf 9002902914162754109482) (lf 1138821)) (node (lf 22542605918217) (lf 9150566931048665137180) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 9150666042126304673878) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 6125057697579801018376) (lf 2105567) (lf 2105567))) (node (node (lf 42334217707533) (lf 3309935) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684992677) (lf 9371783751342576058408) (lf 12684992677) (lf 12684992677)) (node (lf 120410416439435) (lf 1157532865769537548) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980517037) (lf 8560172032700990390284) (lf 16980517037) (lf 16980517037))) (node (node (lf 97316510998665) (lf 6198790635077291409424) (lf 97316510998665) (lf 97316510998665)) (node (lf 65425170161703) (lf 9297996778346138517550) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027432137) (lf 909815645750247450) (lf 14027432137) (lf 14027432137)) (node (lf 135805189939383) (lf 909811792090447892) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663781805736230924) (lf 9298140877041540218896) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 9371927876426256826426) (lf 12685058205) (lf 12685058205)) (node (lf 6241869899) (lf 891820489163980868) (lf 6241869899) (lf 6241869899)) (node (lf 2105585) (lf 765696604551594010) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 909835981883523142) (lf 13355786375)) (node (lf 97318121808009) (lf 7895990176750040891422) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489772093634) (lf 88521021857818) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925351) (lf 7453376393276635529224) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049477) (lf 3424633) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524477583) (lf 9371900844932887904296) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980293) (lf 747686058359308302) (lf 13758980293) (lf 13758980293)) (node (lf 201218144714798) (lf 765690004797292558) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 46732801187861) (lf 6346391609265000529936) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577388711) (lf 9150539919346505515054) (lf 16577388711) (lf 16577388711)) (node (lf 46734814781461) (lf 882795697723179044) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950812216) (lf 909818389160312852) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122606218076303) (lf 7895981166252251250712) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 8043744296414825070664) (lf 17114325179) (lf 17114325179)) (node (lf 999920078253801626) (lf 1157560357452955718) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326221) (lf 1107970178647998490) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110510650499207) (lf 3244363) (lf 110510650499207) (lf 110510650499207)) (node (lf 163830319906859) (lf 9371873817837565493278) (lf 163830319906859) (lf 163830319906859)) (node (lf 99135754527527676485877768) (lf 1157515273314795528) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 693631310173995020) (lf 15638257831) (lf 15638257831))) (node (node (lf 1216014783430656015) (lf 927848735286345744) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 7583703085) (lf 7527055302971760164908) (lf 7583703085) (lf 7583703085)) (node (lf 6375989323) (lf 1107974028549603342) (lf 6375989323) (lf 6375989323)) (node (lf 68727597867123) (lf 6272631653468280750094) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10330573028833030774792) (lf 7895981161854204739600) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16711622837) (lf 9372026952319524274228) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907539) (lf 882796797234806822) (lf 65427317907539) (lf 65427317907539)) (node (lf 8389550171) (lf 1098986069003108372) (lf 8389550171) (lf 8389550171))) (node (node (lf 160532187643941) (lf 6346436651858344083484) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105535) (lf 9371900864724097204300) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 6124949611188743929864) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 909817290185850916) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7379454317793767399558) (lf 3514795) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538124898341) (lf 7895990182247599030312) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 1098966828892192776) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063176) (lf 7305649320498383061004) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600842271574581174406) (lf 927851487487967304) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1491124) (lf 8855419034664868462636) (lf 1491124) (lf 1491124)) (node (lf 999913480378695822) (lf 17247649812) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135041811574325428) (lf 9076680867865308987406) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 102815008792731) (lf 7822257235954015617040) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 9150485882748046737466) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 1157560355305472038) (lf 5973385241) (lf 5973385241)) (node (lf 16980549821) (lf 6125057707475405668378) (lf 16980549821) (lf 16980549821))) (node (node (lf 161631296618535) (lf 7895990175650529263644) (lf 161631296618535) (lf 161631296618535)) (node (lf 46734412161093) (lf 9298276019115222040654) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 765686706262409224) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 7453376409769309945894) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597579) (lf 3506487) (lf 1044928579018309674) (lf 1597579)) (node (lf 89462576903014139050622984) (lf 9372062967922403770396) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 179226167279687) (lf 9372081014206750490710) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105565) (lf 6272640657369000624136) (lf 2105565) (lf 2105565))) (node (node (lf 1207006484530167821) (lf 3457393) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1433647) (lf 8855337967672552390696) (lf 1433647) (lf 1433647)) (node (lf 8634058123378647646346) (lf 88520081948684) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1135039063198040268) (lf 891789697536802828) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 7674638256168252850316) (lf 8043465042451602014224) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515703) (lf 9150485876150976970798) (lf 1515703) (lf 1515703)) (node (lf 14027399313) (lf 84671053053978) (lf 14027399313) (lf 14027399313)) (node (lf 1117028512710705334) (lf 1107970178647539732) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 990895282853224602) (lf 9372080975723843518480) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091037) (lf 9298276008120105762874) (lf 16980091037) (lf 16980091037)) (node (lf 6376087627) (lf 141300398178372) (lf 6376087627) (lf 6376087627)) (node (lf 3350935) (lf 7453367395972985421850) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3211591) (lf 1098987168514850886) (lf 1368199)) (node (lf 128104447385737) (lf 8043591150937750011934) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486466157489704943750) (lf 141303753916449) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908965) (lf 9076707886164538376200) (lf 1908965) (lf 1908965))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015105872015) (lf 9371909852132142661672) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432133) (lf 882794047180668942) (lf 14027432133) (lf 14027432133)) (node (lf 7584161841) (lf 78070828662798) (lf 7584161841) (lf 7584161841))) (node (node (lf 14429905049) (lf 7895918111459421437968) (lf 14429905049) (lf 14429905049)) (node (lf 3825639465) (lf 9371909855430677545006) (lf 3825639465) (lf 3825639465)) (node (lf 64327135043605) (lf 909817295487451172) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775456473) (lf 1107976775717404692) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1318945) (lf 8043618169236979400728) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 9371909869724328706120) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 1157559258209747018) (lf 8389369947) (lf 8389369947)) (node (lf 3326223) (lf 7231871364596804927524) (lf 3326223) (lf 3326223)))) (node (node (node (lf 110510650499205) (lf 3457357) (lf 110510650499205) (lf 110510650499205)) (node (lf 96218878664843) (lf 9150566932148176764958) (lf 96218878664843) (lf 96218878664843)) (node (lf 128106595147973) (lf 1157518571849728008) (lf 128106595147973) (lf 128106595147973)) (node (lf 1108013067185733798) (lf 891789696731086860) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 96216999387271) (lf 900827138461597726) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702701) (lf 8855220876281263800364) (lf 11879702701) (lf 11879702701)) (node (lf 6375989263) (lf 91270269943828) (lf 6375989263) (lf 6375989263)) (node (lf 66528305913909) (lf 9076536752677232869390) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119309428007049) (lf 7379481334988652527632) (lf 119309428007049) (lf 119309428007049)) (node (lf 1531963) (lf 9150485880549023481910) (lf 1531963) (lf 1531963)) (node (lf 14564384967) (lf 909818394999078950) (lf 14564384967) (lf 14564384967)) (node (lf 8523767867) (lf 1044943972181000212) (lf 8523767867) (lf 8523767867))) (node (node (lf 125905692598437) (lf 9371702679952213475356) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105533) (lf 9372081008709192351820) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 9076428662987640897544) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 1107975676206137380) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11476770955) (lf 3228003) (lf 11476770955) (lf 11476770955)) (node (lf 11068316686594672459788) (lf 9297942731852075089960) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1663051) (lf 1157503178955145228) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 9076536751577721241612) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 26939175854093) (lf 927853686511222860) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987297813) (lf 9372080991117006307372) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965263) (lf 135250735710228) (lf 7583965263) (lf 7583965263)) (node (lf 69827109511223) (lf 9076689875064563744782) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120407194820747) (lf 9371783738148436525072) (lf 120407194820747) (lf 120407194820747)) (node (lf 8389107771) (lf 8043708259921224646714) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 1157533967294447658) (lf 14564384981) (lf 14564384981)) (node (lf 1040479) (lf 7453223280784909303834) (lf 1040479) (lf 1040479))) (node (node (lf 96218610196615) (lf 7527109337371195686940) (lf 96218610196615) (lf 96218610196615)) (node (lf 178126521466949) (lf 9150566961834990714964) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587343) (lf 74772293779464) (lf 17114587343) (lf 17114587343)) (node (lf 3424553) (lf 8560199068592405823526) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 13221568645) (lf 3440961) (lf 7453376426261984362564) (lf 13221568645)) (node (lf 101716168335525) (lf 6420241643651337650206) (lf 101716168335525) (lf 101716168335525)) (node (lf 113812943986823) (lf 9298276025712291807322) (lf 113812943986823) (lf 113812943986823)) (node (lf 1777825) (lf 9076545756577952743432) (lf 1777825) (lf 1777825))) (node (node (lf 112710479093899) (lf 3178869) (lf 112710479093899) (lf 112710479093899)) (node (lf 25841409253391) (lf 9150503887250951602216) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458688581) (lf 1157559254048997388) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135035764260307116) (lf 9076707888363561631756) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 679957) (lf 6420169578360718196752) (lf 679957) (lf 679957)) (node (lf 12819292327) (lf 9298077843139431333934) (lf 12819292327) (lf 12819292327)) (node (lf 6107603027) (lf 1098966830100152346) (lf 6107603027) (lf 6107603027)) (node (lf 66528440393817) (lf 891802890870751252) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10551816850933027127310) (lf 7895918115857467949080) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8523341883) (lf 9371864833728054919240) (lf 8523341883) (lf 8523341883)) (node (lf 50033349713947) (lf 1157560357318737988) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 891797394118197274) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 1098989367538106442) (lf 22541666230281)) (node (lf 8560081976655523119240) (lf 8043618172535514284062) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259987013) (lf 725157614459142152) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007269) (lf 639588114242846732) (lf 2007269) (lf 2007269))) (node (node (lf 7527046286980775231620) (lf 3309947) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 855780697969082510) (lf 9371927866530652176424) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 121509793800333) (lf 909815644944941070) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153054011328954544) (lf 6051225688587089690638) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 100066162573446) (lf 7379454313390888255504) (lf 100066162573446) (lf 100066162573446)) (node (lf 8120639529) (lf 9150666020136072118318) (lf 8120639529) (lf 8120639529)) (node (lf 1098999269854716100) (lf 90168611192868) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445854497302812360920) (lf 93463991631892) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270353) (lf 9371927857734559154200) (lf 270353) (lf 270353)) (node (lf 516145) (lf 9371927884122838220872) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 141303753916498) (lf 6241820701) (lf 6241820701)) (node (lf 3457297) (lf 9076545771971115532324) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92919001391241) (lf 3391829) (lf 92919001391241) (lf 92919001391241)) (node (lf 102816082649227) (lf 9372080983420424912926) (lf 102816082649227) (lf 102816082649227)) (node (lf 119310502125705) (lf 1157532865501102088) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 1098955282677137420) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 96217938911371) (lf 954870334929666092) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879686313) (lf 8043618180232095678508) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 141298653020180) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104933028053) (lf 7231889366900686536718) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 32437673631771) (lf 7895990169053459496976) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107371) (lf 9371900852629469298742) (lf 12685107371) (lf 12685107371)) (node (lf 16577716439) (lf 91268122820646) (lf 16577716439) (lf 16577716439)) (node (lf 1702429936701030458) (lf 1044946171204288532) (lf 1702429936701030458) (lf 1702429936701030458))) (node (node (lf 810742502202318980) (lf 7379472334386467536924) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1450145) (lf 9371909873022863589454) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 7305550239107557474312) (lf 6376054863) (lf 6376054863)) (node (lf 3490079) (lf 765703201621360678) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13624270987) (lf 3178857) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 8855256902879259574312) (lf 95119232770189) (lf 95119232770189)) (node (lf 181425459003467) (lf 1157509776025010188) (lf 181425459003467) (lf 181425459003467)) (node (lf 15772246187) (lf 8560036924712169029644) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907356971112272592904) (lf 981897981551394894) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12685058213) (lf 7379517380278345973806) (lf 12685058213) (lf 12685058213)) (node (lf 5436448785) (lf 747686059164614682) (lf 5436448785) (lf 5436448785)) (node (lf 13798732086666477846614) (lf 1044913185855520782) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 981871590655615114) (lf 7600977371862391160848) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4094009373) (lf 8043735281518988918842) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 93469293559850) (lf 14564368585) (lf 14564368585)) (node (lf 140754602934462) (lf 6272640667264605274138) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 127005875364007) (lf 9371783744745506291740) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111478853765) (lf 9298239993616737894484) (lf 117111478853765) (lf 117111478853765)) (node (lf 778329) (lf 6051225685288554807304) (lf 778329) (lf 778329)) (node (lf 3162411) (lf 9076897053841562697766) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 882795696314450053) (lf 3547567) (lf 9076707919149887209540) (lf 882795696314450053)) (node (lf 128104984289447) (lf 6715398556030482104350) (lf 128104984289447) (lf 128104984289447)) (node (lf 127008023109831) (lf 9372063014101892137072) (lf 127008023109831) (lf 127008023109831)) (node (lf 2900082) (lf 9076563770976462258184) (lf 2900082) (lf 2900082))) (node (node (lf 112709673787525) (lf 3277175) (lf 112709673787525) (lf 112709673787525)) (node (lf 34637770711055) (lf 9150512894450206359592) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249052440094493458444) (lf 725164211931660302) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7583948847) (lf 9076897039547911536652) (lf 7583948847) (lf 7583948847))) (node (node (lf 5704491029) (lf 7895909104260166680592) (lf 5704491029) (lf 5704491029)) (node (lf 16577388711) (lf 8855364992568851546158) (lf 16577388711) (lf 16577388711)) (node (lf 7718264915) (lf 747687708901818404) (lf 7718264915) (lf 7718264915)) (node (lf 66528306077785) (lf 1107975676205760532) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10551960982613844549646) (lf 7379454317788934766616) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8523341855) (lf 9371873840927309676616) (lf 8523341855) (lf 8523341855)) (node (lf 122610245001371) (lf 141300532396102) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 909811792627712026) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188989885655154697) (lf 3490121) (lf 1108013059601662034) (lf 1188989885655154697)) (node (lf 1400875) (lf 7600977379558972555294) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 141296371138568) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 7453124193896525578252) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789811215) (lf 3473789) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719401) (lf 9298275998224501112872) (lf 3288719401) (lf 3288719401)) (node (lf 44535523139655) (lf 1044923633766301710) (lf 44535523139655) (lf 44535523139655)) (node (lf 974963) (lf 693632413443768334) (lf 974963) (lf 974963))) (node (node (lf 117659959279750) (lf 6420241635954756255760) (lf 117659959279750) (lf 117659959279750)) (node (lf 12416639129) (lf 9372080992216517935150) (lf 12416639129) (lf 12416639129)) (node (lf 134155184283844) (lf 1157559255659610148) (lf 134155184283844) (lf 134155184283844)) (node (lf 9445854496202495295672) (lf 891820483057057812) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319057) (lf 6862900449926877265948) (lf 1319057) (lf 1319057)) (node (lf 1564861) (lf 9372062992111659581512) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 1157560360539963508) (lf 14832853205) (lf 14832853205)) (node (lf 3391763) (lf 882795692421578788) (lf 3391763) (lf 3391763)))) (node (node (node (lf 6198790635083801870468) (lf 3408225) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053937981860438154) (lf 7379481348182792060968) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107668906181) (lf 1157536164036034568) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361843598065704) (lf 693631313932140556) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 6420178585566483398790) (lf 1144021519950659638) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686377) (lf 9371846803936382615596) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378728646) (lf 111061479538708) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1135043461982748884) (lf 7305793436785970806798) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3959676955) (lf 9371756716550672252944) (lf 3959676955) (lf 3959676955)) (node (lf 12819325083) (lf 9372062982216054931510) (lf 12819325083) (lf 12819325083)) (node (lf 8120901719) (lf 1157559255793827878) (lf 8120901719) (lf 8120901719)) (node (lf 8389566557) (lf 134148203888660) (lf 8389566557) (lf 8389566557))) (node (node (lf 1026919682631049348) (lf 9371720694350722990108) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1614019) (lf 9371927887421373104206) (lf 1614019) (lf 1614019)) (node (lf 8523603999) (lf 9076437670186895654920) (lf 8523603999) (lf 8523603999)) (node (lf 3309861) (lf 7453367402570055188518) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7453250302387237781643) (lf 3162479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 8043618178033072422952) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314784459) (lf 1157516373094875148) (lf 129207314784459) (lf 129207314784459)) (node (lf 16980467917) (lf 765688907970199564) (lf 16980467917) (lf 16980467917))) (node (node (lf 79724190736521) (lf 1080983770423492698) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460773) (lf 9371765740242601426990) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448525) (lf 882794047985975322) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672215) (lf 747682203089190932) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15944730714125) (lf 8043708236831480463376) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 9371909862027747311674) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 1157552658992398378) (lf 14564270233) (lf 14564270233)) (node (lf 1056881) (lf 8560036932408750424090) (lf 1056881) (lf 1056881))) (node (node (lf 1035923583082487942) (lf 9371864809538799108124) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7822338331541218279556) (lf 9372081013107238862932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106390194915959185433296928) (lf 693629114908885000) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309867) (lf 9076680883258471776298) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 1597573) (lf 3391797) (lf 9076689890457726533674) (lf 1597573)) (node (lf 57727112241189) (lf 9298140883638609985564) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834058006599) (lf 9372026971011221946454) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 7453223270889304653832) (lf 1826977) (lf 1826977))) (node (node (lf 42334217805837) (lf 3342703) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611185293) (lf 7600959370658021179432) (lf 11611185293) (lf 11611185293)) (node (lf 8634058124478226456770) (lf 891801246301208588) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16174915757) (lf 9002893890470824935436) (lf 16174915757) (lf 16174915757))) (node (node (lf 114908697043081) (lf 6346364587667236257808) (lf 114908697043081) (lf 114908697043081)) (node (lf 1396149973103861798) (lf 9371783754641110941742) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 16174948557) (lf 1157536165243994138) (lf 16174948557) (lf 16174948557)) (node (lf 1144050661371723990) (lf 84667898478612) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 103914386186381) (lf 9371927853336512643088) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091061) (lf 9150666026733141884986) (lf 16980091061) (lf 16980091061)) (node (lf 6241869851) (lf 1157533969039278148) (lf 6241869851) (lf 6241869851)) (node (lf 3219847) (lf 8560054946807259938842) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1171591) (lf 3293509) (lf 8560199086184591867974) (lf 1171591)) (node (lf 128104984289445) (lf 8043564129339985739806) (lf 128104984289445) (lf 128104984289445)) (node (lf 7896134315035445444742) (lf 93469293944874) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892547) (lf 891787498513547272) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093893) (lf 3449251) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015105904807) (lf 8043744278822639026216) (lf 105015105904807) (lf 105015105904807)) (node (lf 112713566560397) (lf 1157516373229092878) (lf 112713566560397) (lf 112713566560397)) (node (lf 201219084238894) (lf 882783596853755918) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 12282224793) (lf 6420178585559972954128) (lf 12282224793) (lf 12282224793)) (node (lf 3825655849) (lf 9298113871936450363438) (lf 3825655849) (lf 3825655849)) (node (lf 64327135158293) (lf 1157532867380150308) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445145505848) (lf 91264968343572) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12819095695) (lf 7600842268271616311320) (lf 12819095695) (lf 12819095695)) (node (lf 12819292335) (lf 8855401035659521736776) (lf 12819292335) (lf 12819292335)) (node (lf 120960977551514) (lf 141300800831562) (lf 120960977551514) (lf 120960977551514)) (node (lf 3211535) (lf 9003056027753991962650) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261111943) (lf 3293515) (lf 110512261111943) (lf 110512261111943)) (node (lf 163831125213227) (lf 8043735266125826129950) (lf 163831125213227) (lf 163831125213227)) (node (lf 99135754527527676485861384) (lf 747686057956655112) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781959) (lf 747674506507747340) (lf 16577781959) (lf 16577781959))) (node (node (lf 1216014783430770703) (lf 981891930814890000) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3288670225) (lf 7600842279266732589100) (lf 3288670225) (lf 3288670225)) (node (lf 5302214671) (lf 1157560353694859278) (lf 5302214671) (lf 5302214671)) (node (lf 66528306159669) (lf 7231862345302922264590) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 84628054252200188107194376) (lf 9371720687753653223440) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416524441) (lf 9372080995515052818484) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 1157532867514368038) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389550139) (lf 1107993268392067092) (lf 8389550139) (lf 8389550139))) (node (node (lf 160532187676709) (lf 6420223628153316507676) (lf 160532187676709) (lf 160532187676709)) (node (lf 1548473) (lf 9371927886321861476428) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 7231754255613330292744) (lf 16980353237) (lf 16980353237)) (node (lf 3375389) (lf 9076707901557701165092) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7379454317793767399556) (lf 3539297) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 24741897609229) (lf 8043564134837543878696) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 1157559253780561928) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063144) (lf 738667310205927436) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7600842271574514024582) (lf 981894683016511560) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1523892) (lf 9371927868729675431980) (lf 1523892) (lf 1523892)) (node (lf 999912930287337614) (lf 127554154201108) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 7453376396575170412558) (lf 2023543) (lf 2023543))) (node (node (lf 102814874558603) (lf 7896044212248988041232) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094124085) (lf 8043699252721969889338) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 882798996258062378) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609204125884) (lf 6272631660065350516762) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 161631833489447) (lf 8043564128240474112028) (lf 161631833489447) (lf 161631833489447)) (node (lf 1459212463857270853) (lf 9372062995410194464846) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038159) (lf 882780298318872584) (lf 14967038159) (lf 14967038159)) (node (lf 3260711) (lf 891803991187963942) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 106661890015364) (lf 3350935) (lf 1098971775352061994) (lf 106661890015364)) (node (lf 89464347826477860678582280) (lf 9372080982320913285148) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 179226167328839) (lf 9150666044325327929434) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810593) (lf 7231871349203642138632) (lf 1810593) (lf 1810593))) (node (node (lf 95117487743115) (lf 3482023) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189349415) (lf 9150485872852442087464) (lf 26941189349415) (lf 26941189349415)) (node (lf 8634058124478159274122) (lf 141296640081932) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063198040236) (lf 9002902897670079692812) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 7674638256168252850312) (lf 9371630615761105649680) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16577405111) (lf 9371846805035894243374) (lf 16577405111) (lf 16577405111)) (node (lf 16174948497) (lf 141297579606042) (lf 16174948497) (lf 16174948497)) (node (lf 1144050110474928310) (lf 747687700647411732) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8117414157133615939724) (lf 6346382606463792283672) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341815) (lf 9372062984415078187066) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 1044942876494856260) (lf 52232909840411) (lf 52232909840411)) (node (lf 3416479) (lf 882790194863439898) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 3227975) (lf 1107994367903809606) (lf 1630343)) (node (lf 128105521160329) (lf 7379517371482252951582) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 725156514947497992) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1044909887320637448) (lf 16443580645) (lf 16443580645))) (node (node (lf 7526974222789667537028) (lf 3219847) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7010555477762724118670) (lf 8855419032465845207080) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 1157532865903755278) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577380161131920359472) (lf 1044913185855012878) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 12282224775) (lf 8043492064049366286352) (lf 12282224775) (lf 12282224775)) (node (lf 3825639449) (lf 8855419035764380090414) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400632852) (lf 1157536165915082788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775456441) (lf 882798990016725012) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270367) (lf 9371864807339775852568) (lf 270367) (lf 270367)) (node (lf 17114325167) (lf 8855419050058031251528) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 1157560357721391178) (lf 6241869853) (lf 6241869853)) (node (lf 3375377) (lf 7305658340891777351716) (lf 3375377) (lf 3375377)))) (node (node (node (lf 92919001325701) (lf 3490125) (lf 92919001325701) (lf 92919001325701)) (node (lf 102815948431499) (lf 9298140884738121613342) (lf 102815948431499) (lf 102815948431499)) (node (lf 110514274869385) (lf 882780298318979080) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 909804095509004300) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431687) (lf 927848736225869854) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702697) (lf 9371729710346070769708) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300615) (lf 141298384551956) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329169461) (lf 7231871352502177021966) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972878685320454280) (lf 7527055287578597376016) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124075) (lf 9371846809433940754486) (lf 4094124075) (lf 4094124075)) (node (lf 16577667287) (lf 1157536166049300518) (lf 16577667287) (lf 16577667287)) (node (lf 8523571259) (lf 1098987168514752532) (lf 8523571259) (lf 8523571259))) (node (node (lf 99517145063557) (lf 6420241642551826022428) (lf 99517145063557) (lf 99517145063557)) (node (lf 1515697) (lf 8043744299713359953998) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 639585915219591176) (lf 6376087639) (lf 6376087639)) (node (lf 3359007) (lf 7231889380094826070054) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624254603) (lf 3260771) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 9371729708147047514152) (lf 97318390292645) (lf 97318390292645)) (node (lf 50033081294923) (lf 88520081440780) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052578913616040) (lf 7231871351402665394188) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44531361898509) (lf 954875284275494988) (lf 44531361898509) (lf 44531361898509)) (node (lf 11363716799950966136852) (lf 7600869301964008489006) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5436465169) (lf 141303753916436) (lf 5436465169) (lf 5436465169)) (node (lf 66528440148023) (lf 909805195557945358) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073901723) (lf 7527172381168909221904) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094074925) (lf 8855364999165921312826) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 909820594022334506) (lf 14564384969) (lf 14564384969)) (node (lf 1040447) (lf 738675006787321882) (lf 1040447) (lf 1040447))) (node (node (lf 127005338443943) (lf 7896044218846057807900) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747322053) (lf 9298140914424935563348) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 1044909887320129544) (lf 14966972575) (lf 14966972575)) (node (lf 3457321) (lf 1044926379995054118) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 11074117765) (lf 3473729) (lf 891820483862380612) (lf 11074117765)) (node (lf 92919941079177) (lf 6862963501421172195358) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 9372063002007264231514) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105553) (lf 7305676339897124077576) (lf 2105553) (lf 2105553))) (node (node (lf 112711552835723) (lf 3342709) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154468903) (lf 9371864816135868874792) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 1157560353560641548) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039062795190444) (lf 1044912086343893004) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 679963) (lf 6862891436130552741904) (lf 679963) (lf 679963)) (node (lf 1564855) (lf 9371864819434403758126) (lf 1564855) (lf 1564855)) (node (lf 7718215763) (lf 1157559254988521498) (lf 7718215763) (lf 7718215763)) (node (lf 66528440393785) (lf 909817289648668692) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10551960966121102983182) (lf 8043492068447412797464) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 4228309039) (lf 8855365006862502707272) (lf 4228309039) (lf 4228309039)) (node (lf 6107586587) (lf 909835987185123398) (lf 6107586587) (lf 6107586587)) (node (lf 3547567) (lf 8560181047596826542106) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852274697) (lf 3375433) (lf 1107996566927065162) (lf 40133852274697)) (node (lf 8560118005452542083208) (lf 9371783745845017919518) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 1157503178686709768) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876165) (lf 6124958620587021942796) (lf 1876165) (lf 1876165))) (node (node (lf 7527046286980976582788) (lf 3342715) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 855780697969049742) (lf 9150666016837537234984) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13758931085) (lf 1157536164438687758) (lf 13758931085) (lf 13758931085)) (node (lf 7986913395) (lf 6125012664882062114830) (lf 7986913395) (lf 7986913395))) (node (node (lf 117658348617862) (lf 7527028265980833103888) (lf 117658348617862) (lf 117658348617862)) (node (lf 8120639513) (lf 9298239972726016966702) (lf 8120639513) (lf 8120639513)) (node (lf 120960776315076) (lf 141298250694692) (lf 120960776315076) (lf 120960776315076)) (node (lf 9445854497302812360888) (lf 1044928579017981972) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319071) (lf 9372026936926361485336) (lf 1319071) (lf 1319071)) (node (lf 499761) (lf 9298239987019668127816) (lf 499761) (lf 499761)) (node (lf 8389369933) (lf 1157559260223012968) (lf 8389369933) (lf 8389369933)) (node (lf 3490065) (lf 7231889378995314442276) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110511187435657) (lf 3424599) (lf 110511187435657) (lf 110511187435657)) (node (lf 129205167055019) (lf 6420241649148895789096) (lf 129205167055019) (lf 129205167055019)) (node (lf 128106595147913) (lf 891801246032773128) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 1107962482066096140) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124955787) (lf 927848737299611694) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879686289) (lf 9371783753541599313964) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 107762944606228) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028021) (lf 7305676343195658960910) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50029859676187) (lf 8043564121643404345360) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107355) (lf 9371927874227233570870) (lf 12685107355) (lf 12685107355)) (node (lf 16577650887) (lf 141298384912422) (lf 16577650887) (lf 16577650887)) (node (lf 1702428836518117434) (lf 1098989367538040852) (lf 1702428836518117434) (lf 1702428836518117434))) (node (node (lf 1026919682631073957) (lf 7527046286976412385308) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105521) (lf 8855419053356566134862) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 7453124191697502322696) (lf 8523604055) (lf 8523604055)) (node (lf 3178789) (lf 8560054953404329705510) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11476885643) (lf 3211625) (lf 11476885643) (lf 11476885643)) (node (lf 11611234469) (lf 9150404808059149271080) (lf 11611234469) (lf 11611234469)) (node (lf 181425459019851) (lf 738678858970333196) (lf 181425459019851) (lf 181425459019851)) (node (lf 16980517099) (lf 9002758782482003574796) (lf 16980517099) (lf 16980517099))) (node (node (lf 82209907429036952849072140) (lf 981901280086278228) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443220149) (lf 7600878309163263246382) (lf 16443220149) (lf 16443220149)) (node (lf 7583965257) (lf 1157516374034399258) (lf 7583965257) (lf 7583965257)) (node (lf 13798732086666477846582) (lf 1098956382189273102) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 981886983952629915) (lf 7896125277042280857616) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107757) (lf 8043744288718243676218) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 93467146076202) (lf 16711885013) (lf 16711885013)) (node (lf 2105473) (lf 7305658335394219212826) (lf 2105473) (lf 2105473))) (node (node (lf 127005875298439) (lf 7527172387765978988572) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747289221) (lf 9372026969911710318676) (lf 117111747289221) (lf 117111747289221)) (node (lf 761945) (lf 6125012661583527231496) (lf 761945) (lf 761945)) (node (lf 3195179) (lf 7305793452179133595690) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 9597689991) (lf 3178821) (lf 1044942872669470788) (lf 9597689991)) (node (lf 101716168335497) (lf 6862972508620426952734) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211393151111) (lf 9372081028500401651824) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892581) (lf 7305793433487435923464) (lf 1892581) (lf 1892581))) (node (node (lf 95118293082253) (lf 3309943) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154436111) (lf 9371873823335123632168) (lf 3154436111) (lf 3154436111)) (node (lf 12249052440094493409292) (lf 1157509776159227918) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8523472943) (lf 693632409685622798) (lf 8523472943) (lf 8523472943))) (node (node (lf 29139004497941) (lf 8043483056850111528976) (lf 29139004497941) (lf 29139004497941)) (node (lf 2023607) (lf 9150512897748741242926) (lf 2023607) (lf 2023607)) (node (lf 12470512453668972429395) (lf 1157516374705487908) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 66528306077753) (lf 765703198936973332) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671579279) (lf 6420241640352802766872) (lf 10671579279) (lf 10671579279)) (node (lf 12819325111) (lf 8043735289215570313288) (lf 12819325111) (lf 12819325111)) (node (lf 122060556427466) (lf 1044943976006484038) (lf 122060556427466) (lf 122060556427466)) (node (lf 3293449) (lf 9002920919765170602010) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188989886728896521) (lf 3539273) (lf 1108019656671526994) (lf 1188989886728896521)) (node (lf 32438747504683) (lf 8043699237328807100446) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874309) (lf 725164211529007112) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 639588118403596300) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863553039) (lf 3506557) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719377) (lf 9372062974519473537064) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534087) (lf 1157552657113350158) (lf 52232104534087) (lf 52232104534087)) (node (lf 7986896979) (lf 8559982882616152113166) (lf 7986896979) (lf 7986896979))) (node (node (lf 1253401) (lf 7379472327789397770256) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 9371864822732938641460) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269854716100) (lf 1157560355171254308) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 8523849843) (lf 909834881834975252) (lf 8523849843) (lf 8523849843))) (node (node (lf 1351717) (lf 7600770212876601507868) (lf 1351717) (lf 1351717)) (node (lf 1564857) (lf 9372081006510169096264) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 5239505895649074839560) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 8560172045895129923620) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7379382255801213173892) (lf 3440993) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944578930204810) (lf 7527055300772736909352) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 119310502109321) (lf 88519813513224) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608430249) (lf 8559982881516640485388) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7600770206283894702214) (lf 900827140340645946) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686353) (lf 8043708252224643252268) (lf 16174686353) (lf 16174686353)) (node (lf 8191291231262545068174) (lf 5503197204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982748852) (lf 7453367389375915655182) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 6107160603) (lf 7379517363785671557136) (lf 6107160603) (lf 6107160603)) (node (lf 105015911211163) (lf 9372080996614564446262) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401625) (lf 1107976775717404705) (lf 5973401625) (lf 5973401625)) (node (lf 8389566525) (lf 135247849734164) (lf 8389566525) (lf 8389566525))) (node (node (lf 1368103) (lf 6862972507520915324956) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9150666037728258162766) (lf 1630403) (lf 1630403)) (node (lf 14967070935) (lf 693629111150739464) (lf 14967070935) (lf 14967070935)) (node (lf 3326245) (lf 882796791933206566) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (node (lf 11879686309) (lf 8855274917277769089064) (lf 11879686309) (lf 11879686309)) (node (lf 120410282221707) (lf 765700456734605324) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980467885) (lf 8560054939110678544396) (lf 16980467885) (lf 16980467885))) (node (node (lf 97316511015053) (lf 1144034165206794330) (lf 97316511015053) (lf 97316511015053)) (node (lf 1098981675520925860) (lf 7600896323561772761134) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027448521) (lf 1157532866709061658) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672183) (lf 765696601867108372) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 51129237069845) (lf 9371873810140984098832) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107357) (lf 8855419042361449857082) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 1157559256062263338) (lf 16711884953) (lf 16711884953)) (node (lf 2105599) (lf 9076545766473557393434) (lf 2105599) (lf 2105599))) (node (node (lf 1035927981128999046) (lf 8043708243428550230044) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8412634141899923931268) (lf 9150566962934502342742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827037) (lf 8559982879317617229832) (lf 1827037) (lf 1827037)) (node (lf 3326251) (lf 7453376411968333201450) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 1138823) (lf 3506485) (lf 909820588720734250) (lf 1138823)) (node (lf 57727112241161) (lf 9371927859933582409756) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468220762757857351) (lf 9298276023513268551766) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810649) (lf 738665111182671880) (lf 1810649) (lf 1810649))) (node (node (lf 1207006483456327693) (lf 3408241) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12684992653) (lf 7896107275837910876200) (lf 12684992653) (lf 12684992653)) (node (lf 8043708269824413548682) (lf 1157533965281181708) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15369609389) (lf 9076680866765797359628) (lf 15369609389) (lf 15369609389))) (node (node (lf 6493974569610265067656) (lf 6420151563962208682000) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1396180759832100919) (lf 7600959373956556062766) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 14027432081) (lf 84667898535962) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371723958) (lf 1044919782924828692) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 121506572230797) (lf 9372026932528314974224) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 9298239979323086733370) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905995) (lf 1157536168062566468) (lf 52232909905995) (lf 52232909905995)) (node (lf 3252619) (lf 9076563780872066908186) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 9076707920249398837318) (lf 11208351879)) (node (lf 101716168319113) (lf 8855220868584682405918) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486430125394151096454) (lf 141302814277665) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 9076689871766028861448) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835717) (lf 3473785) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218744414351) (lf 8855401018067335692328) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738507) (lf 765700456868823054) (lf 14832738507) (lf 14832738507)) (node (lf 1974385) (lf 891790796242714638) (lf 1974385) (lf 1974385))) (node (node (lf 14429708441) (lf 7379409277394614468624) (lf 14429708441) (lf 14429708441)) (node (lf 3825655833) (lf 8855401021365870575662) (lf 3825655833) (lf 3825655833)) (node (lf 48933972254741) (lf 891802896977936420) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955257345633878072) (lf 1044926379994693652) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14966841503) (lf 9371729699350954491928) (lf 14966841503) (lf 14966841503)) (node (lf 12819292319) (lf 9150548940839411433544) (lf 12819292319) (lf 12819292319)) (node (lf 122060489179290) (lf 1044946175029739594) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244303) (lf 9076843004048964386842) (lf 3244303) (lf 3244303)))) (node (node (node (lf 84122371432581) (lf 3342667) (lf 84122371432581) (lf 84122371432581)) (node (lf 163831125229611) (lf 8043744273325080887326) (lf 163831125229611) (lf 163831125229611)) (node (lf 114912455614661) (lf 1157516372826439688) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 765688905285664780) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 954870333587488792) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703081) (lf 7822203208151649861676) (lf 7583703081) (lf 7583703081)) (node (lf 6375989319) (lf 88521021014036) (lf 6375989319) (lf 6375989319)) (node (lf 68727597867093) (lf 7453223274187839537166) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416393353) (lf 6715398548333900709904) (lf 12416393353) (lf 12416393353)) (node (lf 16711622825) (lf 8043618185729653817398) (lf 16711622825) (lf 16711622825)) (node (lf 12618104422856315822162) (lf 891803996489564198) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 8389353531) (lf 909835981346619412) (lf 8389353531) (lf 8389353531))) (node (node (lf 99517413531813) (lf 7379454319987958022172) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548465) (lf 9372026965513663807564) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 630578720125583368) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 1044925280483426340) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597722763) (lf 3162467) (lf 9597722763) (lf 9597722763)) (node (lf 11068316686594672508964) (lf 8855220874082240544808) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8560262142083443769480) (lf 1157560353292206088) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 8560027917512914272268) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1187857) (lf 1080973874818842696) (lf 1187857) (lf 1187857)) (node (lf 1523894) (lf 9372026947921477763116) (lf 1523894) (lf 1523894)) (node (lf 1712209) (lf 141302814277652) (lf 1712209) (lf 1712209)) (node (lf 66528440377431) (lf 891790797048430606) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 120409073885339) (lf 8043618164838932889616) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124077) (lf 9371864826031473524794) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 1157532867782803498) (lf 5973286937) (lf 5973286937)) (node (lf 2089087) (lf 7231862351899992031258) (lf 2089087) (lf 2089087))) (node (node (lf 161631833538599) (lf 9371729701549977747484) (lf 161631833538599) (lf 161631833538599)) (node (lf 178125984563269) (lf 9372081009808703979598) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587351) (lf 891787497707831304) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 9076689888258703278118) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 9463472261) (lf 3375425) (lf 1107978974741020714) (lf 9463472261)) (node (lf 89464347826477860678565896) (lf 6346436652957855711262) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 118211393167559) (lf 9298239996915272777818) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 7305658325498614562824) (lf 1777873) (lf 1777873))) (node (node (lf 112709673787531) (lf 3506545) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288719403) (lf 9298059825442386935848) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 1044923633632083980) (lf 1679437) (lf 1679437)) (node (lf 1080992568731861164) (lf 9076689873965052117004) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 7674638256168252833928) (lf 5829873768000938803216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639143) (lf 8855355985369596788782) (lf 12416639143) (lf 12416639143)) (node (lf 63227757764691) (lf 1044923634571608090) (lf 63227757764691) (lf 63227757764691)) (node (lf 2039929) (lf 765702099425329172) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853224588) (lf 8043483061248158040088) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341807) (lf 9372080998813587701818) (lf 4228341807) (lf 4228341807)) (node (lf 6376087579) (lf 1157552660737228868) (lf 6376087579) (lf 6376087579)) (node (lf 3449251) (lf 9076680874462378754074) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 9076897071433748742214) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 8043600158137004769310) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120453701) (lf 630578723279699976) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 1098953083654389768) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046280383705464964) (lf 3244411) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 855780697969082534) (lf 9150566937645734903848) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14027432077) (lf 891801246435426318) (lf 14027432077) (lf 14027432077)) (node (lf 16175145169) (lf 1098956382188765198) (lf 16175145169) (lf 16175145169))) (node (node (lf 14429905055) (lf 6346436645261274316816) (lf 14429905055) (lf 14429905055)) (node (lf 8120639541) (lf 9298140893534214635566) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771141) (lf 90165456699425) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641238745) (lf 891806189405683732) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270365) (lf 7896134288639582126104) (lf 270365) (lf 270365)) (node (lf 17114325151) (lf 9150566955237920948296) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 141302814277714) (lf 6241820749) (lf 6241820749)) (node (lf 3408145) (lf 7453232293481722200100) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110511187370117) (lf 3277139) (lf 110511187370117) (lf 110511187370117)) (node (lf 129205167038635) (lf 9371927861033094037534) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035271) (lf 882794046778015752) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 76971317035020) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124972175) (lf 981891931754414110) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702673) (lf 7822230229749414133804) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 93461307203604) (lf 114912858300559) (lf 114912858300559)) (node (lf 13724918087124272185396) (lf 7453232281387094294542) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1269787) (lf 7600842263873569800208) (lf 1269787) (lf 1269787)) (node (lf 4228341803) (lf 9371864823832450269238) (lf 4228341803) (lf 4228341803)) (node (lf 135804653068487) (lf 91264968343585) (lf 135804653068487) (lf 135804653068487)) (node (lf 7718264891) (lf 1107994367903711252) (lf 7718264891) (lf 7718264891))) (node (node (lf 99517413499013) (lf 6641602571436743295004) (lf 99517413499013) (lf 99517413499013)) (node (lf 1515681) (lf 8855401038958056620110) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 6051171642093026263048) (lf 8523604059) (lf 8523604059)) (node (lf 3408159) (lf 7305676356389798494246) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10403045515) (lf 3309923) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 9371756729744811786280) (lf 97318390292621) (lf 97318390292621)) (node (lf 1486237360290627659) (lf 141296639574028) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1925323) (lf 7305658327697637818380) (lf 1925323) (lf 1925323))) (node (node (lf 26939175854089) (lf 1144026468625399884) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416622757) (lf 7822230230848925761582) (lf 12416622757) (lf 12416622757)) (node (lf 5436448841) (lf 738678859909857306) (lf 5436448841) (lf 5436448841)) (node (lf 69826975260759) (lf 8560199055398266290190) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 120409073868939) (lf 7600959357463881646096) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094074909) (lf 9298086856935755857978) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 1157536166317735978) (lf 16711885015) (lf 16711885015)) (node (lf 140754603131070) (lf 8560027925209495666714) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 127005875314855) (lf 8043618171436002656284) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840344261) (lf 9371927890719907987540) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 1098953083653881864) (lf 17114587295) (lf 17114587295)) (node (lf 3506473) (lf 1098969576328806438) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 13221601413) (lf 3506497) (lf 9076689904751377694788) (lf 13221601413)) (node (lf 128104447402149) (lf 7527046288075924013086) (lf 128104447402149) (lf 128104447402149)) (node (lf 118210990497927) (lf 9372081016405773746266) (lf 118210990497927) (lf 118210990497927)) (node (lf 1712289) (lf 765686708946944008) (lf 1712289) (lf 1712289))) (node (node (lf 86321394720901) (lf 3211639) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228243499) (lf 8043708250025619996712) (lf 4228243499) (lf 4228243499)) (node (lf 51132458688525) (lf 88520215658510) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523751503) (lf 1098955282677645324) (lf 8523751503) (lf 8523751503))) (node (node (lf 150638596145172) (lf 7379400270195359711248) (lf 150638596145172) (lf 150638596145172)) (node (lf 16577454263) (lf 7896134300734210031662) (lf 16577454263) (lf 16577454263)) (node (lf 6107619411) (lf 1107974029354909722) (lf 6107619411) (lf 6107619411)) (node (lf 66528440295513) (lf 90165456699412) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10551960982613844549658) (lf 6346436649659320827928) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228309023) (lf 9150512912042392404040) (lf 4228309023) (lf 4228309023)) (node (lf 6107521051) (lf 1157536168196784198) (lf 6107521051) (lf 6107521051)) (node (lf 3383707) (lf 9002902905366661087258) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926016521) (lf 3424585) (lf 9076843030437243453514) (lf 40134926016521)) (node (lf 8560118009301034123400) (lf 7600959365160463040542) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874311) (lf 74769005445128) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876133) (lf 7231763265011608305676) (lf 1876133) (lf 1876133))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 9298239969427482083368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8117504253868195217548) (lf 88520216166414) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958579) (lf 7231817309306648477710) (lf 958579) (lf 958579))) (node (node (lf 117659959279768) (lf 8043537100045640073232) (lf 117659959279768) (lf 117659959279768)) (node (lf 12416639157) (lf 9372026949020989390894) (lf 12416639157) (lf 12416639157)) (node (lf 134155184308437) (lf 1044925284308811812) (lf 134155184308437) (lf 134155184308437)) (node (lf 9445854497302812229816) (lf 1098971775351734292) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319069) (lf 9372080980121890029592) (lf 1319069) (lf 1319069)) (node (lf 466993) (lf 9372026963314640552008) (lf 466993) (lf 466993)) (node (lf 6241755165) (lf 1108013062487457896) (lf 6241755165) (lf 6241755165)) (node (lf 3522833) (lf 765702102109732900) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110512261177481) (lf 3318163) (lf 110512261177481) (lf 110512261177481)) (node (lf 129205167022219) (lf 7527046293573482151976) (lf 129205167022219) (lf 129205167022219)) (node (lf 128107132035269) (lf 1157533965012746248) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361844068098088) (lf 6125012663782550487052) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 113811198697611) (lf 954870335063883822) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686381) (lf 7527172396562072010796) (lf 16174686381) (lf 16174686381)) (node (lf 122609439694991) (lf 141300398063636) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905641074869) (lf 7453250295785603809294) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 6107144219) (lf 8855220860888101011472) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 9150666024534118629430) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108007568621101254) (lf 1044926383820439590) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1702429936029745210) (lf 1107996566926999572) (lf 1702429936029745210) (lf 1702429936029745210))) (node (node (lf 1026915284316102788) (lf 7822194192156302082076) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 2105505) (lf 9150566958536455831630) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 639585919380340744) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 9076563787469136674854) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13624369291) (lf 3309929) (lf 13624369291) (lf 13624369291)) (node (lf 12684992683) (lf 9371765736944066543656) (lf 12684992683) (lf 12684992683)) (node (lf 120410416455883) (lf 1157515273583230988) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175161549) (lf 9076545758776975998988) (lf 16175161549) (lf 16175161549))) (node (node (lf 82209907429036952849072136) (lf 1117009268907638868) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16443154597) (lf 7896026214343152943150) (lf 16443154597) (lf 16443154597)) (node (lf 5436416017) (lf 765700457674129434) (lf 5436416017) (lf 5436416017)) (node (lf 13798705064518622036022) (lf 1107963581578231822) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 981886983818403978) (lf 9371864802941729341456) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8389107741) (lf 9150548933142830039098) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 141298653347882) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 7453232287984164061210) (lf 1056893) (lf 1056893))) (node (node (lf 819750800968704134) (lf 9371846795140289593372) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125907840311429) (lf 9298276022413756923988) (lf 125907840311429) (lf 125907840311429)) (node (lf 761937) (lf 6272586614173472079880) (lf 761937) (lf 761937)) (node (lf 3244331) (lf 882798990956462122) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1122439) (lf 3195205) (lf 1098986069003223108) (lf 1122439)) (node (lf 128105521160359) (lf 7379481342685233922078) (lf 128105521160359) (lf 128105521160359)) (node (lf 127007486173319) (lf 9372081032898448162936) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925349) (lf 882780299258789896) (lf 1925349) (lf 1925349))) (node (node (lf 112710479126669) (lf 3375481) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524510375) (lf 8855392010868080934952) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082885) (lf 738678859104550926) (lf 114912724082885) (lf 114912724082885)) (node (lf 201219084517454) (lf 738668406630416398) (lf 201219084517454) (lf 201219084517454))) (node (node (lf 46731190542357) (lf 9371648630159615164432) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292327) (lf 9298086850338686091310) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 765702107411333156) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950943320) (lf 882796790993436692) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12819095707) (lf 6641602569237720039448) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 8855392028460266979400) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253801626) (lf 1157552660871446598) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326217) (lf 1044919782925287450) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188989886728962057) (lf 3162443) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1342104577880981547) (lf 8043708244528061857822) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 57730333745221) (lf 1157509775756574728) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 8559928838321111941132) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863667727) (lf 3383707) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703087) (lf 9372080988917983051816) (lf 7583703087) (lf 7583703087)) (node (lf 5302214727) (lf 1098966829294845966) (lf 5302214727) (lf 5302214727)) (node (lf 942163) (lf 9076491716680959082510) (lf 942163) (lf 942163))) (node (node (lf 31337759285257) (lf 7527046280379342618640) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622761) (lf 9371873829932193398836) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 765703206922960934) (lf 1761367) (lf 1761367)) (node (lf 8523849819) (lf 107757643005972) (lf 8523849819) (lf 8523849819))) (node (node (lf 1315079681447624741) (lf 8043492070646436053020) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564849) (lf 8043708269816829296716) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 630578715964833800) (lf 16980353243) (lf 16980353243)) (node (lf 3424537) (lf 9076680879959936892964) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7379454313395251101828) (lf 3473761) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944579064422538) (lf 7600842277067709333544) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 128106595131529) (lf 1044923633363648520) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 9076491715581447454732) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7600842263877932630150) (lf 954870335869190202) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550856885) (lf 8855364991469339918380) (lf 12550856885) (lf 12550856885)) (node (lf 936862535504150670) (lf 10805198868) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1135043461982617780) (lf 882783597793673230) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50031738740763) (lf 9371765723749927010320) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550758555) (lf 8043681238323460374586) (lf 12550758555) (lf 12550758555)) (node (lf 5973385289) (lf 1107976778603741222) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025498824769596) (lf 1099005860212703252) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 30239724216359) (lf 7527055294175667142684) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 9298239990318203011150) (lf 1663171) (lf 1663171)) (node (lf 14967070927) (lf 738665108095533064) (lf 14967070927) (lf 14967070927)) (node (lf 3162407) (lf 9002893904764476096550) (lf 3162407) (lf 3162407)))) (node (node (node (lf 24740957921293) (lf 3244399) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686285) (lf 9150422822457658785832) (lf 11879686285) (lf 11879686285)) (node (lf 129206375243915) (lf 1157518572118163468) (lf 129206375243915) (lf 129206375243915)) (node (lf 15772262573) (lf 7305793435686459179020) (lf 15772262573) (lf 15772262573))) (node (node (lf 114908697059465) (lf 1144046259834699888) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 8043618181331607306286) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 891801247240732698) (lf 16174948559) (lf 16174948559)) (node (lf 136905775440055) (lf 882790193923571732) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 85837127663781805736280084) (lf 8043735258429244735504) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 9150566947541339553850) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 1107978977626996778) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 7231889373497756303386) (lf 2105597) (lf 2105597))) (node (node (lf 1035927981531652230) (lf 9371873816738053865500) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412670170696942895236) (lf 9298140915524447191126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827033) (lf 9002704737087451774984) (lf 1827033) (lf 1827033)) (node (lf 3391789) (lf 891806190211219498) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p39113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a52135c2c322d209aa161d16922d909ae30f807d0efa1e045ad878316b21dfc5ae87750c22182c0b181bd050a2b4434a82c306ea09ac25a88010a7a1e445a988bb0d8e16c43af416387a20f2c17e82e281231df43c18b5909e21dfc5ae85b500fa1e045ad88db0eea182c1eb83cb230227a404e80910146062c4af81b305920b9c006816702c645dc5aa8a31135217442b485fb10be1e443d980f5016e2bea8c0c5b50eea0f2c1e181af06ee1d7c45e87930f9606040a7917f86c20b9a8bec3e722f7186c40e91719156219a8b7c77d0f022d6c3bf8b5d0f06185430583d507960a2434686950c4619bc33184b707da1b6c5a986c722dd2d463c1877f0c2a182c31b80190d1a1a5433784b695f71df43c18b590c2a180c1ea83c30566138457d869b16a145b63be83cb0c160f5c0c789e911b618543018c9319d205ec68a917b22de45c48be916d001a36840378077198213746d584c116a145f6674877d0796182c1eb818f13d245dc08c89a8a2f71df41e5860b07ae063c4f48c9319d205ec68a917986be0b9a8bbc61107ae0f4400f814ca2db1df446d860b07ae0f441e58ce9031e27a48b6800d22e20bf48b7917586be0b828b8c77d0c220f5c1e890bb00222d4c0a6811f135145be6be8c930efa0f541e591711a7545b6649877d0c2a0f5c1ea83cb22de01d40378649021645b40fe895f042a01fc1448ad0a2e701d4006517185120994568516f9ab61df41ea83c300ea01bc6be8cc1055a0a4c57d516d99821df430a83d707aa319408680e912bd45ae35d861aa2d318ec851516780de05e28b2c19d02e5458e034800ca2c318543088017001e11a28afc03d0fbe1e664558798a2bb025c0c750ef8fd243bc205515b87aa0f0c017802905594566016842aa2af01bc006515585d607124f8c7830efe19c434549d9874205a40d449d185a6071c117436793a20dac1b389d893a327441ba89f08b9b1de42ad85cd0bf510ae1ee842aa29b140c8a65137a26e060a8a9c60309c545461e18603035105960b2800ca29f01a4057514d87da11928a5c5730a6d28de1ed84fd0bbe451c51b861908ee15cc2004c819902320c1ec514987da170c25b51478b7616f4200513d90220ee2829c61b20a6090a51bc4fd227a186250fca37017a02ec50f4a37946e02e45835145845e08e48a1c64303fd45061ed83fea27f071c11c513d8892137289dc3dd08260032432c06901551e563ca8864a2731e3c45151378bf61f1c45c885a8fff22e43ff48539172214a430c79310c217ea89ac375100716d4135849d10062136431884ca26708dc0178466a263349469183d8a25f18bc1ff512d86260b9a63bc2d30702071c63acc7718ea0f62895c2d30702071c14451298c8618a2893c62b0c5144963c98816a247332c66683d8a24334fc6a083d8a23f00bc006511d99a2334c1ec511b88e2426e84d82448f4b1e9445688409167215c45950cd8c3643340f15119905a1e9e44c87a6a22f0f7c339848c88470f74211511591721f1a889c3b91116223440a5111913222ba887c7830efe1df45f3869917bd29fe14a829d195129f635b861a94f31e0c3c08a7f14f2193c53e510da1ce1022418c8571061419629f813a8f0f1e1c832510b8516091a884c293048d441e8378d14a20b007406e510383c644060e190ffa16e1f7a5d0c7810c22182c360853d0a562e8287ec067218111be3c1877f08de123c3454c038f061e04601478b8f161ff287dc00d00220a2287cc47521ef426c12350f5a1121022879c78b0fd143c63f4840d21df1e2c41950ed915a1e92875c01103ad43a63c187810cc6199421682010812078c873c83110ae1f9a872c01300192d5e3c187810ca619545ab4c038ca6195460150e3802641ca850d0a10c35438644c88428fbb1e2c3ee50cb8f061dfc86550df87be005c2528400a1bb0a2434650db838a436685b87f2a1ab1e0c3bf90d4a1af007c006485190ae2142427c881109d435613a868ca1a70a5412150d183c2433e30d90cd8fc222b443450cb89461a2a864c2050385431e14e81e6a18b12fc6d150c388661022860c017001942fe0908ce8a17b18743c187810c2a184432084650cd942ee308860b003214f285cc00d049a076a85bc8ab0fa942d63c48472a167414442150b181f60074857c06701bd42b612290ab84c21a32854c6511b51429e3788b38a14b0c7438450a38f021dfc17b86dca14321bc84fd09908e94276435906ea1371fec84cc8571089425e69682051b511e26422861b0f1221ba84ac29520fe411a849cd3b040a36d255ac7830f021df455e8ab50d3229a23c2c7850fc2424684082e6a11f019c014800ca11b12fc845c475081a42268338840907f11cc1f5883f210f22ac40e508585fe0b9a841c20103c5420617f81e6a0ff1fd43c287e103c541f63c1877d165a2cc434b8474a0f7019c83cc025001941de007862720eb019c839c01d001941c6033800ca0df1ad430d506da096091a835c61b081a41a64349067915a20aa832c7f70489418e30d9053048d418644c87f6a0bf079c3c387e2a0bb1e1c82dc86b0c352bb63c0877f15da2c743648b1ea0b32f6c34c8bd4a0af411c82ac61b20a71fdc828c89910d5413e823904d83ce412e3fa9049915a1f82823c295048d411614a81e6a0870a546bd5041897e11d281fc6470e0d) (ReplayFast.packedGroup 6 0x44ce0389072a1670124025866a979300cc6304bc787a208e411880211787003c0064bc1a0d2186a5b3c2af0566009c8384b3d8f021dfc36e4b15804a043254ac61507ae0f5405a80b300ce04324fdc069031526b630a861107aa0f44022913291df18541eb83d500ae043a34ac6310f061e0432182170cc9083e30d90b308e105963c1877f07aa0f2c3488165041e18cc4f882c3a2d20a22107c1650efe1e0c348877d0f022f245e586110c160f541e588ef0d8e2f0c107828913e218d4299420f8efa1e045e4877f17961b1c5e1869502ca1e0c3488bc70eea0f541e181bd038e09d40e88a950d160ccc1638651058635ec613875d135a00c410787eb0f1e204c44483b90d5a0a5c27584f9162a2f044bb80d1056526b60b286950f061dfc34881d10d160b0c3c0877d17922f1c0e38a950ca2185430883d707aa0f440878c6112ee00cc4d648ef8d2a05943bf87830d221df43c08bc9178e27ec0e381d1152a1a2c32886230cca36d234ac1650d2a1dfc3c186910efa23bc3c08bc917962f1c30a83d707aa2cf48d486c9192627ec13a86370d160764337919f16ce08540878c6512ee03a46608c2980de2e4e013800c96cf35f43be83d507860abc6ad8295162927ee3bf87830d2209841ea83cb051234ec4f8862b0c6a36d46c8864f0ca21e4e1f3916f0381059634a877f0f061a443be88ef0f022f245e58bc70eea182c1eb83cb00fa0a1413c91a1006246943c9919d167a0dc419791a91afa36d4614864f0ca22e4c54a8057008a25dc16484f901f21ebc3d9878d0f2222dc40a875f077216e41a789fb031605945b351a98f021dfc31986dca33b1dfc3c18691234209e43be8bc70c2a180c1ea83c3233a18cc345866f20ee0acc2708b150d362f028cec77f0f061a44142919ca34b1e043be8bc90efe2f2c1e883cb0d821b2417e8b3c8f8f1f1c45c87bca3431e043be8bc90efe2f2c8d286c923422cf28d2c77f0f061a44142877d07aa0f443c98239234a2a523c9c77f0f061a4413c807d0efa2f1c3ba86150c060f541e1864d0c561a2c33791a913f602744bb81b3059213e4356888f0f261ed407a80b70566138458a80bd178146a63be877f17961dd4305860307960f0c0d785b906ee1d7c45e87930f9606040a783610b462d9c0ac8bc4a34b1dfc3c186910f021df45e48bcb178e1dd419982c70ca2469404e89fb0b720ddc8c4875f0bf222ec35691a78f22222a8d2c7810efa2f243c18bc70ca20b1c19987750c220f5c1e8897709f21ab4444878f11461c9c2b489ad829a26b28d1c0cd001946863bf83d10f061a4414283cb0d820bf28cfc77d0efe2f2c305860307960f0c1b085a316ce1d1c5e246958efe1e0c34887810efa2f245e587750c220f5c1e883cb233e028c4fd8695001e05348d089ad167a15a419a91890d82005417e46958f021df45e48783178e1934327916117251a4634a861f0d2146863c0877d17920cbc3bf8bcb0d921dd430883d707a2467c05189fb029a46242b489aca33f1e043be8bc90efe2f2c3c18bc70eea184430583d707a20f2c8cf8011039e072459e8a95029a063c364832f0ca226b44fd85692311467e3c0877d17921dfc5e58783178e185430883d507960a244f8862b0c6618d48ce8b3d0d9236d4327865117262a540288468a33b0f441e582fc8cdb1e0c3c08db51a7608ac335c66d0c3a19aa629cc5718a610cc63048398e4e1114453888d1071466e020800ca3330f541e88231046e465e0089072a32b1e0c3c081d1038e19b28c9c22b03ad46468bb800ca31f1e043bf86390db5463687e810ca31700b40064b5b80ee00325acc0f90f621e3c5a9c7bf02852d3620588db87d215868438828815318441eb83d1029902463be878116b61dfc5ae86110c16236c04886350c5618cc6da86c70a7a2d4a048c0910efa1e045ad87830efe1844305868b015215842b28b53169a0fb429a4a778b2e36924f4c2c909f21ab24d4c3710ebd02a63c1877f01221a2c346877d0c160f5c1e5918b135227a4054818e9353236c3be878116b61e0c5ac877f16ba1dd430883d707a216e41bb875f231222dc1db8333066a1e3453b89a9110e0534356805909ea2d328c5c77d0f022d6c3bf8b5d0c22182c36086c70a6e2d4a8c4c3770b721c9c3af88a1230f22e445b5185a0aa09128c1c6c70ac216c4393852d10a622821f2c3e5104e1f740e25181a1fe07928b7c7db169f215c412465d8cba18a246dc0910efa1e045ad878316b2236c3bf86150c221934328864f14ee2d345a786330d1a1a2c36d826b22db0fb423150bb8c9218a25a7c77d0f062d643c08b5b0c9e2d343288a770c9a024446d83d107960b9c1718b4f0c6e0bf25a7c7830efe0f541e8868d0d16071c11c804500a20034126809522552b462918ce884d71e043bf83d507a218a436e8649038e08c20b1c3ed0db50246568826b0c3e1e043bf867102c61b6c360877d0cde1e0c308860b0a6a12d434a8091169d33b60228afb80a20032568c61f0f021dfc338826b02c61b6c337877d16b61e0c5ac86150c16180c1ea83cb051245bc34a9149169a16743278b551b5216446d7426b8efa1e04337867116b61dfc5ae88db07960f0c13586c10d8e2d4c85d82e706c22bec518c06f20f1257e676871119cd0b0e33786230c3e1e0c3c0877f0c2a199433181c72292)) (q (ReplayFast.packedGroup 6 0x4ac0948a5101220ca41cb83b90efa1e0c0778b430f9e06bc07887811836185430883d707aa0f440a680f30766261c029810b217e19ac05b8ce7192205ec0c943b381e21e0c3be88ff058a0b0415e8ab915ce2cdc026912b04960032079c7830efa015402c8987058a2ae2077c8110f9e1ef43bf877d0f0630741bb81af01e21e0460d87750c2a0f5c1ea832f060a26d407985f30ab63014093812b14a202441cb83b9033602dc085898701de1e0c3be83b301d6066c0938a5081df1df43c18781183603cc2b28bb70ab630142f987bd060a26d419788110f9e1dfc60e8377035e03c43ba81270256294404883970772066c16280ef1572016461840f38efa1e0c3c08c1b0f7a0c144da832f0efe307436482e911421ebc0d780f111fe1dd430883d707a21c9c44f8123029a45dc5fa8031101200344af90bf130e454c64980f301f1454e07887830efa13cc27b8165176e0fb48f940f3806203c43c1877d07aa0f2c1e182c505820af455c8ae7166e01641258bb7051213dc8e780f3016e0ab285fc05300aa2a424afc3d70efa1e0c3c08c1b0f7a0c144da889f065e1dfc60e86c90eea228439188110f9e0ddc0d780f10c2a0f540bd8195180a049c0958a5101220e5c0c983b9016e03ac4af419590b61f3c3bf877d0f0630742dc81af01e21e0460d87750c2a0f5c1ea86ed0122049452885d70bf6065405b80ed12bf042c4c3489f8efa1e043c18c1b0efe307436482e9235233a2404c04f009a2a42182c32f035e15a408e814081e31df43c183cb0c160f5c18280f111fe454c00680690316282403691cb14a201f48fb831901211fb668887111a311f1e4af8ce88f2f1e043be864723bd082e10587c1111a1fb23c7c1b10f8d0dae1dc8143102622943df43058efa1e043c18c1b23f226d400a8017217e1b0419a85690eea0f5400783d1236608e4326872711461e3c409889f0f2e20243168b3d239629448a981dd06d602441cb8304a17f1dfc3be8783183a1e0460d86110c160f441e590bea397472c078877d0f0623fc0068017002a47e44da877f183a1e0460d86110c160f441e590bf22d21e043bf86110c160f541e8800f002e46cc11c862d23f714d436d436ba2a61df43c08783183647e44da833503621dfc60e877505be07a45c48b3706d60e3c1dc82bd0572261c04c8ae6a367005c00791f90f061e0430a86112366458423286410c5a19928f1d1e31b41472e1eb80672395454e07887830efa23fc8fd9153001947ee3be878323f226d43bf8c1d0f02306c30a86110c160f541e883cb002a003c00b822f2366458423286410cca18b485fc53d05fa2fd485f8b42a2a71dfc3be8783183a182c30183cb078601ac034806d06c2168c5c487471821131e317866281e303c4012861507ae0f5400f810c81e3007c3be8783130e47e44da802d01e22edc01a8025186a315c3c1877d0c2a180c27184c917c103c6012802d0c22185423291fb22a603c43be8783130e1e0460d91f9136a15a40d8807d0efe30743ba8be123fa2cdc05e82bd196203d426384bf0f6632d43c884a510be05942da85faa3fb0f541e18b5383d60ad2078c77d0f06261c003800123f226d40d8807d157200cc162801f23662d4c3c787b101f203c427680b717c244ec8fd4b5380661df43c0878318360cd42b481b116a547ee3be87830c2a0f541eb810d130e184430184ed09ee13cc5f08bb702ca13742528464a3f345dc8fa807d0f061df447f860b0c060f5c006806b00ce01a403689fb22a2282452891f7012204ac60285d723f21dfc3be8783183a0ddc2dc81af07960f0c0c087c50f2e1f340cb839106c22e228fbc77f0efa1e0c60e83770b7206bc3058603072e47ec0c087c50f2e1f340cb85d123ed47ee3be87830c16180c8fcc15523ef168c60851f58c220f5c1e8800f029927ee30583d7079627ea8f9c7830efa185430583d707aa0f2c25b847d00e601dc23c8c11021606348a88be1130e282452880bb02aa32728f8c8a923df218c3e151ed8866364c2a28d8aa3d70afc35651e9a3ca479c2199043a08635628f3cd49052a35aa8f2cd67052a35128f1cc65086a36425c9c0731725470632991c0a3c3367c25f8da88beb1b2419789a90bea1c9a8efc3230e0d060e1bb818293531b244d451b7865e1c9a629d1b718a6361421d8d8ea38b1e043bf86330db52a463c1877d1522193c8e24a918f061df45488bb6a3bb0f541e8913e979319445e451db8f061e043bf862b0cc6188c34648598bf606648ea8858a3b31efc452885ca3af1e443d951d5917e1f328e9c07900191f1e0a287c7030547464568896a39f08548e151c98f021df48e451cd8f021df43228706a39701a48a851c98aaa1c12046c08d001946de6298441236d471e036800ca2df06fc8b783e8a38b195455c51c38c760762548c6511521470601b8c60a37f00b423251bd8efe1df43c08c1f0f06307430a861108d22ef4327803518c146ee59d869b17cd46e63c1877f07aa0f2c348863313e20a228dbc4351b3d46d619a9188a3671e0c3c0866b0efa306c4da8ab9176e195401c8c60a3631e0c3c086150c220f541e8822f08ca190c33150bf8d9242fa402c6c906e20bb43938805117222828d7c02b001946b6373861aa357467c1f351a588be0ff28d0c3eb233f45bc0e1519d8f061e0432182210cc9) (q (ReplayFast.packedGroup 6 0x18fc31443e581de1dfc3be86150c220f541e8823908ce2afc128d1c1177903c6078825107ba1e0c3bf869107ca064e31c87810efe064c36d447f87ba004c22683fc87cb185430584b70cde11fa078c25107ba0f541e5863301e20f9414448b78a3e1b6a44fc1b1066a15a40a091f10e4d20762dc83770ebe05fc408c8bd0f97218c3e54801a2fa362a3c8c64108d10b0e3c187810f2103c631980f104a20f7416183e587ca00323c8c6410cc91e36226806087cb073c59e42c38796182c1eb818f0c660f748dc867f21760f541e1835f02e2099e12f819d0569064e1fa800c81e3094436083dd0f021dfc3be860b07ae0f541e883cb0786063407882c306c245a4133861d0c92190436e86db04620ba416f851f012200341b382612372092424783f503260f946ac85cd03be279a0c9c0ef0f021dfc3be8775157a272c55f8a6d035e16e41bb82bf03261d7c8c3881087cb03bc3c0877d0ca2194c5058b3907ca05ec0ef8ccc876718cc31442c3a2d246e41e183cb01e245a4678836104a20f743c0877f091e099c30e86490c821b7436d8cf51a220ba428f8205001a0fd48d08cfc84cf0d9c319824f0c51057e1338a0713e6057c4e04267913e28d40aa8b8281e30b0c33882c30f1a09441ee87810efe0f541e1825d04be18cc36d86290c92190415a826b04ce45a430583cb07ae063430a83d5237212dc8a483f52322018408780f107662a442e6478d8c16180c2d043e587aa0f441e583c319060f9463a45cd992234440bd8ce68587182c12883dd0c2245a409391c5001a0fd429a426787ba1354337848c84a30f541e5825100e20b0c13345938c16180c2d1426784a201cc03880b70c160f2c1eb85cd031a000c36083dd0f061e043bf877d0c2a180c1e1847f0c3e188c36d86912292168c1b084270852032406a80d70f7a099c3c8878d191231fc6398c8d047a164c5c1478d81de1e043bf877d0eea18441eb83d10f1a053403f8989131625c4486864f0aca46d23c8c77f0efa2bac572874715a91e360d780ef057e1e043bf877d0eea00c402e812b01221e3427c807f01ee2bac57487b506ee44940c9478d81de1e043bf877d0eea26244c589710652193c2b2918884cf1df44ed8267047a27ca23fc7830efe1e42128c5cd0f061dfc128878d01e611fc3c8c6330d191e3603d83678f061dfc31986710d19099e07787810efe1df43ba83d507a2282c48f89db13e627041b381b309f20b241c885d71396207445b88bb0f1a1e44408888710020ee43568267066a193432781bd132208e402c89f6903b1dfc3be8a0d0eea182c301875f0b56168c50345d78ca20ccc2add1130d5909462e683d70c2a0f54085860b0796063400180ef0f021df430183d10ab601e412684e104a245a48dc8633096e2074118895f0bae24e44a28a0b0ca2272a49cc0ef0f021df44c486511271257e226805e928b182c301859f07ae45443be85d711fe227c6398c9d01d230fa47fc0ef0f021df45c686511505227e0ac8153149d20761ee87830f021904332842708962072128c55b00f2092c12883dd0c9207ec40e86390c51207630a860b096e46e40e581c71679202667a8d4110070d4412247bd8efe1df459d8b310e8e2c12392c351160917362e69169237117ce2f9891f010a25122f9c0810106276a2e6c07700ea185403787830efe18cc8e291490b9a156c34645d78c06182c2ce861507aa0f5c085877d192236a46308cbd1b5e03a42c889848b9b0f7430a86030c461384213455b87aa0f2c16143b381de1e043be8bbb1312470455e40f181de1e043be8a0b1396247c5e4899081df1e0c3be860b07ae0f2c07880ef031e28221c6d1dd2256197c4f84195903a0faa0c9c329072a0ee2093c3cb07aa0a24079c7830efe1a42077c0ef0f1a22dc3bf877d0f0630741bb85b90f02306c3ba812701e62fd20b5c63d07fd049e09386c10c22182c29b412980e60032093c7830efa03bc3c688b70efe30741bb85b90eea1d7a079c6c70ebd03be3bf877d0f0630741bb81af01e21e0460d87750c2a184430583d707aa1ef445080ef168603cc4da8569066a050c0a08031023e043c5fa8987006600d455c8bb7025206f40e38ae700fe05ac23481270a7905ae16083e107da0594279880282531dd41ea83d107960bf411c81278d82193439340f3914203c43be87810f06306c3ba861507ae0f540798c050ab6049c4c3810f217e014c02a8ab90cd60ccc6488ce70e4a05ec0ca41278efa1e043c18c1b01e630140778b43024e05ac1998129157105ae3be878301de2d0c0798c05102206bc3bf877d0f0630741bb877511421e0460d855b024e0ee442d861107ae0f441e5814d025205ac008880905fa1b04393416ba2ee0f5c1e88611029a039c3be878311fe017c006877d0f021e0c60d855b0efe30742dc81af01e21dd430a860302d629442eb83990bf62cdc27984ed02ca2f848f980d708f2113426e416b8f061df430183d7024a02441c6839517122cdc06989d882530f5c1e88611029a00c48bb877d0f021e0c60d855b10b61ebc3bf8c1d0b7206bc47f877500b201345db84f70bf6173407b85d7182202dc528915102d60032093c0f10f061df447f861107ae0f4416282c1057a2ae45738b372256092c0a6804d232103ce3be878310221dfc60e8377035e1e0460d8775024e) (ReplayFast.packedGroup 6 0x1c9c45188a50f6206c407783d70c22182c1e883cb031e2834049898b059213e409383b7016e00a401380f501ee01fc040803500662bac5e58bbd157e27448a686de876f03bc3be877f0092185430183d5078600b40158498824f007c024409387ae18541ea810f003a042a024c1250c9a1b043bf877d0f02307c3ba83d70c160f2c0498031076e063c50681af009226dc19a8569136901263bf877d0796182c1eb83b7031e28340d781250126049c02480310c9a18cc3c089010c2a0f5402a898b0db600343e1807f01022bac5e5914900f2428c14447c381de13e4164877501f21ed42c6c863111e27a21dbc1250126049c0248633233a00c4326877f0efa1e0460f890101de0f541e1807d076e26dc02a805913162afc0d982c909f20ccc07c87b5001a218c03580670fde0ab41068a7f16750ede3bf877d0f02307c2b48335012600c40d886c1024a19344e04127809218cc0928093233a1dfc3be878101de1e0c30a860307aa0f0c3318641024e0edc02e80fb0933138c15a91ba876f1dfc3be890101de185430183d507864644036806b00ce136c15691ba860b1a6c59d41278796049404987830f0219ac11586330efe198c32080490efa240407786150c060f5409389b72322476c14480790496136c8dd4127824a024c3c187810cd608ac3bf877d177a012401886c1183e2404077877507ae185430583d5027a0cd402e883902160f84006807100e612dc09340498126049432686c10efe1df43c08c1f01de1e0c3ba83b7177a19ac2b2804d009226dc4c5833506090ede3bf877d024a19343608781183e03bc3ba804f009626dc4c583350ad20c1639388a3114a064e44489e8812718cc3bf87810c22182c04991fa82871df43bf89b712020f5c308860b0796458c0c58a0d023e14d45fd40938efe1df43c08c1f07ae0f44308814d136e15a419a86c1024a19343ba87271152218c3e181b102860edc45188a510ba228445c88490c2a182c1ea83cb07c220d404983ed1796064c0c7810f141a262c1828033168a2afc1c680f2832703bc278877f0efa24043ba83d70c16180c1e5807d22c6062c50685b70bf61264235859f182e161c2c68d0c81271dfc3be8901076e20d43ba86c1024a19341eb83d10c2205344db8781183e227c319860b07962fec200811f141a063c0498192906b0fcc8c747218f021df431f8704876f1e041e881250c661e0c1ea866b0cc6190c851822e8763023c00641258efe1df43c08c1f120203bc1eb86110c160f441e581250316063c03483b1076e05344db8721177a193c63080351316025c00647218efe1df41eb83b10796182c092818f031601a44808543a2c200321dbc3b10796182c1eb8125031e062c034877f0efa24045e143b1803e1df43bf9177136e1e0460f80ef07ae185430883d507622ef44d68467157e00a45e4810d131504963bf877d0f02307c07783d70c2a0f540929177136e150c1d883b7177a043c4d6898b0e3f2f2455f4543803e04921dbc77d0efe04948bb89b70002001c1eb86150c220f5419483b1177a119c4c88029021a02b21d8c77d0efe45dc4db832907c21e0460f83350d8203bc3ba83d70c2a0f5441c8035162a262a194c77f0efa0f5c30a861107aa11a48de8bbd1316314c014810c824b1df43bf8971168a1e0460f890101de0f5c30a861107aa0f440928329029a11a44db8bbd237a193c629898b18c203c4086803900ce2afc11c81cd00190ca6092877d0efe28340d78781183e03bc30a861100620ca419a85690762193c3288bbd157e118c02b80f1131601f416484f916b10ec63bf877d0f02307c1948569066a00c44ed8a0c865304943bf877d0f02307c07789b70762016455f865106510ec63be877f12e228343608781183e03bc3ba8bbd09ea193c2b283b1157e0b1c19987271146229444486ac8763339c3be877f136e2d14480804d00a600344c583b1022234421d8c77f0efa01a403a8c91225601fc57543298efe1df4308860b0a6a24e45fd41258efa1dfc50681af0d821e0460f80ef0eea0f843908bbd09ea193c2b28ce71b5e279c0188839088a0ec41db832906660cd441a883b106e2d7455f89b7117e218c45280530f9a22a43d8898b0256049438f80f91816294c0bd8543032d279e077877f0efa1e0460f864f12020f5c30a861107aa0f440a68c61136e00d44c5918d021d1c863be877f12e22d145068781183e240407783d70c2a18441e88721029a119c4db80f1002e264454a91dd157e2f24046898a932318cc3c0877f02c51c863bf877d0f02307c390872386660cd455f8059136d1c8622680310d821dfc3be8781183e03bc3ba8721136e15a44f38651157e015c4c582c909f227cc3918a0917960fb45fd811f19c6264466c4a09835e02045ac49f381de13e4164877f0efa1e0460f8569035e228c45488a510c61ec43e180f9028a020408f8bcb07da2fea4f3c77f0efa1e0460f8721136e15a401889db835e1b044e0c775136b1c9c45488630f86050a390c44d006206bc31986c10efe1df43c08c1f01de1dd402a805913162afc16484f90ca236bc6cf89910e42228c36d88a507da1ec45e5808101f126463bf877d0c22180c37285450aae302a41cc4f50c9e159441c49718c661e043bf895f85d21b724a2d163031524e66738d8f0a4636ba486c62d1177)))) (q (q (ReplayFast.packedGroup 6 0x1c8c2638cbd0c9e19445de8abf089a08e2263c7830f02190422584c68e47010c1d88041076e3302336c289096e1a421d8c04300920ec433684550896110a38fc06b0019110e020877f0efa0f5c308860b07a20f2c17e814d076e14f45a289b7088633a2336c3b100860124020877f0efa1e0460f80ef0c22182c1ea83d107960bf42c68b450ca22afc11c8231089a0164391853d136e110e0908bfa8763010c3bf877d0f02307c0778bbd0c9e0ec4221858d808236d469c877f0efa0f441e58834888703bc3bf877d177a13d43c08c1f0aca0124201864f088620ec43188a9008601043c1877507a20f2c32086630c5e0bf41db91b716890ec63bf877d177a0f5c30a83d5006204344c580e9024909466608cbd0e2233120a1c671019718dc86a4043837a012402180410efe1df43c08c1f120203bc1eb861507aa032c4c5810d021600440a18bbd0c9e19b438f863d07620ff20a1c0410efe1df43c08c1f01de113422a80570e3e2afc3288db481970124020877f0efa1e0460f80ef07ae184430583cb019600440a1818f141a094422684550a7a1c7c5fd8db519d2324c091865100fe2d1455f81c715d509463bf877d019600c407784f90092100c3c08c1f0eea2ef432785650886163441d4143806203bc27c82c903660124201877f0efa1e0460f807d01f21edc40d883d02862ef432785650885050e024804300821dfc3be8781183e03bc308860b089a115429e8bfb04a21c7c6da8651157e01640a1471f8efe1df402086110c1614f45fd82510a4a1ec46c5425199d21c9c66b40cb809201043bf877d07ae184430583d1029a26dc065807d002a04945de8251187633a40198abf0e3e112c29e8cd717f61c9e2908ce28e3f01043bf877d0f02307c1ea83d10f8e1e5c11b42518efe1df403e8125177a0f5c1e88611029a26dc0738049008601043c08c1f01de182c3938a0d023e2fec29e844b0f861c7a092c77d0efe0f5c1e88611029a26dc0208781183e03bc01a888b18ca1ec461d40cb8efa1dfc1eb83d10c2205344db81bd00920104077860b0796063c41b8a0d023e04745fd8b450a7a18f4065807f01022bac5e581c707da2afc161825081970f843bf877d0f02307c07783d1078630c44458033177a2afc1f68c7701e501263bf877d07ae185430883d507a2032c086898b024a05344db8837093220e40248466907304943be877f0c2a0f541eb80cb021a262c3c08c1f01de2ef43278049197a31840748c9080931a5402443e58c22185423287830f020f94335862b236120de6378c3b01d232623f8c4a500da02b2092c77f0efa1fc4506807d0c2a0f541eb80cb021a262c3c08c1f01de18441e8814d136e20dc41c83e111162ef444f8033157e1f0c64c812519b1227e0658c35024a315a445c56909f20b240d9864f006a03e422287b7103620f241cc77d0efe0f5c1e88611029a26dc02086150c16119429e8bbd17f600d408f8c3a906f01043bf877d0c2a184400b801508ca0edc8f18bbc8fe3010c3bf877d120227ec00680a501460ccc57547278efe1df448083d70c160f2c4a240cb8efe1df43c08c1f01de00c4065864f0ca22ef455f87ef00b2015c4db898b03620cd42b484f90e4e2d623e1c0410efe1df41e883cb141a047c08e8bfb168a0fb417e81c701691c9e3be877f01de1e0460f80cb0ca22afc393821500911c9e03e80ef0efa1dfc3c08c1f0196193c5de8651157e01644db864d07aa0f4411884990e4701043bf877d0f02307c3cb87c6893301043bf877d07ae182c1e883cb031e0bf4506811d1689032e3bf877d0f02307c24c872309321fbc3e1845f01961df43bf80311072224440d87f1111622344538781183e1dd441b8abf00b208ac4db8569076e1c9a41cc0ef0eea1ab241bc20d03ba01222fbc62b0cc90cce3bf878304c21a42065c03100821dfc3be8781183e03bc1eb86150c22182c1ea85f90bee13e4278898b1796042c02b80550142027c03e8abf136e2bac506833306e61e3c08f80ca906b339c17e82eb16891fbe077877f0efa0b1c1648abf00ae262a24cc4990f8732f46cf81258efe1df430a8603099204923d8c0410efe1df4308860b07c214ac06544998f021e0c33582210093185430183d5078601221dbc0410efe1df43c08c1f0c22182c1e883cb05fa14f4182cb450d962fea092c4e317cd010e00f8042819714f45fd404989c60ad40654043805a03bc3bf877d0f02307c0218bbd0c9e18543018125197a367c0248da909ba13045f341258c2a0f5402187830f02180c1e1866b09c62d4c065c77f0efa2f9c18280ee80931df43bf861507aa0f5c086898b01de1e0460f8043177a193c0008901197a31841f28c5301d218f41fe84a51921010e021877d0efe01245f3409390c61ed2024c77f0efa03bc1ea83c30d362cec01582b480831dfc3be8781183e03bc3ba86c1024a19340249177136e06c419a85690e4e228c45287b1012601f4065804113160b2427c80f9006a00cc5de8abf00862f9c8fe830480871854301841309c501063c1878107ae18541ea810d0086010433540cb812601f43bf877d0f02307c360804922ee26dc19a81250c9a1dd42b48727114622943d881b101de02dc093898b019603348dd4127859213e407a40938efe1df43c08c1f0d8201248bb89b7066a049432687750ad2) (ReplayFast.packedGroup 6 0x2fc4aa48a1817602f4512489f8efa0f541e18c9d097e165c65886490c8a0ad46628769112f03bc34d8b30907301e430180710c2a138403c860b00ea180c2d188389117222c05c89e102aa2c62445c7830efa290c5208699144120e603a8839107b165c2c88d0c90731e0c3bf877d17aa2f645ed86990e822c641298b6a906f35dc0898cd2906b186c83484088fdf188c30e87830efe12d434547cd960e2e6c34c8b948f871c446be47c188f21a2a3dfca1f12dd01963b48b2080c7019400080628f6f0b5408547b58d461ece23887b1a132220a3d6caf9214e2ca2391c7e110fa225c0f086a10ca21bd22e6c31505ce0e8409945b18a1a0b74086458d83321f3445f87ad0f8a03d41da81808933140c2de86188887142c08543e58db217143b243b7836e063a199c13b026e007c1a0814c8653004c31791a4860b18d41fe42bf8c6a10020c9c56d0bca13f430c412587c613bc24e40f3804a036a054c0a912b20afc4c340a985920af459b409f8eee16c4366875e80930cd42b485fb23b20502021c06d090d01061e583d10c1618441eb877d0efe24040208043009203cc03880a9024a26dc29e809f03262fec0c78a0d02462d1417e8011232104960928193808602a400e80f300e20124020877f0efa2404674800d00220eda092c04900821dfc3be83d70c22182c1e5853d013e064a054c04900821dfc3be8781183e0f5c30a86110c160f541e5809f021e262c0d980a9136e0cd42b48125114a1efc0a0853d0327063c39141258efa1dfc30a83d507ae027c087898b009246f432680ef0eea064a079c043004a03cc182804300ce0f9204fc3050086019c3bf877d120241cc3bf877d00821844024860b0a7a2fec182804300ce24041eb861507a205344db809f141a047c0068cd7187600a42328cd9086a2ef204fc04107a21df43bf86110092182c29e8bfb0f02307c24c86cb168a0f5c0a689b708860c14021806700fa240430a800d00520ca42328bbd232a0494575898b013e0cca24cc77d0efe0f5c1e88611029a26dc02080490c1614f45fd8305008624041e58ce9023e28340c5802522c50c16024800f002a110a079c04900821dfc3be83d5079603cc182801105120edc5758d3b192609946be43058c1618540248305096e010c03980f3003a0f963bf877d12020032182c0ef0efa1dfc5e584f101e61e0460f878307aa0f2c1e18691051218dc34586230cde0c144c583e500ae08ac10a8bbd055e193c8218b3a87e70a546ac43e580921dfc3be8781183e03bc3c18abf0cca19441f9430581e600c402180b70efe1df43c08c1f01de1dd41eb860b079606cc16480f70f6a1ecc431888d111e1f044f4864f0ca22ef455f8059225626dc5a283350ad2051408e818f141903ce024877f0efa1e0460f80ef0f06185430883d507960c145e580f305120f9431b84690d162ef4337864f07e736a46c7849519210f96326877d0efe0c145e5861507aa0f5c087898b0366012402180b701de1e0c3ba83cb07861a4431589e905121a2c44786950cde218c15787b51676049c8f284951ade0a546a643058c2a0f541eb810f0092010c3bf877d12021e0c308860b07960f0c25b80730cde0c1401484d501be0abc324842708d218ac34a90dc860b03bc3be877f0c2a0f541eb810f131613e416481b30092010c05b8781183e1dd430883c308ca0f945de864f18a627a434a888f055e218c59d87b523ca479c21a80f68093010c05b877f0efa03bc3c187810eea0f5c30a86110c160f541e883cb0092193426383f30932019c0378071031a28340d7858d021e262c16484f913d2223c43187b501ee049c0408bcb060a05344db8035023e2ef48a68bfa8b1b18bc22f866b0cc608ac31190dc860b010c1f9849900ce31bc0208ce90efe1df4305806f07960f5c0c68a0d00e201242638781183e185430883d507a2043c0a68c3b131626dc0198035010201fc55f8bbd17962bac8a6912b06090fce020877f0efa1e0460f83d70c2a184430583d507a20f2c00980170032063c08782fd029a28344c58b45136e04746748c3b0d9600d45fd83f317791266021877f0efa240483c43ffa1de0792024c77f0efa1e0460f890101de1854308804907fe12643278651177a2afc676846689331df43bf849907fe012402189010c2a18442c6801902d6003400e846689330ffc021877f0efa240424c858d003241e224cc3ff00921dfc3be8781183e240407786150c22193c3288bbd157e119c1f9804500190ffe0248043016e1dfc3be8781183e03bc1eb86150c22182c1e5806700de063450681af07fe193c3288bbd157e119c02b80310fde01644c589b709f20cd42b480f70f6622343e08145023e047424c8bfb168a0fb40e380f287ff1dfc3be860b0086019c1e583d70b990ec631a83fe8093010c3bf877d0f02307c48080ef07ae182c1e5802907622ef4327804921fa00342e6c06f031a17345064049802600640244727854e097a391cbfb023e28321d8c0430052113402480190efe1df41ea83d107622afc11b864900861dfc3be890107ae18441e8814d0632003409980d303fd0ec6021877f0efa1e0460f890101de0f5c30a83d5015226dc5e4898b21fa043a024c77f0efa1e0460f80ef07aa0f4411c8abf0ca21632021c77f0efa1e0460f80ef07aa0f4402480430762)) (q (ReplayFast.packedGroup 6 0x32c453f84bf16422c7c3a08a0884a307d4128884312522be458a8b3d03e60b9c1a582470fee22644e04b458ed21a925a1c097076d2cf649487c1114d1eb63c0877d0f592c5657c86490c8636e48628a0b160e07cc173834b14112c1e3c18781163a2c6c3278b0695f31f0457bc28b114d2bae5e98699179d210e0fa82510f82185430183d507860abc421864113cf136c45347ad8f5a279c37586e915ed279e3be87810f5a02443768b2a914f00940ce80e490870f541e182af0c9600a44f388a70d76210c4f98ae98696418a573c651233229b2453c3d507860abc4f3864b0052210c4f9834b048e1fec42b884520fa16446d9484395ce210c422889910ae21ac3fd88a7048d21f6456887c93cf192c0148ad507aa0f0c15786230c3a1e0c3bf89c111321fdc4218ae713ce27ca573c57f04d612e423a4ad5852a358a565d0f103cd22a6855824284d71f04072816d15710946311861d0f061e043bf877d0c2a18441ea83c311523314159876901de09ac53f869d194a2f943218649197a094432786db173645b4345426b81de1894311861d0f061e043bf877d16722c8425f8cb10c8232f4128865114da09ac3464aa98c9e2aa2562cbff0e82300255cc7c10c4a0f5c30583cb004a06740068a2701b92a5686781e6950721c430d4a53915a2946434861a948336a43e08625212e081c8cb8c5a944f45740b84a218a7e1032506cc19156e19545da4a0b8f82189430a861108c6438c2334a098c4618743c1877f0d161a342478261223527ee3a68747008127ce3e0819d02f1279e1a590ac92df00540eb48a78c361d163a58745008107d6305860307aa0f2c1e183610b4607d44538d6f19f2165c4b786490c8a0abc4f38d8092df35bc3bf877d0c2a180c6b584db097e25564128bdb0e822f62453c60b0c06168c1e583c306c21dfc4aa8d0506a227cc6d488a712de1ef2453c3d507860abc0f68647114e23fa4f9c3d50786190c31f82af13ce36b24aac3cb07860d84311861d0f061dfc1ea868b0d1a123c13082430ff6215c422847108e625542cb82af097e192468049e78ed21ef24b8c7f50485255e00790d688df123c23941f58c16180c2d183cb07860d84311861d03ea35bc67c85970d3a11bc421889910d6255c4048b6a92af185430184db0c8a45ac6c048098d3a1df4887874117b507d614583cb07860d843e086250c4618743c1877f07aa25c4345868d091e09844aa8843108a226442b886b0ff6091414a88090c8e255c8518289014e00340fa82e692e3182c30185a31a0a0d4414a869d1a9a24a441248398c4a187400b83fc904b1dfc3be8b6b16e21cfc5b747c18c4618743c1877f0d1a20e441b89710f8201dc4128299016e22a41ea83d70c2a01a408583c305661df4301826104861fd4456882b13ce27cc6d68769164225643de80bb13b228a24f9c825107220dc4b88299016e22a41ea83c305661e0c3c0863f0c8a36a46cb84c908122c6c3278b1c93cf01dc4e8c60b0c0616724dacacb0d2e2b123e0c825016e188c30e87830efe26d43e088a8936b26d41e5883907860d8441280b707aa0acc3bf89d10f7a279c58f874115f9279e3de8783128a276e34b8b2c93a320e44128299106d270635d905a936b188c30e87830efe182c30185a308fa1a2a4b8c6230c3a1e0c3bf868d1072209441b86230c3a1e0c3bf82610d16123c4b8898788e2211442b87fb12e70a641214971898a2092494c6150c0620f632484da904b209403980670c2a182c41c83cb00de20f44948d0507ae063406a877d0c060f0c1b085a302be136c3b486451b5924a625c86230c3a1e0c3bf86150c0611ac454806f09b619243468839106e188c30e87830efe0984345848f08e2211442b87fb1252090a4abc351220e3462454c6150c06138241ec83d104a01cc0378d050c160f2c1eb8067031a20e441b877d0c060f541e183610b46255c15780d31151255e68283510c16180c2d1877f12ae1da46d686471a9a0a544b7caff0e7e2c0a4abc77d01de1ef434d8b708f0b0d4412387850fe9209641e86230c3a1e0c3bf8cb50d1a01dc64e83d722a2182c1e5806d031a20e441b86230c3a1e0c3bf877d0786098434584a3091e11f4656836106a2057c12287690ff6331442b863f0c8a209465e8cb1127310cc1f3483d8c4618743c1877f107a1a32480c21503ad20f6311861d0f061dfc41e80950d1520f613088390c4618743c1877f07aa0f2c144868b091e240403787830c3a1dfc31188390d16123c130883712720a2c12187fb10ae211441e8472927301bc1e5883907860d843c1861d0efe188c345848f04c2255442288570ff624e24aac46b0c16180c2d1847308e225164a2869d8d3a1a6c07749458f061ef434b874d160124e61e5883907860d8441b824305ce0c64494c2951011240648084730b2232e2480c839106e187442188451132215c43587fb048629fc6528647214633148378cc0911725344b980bf125120e603c860b00ea180c2d183d700e245441e5806b031a0f5430a810b0efa0f0c27088391a0a32d44458253056a22a60af8647114f1da46d6488b8f061df444588a71a9a0a744ab894f0d2e2562453c77d0c92191c6cb8dad09921da44be488b8f061df444580bb017a289c34b8a28907301e430580750c06168c0388839098a227a451c8a1125a) (q (ReplayFast.packedGroup 6 0x1dfc3be860b04be0d2c1af85a1162a368c6cd8d010ed21aec2ca8c01182a1d5c37688af0122226416f886b0dba29f46d04b158f82188c12f835f0c96096c58a826b10031f0431286230c06182c2d0848b091e445c25c82610c3a032c865880096af1df45ab48018d761e0c3c08bf5022a34d4400842d0c3619ac433820111561f540e04bf59a1a2f9e2a2906a962b192c301861509b600943e086250f061e041eb861507aa00345d28b1501bd2dbe3c1877d1b5a36cc25f859116dd2f861028a8884d709ac68c4bcf8d761da45b04bcba092207a5e4c6bb0ed21d5a5dec35f0b452ede8bd83ea976b09243464ba58c4a1f0400683d507a243f40078015045e42f25c4cd111b522e162cb847496e3058c3e086230c2a182c30183d5078632c415a84e304be0d7c64e85a116e12dd632a8bdc96e31f0431286230f061df42468cb5097e165c5b7d05916312b163bf877d158a2dd25b0c75720ba22ba53ad1f507ae18541ea8a7496bb47d41eb860b0796063a556c7830f022eb4606865515592d2e3c1878116952d6610281c0967b009459e4b579aaa33d43b485450b2a30025a9c82d0ed22c2e44c887f0d492bae3e086250c4615fc2c8848d19692b565f28b1d0d322f7255ec7830efa2bac58b4ab786322a9a392c7830e492a9e31287c1001a18743c0877f0c22182c1ea83d107960b8c0fb81cd15791f0e6d78723822a3442135c1151b65094618c813a82c70f541e1816304a232a43918649055e09ac56a47238f021df41ea83c30f86191c157872321492a464e087830f0228343a08a79170a19545b04a0d8f061e043bf8a0c8e470f2c1e187030e451fde3c1877f03be1a6455b873f15591f0e6b586230c3a1e0c3c0877f0efa185430883d5079636043b487f70c8635ec345868d094612a46b38463051210cc4e081c717761b743e147f79b021da435d8d6b0efa0f541e182af15221fdc17f8d770a8a2a9a548c7c10a7e00943fb82ff025e1be4072889d09722a423fbc3cb07861c8e17387f706c1094612883190e452a9e0778b2b0df21a6c44e8a9190621032392caa718062e92391c2510c8e19243928723004e2c2c59e49c18f021df40778a911382194c5dd4b0b8c22180c2ab4abda28a004c29a8a538db60bf2391c2510c8e19243be86150c22180c1ea83c3056633142718cb10ed232e42ab85450f5a1a745e942518e4a058c1ea83c3055e0944320864504d632f46528cc5157a0a5435d876905fe294c391426b8f82189431184d5005209ac2464abd8c8a19043c0877d197a329466282950ed21eb40778b39082a193c58642518e4a2af4128831d1615298e3c1878114c52c2e1ea83c3055e1fda535c6510ca62c2a415c6230c3a1e0c3bf8d9f081a20ac45687f521560902532c77f0efa29b4535873f14c92d2e5998a670caa2c22128cca5052a0c7431f8cbd05ce0d2c836825103c52af61ea83c3055e1c943e0862507ae185430886031696067401280f3001a155c55e813496971df43088603194a331465882950ed232e45a4c5570a8a2caa3fbc7c1033a00943fb80f2967b067409d4aab8f021df40778c090ca22aaa392c3cb07860d84539872496531afc6d94a639652298c3288b268e4b1c941e583c306c22bde18e82e695cf1a743c1877d16da1a645b8472587aa0f0c15787250c9a0f2c1b081630efa192c56a8ae719392b563e086250c46182c30184d50b421232392c3cb07860d843928a7386320b9a3c2c7fd0eae203445a472587960f0c1b087830f021df41ea82af0e4a18fc3228d1107e635646cf8351048e29cc5828b010fea0bfc34b88ad0e1220ac510472587aa0f0c1578af707960d840b1877d16922cf456a878519ea1c946b1478589721e141738af985fe1da4352905f10fd1e163c28d1895ab0f2c1e183610efa2b5414a8cf50ed20d4457c8477170616546aa4b498efa34441f98db90e4b1da43924b3d8f82189431187830f020f5c30a83d50912009406f800d01362c56859810e95f3188c30e87830efe1a2a57bc3cb07860d843be83d5056632f464e86430c7e2b9e1a88ca5198a29fc3b48b0490db21b430d4abda3ea29d6023810e94e31e0c3c08a7116ae2d243288b4a94e734441a8904e94e31e0c3c08a7314ea193c5384a278f82189430a861108c6119c494c01321ad210e86781e484a31f043128205040e328461a81f58022435a0b1c6230c3a1e0c3c0877f0efa185430881f504a232a46b788430c86192432389291af635ac6c084bf0ed203bc5f2864f0e222e6c6be868b02c6118a421c7c10c4a188c30e87830efe185430583d50796210c014868b0d1a003405384b700320a22421c3d507860abc42149e78f820f5c30583cb144d1fde31287c1001a0f5c30883d10266011c0a6425183ea1f04311861d0f061dfc1288cb513ce191c4948dad0d761a341308af7114e07cc30d886b11321fdc1208a4186960b9a4f3c7c10c4a1e0c3c083d507860abc6a6829513ce18fc3228da92332282c5208a5b14ce193c53449e79a9a0a541ea83c3055e1f0431287810efa36b43b480ef1672210c3208ae71b51210e30a860313cd09460fa87c10c2a180c1ea83c304a2191c32282af09b6229c4214a9b8efe1df45908b1f15331d0439f90f894132a6454d864f150927063c0877d15222af2421c3d507860abc3bf877d194a) (ReplayFast.packedGroup 6 0xf0c1ea82b50c8a19043e086250c461df430586030e46106c20a842114d235646dc8daf0d7a01942628da9091a1ff42d0876905ce003409789e716e91ff62bf8d7b069644243fe880d0ed222d43ab40658c8a19046dc8649012202dc1e183d5056a1df40324723812202dc32483c307aa0ad432286410efa2cac53187691b7107d604880b703e219241e183d5056a19043e086250c4618741e8825b04be07d41188237038e072401190b883eb07d425c87c10c46024405b81f10c920f0c1ea82b50c82189455384150d3a13145348da9091a07c43248722954f07d404880b703e219241e183d5056a1e0c3be869d164d07d63e081f10c920f54320862507a207d4513c231046e227e00887ef804600320fac091016e07c432483c307aa0ad432286410efa07d455e84150fde35646dc829d00c91fbe3e687830f022bb44e041f5812202dc32483c307aa0ad432286410efa104420d87251ab236e414e8769165507c604880b70c22180c1ea83c303ea190c3238557113e0acc0f8870314d60a643f784c91b461eb40f78a2714d11fbe04881f50c8e07c444f8a6b0532190c38183d5078602dc15986030c2a138c311861d0f061e043bf861107962c6c58e8b070ca2118c2338a5f042a1a343f7828883e302440fa8603016e1844323855707aa0f0c44f82b316de07c40f78aa696df1f0431186250c06185404880b709c62af455484890c862dbc308872508ce2da45bdc02100192dd64ac80bb14512bb65048aed160d2dbe2648d9e96d3185430883f108c524ae05e80bf1255227e0fa87c10c46227c3018615012202dc27187c10c4618743c1877f0c160d7c2d0911715522d2c5da877f0efa2da25a5c6030c1616843c1877d14ee4162534c78114d12bb634c8b7494131e0c3c08a0894d72bac6c048a984024332415caed1ac51c0e6cf8db90a8a36ba0fac091115218fc5358b57169614fc38182e70faa0d2c41581f5099235220fac6250f822dbc6b58d9f20da078c103820518ae07d46944b6f89920242415c09116ae02dc1e183d5056a180c30a84e30f061e0458d8b1d14be19444158d7a96d32c8458f873f163129ae04880b707860f5415a86030c2a138c3e086230c16097c1af85a1222e2aa45358b1696972dec4544b178c06182c2d08a77163129ae301860b0b42185405b84e30f061df414e8d491aaa13245d490589153024405b86150c060f541e188a91b46358c6d98b17055a138c264877f012236041498b1f0efa2c8435f874120aa4422534cb4b14d629a43278a5a962f22a46d18091016e1f0431186150c16180c1ea83c309c60ad412f835f0b42445c5b74a89955e193c5444a878efe1df4305860317a62f445bc87410b420d7c5b448a98c22180c2ab8091016e188c30e87830efe0f541e18a87055a2d5c3d682ff162e2bac57690c70fc222b43fa88a8962f180c30a8091016e138c3c1877d162e2c9e593869716552d5e14e82991a812bb66a485451aa92bae6bb85451ad51f563e0862507aa0f4411881f5046d1c963c087250fa92ae62068ab7a0ce1fd2543c62301962a1a554c4c50992365a543c091016e0f541e182b50c22180c2ab8091016e1f0431286230f061e041eb83d507a2097c1af9151150e0bfc16f864b155210b4335822f003e435c02681349553180c30585a10f82185404880b709c6445c3bf861d0f021b745548d491b2e368414e84c515d92aa6301860b0b4218442ab809109922d5c14e8ac48e4b1e043928c0315512a1e301860b0f82188c12f835f0b4218442ab80910f5a0a745ab8d4893e71e0c0b2869917211f563928ba70ca22a1a135c1c502c7186c8b887d4812302440b187c10c46182c301826b0b420d7c44fc25f03e60b9a135c0910c8e192430886030aae1df430a826b1962138c6628cb915d61da42a28c0084d702440b182a7004e2ada048c26b02c60244391c7c10c46182c30183d5078616842ce835f04be0ad426a8ab884d7058c0488645113e19043e087810efa09ac88b841109aa32f46628cb9193a1da42ca80ef182a193c5d9426b82c60244322889f0e4609aa44fc7c10c460f541e1835f04be27cc15a47238ed2024432087c10c4a29dc44f91990e462acc6d7489f8efa185430184e1196a227c5ed47238ed219043e0862523322acc3914a77975229dc6864ba98b2a16446824ab38f021df40778c150ca22aca5b8c7810efa1da43768c148fef1e0c3bf80ef181e1d045be409182c62dc404887f7174b0d7c57b4ba3881a1a8c505c80110591fde0b18b710c06182c2d080910c7e282c31287c12332188c30e87830efe2dec38182e7176a1fda538c7490e7a2f623fbc7810f861fdc5328a6b16951fde4e08a710d321fdc5568d550b2a33d25bdc7810efa42923e6c7830efa1f325bcc77f0efa2f445e9873f17992c563bf877d17562e8c39f8ba8958b44340f34a538efe1df456289fb16f61cfc5bc4801913221fa048c61d0c9602441af8ab913e6294c23b89f08123192c301877d07ae182c1e585a10122368c6cd8d010ed216540128ba5031a321c503817b19b1024632586230c3a1e0c3bf809104d6200434640918122192c311861d0f061dfc5da8a538f821894311861d0f061e043bf86150c160f441e5825d05ca00940068ba5039e1a2c25b83f514a5024630886030aae1f04311861d0f02))))) (q (q (q (ReplayFast.packedGroup 6 0x2cf2065c8f9019618543018267025a0f7c03c8673144e138c422412d84ce04b46d187691b361df430a860b0c06136c6cb859d16ea16446588bdb054e225a133c6150c16180c1ea83c304ce0f7c03c867307ae138c15a88ae87af099c339886a84cf04b46a48da30ed2184430185571b361afc3be86150c16136c6cb859d0b2230045ed8b710d3a099c10090d084cf17dc065412d91f20f5c30886030aae182c13386730b3a185426d86270c3e04b4381882b0fc212fc3ab426791f2099a422c8450911099e1eb8266908b01943c187810c2a184431584a30cc646742324267908a0f0c1ea82b50c061854271860b04ce0f7c03c88af891a072e0e5825e908b2114435c3df00e218443018557019601943c187810c1621ac1ef807106be2d72435c5a1091600942fb800d10d62266315866290d718543088ced165521a635d8b28908b01943e182678c16180c2ce861509b618442ab877f0efa20ac38187e1097e20241af8a7717b629c4133861a8fc336b42a28da48eaf185430184db019601945a590e884cf21a445687e10eae099c4048a770d3a12fc0f38b711b591d5e4358899115e21bc42b884506960d7c53b87570ed241046d64b7782c60702433c8670c352dd66cd877d0c16180c6cb859d155216445ed472780e21c9a5b6c07515db0d7c12f40cb91f2032a555c01308cd09460158250950f1e043be80ef17ca193c5cd48b38eae22cc4224a538ce209e412e4a43955212fc65a45618ac2102a513c0650f870c643e148e5a11211d2415c60b0c06167430885571056353425f8b7891b700ac09d40cb87ae032a3e1c2a7004e07fa1ebc6110c06155c03283d700560c640ff813b054e45e48a847038c16180c2ce877d16f2294c25f835f1b5a29dc3b48c0081971844301855701960f541e88d591ac620ac3b4870315561c4411891691ab51c0e3c0877f0efa182c3018c0718121d0439f8b7717fa072e1af85a081971e04032877d01961e043be80651486072a0cac8ab03290fde46d840883971c0c03c88e50c42187c0ee86110c060f541e1855703960d7c5ba41cb8c22180c2ab870300f22394310861f03ba185430585a1222e122c25c84e3091e289c3e181cb004a466400689c107ee1da48f68d9315da1c962b083e68397103458a883321e6187c0ee83d507a2300c39281e304620a2c0e5825a8e071e04032877d0e06032e5218d9f11ca187c0ee86150c220f541e88da30ed2032c31a823108c6270253cc65314f11c0e3c0877d00ca290c472862103ba182c301859d025a1c0a412c2ff05c51c0e0ee88e50c42182c30185a314ee1c0c55491e1097e36b465a876900e2466455947038c22180c2ab861509b61dfc3be8a8717b61c0c5388824957b0f7c5c849558ce62af2133c3d5078601d413348258f061e043be8bdb17ae2f5432886992199202641289fb1011239647288f980ca1e043be8a42831f03bc3c1877f031d20263bf877d12a9063e5b6874117bd05de4fd8808825b01d41eb860b07aa0f2c1e1835f05ce05e40bb812d033a003415a82590146063a472c67103ba18543088b9107b6118c00583df0c16180c1ea83c30b3a23941af826784ce05e2472c60b0c060f7c2ce877d11ca368c3b48a7711f92396305860307be167430a84db0c22155c53b88e511e6101447c4b9180ca18a25bac25f056a2d760ce802502e204d45ae800c96df06748b34b2b87e21192593c00f22c52c6e2198b178a420fa2576c40d081247b421d892918cd2af61ef8628954f0bf41724a9d80ca1e043be87070e0a29f617f853f15951eae40687aa8f53215c3d44a43863a1c1a2fbc0650f061e042fb4a278c2a18441f78462941335ac6bd84331acd279e52180b912f922c634e87c0913736b454d8d8091030bfc52048718f021dfc5dc873f175d1fa601090e48fab1c4437b47c18f0628243e086550ca22e523e0c7830f022f743298b968f5b081c0f24411905e07d6440889a83e322044584091840e0ffa032c06503e2192432087d480cb104404881f10c9207d45ab80b707860f5415a86450c821f0431286230c3a1e0c3bf86150c220f2c4f380651b7229a420c86e9098a36b4244800d22c20fc4234801121b91ba63c1878114be2c743288b1a80cb104404881f10c9207d45ab80650a7e02dc1e183d5056a1e043be87ad05fe431c3f4880d10e2289c37491ad16711ba63c187810dd21a5c5994a278f021df459086e91639279e3c0877d1ab2358c3b480ef167219445364411812207c432481f516ae019429f80b707860f5415a86450c8212e42088a691ab236e457c87ac916b1fa44068885168907d604880b703e219241e183d5056a19043e086250c460f4412d81f5046208dc0e487ee8ffb03bc5f28651153907d60fa87c10c46024405b81f10c920f0c1ea82b504be1914320860b0c060d7c2d091170e460a7458b84c51b5236b43b48a7715651c8e6ac8d631aaa35342c88769156507d63e08623012202dc0f8864907860f5415a825f04b61904312861d07a2104420f81f50462071c0e490b883eb1f043118091016e07c432483c307aa0ad412f80650a7e1914320861d0f021dfc0fa829d14d236e43d682ff05be079c36e87e91b6a2034210c87114f907d66ac8d630ed22702032c1f10c920f5432087c10c4a0f44513809103e219240fa8b57016e) (ReplayFast.packedGroup 6 0x1a441ea83c30cde122412582b2a383123c8e08dab00e647263378488a38306f48dd8c930a87019c2a151bd8c560b0a8ddc7830efe123c34883d5079601f424a82891b2218d44f851b7867a1ce28dac5bb0b4546ce00c83fca36300bc0ff51ad85620acc01782cd03f946961d581a8a34301641a2814c884715cc2b58422995b32ac65686188caf1c4432b519d885a199a827c2e505c60d2c17f904ea32f039406e9195859e043a8c8c5450819463e18c81f6a31b151466c5189897e11c28c1d09908e13ad60998e578ae205322a0ce5700ce3ad2181c541060522a614988a8a2ef12e420651719cba0444728516d87020b2c1ec516b9c9e14ac74b4c8d991a322c1ec4d0d9a1a34241ec515d8e22196a841c24304c2420c0eb48a9915245728b3c44d046d45760eb826120a5454e0898e4aa2a31484794514d874a0b9a8a4c0050c51451e82d861b21c220c4575514583ea1f92872c64321c944de09985710aad44be1308244a24b13042385117886a37f2889c1131d49443e0898eaca20f151420550fd82263a9a874c4ff084d439610b81faa1bb0cfc11b50d9897214fc21250d585ee0b8a868c53f0855432e0898f20a18b0be48e147b78a0e1eda838c01520e14306318822b08aa199a85fc42d0a7e10a26a0cd41108d42f630e8426a1771e2c44250b98c82109a859c02f00523b42674c45f19d102d605a8003016142b619e8736a15710b4100879295d7130457547878f0e1f62575caeb081110c621885410815334e1498cd32211429e317844b07f92cae2168b2aa14b10b41fe50a3802e0ff284bcfdd05263b7a60dd05b0c3643845a78c1aa123144c1f5508b8c86087c18781fc9ecf04547b34f1182263c4283ec1151ed141ce418840aa0df05cc0db81870c3141a639b866aa0bf18b4314505d8226379282cc7a90ff5414639b8664a087004c02f5041805607ea6cdc02f197135ae0898f1e9a831e2c1214d19802611348a04d11866a1e5267ec447084d33e6320844b084d33c610181c099db2f0466c4ce98026225a65cc6411971336625f840c99af12fc2034cd386964242440d05b20c222041234ccd8fa60ee2662c29303cd0c0e18183010f2932e6225842899332f042054c7f8cce198c1a3856f0e6d31de86c824298e70d2c0b84c6f87b618bc3144c3f840e433261dc42d0a3e450261ad05b052641841214c318406433260ec1131df122064408a9498370fac289847298330a4c1214c0d8a3e1472605c4411bf1302608a8f88980f1c443674c05833a03ca601c4b9041d2ca631e8b289803044c7834bff81d202225fec2e905c12fee21a840a96572cac2134bf5841207025efc06f033a17dc06e82a3021d2f7608a8f6e97af01a48604bd383fe07f4145820117a3090c5e6d0d903812ed618c81fe97570d2c5394ba98f1607041218201051607ea5d3c069002e0f6c0064b97802e22e237bc71114a2474437b4b9582263bea5bac1151ee92dc631e840096bb18f400c840096a300b41ee8a089697044c7864b2b897211c2594c01903b52bae2388a71885a123c1fe48b987ba22e2535c44d00460172504c01522c526a608a8f7a928b09141a588aa917f0d2c45648b9805a458a456c2e905c922ae17282e903891636260840c835f06bc2c645d78afe2512163c2c70bad22960d7913687630f6c1d8404983620122449c0cb23d120163bb8804903b06bc40e45f58ef217d2446c777230521d603290e890e7032c504486f819629aa431c0cb15d51e36009878c824b16bc092485f8ef226a242bc0cb23cd20ee3bd91ea830706bc0c14181835e06020bfc1af02fd03e60d980f881eb06cc07a46ad8ef61ab20a2c1b1028905060d881408ebf1ddc3af480d90c620ea3e9c8630fa51e8e40687a28f3f20343cf47a190ae1e823cec8570f39212e446884a90ab229442a47bb91721eea424c8b91091045e45f811690bb22b443a479b915a1e6a42dc8ab1125205e45588728c3721bc30d45fb90be17ea40ac85d0bf51fc642d85fa8773205c1dc47b9902a0ee208bc7b9022d1eee3dd8116835b0f6c87e4197835a065a0ccc1ad033103de0d980f6833706b40cd43e58efe0f923dbc1bb0f6d110e0dd844286e3005c3f8416b803205aa182c3db0609010e1ef8042813f0dc404f42bf87b60afa093c1b3024d27a63bd89e894a700545a849d980ca4722457c3db228d229e0da89d8912f0f6c897487f8d3a443a087c1bb021d04260dd8108820f06ec083410d837604320c5c1b703150ff61ed83fc821706ec085418d836e0632244c3df09111ace3c186b287f70f6c1fd440187b610021fcc3db07f110a61ee8428884b0f74212442787ba109a242c3df090912361ef848c829b06e40a6448787be121a245c3df091521ae33790ca8e771e0439d47398f021ce239bc7810e6d1cd63c087348e671e0439941a9836a06a23b9c77d0ee51dc63be87708edf1df43b747658efe1d9240cc06b14a516c60dd85b086530f6c194481380f2445a3f5c0cb1ad5083610683b9102622943f54795877217ec3ca8818901f203c1dc481b8772206c40c4845833a0372415c02908551d5e03380fb015d1c0e10281e48bef01bc45344e58a8a164484544df8c36414443f43d7853a0a647e742b789ca180426f42b185620efc15b42678d2a01943c187810cca46748d8412d8a7e)) (q (ReplayFast.packedGroup 6 0x111636280cb112601646b78d971b5218d41ed86150c06136c3088017096a0ff423390b106eb32d452182990ac9063e247869080b3224c1ed86c50c2a180c26d861106ea1f34233801300b2131434e84bf1962007400687eb0d8a032c305860307960f0c0378d010b460d842cb835115fd05be10a8a5c80b3111444986150c22180c36284db06ea1f34233801307b6032c03287810efa1ebc6bd805914ba2d5c654801d02de1ff202cc7cd00ca26b402b805902de063c5da8b56831f1e0c3be80a910fe00c41e583c3195242c406f85f500de0e3c1b08ae682df21fc3c183cb07861a6439f818f02de2f523d7c4450c2a180c36284db10fe18441ba87cd08ce224c03287810efa1ebc52e83f323821ff23d7c299051e0a5c30a86030d8a136c43f803107c21df402b8059238203bc4be85f509f201f425a80f702ca1ebc2da8849093917d63c0877d0eea182c1e580ef17ca25f44d881b309f203dc19a809307720ddc1db89fe888b224c30a86110c061b1426d83750f9a119c00983db019611142b2c6e9135a13d63bf8b1f0efa2c841e583c30e821cfc57e8b1902df0d840b7800c888b185430186c509b6032c22243758d8a185430184db019610b46cf84bf06ea2c1c222ca9b1af50dd66cf84bf11260f8430a86030d8a136c0658065239e35ec1f98299197a009c0fd91d9019635ec1478297184e21fc3c0877d0eea18441e884f50d3220ec5f2888f1122221c4448565101a461c89c84450bea00c459f91dd029a2b844d88375066a206a8ecc0ef0ed21e5c6dc51cf8c2a180c36284db10fe367c25f842d150e470639e91a38e7e42826cfc42d0c2a180c36284db1b3e468c5838a8710ae1da43cb8da2a3471fac3c1877f0d3a3616599864f01de2cd439e874120c5310e830824696671a743c187810efa2ccc34b8b389127185430186c509b6184423187cd11262c3e6d48d970866361a449cb0f1b0a12fc4498c431b1d224e308861508c6180c36284db0f9a314c06588b1160e224c8d191ce9b0b184430a84630c061b1426d87cd18a6367c6c291c1160e12542628c81216232c28e7c6110c2a118c30186c509b61f34439860b0532470465684331979466631b868a961f184430a84630c061b1426d87cd10e6314c3c1860b2332310c8e08a9b098a32c485884b702ca1a5c58751c18c22185423186030d8a136c6cf88b10f9a21cc62980cb0532224c65891a3842a468a621c6110c2a118c30186c509b61f344398c53019612fc2198a9b07e6310c14c8215197a468e858866ca333184430a84631b0a363c25f8b07150e11c443f90e10e7a416a45bc8b707d1257e3c0877f12be070a336c7830efe185430583d5079619b2362c86b0dce1b14584863718ca0f2c06583d50512184430a84630f061df43e688731902424c1328acd95be26d64da8acca1270f541e883cb078634e489884331a5132061ea83d107960f0c6488c870866320256fc69d0f061df456f869915c13196337806d09521222621c06518a629744494b098cde2af252ec02103f522c64588a688f9b1e0c3be87cd0d3a2c2434b8b0c93e7032c82d861b20c22d3c1218d6710e60f9a373c86b0cde032c03287830f021dfc30a861107aa0f2c31586630d1a1a2c3328465095208ac14446c58c06185427184b910d6032c63289f30402297431b86330dce1b146438d290fd6310c6d046c58d8a35ec6488d39188636d25e3c26516ed1b161ea83d107960f0c5e390930d8a3202849c6c51ace3644621c2650d6e2dda5e3c3d507a20f2c1e186c522611b9e03983df178d1b1621980650f021df41f3881f20ce2174203865b0a7e1c1436286e722f91b161f388270fba34f46dd917d0d8a070a52ec86b13e6180c30a84e300e619bc1ef80cb0f061dfc1ea83cb0d1a1a2c254828903920034013919890d718d443549f398ca032c03291a303f6310c4f990931af6367c1f991cf14b9424e308861508c61e0c53489c111261a64545472588661c92621c0cb0cde180c30a84e30c22118c8d18c4318ca01940fd84b913e647046bd8d9f07e6473a621c7830efe0f541e586910d1618dc1448c432125473e6bd84b90efe1df423b8a9d1b721da45a28b3b166222143a3878b048d4706308861508c6032c534889323ca215c392c725081127ce03291a303f6184430a846318ca1e0c6a28d591a9229a44e0843313e61a6423b8bad0e7e28328ddc6370c51468e30a8603004a138a632c6030c2a138c039866f07be032c3c1877f0c220f541e5848f0d221a2c31b86350512118c6328bc71886424c013801d234646ea849c06503f646ec84991a2a377347469c8d21052a29a2621c06501f603340fd91a3188634741038d38a347468c6308205188d468e10182091ab1319606587830efe123c34883d507960f7c23580730cde1a2c31b8289178e319404c91a298cb01f4308861508c602dc6328c53003a424e007805e978f0f545e34c658f061dfc5458a8f126613c42da8127093621243d74aa79b6a0f740de87830efe123c348806507aa0f2c10090930412356c632802f03f646ec55380d7054e2f0c1444aa780ca00bc0fd81bd0f061dfc247869107aa0f441e583c30566092455351bb840201940de90931ab600bc0fd83dd0f061dfc247869107aa0f0c21391c1239636ac8dd8c9304f20aca8e5c7830efe) (q (ReplayFast.packedGroup 6 0x131c3c0877d0c16180c35591b10e0e0a3c6d48d7b1b720fcc3b4859d1b5e1644598428f808a019435591b10f021df438384c70f061dfc1478dad1b02358c14a89ad0e2636ec35b871515061a5c3c58b350e82091a389cd630c16180c1ea83d122d216743898d3c851f011403286ab23620a3c3b489ac851f1aac1478065008a46c41ea83d107960f0c34e87fd0ed220dc6a691210d761c5241bc029052a35f40d680f0851f1e04032877d0e0e01148d887110d6a2ccc147871b005220dc5288b3310fa2d148e8885d00ca1da40ef86f3136342fc32d483787aa0f441e583c31a9a1c54890471d96661e0c3c0877d15a91c6e59987810c2a180c27087fd16391aae02289d90d551c4e118820514c91aae17f80450c6a131c3c0877f0c16180c14786ab1b6a36a46bd8db90dba1aec3b482df0b3a1c5434e87bc8d57011431a82ff051e1aac3c0877f0c16180c3898dbb1b66360436e86bf0b221c5416f859d0fee1a7434b87bc8e2720dc3b486bb008a019438a886d09721a740fa89ad0df200bc86846ab8f021dfc30586031ade36b46d586bb0ed21b748b482e905be167469687bd053209ac65a8265005206b4644428f808a131c14786ab0e2636b2355c7830efe1adc3898c2b1b022a0c3c587150d3a2ccc26182470e3a1c6c1a786ab0e821a5c59a46ab8eea03bc02086ab0d521d6c3ae87948e2b186c84c8a830f161e0c3bf820f08ea123c4fd912f0d211c4e35b87110ed21bd414bc1f510d90a3e0328775184e36a46bd8db90d761da443680ef008207d43ad875d0dea1be438a87130a7e0a3c25c84c5085600a465e428f8d76416c400861b2132083c23a8b4509e2162c14b828f0f2926b626387810efa2ce407783d507a219443278a6d22ce2c324becaff11df1d0459748b18f061e044e0869917e22a7c32a8b9e912736bc2908db4912322445688db0912314842958ce291131554215487580ca01cc26a80df11de109a42bcb23164a1b2457748498ed236ca3fec3d507a20f2c1e18a7f0ffa448240dcd7d053233023e6c7691b01175e3c1869d0bae276c3de46c5839200448de84688acb0c648d84177a302070202bca5110ba196a022c0570c561e0c03287810cc610b436286150c06136c065877f07aa0f2c022856502ee1a5414486910bea123c3e6880d897e1bb23e6c7eb1a52099464346eda1ea11c21c6cd7d0d6e20d20bbc0570c561e0c03287810cc61b142b286ed08be01143328201085a185430184db01961dfc40687cd103605dc204882d10664384879847103ca123c17f8691071a0b8a0bbc3d507a20f2c1e1912118f6311c2048829105a1e6483090e1007a11c423a80830afe05dc122481b8f9a015c315878300ca1e04331842d0cca080402285650d8a1bb422f880d0196185430184db07aa0f441e583c310ea2a6c89047cd80ae18ac3c180650f02198c2168665040201142b286c50dda117c40686150c06136c3e6480d8d3a12fc3f58d4918ae321c0f187e70fc61e7484c9061007a090c123808313f611ca3fec299052a32923e6c7eb10ae2a6a376c7810f06019431586650cc6032c30a861108ca08ac3364565808a1e043c1806500ae18ac33286630d8a185430184db019615943fe822b21621f3453f86ed0fd632c45548a9a8f9b015c315878300ca1e0433186650aca1ff430a86030d8a136c858804501960f541e883cb0786352489084bf0f9a32923fec7830efe185430883d507a2119411784b5050a1a422b2c04500ae18ac30a86030d8a136c13384b5002e100439085650fd632c455487cd85322a6a2b2c6150c06136c06584bf0aca1ebe0158ba68acb180c1e583c3236a0d8440440458f021e0c03280570c5619941008663085a185430186c509b6032c1ea83cb1b2e35bc2b2804505121ebc34e8299052a32d46a690b1004e42bc62d80e7007a10243cf88328f5f0f2c06586c500ae15941ea8045051209846b78d970f021e0c032862b0cc610b430a860309b61bb46a682670e42290c2048ab704851c8601381ac8ddb1e043c180650cca0f541e881dd10ea08bc8588a42808b1b1402b85651a5a032c6b78d970f021e0c032862b0cca198c30a860309b61dfc30886910d1a189c2fa8265191212d413384651a9a42c40078045052a290c27a45f58f061df45664565819635bc6cb87810f06019431586650402198c21686951a9a0a540f187e71062102c29f87210fc11116130824280af019444983db0c6a015c3144059852a414a02bc0cb112601643628445191235bc31a86150c06136c03285650cfe015c14c829515be32d46a6823d04ca009c5738d2d03fe00641bac2df03b5015e36280cb00b235bc6d486150c06136c3c1877f00ae1f346c28b0680af1b1430a860309b6224c31a80cb00b2111464485650cfe17d46b783db0c22119c02883ed135a015c1ba91c501be36ac03786b71a0a416c1a88c428beb032c6b78da900ca1e0c3be86150c2222c42338b6914ba075c6a68d2d052a09944da45658d8a032c44980591ade11146d48d970c6a185430184db00ca1e0c3c0877f0efa18441ea83cb0d22098414491b3085a119c2b28a5d1a9a0a54374824316661fd483390490816079c29f86ed0e0a36b22b2c3cb07aa1e0c3bf8691051235bc100912b042a46a46a68dab052a1adc8664375819635bc6cb83751b51) (ReplayFast.packedGroup 6 0x109c216917c8d5709840e0469d839619bc4358d9100ca01cc244848f0aca109c21683e7169e186c35f8db08bf31e1412345f583e21fe22dac0650f021df435d91df1b7515960e5886b1b22011414580cb0dce36846be8db508660f9c4108b4f20c2186c1f9c745048d0b0e1ea83c3005200bc15a41cb8cde18cc55e4099891e0f9a022c0450132072c2b282c30c6627646dd86bb20b620041f982c3039615943198d7d00ca01141ee80990cde46ec69d83d50796319414485f519250fce25c84d510362d12161c2c3008a0fcc2b2862b13b236e2161c04507e61adc0e582c313b23602161c5b5008a026443583f30bae019443390b7210e17e41358bf503820ba410082050586319c52e8d6285871b04308860b0a66195c29082c307d210b445846578f2e35522fcc5b5008a026443583f30bae1e0c3bf83d507a20f2c1e1826104ca1a4424784a907d6148464645d793b2364a1f9c6b503960264022806510ce21b440b81f50bae0fcc388871d09aa1ff401791b103f60bfc10086f50d32195a1f9c5650c56072c04c804500ca35ec14c83f3197a00bc0fd84d518ca21d22ebc5650d6a16d482d88010c56019402283dd013219bc8dd81cb07aa0f2c2eb8d7b0bf231941448c910beb09942fa45f989722d122ebc6b520b620043888b33168916d62b2862b00ca01141ee80990cde46ec0e58d210d5634f435a905b100234e43888b330e3a1354650859385322d122b2c0990cde01141ee8b9089eb0d2c5e744f18d6a1f52275c29d03c5072e04c80790cde01141ee80650c52096c34381cb09150b0e3c0877f10ad0a3e4288b4f0a42093485f83e88397182c30181ca849b1ae4290851c82cb008c21440998f061dfc02283dd013219c403286290c6a1854305818f096e1a4431581430c0605941478075049a01c42c984e10bae2022147c3d107aa019401781fb0472019401781fb0c2a180c1478a2709c10a3e1ee806515f6109a0c7c67104f201ac12d416582ca1a7404c8143008a0f7433880650c5218ac31986350f061dfc30a86110c16180c25b869104c2063c270871d10fe2db4147829d196a32b464e8c6b0b46165c24a8bbe851f34746ad86c90d8609aa0c7c69d00e20a3c57680650efa1e04382860b0c06168c0c783d507a208c4391886910ce186c85b9099038208145c4428f851e0f541e8823105860cbe6d7811319cd0b0e308860b0a7a270445886990c16180c2ce8891155a361c2c88d8a851f01c401483dd0c2a1844234840f0586037a0b2c04507ba026433880650c5218cc31a862b028618541ea8165005201c412d82610d0e09e414784b901be109c08782c380960032147c3d507a208c43c0877f051e36a46c78db5192212541078b130d862c42147c0650f021df453486e9085a103c3828a63031e0a3c6d68d4d1b561c441028ab4851f0b0c85b828f16b23512161c87b10ce1a9437786b71b750a3e85b908703820f9c102849518f5063e1ea83d107960f0c8988d2d1a7631d469e84950d6a083a0b2c3d507a208c403286150c0613840b28023084e10b40c78d2d194234e426286e8831f063c38e877f051e1ba458f8d8f1b6a1b1c36189ac851f0a3c1028d4d098a3292147cda9098a32f20c7c7830efa29b4533869714bd05961ea83d104621854308846914d236a46ac8c61197a34e410184c514bd04be14a81e2813f2f341224099808a00b4097804500ca027c04c85650ff9026604c86030f061dfc30581650d2e2cd439f859d1659059602280650c2a180c097809f09c2109c04c8769051e0f7427a889b0d8a473418d82c2825f02643c1877f07960f0c1b08593025e27ec39f8b870d322c0a097c77f0fee1a6441b8afe813f0a3c02283dd00de003404f809a814b09840c7409f8c2a0f5404f866d0022043a04fc7830efe26d204dc19d01b502661e183cb0f7a0d84022871b05be00b430586030b3a0104077828f008a0f7403287830f021dfc3be861109d602dc037800d025e10a4362807d22c214d432686df0132026c05280a9013e1ab44f485f91302256c4c4891f02460cbc402409f911e221c0499187024e260404f895a813301f402080ef0f061dfc3be869102ca02642da84f101521ab44478093109a049c24e889113011b163c1877f0c2a184430584b70cda1b14348412f808a0f74037800d0c16180c2ce83cb025e03cc5a181728b57012c08744eb808a019430a860309c210ac38e804101de1df43ba8319025604bc3fe89a714522cc45788b21036215a42ec85ab10be13ac8c387f08e37182c301859d07860f2c3de836101de0a3c02283dd00ca1df430a91b105c600b44ed84e10ffa1c6c2138b3116420b0c25b88ef02ca46f4536846d2151276e0ce806f146204cc53a80f285870f741ea83d100d200348b08015001e18ac11782c28f7b0b9c18c87bc936b026404d869091df1e0c3bf86150c1612dc89586908f7b23bc3058603136a0a542ce87bc936b23bc6a6877d0c16180c2ce8d550f7a16443fe8b8316de0d4467a48ef808a27641738d810d760a3c6b380ef00ca1e0c3c0877f05fe23bc6be86330db6147c436861b03ea2d3c37a83e9085a193c3318d7a91df0a3c6b78d770b2223ba4d6d17b07d123be3608d670efa184430586030b3a35dc299852117dd20de34c88ee8e27427c3fd46ab93b20112147c04500ca)))) (q (q (ReplayFast.packedGroup 6 0x359c5e98d24848345bc1f48d2110424184120465180ca35f45e98d3a88df01043c1877f0c2a182c338846f0c561944346446f88de0d9e33880410f061dfc30a860b0c660d9c328c68b0b4709e425b4543808236a43c1877f091e12543488279192111be0288d8f008236a43bf877d0c22182c4e88daf112614cc2c88bef17da2e743a0854316e507ae0a180cb0082011403286150c060f541e8823104720a9c0f5844d08dd014647c80508a7b07a4383446f89c2109a1fac52113590fc610281c121fe078a078d0f310f1034e17f809985d20b8a028c09900a2034c078834b10d241540c6d10b008903c64348041031a1ba46d687110ed203c21f7cd4108e106364348041008a0a2c54186e90f1636ac22287830efe264434840f18f021df45c6874501e21e043be8b8d0e8a29448e890850de903c602080f081a70144069809881e31ba46d640d38476184430a864d08c6072c022824b22b60f7423480410c16180c1ea83cb07860034159806700de034c33683610b46063410a846f01e1072e0e580448497184430a84630082458436240518132193402080450c2a1844305860307ea032c33881430a8620641f7824b0ca20fc423480510a7a1674237453d8082182c301859d0a790fc631a83f113e119461ee82c3001914f6077864d07aa0f4436686510a7a113411c88ff13f62aca29ec3dd00821df430a86110c160f441e58469096e008c8dc800d00a20bf429e83b70f8e272c537812315450fbe02087830efe185430586910d1a0fbc25b454381960f743388041008a1e0c3bf86150c22182c12982490d221a341f78469096e008c5e1446f8f061e043bf846f13f61cfc5c38b8b0ca22a02237c77f0fee11bc3288ab10e8229ea237c7810efe304c3a08b7e81e303c4366877d02ea057c3f68d1487eb02643268041008a0f541e18d6f1b020fd46be82b3055e009c3e6846f07ba150c07846cd8f021df460a89fb171911be30a86110c16180c3f584db097e16742ab886316f10fd635d87690e2201144368a5103ea217437a865b05fe08041c6c06507aa0f0c15982af004e07f204cc46f07ea1adc02080450f061e043bf877d0d9a0e346c38dad1ade1c445dc8bbb0e822d8c30d8249169e0264348438d88de0fd43c0877d071a1b9c6c9438d8d9a11bc1fa83d507a20f2c1e186ef1b021c441c646ef87ea1adc02087810efe1df430586030dde1c445dc8bbb0e8221c45de8b628ddf1e0c3bf861b169e0f9c24784950d2209e464a46cd8e360fd2355c0410f061dfc30a860b096e4664336446f80820fd4366846f00ca01148ad842709721aac35b87810efa1c54377471d8c6a1e0c3bf83d507961a448d98305002e0a22355c7810efa182c3018d810e222eec2ce887088df18d41ee879687eb1b34326804107ea36ac6dd86bb0dd21c746be8a8320b6219c3ee90e1210e1dd43558d910c6a11bc4f846ab8f061dfc1f3848f154e1aac3484775808236ac2c88db087eb1b3402283dd0f7a456c319864d00821e0c3c0877f0c22182c30183d507a20f2c1e1859d07ea2ebc5d687750ca20d84544916904721b6c29a801314620aca1fac7bd0c66010402287810efe184430583d5078629dc8b486db0a6a2f5c15991b907ea28c23dec6330f2f01943c2c6710c511dd63bf877d16be2ecc3a08bb08e4719c48dd471d9a76050c6be471b8d6e01043c0877d0dd21bbe6d686e78e221da45dd46cd8082184430586030d9a21a4374859d0aae1b9c58a46e98c362a0c84c878b0b691b9e3f08d968d9b184430586030b3a155c4378b148b6b011414587830efe090c123826113f611bc348438d974244720e5c3d507860aba020c1cb0d6e21ac02086e70cde011414587830efe0e3431b868b0d1a123c13089f2871b072c35b85b510d60104373804505161e0c3bf838d0d22123c25486cd10ce421c1f38c81212609944f946cd90e645f21c6c1cb0d6e21ac02086e701961b0402283d507960a2463284b90d9a1fac439838c8d9b0984363c28b20a5195e21988348b6b21ac02080cb0396011414587830efe359c2da869104c21adc82945b58b6a21ac69280410dce032c6b381cb008a0a2c24784a91906099435b89f28baf12a4144404190d601040e586b7008a0b0c1458b090c56195c3b485d68caf363c52891d110fa019435284b9085614fc2eb828f8e221bca020c0450cde0b0c0e580650d8e01e435b8041084e1224216848f22f90106305886b0c22072c3608533161218dc363866f0d6e01e4315804505860f541e184d5056a077437482610d0e122c2bf804100ca186c1478656808301943c0877d0c360a3c69a8daf1b662124388826b00821b345fc46e983961adc3c1877f0d22123c8bd86c111220faa36fcb451a791b2635b861a8d8f2c2431b81cb008a19bc161828b00ca0f541e182b300e61354632842708561224246842d0a7e123c2bf83e71042208c830884f049a0f541e883cb078634d46468d770d87099412145b58cde0f7c03291ba8acb135463241cb839601141ea83c30aca1b0c26a82b50b6a12e4145905b10022d143cb8dba8d87159425c886b039636443738da11b6a10cc022828b106a1aec2da8dbb153a356a34ec8310811159633780450d3a001c1618489091e159234ec1cb10d63644022806507aa0f0c34e82b50566472c2da80cb091e) (q (ReplayFast.packedGroup 6 0xc440fe4041808245b23eac04120dd12660208498832701040c947d3808228da30cc0410c310f6602083d8880f151420347cd8d660b443e3c27104b51f1655b84088f830a5458247bd891e1e5e25c84888f0f1f4c40546c98d9229323c1cb03160a1cfc57f4781838e0b8a26fc4df0d491dfe3c381c48efb467c1f44775897210223abc4a506511d1626a848c8e7b27e451e815316c919b633689d482b326e450c815914291c7605d80b907dd1c6e07d805c8e2b060409391d70f911bce2c890b48ddf081c0f146ed8032075a374c351048d11be1ed846e8dcf10b420446df80de2112366c6bb0c351b265c0815314091b1e03a81788d57165c1a890f88d2b165c35b90b48cdb055450b465180d602ba327c00f0ead185624a820e8c2301c412d460b968a1aec26f460394822f3a2dac02f03f90a5e35d829700a1150e40b88668a7b2d3c1f443f3848e416406243d58e7e28d21e8c07904b90f2e03c825e878701b42528488865f18f431c82fc85871304376424b805e10a20f5c11322450636139896e81df0084008821500c1035e008890081971f148ea819680cb00b421340518ed21bca022c85b10cd01063c1877f0c2a182c022804100a210b419780651b52032c33880d70d161a3413c8249096e07ac4e083cb15221d0453c40d780ca01041978da900a21e043bf877d0c22182c31a86331b0e36ac6d285330a42035c077864f17ee1cfc5fc40ef8f061dfc077873f17e5035e03280410c6a361c3198dab1b4a148430586110a66180c2ce832f1b5201443c1878117d6193c5f440cb8196010403286bb11f236b2065c04100ca35bc022828b0f061dfc82d90610196111434840cb808201946b7905b20c2011414586150c160f541e180cb031a0d2c1a88d050486035c25b8c890c6a0994696801905ce0abc0f481d681af010419780651b52014402284b500d22c3c6c383dd22b6110406b418d808201940c68d6e81af2f0c62d40cb84c201040328d6f0d8e0112032c0cb049612e4028842d008a0a2c06b80650e3a123c16183d108e2211c3c583f287a31afc6bb42c381ae014421680650e3a123c0658c030495072e87b847080cb032c1ee806501ae050e31a878481af032c06b8051085a050c19783d507a2185412580410c06138402282a70462072c4e083cb0e7a0b0a1b3d1d70fa10b0e02280cb01ae185412580410c061384153832f039601440a183d507a208c41e5842d138212e48d14267840a078a0e5c3670196092c25c832f1b1e36d42a18651041d035e06580450586092c30a80410c06138406b83dd001a032c02282c30396092c30a80410c06138406c82670cda47d4263c3190265099e065824b09720cbc0088a530392131c6bd82671b1d131e065824b097201442168045051627041e58a991ace110462543cb885a1e043bf8a0d0ca6193c55d424b80a210b402280650586109a065c32f00a201141ea83c30196092c30f86210c6a314c355800f16cd092e12587eb0dd21aec47c8da2849712fc022828b0f061dfc34a824b0d1a1a2c130848f07dd092e34a84c7008a0f541e180cb0b6a0acc013832f00a210b414583cb0c4e092c130867f04861c743fd8c53213211d42bf880906c241dc03790fa84971a5426385b5065e01440208045051601943c187810efe1df430a860b0d22123c1f784711082211c43e878b048e1b3425b86c904ca14f400c81d7042a07a4383824b085a10ec543876918cd1b3602283d50786032c159832f00a212d483b8c528d930cbc028842d19222a1c3a587148a7b0cbc028842d008a0a2c03287810efa34e436f853d0f811a562da80cb065e0144216804505161e043bf88731af61c742478a870f6a193c5f1873d041d16d602086150c06136a263c0cb039511be00c800c865f014421680650f061e0444c40a585d6070a028c78100ca1e0c052863500a2199402283d5098e032c1e182af03d2010430a860309b60acc331845f004e032c30a83cb078606b45ef917e80a30144197438d905a1022125cb451b7109061329154814b011403286150c2211bc12085b507ba456c0e580a5097210ac213824b08d2003402283d507860acc0208067018e19b410a838d0256016a052c0a5008201441208da908de35ec34a8db4814b010402882411b5211bc6bd80a51042363c3c0877f0c6622da34ac6510e290296022828b0f061dfc83090e10486029423846518d7236ba2dac051048216d402091e08b6b184430a824108c601442378d7b008236a4022828b0efe1df430184db17362a645cc4267808236a4022828b04c20a141218c910ff612548c1424188de01141ea83c30c56090413382ae8483090424787810f0601943158665008a11bc0e581e900821df42da8d871ace1c1c43486e88b6b1e043c180650c56199402281cb03d21a5410080410efa1c1c32883e71042209c5a7906121c21f744af86cd0b6a1b246be46cd9b5a36ac362c6b50c3519460208d211a5a34f435d86e884831e043c180650c561994022846f039607a434a915b04021dfc3be869104c21c1c12086510d8a36043668d208d8b01043628dad1a5a1b3635a8b768d8b011414582430fe642dc0e08d3d0d6a1ba2120c46f008a18ac3bf87830d2209843c080650cca072c0f4869522b608048d486db05d2147c173834b08de011414580650482) (ReplayFast.packedGroup 6 0x25da4b1c1b5036e05d45258d03094606d40db817519f6331c0dd896912c6260636c82e492c706d40db8175079e06ec1e483d30782343429189630e9a2602525c1b5036e05d41e783c907a60f044b5498b879206d40db8175079e06ec1e983c1016a12a440a496b8b2234324b4c9690e8e1cfc4b5496992d21d344c549bf80e606ec0da828b01b6009c14a8cf2930f18b4394866290ab13144c343d587aa1d1c3a08a4e87ab0f5451948159a1a16446814141851606ec0da84b902811bf608f8cc68acf02d4638414181c202f464d40f9a3de0502049d1ef0126159c07c46fb8c0a0f0437d877089ef18141e086fd0ee103e601a84f7028a05ec07c415b82b626fa2a3c81510aa151a501ca0302a6292a4cac1530b7229324c7c1b5036e06e44ca8153131d066e1938ccd03352f360da81b70e9a1d043644bbd8c0a185c038807909c12eee01581fc97730c6c1734bb582460faa5d9c111022a3c5a411c5c110452ec61aa82e4972309940e04a279722289a5d7c625003a455a5d6c43319312e861a08b9f8aee05325cec2990d452426339890897370d0c36b873a8a630b54087452f8a5e14c430c4b998946122a5c8c42909fa10aa5c6c48b09f612325c5c2f305c92e2627f86b282cb11340b24b87800645925bcc35f07a12dde2908c0696e70bdc3714b7185520a841ec4b698db60d0c3714b6785ca0cdc1734487894a121a3c8c5ff0c0210ac3c8842493a319c431b89d091230e740ed889123852d8e25f8cd921122e120b5c3db02d52d7e007907496b320842ef848a96af18fc6374b438052037259fc641089618bc3334b3585fe04da599c3cf03760f4c0dc842d086611046428c2d10be008c031805d002208c2592c1bb036a0f4c1e080e101ba009c1574b23826604dc01685569643009406e4b1f837606d48824b1d837606d458ac02909aa0372589c42d00b92c4687f81c0961f080c3c94b0d8e521b72584cd69086a31220bfd09b08e5032e065817e960f18b43948668960b421c85b83e90242070a57dc1bb03720804019806318592bc6220843318a92bbe19d81fc940b14045024aed867e0cdc0fe4a8188821c441f48a810cb5038e00a828503b50386070800701c52b9e037819d15c32dbc56fc17115ab17041db4ad188aa008c2134acd85c60de41734abd866e18dc0ec4ab78992430a3f6c2cd05a21fb255ac3dd07be179426e860f0aad2ace1ee8ab18ada155a556c339059a07a411b4aa9803e04ea553c4a510712a8e3118a9f83fe07f417182e7073e0b3419f82f507b12a762b9856b08512a6e38687070a921cea54cc5fd0c121382140c28304fa0f6213dc27b05020f62548c38507c92a1e33791ba95032d3c43b4a7f80e6135424449f387ba103c4f991b30b8605aa53cc95f21d21aca53bc649005e217c215856d08d129d6168886912be217a537c6430ccd29b6323862894d315bc3994a6780560c7c0ff4a658a160432531c50114a7177c2714a438c8607f251bc01509520a140574a35842a004401086310c8643940ec80d7145307f41d28337008123e631e81d881df008400880ef06820cec47c81d881df016c22180ee944f11a42144a19800207340fd4a1584b6000c00381fb0c3a075a139c2731429285e13a86370d1d285612d825d0fc20632506c63f0f99281616780d1021527fe2f0877093f719cc1d683a3079527e633983a5073a0f2a4f9c1930bca05ac2b5861893e3006431e8b71091646cc2b985df0b7613f430c49e98ce624244098427085612662ee849893b712541f349cb84ea18dc34949898bd246920c6c01504e606344c489cb03b5276603a825c93ab0a2c12d49d1800e000412e825b03ae076c4da837913a1272e1bc89ca93a719cc1e8825b13a30e7c4e5c2cd07b127062e583b6936b076c19f81d6935f004411381d69327004411381d8932311041f3498984e600540c6833f03b525be2f481a890bf00bc42f495f8a121aca42bc38510ad0e0600882150701256e2e186188703075c1c081d8927b155409c491f842e190c0eb800103f9245e017842a921301e4244490186f2076a47fc0d7042a23e630e81fc91df13ec27048b78bd61dca458c3450265226e32491b086f7097c1bd825a893315b424c4899898a11d2058c279103202c40b3c37d02ce062a449c0790ce6192401783cb03f6096c1ce88918672221a444c25f110e096a1e8c67307a1221e169837b07b121fe29583e890f7085c321866890e706ec0dc8021002221ca263c1b50372131a43ac1b5036e0d7c0b84873842a016a3fcc6450ff121c6216806290df06ec0da81b9135e242405d899290d71a3434783850b9317243b2486989fe0b44359486388661964204883110ed217e324842690af188c30e86930d1a141628286b2909b007c8b148498bca186209ec00120ce1e6c824840b007e079429f813d05fe04e2422c06701f6003c3278837815a208e1c3818a8c23043c08482cf0c211c0638090ac8fff15bc39c42698b7244543ff818106a209a2410c4a32391206e2be83490299202e4058081010a24f2405c9d30106245a404c2dd021d03c6103865b01e20792402c57d0ae21c223fec56d0af604e232fc2f505c1197632f865c8ff300b444447f78afa1cea3f6c6250c4219923f5c4b521451f86035825b073e0972059c0b3015a0b54086421f843e))) (q (ReplayFast.packedGroup 6 0x7a60da81b702ea02a467b867100e2049c68b825f035f0a2c305419b836a06dc0ba80b70336340c0938d17053a1314305419b836a06dc0ba81dd078202a467b867107a60ad41e54127836a06dc0ba80a919ee19c43098605079e185c1e983c10ee6049c0cd8bbd04ba09d467781af1a060f7c2458b990d0e33ec3c286470c7e19146798d0f08c608c467f843317c106be0da81b702ea18141e08773024e066c25c83cf07920f4c23a90991a1a1afc30d419b836a06dc0ba80a919ee206463881bb1026340c0cd84c5097e326c67f80711685066e0dd81b712f62f6c5b589fd0e8201fc0408bd915ba1a245df4127878206d40db8175024e0a2c1e783c907a6066c64d8815036a06dc0ba80a919ee19c4038825d04ea33bc3938cf30c0a0f043b9881309aa122c25c8cff0d1206bc3a1874f0e922e3a0d7c1bb0372294486690670402080c20488711879066e1e0812707a602dc5dc82b4824f06d40db8175015233dc33883cf07920f4c1e083cb04be340c0388c9b177a13144b580f7837606d451f897b01722c62054c0f7036a06dc0ba8605079218341e0877307ca02a43b2812703361e0c3a687830e8e2cea0cdc3cf07920f4c1e08299193626fc40a4127836a06dc0ba8d130d6e049c68b87691662050414c90a1193626fc6814127836a06dc0ba8d13036a06dc0ba819b024e2cc20cdc19b053225f20cdc1b5036e05d43b5876d184606ac0dc81af0f0628cc4d58b81057a0a543ae819b19e60c6c5a341af836a06dc0ba8741165e049e14a8bb919e503de0da81b702ea0f24306818107ca02a43b281af01ee1da40938d1681ef0d341a781b5036e05d4689823b0c260f3c0dc80f71a2e1cdc0f487470eb60f544d98c150ad20a2c11d8c2303560f4c1e082b30c1602dc2ec84ed10b107a60da81b702ea345c0dc89b7183e1c4419a83d307820abc0dc89b7184606ac0ee82e703d22afc01982c5041906be0da81b702ea06040548d130d6e0a2c83141818c0a0f043b94127847603de1e983c10b1102a605483e5035e03dc145818081ef06d40db81750c0a185c07b80b711420a645988b190ed2138c3228d1681ef08ec360812701ed07b635d90a0824f06ec0da81b702ea326c070834f03da2894598812723ae176c3e8819883db181430b8295137e20f46794127836a06dc0ba81bb1936038431186130c0a185c1e987410ed2345c323863f0c8a33cc68786b319fe136c14a8b2d00e62e644f28b2f024e122c67d846300fe1a242198ad8830306dc11d83e50d8202a40d780f7069a0d3c0f981810ace02dc0f685f10bb617645038c110e2a01fc1218581a1761a922b3c3d307820aca0c0c1b5036e05d40c08a4e83db07b40f9c61707a60f043598643055d07b60da81b702ea308c0d583d3078206e40f689b318220b240cd8b5503e60aba0f6c1b5036e05d40c0c3d307821da415786471a2d03de1e781b507a606e451989ab1706176c1cd818116fa0b2427c856703321f448eb91a701ee1ab401880330d32193453d8aff03da08da2b3c1b514660f4c1e080b701720acc57f4181836e27bc2b38ad30d061a145c08b650b720ddc04081808acf06dc4f781b502ea1bf41b9807f0d022e042dc81818ebe20440c041af815218cc1f281b5036e05d42b388e1035e18a433b86790dfa2b4a2b3c0a907ca08ec1a681b5036e05d42c087410c66185c1e983c10ed2159c68b86b30e521c1c18d8cf3055e0a5446c8b2f0cea18a22c0c6330d8206d40db817518460f241e981b9136623f450386290b02305c2dc881d0ebe047445e8b410f960bdc0c0807d00fe0a245724581836a06dc0ba81bb0cf619f45e280b50be631c22b3c1b5036e05d40d786050c2e1d043b48d170ace18a41ef83dd11f6136c34b88f28acf159c2c0823d0d322b8c33e8c0e8acf06d40db81750cde340c0dd847308ea123c34b8c0f140219f404085668b0308ec1e983c1108e1e2c12185810b132ee4157458184c206d40db817503762cbc4f2867b00fe159a0d7c1b5036e05d45c18b7d11c218a43378d030d321a5c87c40a98c660f940da81b702ea0f3c1e483d3078229cc05485890b9e1cfc3e085810dfe06bc314866f10291bfe679823b07a60f0415782950dfd06be31181b5036e05d467983e50476181430b83d307820abc14a876d0ed22c0450e8b0313ba345c27c86970c8a2bf426d84e3016e01cc0d7848b00fe1a245604581836a06dc0ba83cf07920f4c1e085811a191f061e783c907a60f041ef88148dff2c0c34186810dfa2b022c4ccf304760f4c1e082af0f8102a60da81b702ea29cc67983e50c6608ec61186130c0a0f3c1e483d307820d3c1a6874d0e8e34342c085910b12340c1ef866f0c520abc48e8295015224343208d17169233fa054c1b9134e184c1e781bb0356185c1e986b3166e02a427c891516721b5439c86ff05c12476679823b07a60f041578295167524562b48d108df31da437c490b8cde01b4254848a8dfb09840dd81b7016a31c4041807f13d50f961f282e486df0dbc06543e585d20f2430681b5036e05d40dd83e512d21d9448a83cf07a60f0417b8d0d19de1afc13543e5836a06dc0ba81bb079206e448e890b12ce26143a0898305ca0f9437e897e922b0f2430681b5036e05d40dd89690eca09844c58c7112c6258404285f30e9a24524b0c9610e9a) (q (ReplayFast.packedGroup 6 0x224a3dac4c50f6927c6102829513e11eae3d58884916f1c2c1d488b688a311442a4842891cb18d43158f408b1b1304472858c944318d47dd4a1d891e193a2e9c5d30a8d2836315900a940f18cc3159038940718cc3158f5e8eeb1dd48584a018c6e18d473049ff8c6618dc7e446558a5619524fec4b9144127ce4f9901f0c5e40e24f9c62d0c72407215dcf5b0c5a3d62106c2bb041927c6588826693ab27544334387870e09724eec52313b927be29185211ebd27ae29185211ca526ce31b89b293cf18cc79449e58c5639ca4eec5211e6d1b4e2b985770da5275684389388f2f123c3cb840893a710243de893893a31c3c32d47c183821f0413349bf81f602aa4ddc2e9038526de10280a4936718d43158fbc935710d420449a780ba42ac02d4995887637424c7c43510fd262e3ee80a4930f148c1f449858bfa182426d4983886a38b24bfc43507ed25f610282091c2125ee18d870a92ef14842918f4c92d7123c49c418b815602bc2e5818a8b9f14fc2e749698c3e0d6417383a504bd123624684890bba16f42d0496786861cea2d8c6910b6202ba3bec4410ef9258e8bd83b88efb08243be4961836e06ec055485b8866216a496c6a70cd5247e24485df0b41247618d81f8902b08040e144af902a3bd2082c4af020a02ba48bc3ad0e0d24561ce83d891ff0e741cf889a91fb0df40c548fb8c122a6453b48e186fe1d9246cc597216921262468b8d109122c6015830f116207f245ec39f03fd224e1ec83111125228601081fc912708740fe4891815a0e1c057487b859e0432143c3ad0ee509fe143827f07b1216e21a8dd88cab42dc843885b03860fa432a86ce868f0d1c39d487586320b8a438c31b05c5216608a8eb2909b0a54133483d86a2411a41bc837015d207614a8ed8902b044c7574811805a11442a584289013044c74f47f78b76170c245478d8f1a3b423f5c1131d611f5687e8ee68fa30a2c0c747cb840633c40f187c184c227523dcc4b90b651e5654182ff21e607923c6c1131d411e0e011845508511dde2aa853b805a10a229cc53b0c0e14e23b6c43313591dae21a82030ef9126624c848c8ebf12e4632475d8bfe16823adc30d05c5156e14a904e836306c448a40b5836202d20d9c1b30ab51d1e3228a9a8e8701a43ea42c78ef20b1a1eac63707a903be10a80ee8e832ccc647473f8c76224239ec63d13e51c6e03c89d2816301ac058418d873e063238ac9f10911014635d80508e031ad460340498ef20122196c4fb06591bfe19c8abc8dfb128c5ac46fb8c46283237cc00f1099184629886108dab224c44d46d3801e1c6a368c63f130d1b263378b98846b18ec5b94233846a0f3411946c784ea2742356c0731629121e03684868d3301b451b421f8c7e087a34bc02111fd19ee318891e8cf318c443d467586be1b1a2f9c641218117c6011878c830716e40c143698ce60da20bec02b02f9056631b81588bc315d45cd45d580e62c722e7c649122d16ce3208ad081c718dc071424b8c92092a2d3c8731469169603a88748b130d243fb45638ade1c022aec50d101113de31a87ea89e70e8c4ff43cb8ce60f2a265c57b23410fb631e91b287cb00ac84543d58ce209d40ea81db0006004412d8aad05c50ee622083e88727075c001825c86d71404085436980f2122a196c6090c1e13f41fe83fb0c7214da193c4c9053a2b2a162c35316e10b0635d86f884d3169c2fe85a483031a9440087e282fb191c19181fe82c30c74171415f8b7e1d920adc2cb0559056600a828503ad055e311861d093e0ff427e8488815317843b940938152024c0b080930152055c0548093036a06dc0ae89ba816b15a419a836a812706dc04989ef015206d40ad40938152173c0ac80b5012606d40db83930302057a05ac1bb036a02a42e78153125a06dc3bd87770b1229343408683147a02d40408c2082b318141e08773037606d405485cf02a624b41648589036e0b040ac868307aa0f92049c1b50152173c0a9898f036e0f2430680930aba158c2b48a47148a0b1437d815f179a1b4c3b24093836a02a42e78153131e06dc0498327066a0cb451782c5145613dc0af8bcd0792183436a8764812706ec0da80a90b9e054c4968369131e184c0d581b70c2e44f41dc91ef012628e413484f309961e544ca85b702fa16cc39e8145148a1a0401883ed0b1211a4326855a899702a42e78153036a28e405b81b50152173c0a98605036e185c1e084cb147e138c2078a470baa1dcc0af44f38356173c1b4913d04d21ee48eb81bb036a02a40a9892d0c0a06dc1e080f500fe02040ac873d0d120f943b983d484d306ec0da80a90b9e054c4968369036e13cc27c873d0b121a0434283e502b201fc13445cf815206d40a88a328ab70b2427c855a8b1306d40db8a0102a62922162c0a9058a2dfa1f2c0a9036a06dc36442c5836a06dc50142bd89c61212135c86710b61b420f9c1b50372000409a41e980da122a0cdc26504d5049e13090d2815306d40db81750152066c67940a9836a06dc0ba81271a2e18141e08771015233dc33881bb0c2e1c9c64d81f305160f2c270876903d2279a0f9c1b5036e05d40548cf70ce21c9c0da81b702ea326c0548cf703d206d40db8175024e182c68b41e9897213144098d02833706d40db8175015233dc0dd819b193601c40f484b91641) (ReplayFast.packedGroup 6 0xf4c1e48289003e0044537c3df07920f040068b5b08fa287e1b0809282530f7c09449a78526078a04ac2850129249e04986130c0a06d41e48617078232d23dfcaf118be10d46ce40a7899210d40534793943e029c4a580bf124d029e0dd81b50f7d025604a80a70f26123c25486870d0a29ba3c9c3e104c2123c30b860d08d612dc1428279014e02545878cb10f2632f430281bb036a185c01384db01b91e4e65891af0c4a00244d3846b0c0a185c1e983c109b62c9415981fb040207043c987db0fb22c2484c906108e609142bf834b012532d63a18360961f183430b83e108d612dc04a80a704f20a14247846b0c0a06ec0da861707a60f041578b0f01b6038401484da961f09841e783d3197a2c3c1178cb4997b347c42a8c9e996b181430b846b09c20f4c1e082af079e0f2465a8c492242329c262829d0406297a65ac8551866328c63bc29518ee33c2587c261191d0fbe42a8ca3052a12fc1f74a6f84c234ac6478a6e934f06ec0dc89a694df34ac5878a6f19630f7488f4a6f98b20f84309861708ca365421a8793040208245378da6991f06ec0dc801f134d2c3e62c8d2b079e0f4c1178d4b161e10b422084351b4e323c6ca4cad822a3d9249ec02d12792d263188b48825300740944ca987460d82652c5c30a6d328672b8c10993b0bbc1714c998c5e19a20f7c1ef05c532565f881ff07560f62649c2f70c761b8216ac63d0032088c16a8062969b10cc5a64c91892a20fa647c6410ccd2476323891c991301cc0724bf183fa0b340ff4967a07e2fc42b7c56f12cd118e231846700260afa16cc2d9021d321e318919299070e94640c39f05cd31ee1d3813898eb0e143b24c6f804a04e2635c01f0265319e6308f910b2a408a630c5910b2e3e4a5adc3df16b5316e31b81d698af1874311868a98a718f40eb4c27984e0b9216ec50d05b9312e136822303ad1cfe17b873e85ab0b540eb4c478226333a621c5c70a6d30b616a82d903a530ae324816e984f0e0c1db45158a2a294248ac33712292a7e3128009153d2eee1918bba984719043144c218406440a60fcebb0b2e3bb260bcc170b2a165c80c4c179f1a16447c54c15982a3db42c88f6a982b165c2ca8fc2982719cc03c8359054a097a608c02b026523e600c88f8981f0c4c0fb4c07980e3de42cb8fe8980f16542c88f76939719c44e54c0380f219cc12d4bf985ee18ec0ea4bf7863a1c325efcbdf04d12fce184802b17c20b8a50ac29f14292fc618d86470e192fbe4208bed90fa2d121c3c075070e05c23aec5bb0eba14da5f5cbe91fba3f7c2928f1e97d32fa48a88f2497d314ac2918fee97cb12e44104be3915e16825f0c30b068204ca5efc5a10b7a242250ac21114292d56179835305c128561368a150c46187c5aa4bd98056463a5ebc35f00ea096216ec2dd02152856136829f14291cfe39f82e4960b1e641018b05007d2f561d282d107b11cce2bc873297a700b42a5814d02652f36347868b178b0e245dfc5c50ec92ef62dd856b0bba18625dcc49508e52e6e19b833d0db92e662f284e092b745041fe856b12b52e4e22790e90cc52e3e25283fc971b0a747e64a338a4228ca5c1c28b16d92e0610189ba9127191c4494b37802a2cda568c07715a106ce3bd81b296ef1ad45bb416f804205ba082c00f020903be1e680ee851f1ad41474afd8c622bf2586c62d16192cce3238b3288a3190422846fd8cde1bf2535c01314d52c4603a8b109023190440847838c821e0a3bbc6450eed131e01584c696ff003c07d801d00bd2df61ef802902512dce062857f069606440bc4b6b87be474a5b2c3dd211d0ee65e583b896b33c4c0088de696ab075450c81d6945318c451448a18c860884450427380d609ca393c6710e4d2d261158b47802207625a1c07104b92bf600280091451126603984d500521262572c3df172520ae26a882a93a72b94833904908122bf40f147c188661f044188b4f13a5205617488148ca70a540f186530d452d0614a9080967710cc10283fe9487085c5214b398ad61c2a59bc1d903b6084c13d4b3386420aac0ff4b318ce219bc7fe4b2f8402199a596c66f12192cae303875c9453190c51447c18fb61f9c3e04b218c7e255258ec22b02b12c5687987c08ea31da43a84b118ce209dc1ab825c96074514160410d85b20432568c66f15a12c063b485f895ff0bdc0714afd840246721d7c3af0ee12afe37186dd0fee2afa572c6a70d452b8e130868e95bb085c0eb4ad98ce20eca569c299048d2b4626684d30c32129c2cc848a82ff1254132817e93a30ba44e886e09583039c130914e957f15d429a4a3f8d7e28fa55ec7e703c92ab62f38772916f1ca454c86dd0b8a14d224cc427093210aa382c8b70e092a6e43681f5058121ce2e380b282df21cc0b74a998e521b8224cc5d509aa126453f4a7b85160d2c1e54a77830e02ca527c2952105293639487049497165c23943818d7640d20b7c38102de085406b81fd03b20b2c1d28aed07b128a6872821703b228a40eb4a498a0629da523caed00810bee17d81da948b1aec7d14a3f8d76403a3bcc295208e42ec35140b58ef202d251ec61d0aaa1c2a51cc29d018928de3198e96946b18cc7f74a1d84c22872519c52b1e6528be26c84d10c3128ae5a7909916560f9a512c4c52141224e14f88928f8308143e04893854a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x268c01a803307fd266e0db823d04ca01fc64f89ed06eb18dc1ba498d837606dc4f1895300fe2b224b8c1bb036a06dc14989e31446254c56480bb00fe2b2c642496d822a345a4aacd510226332a079c2af01e5253e42088472092251e3c58cd29283351c389c713221124ce6428c55052603a44a949278c6a1a4a04ac1bb036e258404a80ac8243273c4c6812113ad175e0dd81b90bad202e0dd81b7101627d44b6807f15ad24663188adc921f128c18248a3899230ca44bc44b112d1efe65b8d991aa218140dd861707a60f040dc82b509c613244a789a5006a2b121f7c1b503720fba3bdcc390226317233fc1bb036a19fc3bd87bf010a248c05f893a8f7f06ec0da81b7122602fc487477b836a06dc04180bb010226e233fc6e7010219fa373c1bb036e250404289188b3f1aec580459380de05ca07bc4c701ed13e614c860a883713142c94327864e1efc6c141f9842e190c0fc41eb83d635421f7c31d02650c9e3df8d8d0876313a07bc59f01ee106c1308605037606d430b83d30782136c15780e109f20a1437383ef000e06d40dc8133026a0bfc29f83268e833064389d04b198913e60dd81b50c0a185c26d83d307820abc0708caf194e32cc65184f9052a1a1c4b843ef8c0a185c26d8d4b07de34fa373c6050c2e136c6b483ef1b291a1e0da81b920ce412420681e70a7e2cd233fc1b5036e278405c89bc8baf007c02e459f81ee106c30283cf037606dc1e4861707a60f040dc84db055e2c9414285d71ada44846b48ca718fa13e414e89e1129e03a40408c490b3e0b0c0088b128baf106c14286050c2e03dc26d8b2507a60f0415782610bae0fbe1f783d307820abc0dd81b709f219fc6518c69052a2784040894e8cff0f4c1e082af037606dc0dc8419048627844d2894f0fea0204833904918f232140f186e715f5175e302861709b606dc0dc8d951a9632cc264829d13c2269408c8cda87df0fbc42a8cae8b3f0f4c1e082af0c0a185c26d83cf03760f240dc8d6d224235a465384f9053a0b0c00f89a5129e00d4624423f95ea251c05d8a1a81ef08fc07b806f0acf18141e4860d0782167c50f40f781ee175211fc0f7005a0f4c1e082af037606d406d85d481ef181430b80b709c21fe420c86050c2e02dc27083d307820abc13081b5037200b409982ff0ace04d429f82e50696092407b823f218e352c2c88d50847f1f8c3f2906103ea08fc1608d7e8acf0bfc20c841b04c206ec0dc81cf038e016c2b382430fea1fec824909905be431c0498d4b0afe226220cc3cf07920f4c1e085d6882b06d40dc8415083204d22b3c6050c2e02dc27083d307820abc1e783c91ada312489084c5053a159a2ebc299053a44822b3c1bb037226944a7803314bd03de0dd81b5114603da27cc4bf098a32ba20dc249083511e6389824288370f4c1e4892705110926302860d0b3906c61e483d30bad029e053847900f20f7c30b8605037606d40dc81b109f2024c4098249003e04d4079868709c6106c3c244f98ace06c4053847908ee15fc26382610d0e13e44aa83c107920f4c1e7912300f22c7c64b82b507960a741a583f119ca18fc5e78cea8b47132420644f98222169427c4567814e09d466481110acd13e666381131a1106c60538479036211dc27c45678b4a33ba27cc5a50c0a2f7a23cc0a707c2185c30685a28363029c13c81b0849f1afc0b141b1814e024c12782750d0e06c401281b110260f7c314841f8c0a185c20f84e283630f8400d8b6a814f0f840da81b70792185c30683c1012a12dc053847708f224ca053c0a707920f4c04a86890d0e19fc306861707c212dc14481b114de000c0e783e1157d06c605381bb036a13e400180dd07a60f2404a828903922bc4342867f0c1a185c1f084b7091e184c0d883990ace1dec324864708d21efc2dc8cbf197632bc66186b513a906c61e983c9012a0a24306861707c212dc1ef867f2376029c0dd81b509f2000c06e83c102b60f241e980950c1a185c1f084b70512072457886850d1209842478613079e1dec234873b03621efc3a08645142211044cd8cba942331246228c63138f1adc02c499b88822ffc6db87a10d991dee30983cf0c2e317a2eacc97022632da27cc0a70c1a185c1f0809514de12da0d8c3cf07a608dc2ea81b0814f00ac053439987be46ea053c0a7012a183430b83e1096e0f245788007036a06dc1e084f907321dec23b893381261e4e0b983608ef70f84309861708d200942eac3c102b616e46518cbb040e30ca2dcc1bb036a1e4a1ccc0a715e20e6227cc3d3012a0f3c0538af1046e183430b83e1096e1a243428b0f0c261cec23483c109f20f3c1e9823707c2184c30b8469078217543df82af036113e60ad81b1073300b43df43358c8a18a20d8c1bb036a06dc0dc8a8b133628444e38a8f151a24cc52d877b05920cd42dc837709f20e640d881b30ba2176454484771509029e04a860d0c2e0f8425b83c907a619fc344868515e22c3c1ef828904c2184c65881c7237e0f843068617096e0f7c6588217040246ec0038617091e18140dd81b507a60f0432082af05ca0b8c1a582ff01e6138c05381e50fce1f8c5a7906107ce091458440a79a8e31140538ca29963184c1e786172376317e320863f08ca41a2587c3d307920a241f086130c1a14d411a4af1812a183430b83e1096e) (ReplayFast.packedGroup 6 0x2734040871c817f099430281bb036a185c0dc80e902622ffc5fa8923120a24bc05f8293091e1b9c6ab803909ba112c4054151826e03cc1e781bb07a606e400f80130bae016c22f84c70461050609b80f3007603dc0dd83d3078235b46598d2b098e09941568d4b052604c41f88c591b4e004c22f85d6826f01f4079803b01ee00cc049834b0376185c30683d3078212dc26382ad026e050411e84b902f605446b68d4b18b2054c6954151892a05420bdc1bb1aca350c6278d2302a70a4c098415187a60f3c11781bb02a2346c6208d1f052603a44a64151879e06ec1e483d3078205448908c49040603a449a415184ca446a0a0c3d3079e08bc306861700fa12dc07b8c33193e328c6538cb319560994101849514ad04de1e983c1098e0ab43068617007601f425b80f301ee00cc049834b037606d40db8137193e329c6598cab04ca05fc24a8c8f127e2b0c336911b000605cc0a0413780760f4c1e084c7055a183430b807d096e03dc30284e1047903ce263803b01ee00cc04981b5037203cc635801106e903ce0da81b7006604dc0b980f2826f00ec07b803301260f3c0da83d30372000c003813305be076c0e98631046d03ce01d8566812b130414991090d0e1fd201dc03301260f241e0803b00ee0d82042c203040e34da01dc03301260f041e481b5036e1e4a019c1bb036a0f4c1e084c7049200cc03980f28067131c0da81b9006614fc09b8135063a00b401d8d511abe15146a3403b837206d4019853f026a007c0168137063a0bfc263803b012a02146bf85451ad102566618545195d02160dc81b50a7e04d40168007026e0c7417f84c7036e02140b8834b128215140898cea810b06e40da853f026a00b409b831d12da151408a8cfe807735cc65b8c5d05261efa019c3d30782131c15686130c0a0f3c0dd81b5036e0f2430681b9006600040f983ef0266155c17f808514d6004400785350512255401d8d73196e323466f8d3105260994563899d023e273201dc003079e0f241e983c1022600ec88e4085836a06e4019800102660bfc30983ef0492131c1e781bb036e0f2430683d3078202141b880150a6a07ac1e983cf045e000c1e082ad0ef6025401d8cdf1a62080c0a88293196d05460db81b914c2266408f89c4807706d40db83ff02e20d2c01d4085898e00cc00083ef12aa06d40dc813305fe000c0db8095010a30cc62e8293198a045461e8171069641b204ac0030afe06d40db8d7f1ae6045467b84f502e102160da803300060f4c1e084c7055a06dc042834b02e20ffc04a413181d2099449d4095879e06ec0da81b707920f4c1e08cb7191a343414980e91226054c4924085836a06e4000813307de0f3c0dd81b707920f4c1e08085196e323414980e9120e244c492894909e6256408c81510f76176c1cd87cf032d021617f803b82261c4c64b4033898e00cc4aa403584ca1dfa019c1b90c2618140da803305fe2c8c63581370aaa1754173834b006a312462a803b1146103201dc82d20c2442201ac4c7049206e43098605036a00cc17f8b2318d604dc2aa813302c20f4c1e082ad000e00d42ea81bb0c2e00ec6b48c85052603a40428131129502160dd83d307820ab40dc8907079e10b404a8039010a08dc498403b806617542d182ff0372184c30281b5164609241e983c1098e0ab40b081370aaa31ac0998007006a1b940dd883321e6029c074803b085a025421d80851af20a4c0f18039120d029e645811318d900ee41687a710521e640dd81b701d200ec01e833103be030406189130bb20e5c0a881970f0e0c1a019c4c7049206d40dc8033063a05841f7893d18d617543098617014e04c623284670cde2d5a053c3d307820ab40988095014e0ff423b8419037606d411f40a7879e0f2419740858c7e18bc04283fc812b001c1ef8095064e107c24080a70c5104c60dd81b512ba2bcc05c8a2c814f0f3c1e4890d0c620bf204ac5b9064e18fc8e4808587be11ec893403587be184c0dd81b70c2e0dc40598961012a11940d8847708f6074465585b90c5218fc193403387a60f0426382ad04920f7c3098605037606d40db861703722c8c019806d06e202b400690d7012a11dc01681311aca350c6558c4f08ca21bc14985b9006a254a019c3d30782131c15680330baa09241e483d30cde0a243098605079e06ec0da81b7078206e404280a7026a2d6c2ab8399082a175c1ff8d73191a3174684829919be03a40bd891287ff044c08a8cc6814f19bc00384891042029c6c4811319a902160dc86130c0a06d4591824907be131c25c8483001a435c016813112aa0ffc5658293010a35ca1ffc1bb126635a2042cacb0526044c66840338372184c30281b516460f4c1e084c7055a09241ef81bb036e00cc6518c7907fe11dc241800d21ae04c462280e91236250c042897487ff0f7c26381bb036a08f423e800d21ae04c4622898d01d224ac4bc40338372184c30281b516460f4c1e084c7055a09241ef803316b6003423e848307fe32dc08a8c9a87ff08f4645811518e108f60dd81b5036e19fc445823d158601fc4ef423d817202f451d403387a60f0426382ad049206ec0da81b7005a007c0988033194e31f4624898d01d224ac48d894312f2021423b8974806706ec4b88caf18d230cc4c68033128608f4132896506ea327a019c1b91336)) (q (ReplayFast.packedGroup 6 0x24de2199106926b141c3474933967a24c6099854d029924be2fb89fd167924ae11281d6924b1afc35d903c8ee31adc35f901e8e770444799470d875a1c3432387710bce17bc128470d8e1a0eb42f58773155a1dbc2ff831b12f619ec86a873a8e8b282c206470d875a0a042f5c309193908861778040818f088406344b78bc612dc2d0826900e603642de8488896f178c8d2442b832241921b3c0730e89047e322842b0e1a17ac1d1877281eb03d41b3811e876315ec2bb860f0c0e0ec425b4857846e1874140885703b5248e01581f68f8f19c43e343d986f20f62490c5df09f608f239bc5790e6d246e2f284188f0718bc009878319d211fc2d9856b0b8617942b3823c879f18c41e79128922b0f7461149138c7a05ba488c5751671241e31f8a4c8e5f15442698424818f190c52e802107b6117c009832900be141c5bd80c7011e1cba482c2a303ed240e25a8328917b0eec1e382ac91470b9419b82e690f705e40b9837d13811f164b984c90f890346068887a9127242c63285df0952005c4878635065a0afc2b988af0479015e35a871100ad222e262849508e10cde19b83cb07a227e402047998c9216d2024c03f0092196a199c7a90185092e42f824b09f60cca3b1c68f0d261d8c3cc488994ce0c7c1d58c109017202c21991169017302c7ca435da302070a1abc07504ba096c1ae83571015221e21a8203235521be25f883488a7152c229853a909320c45a784090f7a0f9a41fc433107d1e5e52889d520ce1e5a29ec7ad01e21f9c365853c907f1104712479b8532418a05ec79b20ce10ec05e840890170a7c11b46cf808a1b3a2b0c4330ac224e2403c61b087641ca3e9c1e3017b02f401e44878002001c24384a50972122c204861f21491f3e18c889a8f7f0b945b380408f770b3c532479985b61e4e19c82368f23007c5ad439980420e623c3c3bb078e0aca397c2cf02150e462008aab07f100ce01990d483330b6c330895e82471cbc11e411f8722066208ec11d133e047c567411d824604744d0417582e205d403b859c8ef715443c8473f970e28c239ec503047906e628381b881f303e4403471d9da20a647e9471b83fe2fc457682e70e2b0de41cf82368893190c01583190c5a0dbc2248628860f076c0ec82e103de22f418346f38d7e1bca241c6bf0905107e00c802f0c9207ec2da88f918a60e9420f46ed904218d4364823f121d104e20984fd08cd1b9e25f829521f11b5635e8bc1220d1b1e0ce81328d0f3c341038f18893b212c24e467f9bbe044c703466d840a3782333c5e918d5186625a84008c2f13ec057461398f606a2306c1151df918165198ff70a4a3cb22fcc9dd1ff117660ce81708baf3e742c88fa08bab0e9402045d18bbe1e420aac135027615dc0aa45b9804a067409a417f804a05fa2d2c26503890e1e1ab83868b4713145f784748b271aec3b48351052a17e210ec219043a08da2b3c4fb0a63115c1fe408d80460f7400780f704560234297c4550046017a279c6bf1489131e2b5855689071644850448185260fca23ed0f103c511ee17382e311fe0de411b4477840e2a02232c1131e1d00ce019873e889300cc54f441f8066291a20cc03312b510560198bd487ff00cc42443ef80662ef21ecc03312290f4e0198c94879f00cc57e43c980662cda1e0c03314510e6e0198ad084e700cc13943998066224a1cbc033145d09fe019827e86eb00cc29742c580660b1213dc03304f50a06019828086e700cc363437180662dc21b7c03315450cce019873c865f00cc444432780661c6a183c033110d0636019818c853700cc4f4429180661b52144c0330e2901060198040832700cc0c9424980660cca11fc0330fa508f60198618846f00cc1ec41f38a4220fa0e9c49f03a607ae001848883a7111c24f848907fa001c85e41d1894618d40038001104244ec1fe41bf8066128c31a82bf07f2000c2258449088e1bf436486190b7e1a2c0ddc69305ae257a0dcc0a10a6106de00c8c5311f218c41f691410d0a199c335863f0aea1b5c1a18736836b09f416d8c528363200483084c905322e7412186a715c506ae03986fc834701bc0d19196832f0c74554417f833a2cf40bdc13502ab0cec0a641538c7a1bb20a8c6350946208400183fc8283004c094413f897e2e1209bc4a30cde1a2a098d099231103de0088c8681e71f744dd40cb8c5619a205fc265014f436c60c409586961dfa049c27518b502163228ad88103457c0f2403380661694040403b8406070a01cd0ef03cd00ce01d80330c2618140da861700721d0c2b340398072029a040c3cf07920f4c1e083ff1a1a044466f4039806600ec01c8567036a06dc2c94039807603cc07b803301260d2c1e781b5036e0f4c1e081b902a200e46198c9f194e131c13282ad045e328c12282030fe6296450789c3132e295485b85d102ba16b4148811906de06fa01cc15101e600ec07b8033079e06ec0da81ab036e0f241e983c10372131c156822f007230948908c491a3e080c07489371222240c4908931125e16b41b981550ba20ae414d80cb032e04fc666403987a603cc1e78151098e08bc1e082ad028204dc01d80f70066024c1a581bb0372020468d8c41012a0a4c0748d271262241c01c80850896252a040c1bb036a06dc13282450ff61fcc3d090b7017e3114149893b1426) (q (ReplayFast.packedGroup 6 0x3ce34d863506ee3a1c36586330c9a10840de861d157e08cc736843d030503c6078865b05fe21e407982e2887b18d42928e48830700b4388864d13ca1c04534854b154214cc2d486090b86171c2e284691526272455d8a8d030613bc24e87c886ef1b2c31a86330d36193421081bd0c3a148455f802d046614f43888a810efa30bc38089e514d2152c55085330b5218242e185bb0b8e17142348a93155e272455d8a8d03060ddc21e843f0f9222944258587093527962148a270e662a74550453d8a7a39da365c69b0d9628dc74c8abf1ce2393c2958700932f15442ef915892bb219c54190b721e6265a3bece6d1b860824540453d9d0e3a6c6e584410a7a1df22c4c31d0b11143e10282932199108655f84211ce213c60898e4488431a6c210820509e218cc746850f03c91f961a980710f8e08da287c2050fbe42dc0528e4a89e31a6c210850f09e21b2e31a8e8089e31a6c210895d05d213c42a286ca89e31c0c4ae82e9120a1f940fa84f10d9718d40b08e868a1f1c0c3ef8817216e1f9c5a790f3040a18cc2198b3b03860fa432d86cb1d2e143c541469b8c562b2a210c69b13ca280c31584210c5645c2210c6b705fe0b9c1a58aad084239f450381df20c52b2e5688aca8d371a6c73786330c6a39d473686b70eda1484738469b85fe081456e8aed15de1a6c3eb809903852bbe5568e590222392a576c2ff05c6081417481c30fae412434d884d1cf12b8e35b88668d3741240f1885d20ce10cc204869b0cb12b7648286b705fe081451ec2e305d2058c0e14589927a162451e49058c6618d474240a98c7e02a210cc21912092ae62648ab915a52b5e26084e495a3044c7284acf8c42187c30e862b2376399a565c62b1d292b2601b80c2928b09944a24ac78fb61f9c3e54ac3801e2a12503d0f30fba265a501ca070226280a55fc02b06322aaa556c61f00ea25a41904aab8c3a2552551c02501c92a7e19f87149537014c63547b781421eda54cc34102992a3e19c8825867e0b8a29ec2e9104a14f2545c6bb150506e60dc80e086770cec1a082e29513433c6624a8587be471a2a0c54100de01a471a4a75898a0a6487c4a6f8a8a3c6a532c7f70ae6298626b823c94bf081c09745f586a2200c2fa875294bb416406149fd868a2bba4fdc7dd16291b8e4fd87728dbb1b744fe8ecc8dbb0a645c640a98e52241c38583a9015115d636e86e30aea46da4d8c711136213c23dac29d0f691c6e438831b0e35296e0168bd30275296671e82651d91295e16582cf0315236e19188da8b6b085c2da4a55805e1924009891b82ca1134526891b084d29361968cfc916f08240e146f78c5a22da1fbc6b50ded048621983f6823b047409041a38c02068a4b3c31b12cd286e50d8b289373004c4dc42d3867e0b4a4cdc3df1335033e2f680ce920b009c48249138026244a397c02d0e5d291e0088c2a837f19bc0df41378c6a04da0dac0190369285e3388a16948b005c5c74a3b8022312a519c353171505be008816e924318b454c48e18b7a24822f7c5bf11c10ebe2f783ae945f1aec54d46db8e5218b436d83851531179e38585e70e0d28b625a82851436038a514c29f0f8d288e541878b12e5287e53a897a9437054c00c82bf07da2a440cc8690871b19041c64a1385620b3c3f082b494230eac1d28132926b13fc34745498bca08f42a484da8a1b143449a4a0f8ae204ca505c2951e5927f614a8ed293eb044c71649ed8a422d324f4c5770271278e7e581131e3527860898e5493bf0f1c15749d7840625e613289788d0f3e042a28f828353433c381416d8bc60e840b681a88cdb0e7c02042d385a644fa2fdc5fb0cda1a1a4e7c2d70d65206e40d81328247048c35949cd8b7a177411e49c59e4a3ccc7a486e71ea1270e26484f8937b132483549bba0e61b324dcc45d02d615dc02e49a590e20c6c323871a864301d41af8b6d0f7e097208fc02d063a047c57b431186420c4411b49a385e20bd411b49a1801e2d923a8c6bb0ea1267e2518635121e15cc200499d95a60a645f687f48f2f10cc3cb499b80da00540ac919b0d31063631b8819031a063a4ccc49503e51d6e178875a8d3b10ec34e86cc904f0d7c451481f904e1f7440f9049132f07944c6c0d30385262e149907f183125ee017864903f50f0601583c0836f08ac22f81b692f304bc82590d28e8b1d145a24567899213ac14e87e310021a8a1c6c44b0acd06c626480030cde243c251842d03620e324bac7490d4914563a686a487ef10241fb90670a291d8e31987628cdb080c1048f26819f0f741ef80cf09b9184e08a8f068c0b3c447dd45fb9bda19b46ef45af8c2604d21a4c57d06921ce2092c5af0abe17ec42581248bf318142fc900c92e300641e0496d8056225618c89548e030bac3808205131622524b2c84120ce33624b0c43310fd2576102835c92b7000400185df0bc60392117c7290c3e188c368866905b608ba4acc6bf10cd255638d82e283a713340e941ab835601cc1ba84cf10410e8e385870707462ab2411c6b5008a1c02056c0ad104602ba44bc019112d254e30e86e0929b13f428580dc8acf18bc21484270ace18bc48d473f8e7e171c4a4494b988e35c24a4c73f16de0ede1be83b69287080447c4941804a06b249fc4c10905034628080d08e270b8c172834b05fe1c4a49dc0271665) (ReplayFast.packedGroup 6 0x341c0148a2b092229448e8887d20921da414a80590dea1a84831826303c12ce614a8b3896772cec7bc4b4d85c60b9c5a1c37906c20ef417e4b3f852a12fc305426384c60d3c1634b3b85ce0d2c7c184f320ad2ce60f384bf11692cde75c8df916be396259acb951ef1290682b8f809313081440f8938922f10b45bf474785c60b9c04ac2e90129032606482e28e1b432478346db9482418a334c2031085153e099898902710dbe44d870d0e8d0c4621d86d48497092c1f6428785022fe210fc02b06dd086e32387070bce0a1c0be41238e5218bc323802f1b36048c5c9821f0a9e086c18883750db5048e0178cf91b36179422586490c7225ec59f866905a213fc091837509620fe2188c647062208dc48b889a93a32a0c43389ad0fba205c28f89d103852cce0e182e912412cb63238bba96471a9c347457585ca0b8c2ba834b0eb21d4a2e7c97b0f320a2c17f860b145e12e42e74a4d8a8a2fea4e4c9a305c91f965918f9a8cc30d2c57b409390ee024c13a866110d50dae0098645089a008c1b54429802601840a482ec8133080c54188430fba0bfc04c88b686d710a4526854f08310b7631f83db0e5224341178c99077a0ce42f387730e0d047e31f83a30e520b7206ac555023d023e00f863d0026113468c847f05da152c4dc85771392023c16a813501aa0daa396c02d071917ce00c80328307060c12f452f858a0d643f242dd8e5a0bf2064c2e921910236008822b0b6602342f9852f01920b724f6c54513d908c619c8230927b0044019457d8c8a1554016893d144e15f43854b2585ee0582228c4510ded2c8e0898f02963f080c5288867209242dc0f2c1e5162b034c01d4b138bd60c6443a869705cd2c3e8bd898e8d2f085401086970cda07da584c64312d92c0617f8a2e87730ee43d6495d840a257257ec31921a918b631689148fdf0f743f74afb8a42208a57ac3df1659116622e845895e700844d24af1983a3db2577c4bf052a2b721f9cab907e61cae29f819104a105b61e8816d1025198e39584610cc52bb625f861488d309942344125880a049428e4add887644343774acf8636191c565c02b12a92aee13a8b42954309944c54a93873e0aba221c1131df9041e083844306d62722493d14d0441107620e90a682eb01dc41086fd01b205d2223c66f124d074e22384cd03a6281c5494a9d8d262a7434841bb8376315a4efc39f13be0d82056c06d0159142627f850902a12a763158868871318d433781370d920e243474a8d8c6a2a32549c61f07f92a363378bcc94c3133c530491387da2d7448989710ae6119a51ec68f0d160e261c4815e946f28dc14e82991fa128de76782951dad281e00080030912188c2134a019712054240ec71d053a20724f2c01700da1bb24f0c5fd0bfe14da0bdc17b02751b7e01286de939b00a421249c9804610924d8c7691ded25961a88f9291fb172c47e441d800232e2030c01f00c1105e0368017001a107420b83c30c3e29124a3c017150924ae00a8a84920b304c11b46af8c12183c29b844722820fe400084fb19f9116622c823c8abb19bc03b839b09110ffe33784a7094227341ff42d98c5619043578c7e821f043c16c855d079a414227ec66f037e128c0e983ef0d921214001840f121d07ae1fc840109fa07aa457c4ab08b2004c18245ab946201bc2fb80dd059e16aa2deca7f0b7a0d9a452c53f1551227624786f290ef09d4594426b8a5609aa425c96523111f260ce806f16de05c4170838315a91df687989468e7b1f9c37747378e763e0a38cc1111eb91c5e5e589908e03044479f46cb894e128411e469b9e7e18460888f8c8c1b37ec0888dea8b8f045472145c3822a16a60898efe8b133fdc2c3c1131e5915be089860c8ac7044c785453d8a562eda24ec4a7093914ee0898f088a6725f40e14525925608da24ec06522b2154439e449b85261bba234c295209a434a21fc211042608da21ec2650fba2ea21b7c31906dd1086219884887ef01cc251899f0d92100445781ab0a6d0dde2b1833d0e6e10a2176d141194a0ff2154c359046d0a8680a81131e75060e15082a900821c545a1404b809618420bbc16322a903c614f8353046d01162f280dc807f00fc31986210c3e18748dd8e6502ee01140788e630a8a39ac18e8af702c21c2c1bc834305f903c601f86210c3a187c8dd8acf140205dc0c180f11cca1ae41fa4183885a110421480231b81011601f86210c3a187c8dd8183008a398a0c1c03f140203c4310861d0c3e46ec7328521169a2b3a0bbc03f140203c4310861d0c3e46ec7328521159e14fc0bb8b4d1cc505de29f804481f315bc3834045807e03c4310861d0c3e46ec73286b90c6618ac2c48e6b008a00fc56780f11402188430e861f237639945bb82e905c60bfc1fb40f392c22d3c36240f1807e18cc310861f0c3a46ec734403f807e18cc34d864d0b12108201fc69b007e08143658113157e391201fc6cb0d36108401f80f113c21ae4011861d08a603e429080f3169e214458b8115022610b429d84270a7e1474721839b0b22393207ccabf0c6a39b472485250e0103ce30e87db10ee22740e180d3136103c636586330226394a01fc6cb0c661a6c07989051d36372435e8441157e39d407887190e2e00fc17f8a3c807f11043d6817706ba1f9c3ef836d0f3a2c1417680f9007d)))) (q (q (ReplayFast.packedGroup 6 0x1431f81170fca00143208059024e2cfc3f241279f061a1c35e8cec80b31f94002861d0c46190c31f8641024e14ec7c086411f261af41ca80591bf209944818e58824f3d8c7b28f711eda3da42a284bf052a212c66c8ba3091e20b4353868f20c2049a29dc7e5000a190431f864309e6227430d883111ea1c6c29d918d0ac523d67cc87b11f2522ce7b88f6d09ca3da244ecf8f1f121dce2728f8c8e373df432fc4e51ef1187e5e0918c8bc32d7c72d44698efa2a0a1ccc26500b10d1e23482650b01086e1ed831b0bc2008455581ff03fa29b410d82a50732095432f82e1068e259c2ff87728bc30c6c38d82e305ce08cc0038001068617841ac80f1123a0cbc30f91410802140c2bc8466847327f411c487980560f9418c81ff103f0a9407882e68ff320c484c8aea8fdb1ca410d474d898a120a28aca830f16294443e829915a6289426285148e1b01ac5e146d7898226aa2acca8320c61f741a58bfd0385116629f8b00800b25b4002436d916611d20f9c00b0fda1f1a07cc4bf0905001659a874d03e600141b684590c6a03e212bcbe105f903e600983db0c52095c0b08af701f20de4654445983e60db422c800484af2bdc12b90d688b30f6c56c86390026058457b855905ea1b5c654840122822fdc258855308b10db6386874d183a30041b686bf01311c360f987f90e19203e35b8b1e8e1b1c343f247f981aa00123e8c02907191e16038907885bb1e0c22582dc8e9b047c002470d828614ea119c3a305cd047e0b08af7063a0de408f41f383e608cc0028c1d12b242dc089816105d21c320f9c23303e616a2382c7290e091cce2e6836083e708cc0f980048e4b164437547058ff2155438241f38e6609a43f2862b0f0a1c943158671122a1afc2c8816103e6044c3758f0883e719c47cb852103e623d4247849515221a4c13c8e588e671f9406a86bf09062bdc1a584bf14811bae30d8b4f10a22c5c8508405049908ce1198f8c8927077c0e14491886a2c12119c0050dca1f9437582331eda341c6858f9f09263e4c24884290c6610cc102867115b2207c005893913f6123c24a88791cb6196413c8b228de342dc86444939f3e0f7404286f08467124c7c9823308521c96394855995ee0c741d144938c5619c448a449193aa1db45d686570922124c2ac84bd0a8d1bc6214895c8dd7001406a87e50a773e0c26f8f9288531adc7d040f982c20c7407c8bf687f7081442687df212a42dc1a588ad21910a3e25f8724846718ac25f8a510c2a06043e88e5a830321f44e94005966a001408bc5631f4501862168666800b045c13486bd15e200143f28429101e06043758a8b0b22294443690f323a2213c030801318020814379848f0a76044c02b8f01085a151460683fa80c308cc6fc8dff00c237f42a282050de20a3a375c6bd0062080c119874c83032bc421487e5000a045c40786eb15161f740c0844d0046199a375caf108521f94002811704d2203c35e8031040608cc54585910cd21f7417f81c305d200b4170866706961ccc5b086eb155d1d3654585910cd21f7417f874d0385203e40783950b220db400986bd10da213c31c889d0a8a26ec61d851c913b25747ca480f8c7214f41ca836c8cef22741944429800a045c57887e5072a044c3798ddd091e0ca21cac6bd163d0db60898ddc830337f46ff89b71bb9045e0028af1022e13cc4ae8f9e822f1f9435d891b03023e4c54587dd1f42186c84c8a5120ce18bc1ed81171bf6004c22f890315d610a472d8ebb04022f1c33b41179a16341c1018c310cd233c405281c3072a0c0415c836d022e203a0c0c91b0fca18bc1ed905f1f2629a46fd845f03020ca233bd1331f0506060c08677165d29a635d8b1e83031e147c18769052a04bc25f818092371aec3c18b1f1bf51d1e103884289cb12fc272414387b6050a2c0c2ff0e8d14f600980231235001600285a91f1a00160028563000a2e5400284f30fca14f42c0495782263c023d8c4f30b03044c780886d109e16442a286d50a3a0f8c379453d8a7a001427987e50b02044c4ac908707ba2c7c6ee80230cce10b458b87b115b23c223d8ca8b0f1643cc3d846678cce109a3d8c5910c3642645dc895d1f0a397466989a11d791d3617482e106962d84378c6eb0de22abc5348aa48e97125451545818fca13cc2c047038b66199e25c84828b03044c4ac90b7090612e42d98ddd162a19a229ecc1d0009019625c842d00c900160028fa289bf0a5425f81e109be1d2c3a786a50f6211d226fc4bf052a1b9c12387490b01078614a906321421d3426f40059ef207843f2800505fe3db4279853d03523e7a29eca8b21e6255c7c981e70516063c5768e5a819312e45514005800a3db40648f9e80c31c0c6fe400583c21f947b684f315161f7487989571f260014338861b213229448338ebb0982449430a89ab091e396c6fd8279031e01ac0078a13015d00163388071004a1f2c6fd853d000a0b9c2978147045a018409c8667156514f682f8b5f1f423c1429e8e5a92af2a2c87987dd0c5619c430d802d12ae28ac24784951cb609e40c787e10d1e1ac415a495787ba01c43e58dfb0b662d7c25c86151cb51fbe03589568a7b125429e46f5801e1fba064ca8b0fba0322131c495127107863f28b3b1ef20bfc7b68f8303c22ce47c941e185fe13cc5448ebb0c36) (q (ReplayFast.packedGroup 6 0x312e337807314c21b2c24444138002001c410899f0826243a624c4c9053a2b7253bcb4b1f6112ce00b8069096629da623c4b901ce1b7a622cb6f033a265c5b9444f889e249a620c11504bd0e360018007071930f65a28fca96e716742e0817095a72264262829916e62b4a3d2c7a50185306e24a8c1a9873099424a88549867044c7914c2f82263d5a21ec61d087930ae24a86f2984b0994511424584ca0912611c5910b4529f653e9099178d3046262820e981b0a4c3744c0b879a0aba600cb1f1b891c5e38b87ac8447088c8754bff8b921a3224cc66f09312fee1a8905697ef008c0088b5a8d171a3c345828302bd2456337862b12292fbe35d839897db19bc3144bd584ca2a0c3c5880297a700b45ad4bcb805a2daa5e3c7e70ff6293a5e1c6710641250e17489429473131451c4bbd8696415a55dc2930efa211a4bac77d1515211e2628847110a25d444c49d1891e2362104c20908822742515c49514552a3616d886a94af00641c64a4b892a292a046c3dd00460044046800c86df0c6c1b74927804a16aa183c5eb060d246e2ff891a85b3113c16c470589462a321c4c4a30711195617586548cc70f1c52b43f78c6a0fda214c6410e090b7635f84288247048c16e449f8c7e198a152c92705c907ae24f81ea81e30a94078404b8a16012a500c95f140117462ee85d082af005c0ab4aab8ce22aea223c4a3088d105e1ee8416810b0f7404245b58c8616d20e9c49f03a52a7e1668a9e819f140406741678b82059a183caab060d06c631a81b0864345e419083a516d92eee2cb86bb14492ea62cb8ba386a22f3a5cac64912d9268e14c85a28eef131427c443d887a2a0a2aac3dd146215543bb85b9009e15ec0bf438793460b8a051c19d070e05c40518ae6972701bc59b4b8fa0b6219c83090b712892476247891c971b123c1824b8b840a2f1a515ca2b0c352b861c38ae09713250439f4b878226379a5c2c2ff125d16ae0ce85aa96f714fc17f8b3c96ef044c6f1451794a24284833851708192dc60898f3c96cf412485b87ca967f275c6f3449385fe0b9c171834b05d2124c83149178402245a59dc29510952cde1ed90e2816713dc25a80b2965f378c0118f2e964737343c18ea68167115c05943f187e23bca58ac40309920ac415b88d4960f044c79a492987b624a256fcadf02f12c160898f2e95e3044c79c47078c7e1c1a563c1131e6129f626284708e0f1ca44838a7d0e0d057614989670f524264062815d08e92ae631f8b06956718d41fc418189920a740c04aa5852608145524aaf8d6a403a553c1111ea12a96389826705d24402551c26518692a2629185211ea92a1608a861494db18bc22d8a4494d300b45424a6590220e6a3cac7951841290613285808903191424c442b89922ae4215848093fb10d442449d38c8212624ddc2070785220614a8880936f081c70349678fce1fec669442188421f6a49cc2e91841247621683048e8310d44248ac68b0316043a0491b8046152c0a485ae91eb1ae480848b3885a45721e1c295219908fe00986ec83d317fc2d7415782ae18745538017094a0f0c11f81e882af01b430e8aa721be0f0c0ab8a649097212c610489d82223d62425c2e90ab5205614a8c308f63008c561479585d21c4a3b9c201178d1bbe00f8ac28c2b04447a4443798ca3a2a12fc25f086e03e43f245d7897e428212fc7e500b2001412f86150dca175c630864b0bc32eac5e745d7886e00143b9825f886e1f9402c800515e2097c3728645113a318435f8867216e2944824861b2132289475c86250c461ec403887cb1bf22cdc899801317723e2212fc1dd0c9613cc2eb889d0b22289475f802910ce42dc52890490c364264312862304be3e1c03887cb001a380400780131cbe2ee47c7425f94a241241028295178e1bbc12f45d789e630042c88bcf069608143ca82e688730a742d144378fca01640028f6d0bae12fc21b8f790c8e3e8c279876920b6200434f86a70c8e13cc82d9111041e123c62b875917561d4a21bc4031f3e077432582050dca12fc6858d0702c20ba40e187d70fb6419c84c8cd9081211d421b84390b06162c2a345d79f263db402c8f9f000a212c10287e50c8a3e8c54590f309d63aec01484f320b6444436690990fba1da4312861d102a01c458f800d1bf6178400981c31e0a3e3417482eb177215d42eb481589d63e0c58f88148c2b18547cc86491ef922767ca86451f4d21be7bd86491f29212e7bc86491f2520565e385e08f63081427586251f020a545e386ef166d1dce3248b948e3719b45ec45e19bf6178475d46f180b230047cf465f85162f6230fc28b02c721d440a8bd8814b058c05246158c8e19147ba425f9cbe26847004127887621ba08bc2670de21f7a02cc0050c8618fc32080591efa3dd432f87e480b3001431f80590fca045c31f86411166049c30a877309e6187c27986231166189412f8ebb00e2219c52890b720921f2c8718dfa84bf12fc30e829d168a2004441882d0fc642642758aeb0406004c6fd40418082097a30ac1270c7e13cc30d88310c4a12fc8c686151356396c3f78dfa824f190431f8f991f261ec40938f888d0f0a745a2456385e214ee18582e2830701c4297818305c90e5621a89ab160a20a2093c677072a37e202cc7e5000a190431f864300b23df432f8f7480b3) (ReplayFast.packedGroup 6 0x3f2c2d18077003e2d6c3778403085605f425c8af88e5701dc00f8b5b08060c645678fcb02fa168e4e18ec88b0711942d1846b188203142d18c970b0629d425f882f1112047c3954889905a044c5378cd88b47261c23284030b461816567811f15b9168e06283031e22100c08a81130b462b7477c86ef1e361d5c786854508560a5425c87448b470c6445086051ede10cc2d146058632007c2018b5b00ee05f478d89c31d3d05f60ce8045803e31ac5548149008e01142ab404d803e0c8c0be8b2d0c8e18145f8804d1112067415948338cde0eca302c323165a11d60268c6a860731b4181846b17ca1814181883308ea288464d8e06944320cc23a84bf086a26ac406882d092a1e9c83090e11936399464e8ec888eb11ac01589a508ea26765f08e0688eb12fc4d5882d21c2200423a85911d92106c7e54833897e3234417882d0fc633644d5853f1c062d0459e482fa0c2438423a857f16de0d2c12382950b223ec2302c0c50c09160e7d58fbb0b061b9e57b834b0dcd160e25f85828cff3d9c7dd4303860631f22d1cacf0daa3dc2181c303189113e631f83df0cde449a181c0c50806168c33f830309f22b744178e07103a26ac416811f100230f2417c1130eaf047c7868e9f1e36151464244f986062b3c17e872b1d9213e47e5472b8226048478c467f9f763b1435f84c9053203b457b865f86961e6a2d1c0c50806323456e872b012e047c25c84d70b06168c17f865f135619fa395c3df1462031400d465f905e20cc0fa90f3208a3ec41608fb28607132476486bf0605168e012819d226e2cf22c1cfab052a03b2215c025033a322436f82cf055e0d6c1d287c886073b246e78e9f086a31a204bc02507be28c40ce807719121b7c04b80fd152605c2076c0ed0e8a3efa0aacbc1135503b67dd85451f7d03160628fb7018a1192075c65f20c5031664381550eae2b245f280c51f622e4c76482991a5e34cc00984bf07c20f6c00f86f91cca288443d80c301d603b4181842b1f950c0e14c84bf133a168c6428b39069a160c2c58302818b2e4c7648299002600844d28fcb097e2afc43d80c50e561d12564cc9715923102569d06121c22b4a564c01307b628c453acac915ee0d2c53a86e78b221b9a564c113191d1d5e643815519321d5c5d9825f190e381c7d88aef1f8e2b2408f8fca95930a5425f8b39168a1d1417f8883110a14fc41887a921e62cf4204812f15923b223abc75717cb2ecc12f436d86a20db23abcabf159e00ac7038ba7191a399425f8ec90eae0a64074800317c932666438c991937044c64d4a7594ea3b0264ec06915a5326e6ef8f0d15de3c64272811f1e35326664b8c8694eb164453a4c97822632565678c8f89ca3c6a646c319033a2cf45f98ca0990f05546438fc28b3718fc2cd4c8ba232030a643c155130d2fee26482990e892f96061887b8f4e43b4416884115d51cfe1ed873f033a01bc43d894907f218244c2892697c338142728e08858315141604b0b80ee1b241c485990a1228044e783c70eca111a3b3c767161529b635b8bfa8eaf3f2c6438ec882ab31f40aa83db00ee1fa45f082fd8c860f94015831908921d5c0ff8bf10f0e0acc17e89e386b60b823abc02707ca0c640ce8eb51679055663e840308d62b7408f81548b370b9c243c72907450556201846b15ba18bc4f181550eae29b4522845712821aec4a384b3047a166c5e0848682ab278c636807702aa3c3478b82950a8a2f943a24155880611ac56e815502263ec20aac0771252321c317829509461b2437e88210226166425c8ec918961d140ce802508b614fc0aa83f8990f132414c8745168a15144418e650f5224a406180e91c0d3216264829d0e891a1e264868698ff13248c84b9d89922e725f0cbe118fb313c63dc11518392f8656789e317c20f7c03b87e90d9220842bf84b90cfe10ec204882d100244443b4869f0ea21a9c3ac813685af280416b83c702be111a63cc35f10312f865f08fc698db11947db4a9d98ca063c25482791539317625186c90dfa168430386090fee0e4262dcf1302263f02624c9871f8517be2f78a9c97bb01cc83c49a7a212412c4d34add8cc221644c34a77822a1f92215caf7063a0d2c215498782263c5242cc66118b62f7462d866120fa316c53b86611892317442c86bf20b6186c8308b4f1ece20f421989871df121660a08add0362216262ec6bf20b60f0c8308207107a37ca624ca7718b619846248c5d18da19cc03986bf18f1317635f8c5d00f219cc63cc7971ecd3126624801307be32b403c90d69893312435f8c7918f612e441a4c7b80e6208241ac43b1069312663c8c4910b131e608a8df298b729dc62d866098e3212430d4be182263c62499c161063a00940ce8be112652d660898b5898db3ed478784330d7e31a629189ac98c7465436f4c618ce62de45b682cb18bf320c15a4c5d9f6a3b0c264812098b73164413846498a714fc6294c598d7e2202629c31d16792b76494829515ba314c6e74add852a132456e81131bbd198653b8c4f1f823f0c7e386611d92132414e8c591f7610cc55b8ac510660bfc3be91791f6d316676484c9053a2b747038c5580ee24a2330cfc718aa3eec2198077104e3edc14a866f10921fec36682470cc23f2a62ac0770282381c62a88271f6d315614a8c5397ca2b72627cbb31ed9))) (q (ReplayFast.packedGroup 6 0xd445418b610f1615fc401826512163a2a0f6cb0503da2a147cc41ed9176255a096c12d008a07b438c8fa283db04b4405807312ea0edc8058ff7086619bc0f643b792ea202c09680c5008a1aec337807307be009c5289067087a2d7c4858c650afe12e45e78351076e3e3221ec76910ce421c82d9061087a0d444018bcf04ca15fc74a8e8112d6122a21ed05b2222219c7cf8f051cb63e3432a819b087a3e841748574825b25d44058045025a225408a8fa71f1e1db4785412d8a8a1af45289067025a45dc632412d95ca006c0228319025a2d322acc31903fe07f414582010ab125d6405804500e624c633789258c6a317244ac11509e5222608a8f98905f2a147c9480b8c86009c44a48098b2a0d442cf47bb8d7640ea3b6c5230ed91d5e45b8a510e3f1aec7184045804e26940398ae5063206740228c8c8cff1adc49246518d763a62026c04d0ecd101e304860f0a6d01462a28050876f202c4d584071bf505ce0ce806f16de0edc0b945d18bfa181c2ab817a88eb2c0c0f3409788ea313c23a85d11f8620247d880970f8619fc764829d098a03547e58439168a15fc3dd88828ba311d4328809688eb2ecc60e80970f8611d40ee867f18c2261c06a85910ba101963058065135919fe04b855100ea0d7c3e18827188917460898e9f08723c6a2a8c623064111d65a5809708570d7c53940978856313c2158fb70f86025c764882f1f6203544ba8fca812f10ac2a88fbb1f6e1f0c1ee802922ae11d404b8fc30eae17440078e65092a1c7c7db8fb1052a00a41ee87b3097219fa3d9c7b316891d5e35d871f8aaa3f2a2e8c4751f620a5457485d0812f025c3e145518856313c2158fb70f86154476482990e3e3f0c26280d50ead1c7e38f87c28aa310ac7db87c307ba00a40d6806f172611d47d88295012e06742aa88891f9605fc35d8551126215fc2ce85c118e6167a498cfb11f6e2ef45b7442b88ca20242158b4b02261afc2348e9e8e3f074c03b81d109fa06fc37e8cb90e3d10ae2158c7a917716545d1442b88ca1f0c2aa842b101222ec215859108d601bc3e1802910120f740ce8b4b052a044c78d859f06962dbc0b885d10b8219fc26c859c8ba30674037802916de05c42e8872691771f0c01481ad1726164423583dd00de0674444817f0aa22d2c14a81131e36167c1a58b7316dd22c617f834b0f91222630385ff1441013e2bd804f029910ae3e18809130e025e26a80970855216614c8c2288eb00bc1ee9157191a0c640ce84750f3120be3e1880d8c920c643e78c83235920265ca87c28fd3008456147c3818a316a16dc02f0c92287c16d8a788ecf191c013819d0646236c45889308eaf182c7e5473f8bbe1672393c5c10b391c7e1ba8b0a8cff28c42fb86df059e011c50882ae8c0b318c2fb45318d76175a256c495101907b642486cc824312b429840ed802e1c7a062c121018a03b418e917917c903b606280ed02423f0c25f8fcb0c0a30540f64605897e19c40d78b6c824303b432880c481db0314076811504be044c35f86050a2e0d7c57b8fc50a8a0482302c4bf1e2904861af8b0105cd03b607687270c0a045426480c50e7e048433f473f8e4e044c05b846b08061d5c56e467f904e22247b785450cfd181623584030c091c9e40480c5022604540518ef88e0f10d4638467f8e8a198614582a68b4719cc48582790952063c50980b0854f0f94321867300f2299c197904084ab079c38387670fc5094e5ef881281db03141298fbb01da3ee427285a31f7d03b612980c508d6100c12a8ec509920a9c7d58859053a193407689b316410a9e339802b134a03b41458b6d0cfd095612980c50cfe028e1ef807920f219cc1af80a316f1094e15386611f8612fc06284030e4e0adc764873f1f620a743e18fcb063a058457b9179182a09a458c825504a62a7c5ab8929152e26dc7e347c38d0e10e4441857f182a1eee3d48675032228e239fc3191e2e04448bc825e8e4f031420180710e4e2f92330c0c5054e19463398f1702220c847b642a7854e1eec06285a3863a45e462042a7854e1eec06286611252267439f882f0ca2168c7e28fb31d9639ac2c8829d0f4b03a43d288988e7f031433084030e7d198603886608e7f3104393c35f155a25040ce873f02e2170461342a78f761fa20f7c727054e1f0c2978bd9067e07ba3f4c113192a3c523ddc0c50ce611ac1ed84030f761fa456e862f11751fa656787bb822a100c23587bb15ba031433981131df21d5c1af872a8f77031408a88890a8a044c03c83db0fd219cc01587bb1df22e0c3a248898ce60c847b847bb8ce612e419088888ca3005c25a84f704f2063c3dd865094df181c2ff859c944316744a4494f90421bf41c4850909c50eee339807907760f1c15a837a911319cc03c8813091a2f7c2ff85e302f520be25f84c91d8d1cae03a8941033a2b82330c5a301f23f122d1c5450b4613946428fae8b4713947634583808e036a1b6c49513a90c0e3b486bb0b2e0db210cc027134903162c180c5189d04b6567831900e604a410c8045034a0e1a062c5831f6e03147dd83030b4611ac0968fb1052a19847648b150df239944a7888a8cc312fc417882d0fc633645bd9044825b0c6456788a11f963f1c35d84330c3614544188ec9025a335a2d1c5831f6e0c0c2018fc30e563ec43308295023e) (q (ReplayFast.packedGroup 6 0x3b8a0d8c6bd036204547698eb7171e38dc3f482fd1ba20c4477041b1822a209c75b4199959e08e403d81131e8a132408a85450e8a3bfc5fd828b1e5a0d7c1e5407b847207ac0cc8af300f5031e4018eba80f701ec77b80c704363b6401083db03623bb418186bb1d762c9c5c78e3c83633bdc009813713ca2d6c3ac8a591d7626c435d85f480f72bcc31a821b002600841ed81b1082601ec593831910ea0b9c174834b006a270c74c407b818e086c0d888af002600841ed840321ae01ec27b84b508ba118c18c895510ea0b9c5668a9106c2315c1df895e882728fc11fd147200d06c610d8013004208fc5ad81b10e6d086e00980c700420f6c2019173043619c431a88bb08263bdc60f85311dd9104e01083db002645cc20942a78d6e38ba0ccc1eb04720a9c0cc85cf1bae3bb476c8acf1dee1aec0938ef30c8615622e7cacf0b9e132414c89c31c6240d4355802b04be2e9c74c85e181d225aa2e7c4c9035d0fce14c84c914e60d2c1f94199854e0662224c6bb171d06be807802b063211240d791428893385c807869d20150a9e0f58239080619c415384490b9e10ac4d88eed097e100c15b825f04d2307c1d7cb6317b614fc1d782508b9f10ac2018671089218d420182a708270c6443a82e706b203c45ec8163067e1f5c3ed90b7065e419c84c841310cd112631a867111b6173a209c38100062baa078c319005603c2153cb57043503c607883410a9d07ae0f5823915e61124153841288932bcc153893f0d7e186c41881130dd90a9e00980c7094604dc15f8a9110e907ae56782a7047207ac22485e101f23bc22f0c5e1127e1d7c32181150d7e097c0158319174e07f43b98e928ebf24fc81b8e2b09921afc41a45e1927e4022224c3090827044c4e743098d7a07ee2a289bc83d70a9c0ccc3db0472100c0f586430c5e19bc251905f129e000c003830508021c140cc86b103fa07ec18982b283d70c2430e86230806104c2518137063221d45488ab303d60f963fe846686130f6c31a8bec854f0c24153829e86130a7c11c84030b9d086e323821a847308e45ca8edb159e3b9c77586bd06123b540158b8f1c72251c5d38ee517523ae2184ceeb1dce0c2477285910bc10c2603c8827054e24c2127d1131dbd08e611c8309049e0f943af901520463ffc063883305321aac12f8449205a0c6c4d288710fda001c17480b3136e3a2c3ec85a4889322cc20d8265110622142248e8a8ebf08e4184824f07ca1afc321874d0ab23ff238ccacf20590f96184864310f1093e567823907ca093c7ff902d086f0a6435d8a230c16099425c8436849f0f94184864300560c640ff8bf103fa0acc100839f05c20ba412781c28ab300ac2ac43e586120a9e18c82a707ca207a184cacf04721c64184901306af1d3480a43098e3208e4184835720463ffc3bb902c86af1afc541878b0e9a3ff414c8c250dd23a243d7825e86131c6411c8309204640b435d84c5144a182c633828b0ce22db2184c71906120f6c010801322e63102184c2390d7e1c6454187dd0e9a08ec8128e2317ea22dc08a826105d2097c598917506120d5a3a9c42b18cd1c6611c8719202a405c35f87531fea0a64612860b0ebe39fa3a9c82718111c663a9902d0d7e1c648028c2513ca3a3a3a9c5cf0ea63ffc35d8c2513ca3a2a3a9c6bf20b6444409b83190eb2128c31a87690ea21d4c2bf834b0d920b840018a9108011c6641386af822a255a2e7c67300f2304c4a7892514520d7c4e44239805e269411c44498f5242643c58c9c8473142411c8449101a173c215811500b1112622486ae847300bc4d2880d0a1208e414f85cfa032408435d85cf1506131451282010fba182c60b81c1051609845eb429f8856310211cc02f0c921f3c2158319157e0a7c2a7879914aa08e2284c80d052300bc324842b05220a6c26991a506322fcc40f4137826e142438c49cf9d52139475849b78f4e2b4a4d9c6a70da126763238643156e40ea376cf5118fe3d5a28cc0770dd9145e28c851692d709944b549918982145a4c3c1131b9924ee6eb87071dbd1986264893b08124064810843b0c16198480e4975a01e243480540bd817a1f5a4b5c4c9053229744b9493b899226aa0abc62302ad23d67178435203d03b61ed80ec91b70f7c89448bb80f208fa459c9732176106a44ac02b22c5186600b86350c3102ce00b806909ee12d4059845b18860afa448c20111651abe01786490c5e366c67c86af173120ce2628ee68f87408c3b6c1131e8d05f635b817c8ecf099472646eba2f6264207ec0fd03151b1635e86b9205d146e35e88f481d72a0c3ee8a7310ea0d2c17481c3040203aa236c6c50dd62d3c28b846d2121146628c851b21191c6622389cf026d15d60888fa086470d2c191443d8c4a25b2191cbcf201d08664c2873e8347177c0d1404583de2e5402241f189622aca022c027134a01120bec2eb033501360f88574808b0114026817d150a097a026c219009a0114191825f0e760114026832304be2a9c38c8303897e0c0a1dbc11500090c8e0228c41009b0114026817c82e72284818404d927601bc013819d0ece0c8c596804d11b6087454d855301ba136c4c284fb0b3a22440b9417d80de323418c817d175e25b20f6c0fb001e016a096c3df1065011601389a5008a04b43e181ed1ffe3e4c81686bb0ed2) (ReplayFast.packedGroup 6 0x1ff411f842500321cb406a867f0226138431e83db0c060c0c45489bb1d59180e08a89bb1e0d138600c863d07b622a408a861e884b044c35f80190c7a0f6c08a8f011462180a10dc023089a346417689e1043615ac27084248847190431e80190fa2112c44b90a705da278447784228ffb006401987fc906704447c947fd847e20cc3fe486f865e28c4417483581aa38c2419c67f01aa10f240fc6b71eb50b7608882dc86df25046eb423f803200cc1b7855d06de08fc406c56f0e6d200e0888f82847f0dbc00c83db029e08fc401849d127e3a8a401c113047f0dbc20e80190c7a0f6c11f8a311db10dbe1b783f30ffb006431e845c8ff3044472d47ed8ff2259a3f5ce3d022638ca3f4c7af17f11bb631b86ec819330fc06490a08fb3158c3d782868a770bbc29d46a3852a1a8a3e7c2f317611ebe0e68225176208da1b7c01906dd1dce18a813a8ebf123c40186d384c2286a146c28d0da6200a2ebc5970d6e175a3a9c495032909b61728a3306b209b411b8a8f0ea509b6136822517f11c5616887148eaf0bdc1ea475384ea2fe232fc23706b2197a392c4950d291c1607b8261138d1bb611b828104451b4e89a87548ab70bdc2ad46b38c6e1172355c1111efd1a761cf866082cf0d540b382370206219218bc3170cb103f6033801504f603f411b4661846e09ec111465f862a0b9a32cc35b05cd195e008879083bf08040ef844521d5187e6ee8a311b99181e4548eaa8c0722a475345f5803208e22aecac7200d0a2633784a3051112765188efc87371904408855d073612720cacae30a5606522e7c66f00ee173c24445078c0a141c36f43099eaa125418445cf8942181229ec4330a7915667998e17161e40322a1c0752315141643586b30a0a182463a89ca8a7b10d470c40c985160322259c59119210336259892b18ca033434c413182622f1a298c3dd0605058e26481628a4b18dc454450996a23e3227ed00711523bb2277c495007d13ae13d81d68967319434c8a63121510de21b8ab688e70a5425f8478866703a41498bc7098a0cca231c78b21e6293a22ed05b14a241848248a4e88af0a0429240938c7a024a21ec6b7205510de87384ea87e71afc1f9442b8a86196220ec6bf0d6e4032209c6b71d2d0fce35b9032878f1adc81c43af81aa19fa1bdc6b71de90dbe31e8bc7097e20c484c8471123a1022197c8a91dcd0c16255845706090c4618a82808613164423943038052455a17ec60702fd0a7e1ed8948852317ac1b742698c1212ca0f6c01d03d908e61ef8bdc843f19bc54e421b803a1b4a077c0ef01e107ee0228fb080f706f403d4045808a03c2092c4ef024907ae35f8724836318e429e41af837e13f42518705083a280409b83c7177d05ce26090a082c726ac0748c8a81e301ec04b40eb8aa2050a03dc0eb01e201ec7768163159e3bdc25f8a8b0436182a0b1c07b01e20c640158ee70c92255203dcacf01d603c40b9816300f640d418c81af04be10ac807896d18720a643128643133a08e474c884710ea40ec83386f90fba0ba43ab41af827e165c42085d720ce2c2455b87ba82e7058c07880eb00f605cc26081b106321b944e181ae8363058c03d80eb01e205cc2158bbb04bd05ce3728381063213240aa865702e638a20ccc0d52069058e078816303d625b20b1c0f101d6058c5ca86bb0eee28943a98ffe82c72e5481140f182c603c40cc84e5159e1faa0ccc16301e201ec07586bf159e3bc414f8ed7171e04543668e3b04be20c45268dd5087a1be20b1c0f101d6058c0fd859106322b3c3018eea82c72e5477240f181e203e40b183f301e31d3407880eb036200bc4d28c2e81e30c24078416381d6058c56340f18d7a066407841fb82c620320d8cacf204d03c6075896d0c9203c43a68ffc81e31af42a880f082c70a7c075c16301d606c45678ef6836303ac0b185091dce01ec0d88ed907c200ac18c86bb171e38f403687e91276188c4aa416382c60fcc0fd80eb159e06c480741fb82c603ac03d86e509920c640d881af947e06bc32b88a1201506c6339882703f5058e07581630e3203ac0d8802f134a0a44807416381d6058c0d8843682c7058c413821e82c7058c10fc0eb101a3ffa0b1c6bb01e32a0c3ee831905ce21d4078816283d71924323902c81d707ac35f80ea843b0a2c36d41eb83d604540898ea3104e3a720fdc02b0632228c43a80f103f60cfc0fb41eb959e07ac08a8113043a28fc4de85451e71087641384f3137a151478541eb959e01ec10e85091dd61af40f5823b171e38e43f48dd31d4e148c08a89631d720bf477441eb843a14240f58eea843b142435f821d0632087c11cc65f05cd087e802842b1111087635f80eb0a1207ae0f58319043e21d417382f103f62c1210dc7dd0c3d07ee2158319005601e460980f1065e07da0f5c50900f6077418c811512da190c17182e903d6209c8018afb200107ae7cb8afb10dd06c611d880c83332eac3cd407b847201ec0d88edf0332100c15b8acf2042406426081eb0856086a0f5d0210ed240647c68c1704d20eba0d8c19900f608e40d881eb09ca3b720d8cacf047201ec0cc86bf03f6264480d419980f608e40cc8edf159e40840d8821b93863fda0d8c4c9204211ac03c8c130ce61b343058831051619845ec837b043a387a0ccc07b047206640d881eb959e))))) (q (q (q (ReplayFast.packedGroup 6 0x2340838b650226078475786bf002a1492083c0650192023404781130ee2077c0838f4083bf164400a807d07ba06f482d81df0de6120c83091111bca13a40118b271dfe0d4414686e8820f18c400a88a9020d077e61f8293020f2d94752406581920f74046810707e6077c544810f1eaa04543f280d51eae26b40328f530882208c6f482e900221c4c5188ea880cb3d5c320806483bf041c0ef808c820f032404681070226078472983090d7e1e220f0c6b90a4221b44d6884f085a1644241802d21b20932083c0c9011a023c3b8811307ba18dc08a8eff020e004451888a91d49041e06a8f450b2237940838f41102207844d18ea483c303547a2817f0a7e282c23a88b10b3d041e61f848305160a4c25c85f71d49032604681070191077e0478b70820f005435f86b28193023404780c907e6041c544810f1e8e26b408a8433086a18dc3f28f531bd2004445482c31d51043e089808c820f023c0468b710193032408980fd1856394a07ec5210b2232440f58e4a81931dc40898f3b0b2203247a080fd01ee098423940fd8b223cec7248de501fa3a9401281151dfe067421184e51e8903f614984c10f49032631b859120b62a0c49f848320c243cc75284b9022a3bfc03785f7033a0a2c06490cd03ce077c6f2408d820e023400a80fd103e07847ac8631002a22a408741e1a0b62a0c83090f303c23c145b280691d561bd424d8dea83c33034087cb651d5503f60478107011a043c0f080fc85b32d442ba41e18c6200541d7845c826320f46fd40fd87ba03f40118b2705ba15d4295801515062edc3c5848f0c6e0a14454864f107a3aea07ec3af01fa40e44dd8e2e81fb14ac07e896302222d447cf40fd802a0f740ee863702b2038c45490dd05e60bbc6eb83bf060603f2087cf3f02221422046c107011e043c8198f5b026215d480f8e97092a0f74046800101aa40f414a87b30972131485c844f1de902360468e2f0c620f7418183331de904c680f8e97092a06f44ff813100223d6c1ee8a7d1dea0c0c2ba4131a072407c71787170dd60bfc2be867e821f023c083810f20320fcc7a8852b026240c4320819900cb0a5403241319ea214ac1ee89631c52004431b84fd060629b43f2410f811e041c09886310c82043c0f08e4f103e28ac00080290c0d07861d7852b135a115c2168001217212e40f0410f811e3a0479f81070262023470f86110c6207741b6810f1dbe425c07484c501aa030c81087a91106106a087c001000619040ee829501aa4084408819d02fe14fc16c8475021e0bfc06d87c914b60d6c605436d811a387c31883dd06060ccc76f413187ba04c41b68e4f103e3d6424a86eb0d2a37ac7828011060618dc303436d8a560db400883af08af0f745db84ef092a22a471e830314da396a1b6c52b075e2edc24a8e9512c6371a098c3dd1e7e1dc480e8a830c6e43cc0888f8d14be387c00888a906063b7a083c08f020e0054098901920460fcc8198f510a562c3c4d68e29085a10cc818863104562dfc27e413182620db426f902a86db0db422b8631002a1adc22e445788ae005435b819515c6123c843847f12c218dc142864f065d11fe00a8637050a22a43278ef288af1adc221c52b135a20fc11f8e2c8437186c4188a8321e640540ee8e1f084a30fc3d6828b170a425a083c08f020e406481183f320663d442958b0f135a044471484330c6e1f940089031058613f2083c1070263137c7a44107843618c4047810700221c1480f902b1d2e12540984107811e041a211c63f063a206c1194107820e407c8158e9711ea12b2083c10706da1adc0ca8b0f08850db626f901485870b0c31887cf15ce0d6c22b42c38c620bbc11481d88437023c1b6821b0022108c0ee86b7020e180c1038c3f084a2b8c30d88430516421c41882ff08fe405449790968437023c1b682c304350db67a48e4f1e7e207c1b642c3893a407c8158e97207210cc24a857513aa0b0c2b0867f18a60dea24ec60315c6421c23f81110c6e12747c646039d2a1d4c80e449d8d6e2b8c454908708fe3b7c3e78ae706960d6c8c286ed04c226ba23fc19512c2110e24a8e8a8437023c21186b704363d247278f3f06db0db47ac421b811e108c08384250c6e086a212cae30222421c7c9898f1f19086e047821b084740ac81c8aef1c5d086e35b8107043608fe8148b0f2039086e10388a910860bfc10d86270f9e0b8c17382ef06b60a0411b8a8d03ad086e518886f161e3b7a083ce1f0ea6371a047c0190066023c2ae808f003218f41ed8425047e108c011844d1a320bb430789b90aee15ac08a821b05aa041c1818442884708fc212808f083a006431e83db0846044c6f18f350b22081c37990a1022a2a0c247849d0f3e43cc1fe8ea3085a1f4a11fc425011e08fc5824425811e08fc00c863d07b63ffc80684251c2e008c046836b089a11fc68c900b201e0bb4247851f1046183c4dc856b0d2a0ba410d8c2d020e0c0c7c144e196a2200a212c08f047e3ffc20e801907b60774211900b0e6e30fc181881c811f0064019808f0ffa10941ed801907e618f4089811511521f941818ea8884b023c3fe823f0ed9023e3fe823f003218f41ed842521ae023c270907b02263a9c35f88a889c30f6c00c90d7011e18f408986bf0b221bcc85088a9022a123c25c88af1d4e3c0449383fc884b) (ReplayFast.packedGroup 6 0x1c94727407f865a136a032cba1029a0ec4200404d9562131c8a04037818e24f406382f70c7600dc032866f0202042403f808100664354172839d02c228fc0268915022a1f647c0404d85fe013408987471e69013670d886d0ed20132040c1dd1c2e3ffc3168645201628fc3758c3f091e29fc40e407f82120194063803700fe435417f808115ea044c6f18f39149a10441604081a1aa0bdc17f81610a7a044c6f18f391e6a1514048407f8212031c17b80e3006e019433783df1c2e39ec21a810b0c9a2bd44ba8769006643541728563062a0bfc140876f17f208043b187af0cba020447e8adb00fe27da085c4352016081c01990d500060bfc4248abc821300dc06385f30b11031e0638037083a019408585f9021a004408481150f223bf2086c1131e5a378c4b189ad1e6a10d408a8f2f07363bf2085c1af0215042608980c6819b005431b899b019a1a640ac82850cde2d9408440c7806e40347998065018e3ffc0d785f91fee04447c18bf70736035470b900b08ee403a063c0371e661074032840302163fdc063855882170064144810f0191031e0088791100500de03280c7006e005453441098a1a0432063c065019a00de2ad803681070bf44a44037810600dc31b8011018d041e0088128819318f4251813708022f1450d4083806e01940648083020e1afc29c81dd0216055c1588295022a07ac0848def1e1230fc1cd8f5e82130a5435f852102c6415c1e1905b14a226b425c84cd069e0d3440090490d46194c08481e712a20c940d941eb852a379477f8c3f07363d020abc6bf09aa0a5408a815702c6173c78441638a4226b45db842d091e281a0abc0010006379477f8c3f0c0a06747a0894d2171042e35f8b7d022a2f4c2348e9c820f01940d780c882030f7c54340c98106032400c8001000600dc03286bf01fa040479d8f4f12ee0a545db860b0cde1ef2080c101022a041c7b08f090a8a0a545fd87451d5e12e42e741078d7e148482b8a51135a0d3c1a6887d23a210d42178c371be21da4028829507860b1c350410183ba3d1450588090a8a3bfc5fd84750e8a3a9417f84b9033a1f2464480dd0c0a0d6c08082ae81fb2ef457b40c98c6e00dc063c6bf08b9023e1fe914b0801020e08980378ab601940478037002a03341d7808316ca041a041c0cd0f6203341d782d9002a14ac82d906116a204c44b181111f3e18c44548b651d7500de03280370022031c0118b5b075e416c8308083019229b478240c980ca031c01b801100462d6c1d780fc810720f47d0403780ca031c01b8f5b103e37ac14a8a6d187e3c141cd8f58806f0194063808f07c214e41d78083019200dc2ba40c98aea14ac82d8a8320c204c44b181111f3e18c4231408387c214e45e980371c5e0a5461f839b207100de0ee852b032a416c4d6848f20c210b450384d5099a0ac414a8109219a254401b8dc70106090a063c065018e0044064881f0252041e2348eaa8193032432b80fd8022044409484691d750326008879105b9031e0478065018e032407e8f05020e0d44039906305263aaa07ec8330aea2c3c07e40c985ba207a063c065011e01dc083810b0c6e19bc06381572055031e032808f00ee041c085866f07c2031c3cb80c909f207ac71788f5207a086c77a829502c5086e2e784b908120a545a941eb8cde18dc0abc19520b6123c4008489091612e434586a70d45042e33f843d054e19bc27c89fd052a1cf41e34107903e37ac7a4866f0e0d03261f084432071031e74b8b0f1b8d023e032808f018e1ec400a80c91e7e2f4c30840c980da005431e90df03a6105c0ab84a5148a452c4158872818f023c0668064811f01940478011018e008c5ad80c9203e29b47c640c98046004431e81d3089a050468c82ed137215dc16a810a818f023c0088065018e3cfc40f863d07ee181a063c0c9011e184400880650c7a0b74337890f09460fdc216840114360cbc3ae8261090a12e4204882d20c2306406340c980ca195c047c0650192023c0d78f3e811f023c308863d00320b74454811116fa3aea047c077011e06bc3b88295187e0e6c80e40c980ca032479f8289020e043e03b81de8193032480a80190c7a10f403283df10dd0326032810f00ca077403b808f0512407c3b88e810436407427c902101923b7c84b80e909921a1c3d580c283c30d6c0cf8ade821f03f4087861103bf19bc31b801909460c141fb840113c21d7415e410f820e109480f41078c6e006448784a3133e119c2008609229503f60888dfa8193173c25c82950e8a2d1429f8885167a43cc5a0408f8512387a032c0650aba0324032808f05ee03f401990d505ca005400882ff073a041c7238de3092a1c5c08a8f350fb23bf2083c11301fb023c57f8065011e0bdc0648e7b092a041c28f8235192600cc00890d505ca385c17f833d073a0dfc38b80fc820f0194799808f05ee0324088803321aa0b947c1801105fe0c5418583551c2e0ee407ec23720160894143408f8192019404780fd020e3cdc08a8efd16a207ac79741078226023a07ec08f019201940898f3703c203f2047c065011e17e420e80c91e6640340838e7b050a043c2708ffe821f15644d680f70866402a083c7531e650326032808f0b1101962ad8064811b1c4c71e40658192019400a8b65011a0fcc08784691d51023603280150192)) (q (ReplayFast.packedGroup 6 0x3f413481131d5208a46f440fda0b641840898e4d01fa09941228243022a3aa41a5828b0fca01bc0ce8ae702e22dbc2fb81890e7d0a1e03f826d09be01fc1c0803707f6047c818426d94a24124822826990ce42dc249424d92661c7a05fc6bf103d027e35f82a680ff00dc062405980b201fc04f824d08d202fa126c05900fe027c05f822309f200dc04b86bf154a4072111c6bf0d76408205fc037012e08ec0ee8edb1dbe1afc05f8ee109f23b8c2a286dd0e8a12e463283991c6d02fe01b80971dbe1afc5c5861b1c6e20c463284b908121bbc4ca40a7a16e02ca04fc07f006e016404b809f017e029c28788930946088c194826d1d16275c7124223a052044c7a540a791261c4c55282e90446029c27c82650499088e35f9028817f00dc04b877d0e262214174866f094618d405382610d1e1a9c5ce409f817e027c01b8097171e2c7c44984a3065236f20d4d10f1de502fe04f8037012e219c5c790b70166224c71f40b3840a26340d4409f806e025c35f86bb06f63bdc14a889315ea29641f8407f80b201fc04f8b712031027e12784df06ad01fe02c807f006e025c3ea809f002e00dc04b80bf1e921afc2878f4b11ca12d448181150802379c780820300d202cc4c582610e261b642d840bf802e0f6c01b8097022620bc03486f91c4a09a4101898b134e09841a58635096a100404789810b61027e04f8f491c961afc551409f8e26044c17480bf1d1501fe02c807f08d2027a07ecc35127e1d9a04fc07f013e03f475583db006e025c58f8dcd022a088a07ec09f006e025c1ed8b1f0222044c07e409f806e025c5c787ea80ff0f6c01b80970d7e1adc04f801700fe1c4c14982e918420a1c55289f302221fb43f286f91c510a1e7a8881f0c721fb207ec36f0df23aea04fc6bf006e025c03f871305d2029c13284df1d2101fe35f84df1dd9016602c809f00fe405435f80fd07be0a541cc8e7f16be30c470e40fd80fe405411d81dd2026164407e9017004a0a542c9859f1f120d2c037819d16de176410c85c10dbe17dc2ce82cf0bba1dcc1574125804a2b34173813b167a06941b040fd80fe405435f80fc812718fc243407f824a0f7c03f8093050e2d7c35f828d8786080c82e42878d7e0e6435f8a8321e6416c4008e870a8a1b5414a8769052e0f0c426842d0d421c3c100892d1d05024e1ef90210d760a545f78e8116be30c470f407f824a0f7c11d8037050e058418e8af7004a0de403f811f01262d7c54c893319522012049c6bf01250a1e01b816105d2047c80e8205220221320d9c33b046d04961438b71050e0a3409281b30b221394743826508e50496143828d057a164403e84830de612f435f861b10a22c7c7108c4d18a2049436a42bd8d7e2e3c600428d850e2dc437382868127024c0898b8b1c910a1e26f9018845329444219067209208040f38b7f051610b43ba409f806e01647dd80371e2101fe2e686c706c1016603f823f128201640a0809f045209b68a98113167d08a635f8399028201cc0898dbf1caa080c2a2882109720a5423e409f8282027c0a08b8f00e63a646e38203104212e414a88b5025d027e32882650d7631dc7184059813e08a45c9803702261afc2e38b8b00b108a604f83db006e08a435f81131c962e2c08a82871e9508a604f83db045209b435f8b8b006e068c02cc11500b23c1a143c1a300b109b672684e51ca908a6089809f813e2e4c11d81dd04523d44782859706a22712114c03704ae1fe45c581110451095e08884f2813f0f6c0d1860d0406027c58f422980b23e7a04fc4f30ca209941a8809e834700940ce85d11292068c2ce407f80fe0504114823b02c20c7457b802504da0bd465483610b9a201454c40ff82c22bdc12b8b4281c31b241c484f905ad01fe114875b0c7208ec0b0831d15ee009413682f519520d8464185cd07422014124814d0aa6004c07f807f01c103fe00980ff00aa1062136cb93126508a611d8037045200dc12bc16115ee00940ce837904ad093635d8e8e847f00dc04b4229863a2d32112c01503d618ec13d82fb0cc1088e37c8e9c843718ec17c822903a9081e13d8223055d06ce25f829503661fd44208243143a11c20f5c227218906d61a281d481ef117c11580f70652007c3db9042836741248338409122e078a033c067137d06360898e8a82c739ec24a900681030204716415793f21e4a087c01509d5043606a8e8a82132abc80640e3822a3772040d03920763d6435a823e806f020417b803704da02043ab80368127044c7a04081806e09d433883730c6e02440408c0307a228cc04980e303aa0c9c1a283390a9d038e31b82ef0e2a21aa049ca3304ea300c31b80e306e1020601b810904ea19c4048818d0126020408a87e502263c24721810b8b222662040c0810fca396c78287531f41042631b867104ea004451d80f70a0a076a049c10902160454084810b006e09d43388091031a18dc1b981dd0b52006443b80930219042e01b82750ce20244085810f0d3600dc13a8671012218dc0c68373003221dc049c9b50126019417691410bfe15ac2d7410f83ba1c04086c6370ce209d443b815310d606d486e410b8c6e19c413a87e51d763e3450d8877091e21ac35387b4821300dc13a8637155614bc071c2ef03aa08a41ea40c78b861a6a048c35f13b102060888f511eb6) (q (ReplayFast.packedGroup 6 0x2d1a153c31313c50a5631b81d903b60a0c21f429380f20f2c3e382a8851b134c3bd4287822a05920dac1330276395c1a081b4845f0c3c11742798ae614d213bc31906aa0bcc170426d86820d140ec425583ca285451985eb1209007e1de801f0616051c09c896f0265093660188690d19012e03885bd09aa0d9c413848d0b4227342f1804b0d5908fe11f852f04ee0dc41e5423f98060b141e8423b822a37d2119cb771c2d08c66408c0e845f0c7c14042298c92087c022422387b21a5a10fc63702dd07ce6198fe883df3f4c0f3c1131e3907960f780f083a701147d44151a20e103421684b902a106fe35e86b91fe506c60888f74835f044c79541ad80321af435c80331fe506660098e10831f00fc7fd417d8d7640b201cc039147d059e7bc816582223c920aec1151ef904f60899038826300dc096cf1f02263f72095c1131fdd04368658fe4820b044c7f640fd904630ec02b40d18916294c24440b1923e122a056c671121a1ca40f986330c7e452440c8279031e1f8415a806706fa08dc1168ab903da118405640a78aaa097a04fc18f043e12a44858c650b7e02c42d180fb01a101fe0898de080b3074c0d786fd06ea06fa021c6bf014e256201fc23f007e03f402180590d7e11a403f86bf013e20543d88986813f1afc1cc87ea80ff1afc23483dd006e01fc04f8023164e310204fc6bf02262c7c6e6407f8d7e023403f8a8321e6027c71d8703109a38fa04fc11318363aa2046c6bf163d01fe6ea8c1b1b7901664408043047e03f402c807f0f62023203fc059008608fc07e83dd006e02340118b2704be0a5403f8aa50efa05942d984b902ba027a03fceed175201fa046c295011a1c4c1748c210d7620d2046c84b1bad0166021823f01fa016414a8403021a09940828581040a2454779407f81aa3bda02cc043007e08fc07e840300b2008c086826500fe0994134874b0b023bb202cc29500b2080c610810505d2023202cc0591b8e30e4714404398b203f4021823f1342220435d8b3b1069010e62c803f110203f411f812b0086099403f849880870a9c0218412825703f4014823f08060434132826900fe1d2c04fc6bb033101fe322864113e21eea021c645025900fe11f80fd007e010c03f809f00460f7459385c2813f01fc0d6828c80ff01fc35f801702260f0c01b81dd0e5a17ea021c03f047e03f409583990086027c0898e488257010c0d6809f813e1e0c09582650d7e2e2c61a910e8257027c3c186bf15a2143c3f5409f802605041ee8303006e3102021c09f0d7e0e64021409f8d7e2052021c1131b7d00fe07e823f07ba08ec0218023007e2c9c04f812b1f1a40741a882950b66115483184b90ee2088c4d987788257008c1ee8b27089a1e0c09589471f3e191441c90310f76274204fc02307ba00fc593807f1f1a20f43fa9049109901fe22684f6807f00fc7408295073209943b88223020a27c4100901d08aa2ae201fc4030f0600fc04f813d14823bca01fc0130f060f7401b81410606097c01f89f1113900fe132803f1d220dac5d48e98808703f411f817d052a01fc0218e1f0f2a3b7a021c295008604c410190cd03c643cc4498165089613da0b2cef3108e40c2098c01702cd010e00b82670fc6418455288b9008501fe201809f00fe05941018130813f08144bc809e82fb03f411f817d1c3e20540d6c0d5044505f607e8029047e06c40d6816582ca2054101803712f2104c1538123050d05966e38deb02ca38b40be83990402112c7178ab90e3d06c607e823f005206b41028165102a08142018979021905964bc8dc682571e0c01183dd164e00dc0ee81b102ca2d340958a6b0be2040c11841678e5a38b209ece810f063a52098ce8115423b7a04fce3d05260434866407f806e387c03f8e2d013e048c38f410d821a0a9a097c0fb180903f607e8880820b09945e840fd807208fc35f810501ce08ec35d902d02c22bdc41782e906961dfc01a82611d1619bc63284a90c66242c07e85df126a138a082c0e704761aec35f902d2046058457b882f05d20d2c3bf803504c23a2c07e8abb1dcd03f60348af706b60c742b18125126606742a9854d001e059c082874281cf1afc21e40df840610d409e407f9bae2a8c6e3403980fe00e413640a993d645aa02cc6bf1bad00f635f837a8073016403f80fd045200f401c40438dd23aea01cc12f00721f9c4b386bf0d763bdc14a81e704ce0bfc2cd8ef2807301b416180390dde044c0544039825e1bbc5a78dd70e3e2a9401c403d80b203f403f8229045e00f43ed87e703ca00f402140ad86821bda021c7fb07be2d7c0548113026100f6036823b03ba20c43ce8b4f0466080c21a89ab007a0f9c25c80e7091e010c056800101be0a2c4ef88ad184108ce1ef8b5f0152044c306422f87be2d7c11787db0fce09340f2c20303c908be1ef8b5f00da0b1a054c6bf1bd500e63ad803707be077471682950e52243431f8233045e0bfc216825500720f9c25c853f091e02a402142c7849a0b0e33789fc849b1afc126412f817e04bc33f811306f61bbc0b082931272027a097c0bf07be2d7c04f820309221f7c09742bd82223e92114c22900fd0a9e35f8650850f1afc74a42698ff61f6c4a24229868e08a435f8e4e845300dc089865107f6047c74a4189803608e207ec4df00fe0a1c35f8b1f08d2) (ReplayFast.packedGroup 6 0x40e1ec833681f725a40d940f580c226b2002c1bd08d600141ee8be90a463cac35f8ad90b223c743bb8bcf171e1e342a0834b1c8a2dbc2ec8997030e1672078d03d204238c45878f5c81df09844b940dd80520f7436f84270a1616aa06dc045050608a4324802f045e1e6410982c2819f26443c640c582262e4c6f040bb880e244a05cc06f0bb102d61ee83348157086c1ad87e90065028601b86b9013b00cc024409b891e1b4a03ec2610ce20242033c1b9180501761a587590ea9016e21986d480ab1b5c3c64053880611ac0d1400b80161fba024c12b1e51010600586f8803f1ca431f870b0752241a007c00b16bd0036007800d0017003c03e80310c420f6c00480ef003e06f401b800b044e09b44d781eb1326016c04e80a10a722fac1a188c9118e23b446888f70b6e15a408c804880171884313801f04e600dc07783db0016003c018809b00820894087827b0cc20564033822b03b60d8c45e83830e6a14e45f580ab11ae237c46988f700a60e3c15c80b5118d010604d86210c4e007c139803701de0f741ef80410f1a01540cf81a70756036c0a240558172017400f803701de026c020878d0c42189c139800907b60f741ef800f062a2aa454d8c6b141e075c02a8557014217f429a80c50206238c47583e311e102e604d8041156a0c54554405d803e00dc077809b00821e341ee83df00ba2aa41d282b707ba0f7c05c405d8136002400780bb029215b402e40bb956a007c01b80ef0f1a0f7400583df0aae177405d80cf025e02e608188d5118602e446640cf82f2301a05dc8f3119e02ec462404181f606940788aa9008215c46354067803e1884007827b0cc2019c0ed409b82b6037404d83df07ba056c06e8985097203ec05b86210c4e007c139803701de0f6c007807d0516033c0b780f1075a0e7c55485490326139c27d84ff16fe2114327822b029e2dbc130857f01ea06140c584331fb611e47e6418b9fc611e47e741859fd611e47ea40f591ce230447488dd11960b242ed80f482df1884313801f04e603bc10340dd8c42189c00f827301b9056e3108627003e09cc01b80ef07ba0f7c3c682b705620516081814511aa28dc49f83d682b3007c310800f04f62404330412f8c42189c00f827301de22f434e40db87ba002c1ef800f09ba182428084fb106d033e1ee800b07be0eac06780d90bda056c30b84dc81370f741ef82b701f62614004800b01b617b426d84fb0136211206ec0ef0012002c00780fb216203741d582af0dbe198a081c4c9098a3f8a062c2b107ba0f7c15b878d07b63f6c36e84c511a9017e0628fac808300241ee800b01ba2aa42f28556803f017c020801f061605bc17140418016189c08182e705ca0c54097804104b904be1ef862500be001408a815907be189402f81850009040e0ac83df0c4a017c0028103025e061601f873a8207002c007835906a608dc081826f031505be1a0833f03d905661ef862500be056400240678706019a0acc0ef050d04be1ef862500be0eda078c00900160e941d380da80bf04bc02f80ef07be07ca02fc0ef025e0f7408680f901de189c190805f01e204bc3c684c1028b0f741ef82b70e3a2352097c03f01e2189c19083dd07be04bc0a284c509923ff20a2c03f07ba0f7c76b84bf1da904be3138321007e03c41ee83df025e3b5c76a85171db104be078805f07ba0f7c15b829d11a9049e5828ffe81e3017c005812e815f3f747f284331fd9017e313832101de03c460580f10c4e0c84077800f00be0ab411b8355030a1efc033405f8c4e0c8407780090016003c16681030596016c02f80af10ca15ec2e582b10a0608f40d0848f085a0a2c313832101de0f741ef86df0972064c4708b3d032e2dbc17f834b024e05140f381cb186505161ee8ac5007e2c12093c101158a00fc7ff41018c163fc2078c3a50cb103be310862502de0112028c3dd006e227c708404986621e3c0a283b5041500f6078803d15fa12ba01ec0ef01e2014400c80490d82049c064803d1baa3bb4777843b159e1b54778403d80921b04093803d01de03e4080412781e20b5402841019bae049c77940ef81e2014451686370552035c07782a480a303c431b805100220b1c10a821f0552035c0ac827d01de215c111912c80a3093c3608049007a21b430d81f5169e014416b8dd680a303c458b842d10b610d433c82170e1e2cb40288dda809303c43ea864902021b0402487d504ea0b6c0788637148e06a447d81c90522092c0ed829511fe0b8411780f0852318dc4bd879903ae076437f85d484eb03c42da831b04e9072607880490faa1b043248637148e0b6c0d488fb052225ec50c81c90d221d941bf82e4852303c450b87870eca1a4413e81c905660c4c3cc424b98ea0b4c34841a9805e192417c88ef0bca17fc51340498faa03c420f8201049610b400c802f12e21b040648a2d007a18dc52381a90d8203c402b82911bb63bdc7208ef10856186c52886f30226120c354879d10ba125c261804885870f4c52d4275805e19240788637042e09d42da90e506ee0e9416142f99492217a16cc24b1122107a16bcb0f1d550b5600c83c0859f112c487409582c2025457b42c78b4e03c2162c23717360e1a052c6b701490a9610a8bd90cda0a92161c2b30d62199213ac217142a09d433883930cf60f640ea42a9842a)))) (q (q (ReplayFast.packedGroup 6 0x2c2076c67f10ce42dc8aa81c1040a0af2071c07d03ba0eec0698293077a09c413080dd003e0e1c17182e9038a1f7416e8a8281a709c403e81dd18bd02fe00d8bca8173219c5b38a50815b02b4089812a815b417470f40938e6219aa03ac4e304a5018603e80370f0a00940998147003500ee089801f8ce201f401d801f006e02fc19080708077007c05f803b022a209c783403b80fa00dc04b801f00761afc03c867320b6219c4368a51100242dc0fa906720921f2c4138075022a3c2c6ee8e9d0ed201842d9829d09721a9203ac07d0ce61afc528904900f2219c85b87cb20ce21b40fa89d301c60454030c0790ce63c2c78085450582103417f84b9102612345ef85e3155100ee413801f017e184c03e8037023d007e05f807d006e3d6408f8f5d00fa00dc04b86bb003e3d4405f8f5920b604b44008deb00763aac14e86870c161ee47a4403b8d7604b46f58a5120ce416c400861b0ed201e43398ce119ba3d644e98f4901463c1459b8f3f086221240ac842f0afe163c2c2881310c212e4447860b10761a7a00fc0bf00fa00dc04b846b003e00ec7ac8f5d0d7601847a484bf20b6182c870828b053a04fc7558f050bee067410c867480c319040308f3f025a37ac01180d30125018603e8783163e37aa01dc06100fa02fc00f8037012e00ec07c86bf08d601d4053cf3b1e9619dc6f3407590ce42dc03e8037040619a40e182ff05d245d4038c1150de1018603e8037012e02fc00f84030b2201f435f905b21c2226401d80611d4a3ab458f8b2280c301f435f803b08d600dc014811504be154433380610e06112c58f8de480c33d044a080b8807701f435f905b21c2164444c8bb900763ac472a800f163e37c201dd05b21c216445dc911109ca2f241a5803b1032392c72887031b7d00ee03e905b22222f241a58867216e19a401d82ff17f9007e03080f900c212fc03e80bf006e025c7ac863f00e20aec7ad80751e7e029c6f580ad085a2ae436882010d4e007c2b387d70fb642dc755887d2132219c007869f1c9e1d245dc40ad80fa00dc04b8061097e02fc7ac863f00e23d6c03a8f3f014e37ac0ee84ad015a393a00fc07d006e025c31f81c1038609841748b0d0dee248424f84610ad624443408ab9003e19c43b140a7840626ac4bf88290a3e42dc5994075817e3d6431f814280e301f42eb86b71e0a294403a80711e7e18bc0c08eab166e37ac33482ff22f101c635b8a5120ce12fc4d58aed1bd6002c727406180fa02fc01b809700e21adc0308f591e9218fc58f8deb0f06008c0698f3f012728ac727406180fa00dc04b80710d6e416c87080bf0b22226404980611d4e029c33b8b1f1bcd029e2c88f3b1332203c725800f1bcd018631f807d006e025c35b8867210e1c0c053880f1bca373458b802900c1029e03e8037012e1adc381863f14a2412443390b7071a112c333802901da3732049c07d0d6e416c8708591113211ac01b809280e301c47a480851eb501c603e846b017e00dc35f859120b6438444c807101273d2c7568115014d01c62c8807d0d7e416c870889914a241244ac90b7006e025c0b7867702463d347538de700e2080c678866903c6098417f828b01260962091c63f0896048c3338029095d05be2c8807d0d7e416c870889912b242dc01b809702de3cec7528f430e0600a46f28b8108a105be2c8807d0d7e416c870889914a241244ac90b7006e025c5dc816f1d4e392c038800f01da379a0b7c59100fa1afc82d90e1113211ac01b8429022a029c257415b9786097a0acc0790ce601f435d861b1092416c88881590ea212e42028909145e0a5c2478301111a2eda096cb1f00f903b633887ca81a701ac00640bf80fa00dc04b820501da02fc1ae82e905c61afc35d831d1eb902fe03e8037012e03b406982ff05ce0b8c08b829d017e0bc429786bf1d5503b603e803712ba025a06ec07d03ba318203ec07d01ba285418c8b5502dd03760f2807d80fa0372075c115166903761438bc31ef1024660390b480fb06940f980f9036200b40d2815b0122097c08a807c812306c41ee807d034a07cc2a886bf012204b456c80490a4203d2048c0ed06be01d43388b1101222db456f827107561cac15a407d80fa0a1c0758f7881730d7c2a880dd16de02e426c872680fb06c4016815b03f606c409683dd03721c3473881a503e60a1c7bc835f0aa201f43a587db115506e60ad81b1050e06e47bc8c790035056e0d881bd0376056c79241bb822606ec0e481cb050e3de41af8a3315cd072e0d2812d039239c40f9878d1116426406a86cd1fe1072600a81b987ba0a1c0dc41bb87ba006408881b98a863de20d8cf210ce20c840d841b3801e39da0d2c1a504aa209c0b341a98ce628f41b441a786d2242403c867304b617bc12e41a584aa045408988271df5060e41380790ce6016425186c9016218242dd876101a22da40c141a18dbe141c302850b140d067e339824c81930064064406780ce24220c2c61d0309065e016828c83271afc1e3418b87b62e22090c0170241061e01b81f2830b188c0dd417d8d7211b20bcc3490e721ffc0f4416f8a76197a0adc097022a0f740898efb0aa21c8a0acc60b14f62f3a0a7cfc1006e3f9206cc67301b212dc409414988ce0bb20a2c6730f2d04be339817d0e821c7a095cdeb032a38ba08cc8591e55) (q (ReplayFast.packedGroup 6 0xe400e8047007e017c01f801b15e1017e00d900e808f011c7f880a31c61011e0238107021d011e02281ae803b00e400e8105008e044c35e804500be378482d906100fa003c78e8e45048a22fc0cd4047808e038411c8129822600446f040e18a8a2c040704105820a202c708410580fa003c0948011008a07ec7e980b1889239c2023c0471fca3894051c5a70089011e023880b1c1d024e18c80e0808f04a400880452195007601f801d008e006c582404780363ffa00ec03f0146006c70b8a3f0252186c799883102223e0c0238129003a12e4206853f0c1616e40ce828b0125028e00d86bd007e028c30d81290a8a1af4418840d097215bc023c19d0bee1b7c1458047152a0bfc63540a3807e2dda01cc105026604d401c80a30162384c01f801b1c3502c62358add016200fc1028145025e006c70b414580363852097c6bd0c3620c454187dd0a8a4334206828b097207041308c03022a17dc6fb40b19c1e383470886bd0c3620c42a28150814700e4082813300e602c40518e0f00b63842051c073020a04cc01c80b1007e028c70a8e170a7a1b52051c073020a04cc01c846b026a2b7405886730146389409787968147081435e805b15061f7405181c11bf209842ca84f507a102c67138e311c2600fc70d86bf028900e6082813308d604d456e864b028204a400d80b1028e00e47f8803f201d00e6082813308d604d456e8141025202c400d864b028e052c21980391e5603747eb852307d22d3c1344039807e00e46348f3882973f9c01f9004828f051c01f8a3f12b9051e1ef81471fca3c940798a3517d9051e02d90ca828715145d640b1803604f40a1803f1fb202c47ee414380363fd40588ff6827b063c7f040b18d7a1514541861b0fba43cc4188d6b007e0814133840d03820a2c25c82610162300c796819d0d5504d6083803700fe3842099c073008a009c572846f002204cc6f58e311c4a387c0798afd1c5d04ce0228011037a2d6408786bd0c3620c449b905c820b041400d8f350226402a096c07d1fa9041601f8239025a0414793412d808a00444fa8dec825700541e04123850e010477d411d8ff61f6c5c885a5048a1b0c1958365071e0832087c1131be1040e5a7909907d6144c5dc400d81ae00dc79980ed1e1e2c7c82d8de30b2243845dc8e4700d200340078b2f02e63a8a06bcf2d1e663c7402280fb13ba12cc7238015050a18dc48c80d71e6a258c6f140fb95fa011207ccf73006e097a076c56f1e6503967fb9007149639ea071c95d1e6903860138a4280f701ec3c640dd8366384a06cc31121a9034e35b8b8e817f0d6c89640b9850210fc0eb40b18006000407240ad8d6a012204fc00f1bc1024e0018582810b10fc087407583f219ec145844480cf0a8c155823680c7009c83840618222056a027c11104bd012e05c807c80470444020825e803701f401b8097010a008c11f83c5079a0ef403e804b00ea01e433983df03ba006c319832115b20bc41c382c5009e192c19e876112a602c429a82790d02024a00dc085004608fc1e283cd00fa007c03a80790cfe006c55680fb163e2a0c3ee804f00c209840bb81c1040a280a030c07d003e008c03a867f03ba027c60181a701b2123c056801d00c22814031842d22fa031a030c0790ce6123409a404f878a0f340ab882480370214011823f078a01f400f807503ba027c03c86730036122c40984a70b922704530804f029601841308c03033e2814230822d00c5018633f8177029614e454187dd038a07041748201040a0474342813d08c2024a027c07d006e062200dc0230ce60f7c0308b6d00362f7c4ad85e32266019a00dc07d0ce601845b68b2b010a008c11f83c5077a012c03a81dd013e0f7c01b84d70aae1e1400d8147009e31ba030c8a3010a008c11f83c5077a01f40ee809f07be0d7c06c804f00c10216011823f078a01f400f807503ba027c03c86c90dfa128c31a818315aa057c33f81a7026e09840bb808507f2116c62585990222044c7d0408580f21b2433987f70eba0d7c0ba8b6c80eb008c0258079010a1bf4371807501c1021601180850eb608fa042c02309f2012c05f8a830fba01e4339823f104e228c18680e305c61f341748343038a0e8c130861d10d501d603c8821099e18d4251867307be2b6457a81ab0df60fe41c8868f0ada15e4138895302061c22025c07d03ba027c339804b16f9008e03e81dd077601e433980dd0046034c451835901c6034403a85ff07fe03e4076808502c20c7412440f98c6609c434482c481db17b40b6408581ba007c12b808481c7182425080b081a7008c03c894f010a02fe03c867300fa039c33f877109f21f040c9408580fa008c06e801f00f219cc541905b0222044c41789fb10023e7c75d868709f23e8a027c67306160a4c11b841505962ffc0d4402380fa07741dd809f0ce6034c60183d106b20ad41688023034e1724346861d00f201f402c8037005a2dac14d801b09a6114c365402380f201f402c81dd013e00dc05f807d03ba027c06e807900b2034c1e88c0306b20ad41e680850c660b44339868d0ec2038c347802316d6008c2a7891b009e1cbc36540e38ce618b403e803705be00b45b5817900361b8448d853481a701e403e80dd03ba0eec339801f04c209c40698293077a038c186891501da18cc16287610d12) (ReplayFast.packedGroup 6 0x5c0f9866f00fa00d47388c650972003c7f881010d9a008438e400f802e07cc01a8e7118ca12e4005806d095219bc023863300a63f7427c875b1fda3c940888f79062e09fc34786a709fe218c00780d0808f002c0298fdd002e07cc03e8fd300921adc02a8047171e39c2023c0490d6e002c33784a918ca242c0368a3d0bbe1c1c27f804709c501560298fdd002e07cc337807d1fa618ac5c78fed1ce201b43cb4053802e07cc4498e71006b01f47e98265171e1aec04a8ff0802f00d47ee80550016005c738805b00f60f6c1438f79172624cc029405b80fa3f4c13286350bc2066402d4017897e18d403e8fd3002e12d44a0878d0e3a0a1c43d805b01862b047bc405580d603547f8802d006a3f7403e8fd3174e02c201ac071009228d403e8fd3006a39c402a800b00d601a437a8e11005a03542b18ff10d761ddc104807b1fda06744088a5b08b205ea02ac06b00fa3f4c03a86bb1fe200d47388079105a0104708893300a901e603e8fd3006a39c4830807d1fa6010457b893306961c74123407580fa3f4c01a8e7120b601d47bc80411c2212fc0aa407180fa3f4c01a8e710d6e416c038800b00ea3de47928b0f0082384203ad0e1027d01c67928ae3210e1adc29580a505d6195443f82010d9e3fb4216870f0c82032a01acd4f1aa6099424a82690f422d3c84c808b01120fac4ed8bb908e216b4276855f0b161fc442985ad04d22d3c0698b8f0a5a1d3c5da8034801f003c4be406b850e2cd202dc85514e21f12025c00f1bc229344998f2a808f003c708403b80fa07ba010c00b00e627f4023400b801600fc01080450219008601d80211c9600840c6803b80d600ec025807100b6408c24a8b131c4a1bac037902880b700ec0898f4700e2012c089810b15fa3d32025c037021a012c150805b007a01ac28a800a80b717cc00c83db00d6002c614805b205625947c9918501361a5202dc3db003230a4357404b80761f0a010c01500e20084025803320561ad438c404b80e22c4c0388021002a00cc8158acf205a4274830800b009628b480a40098c4a1884004805b06262552010c1130041016e2f583c905e60212010caff00e22b3c362805b0bd61cd403a8f3b1e963d347a7853912ee045438889631e0223dc6f38021141101d6038801507b6045444a8f0080e300dc086405b802a00dc02d83c11fc9016e01b812b219500ee02d8113007600dc57e8f2080b700ec01b805a807701c48158a851f2601dc14490150cde01d401b8fe500d600ec1e7844280eb3d24038c0372196044c357807700ea01c403c8f3b007601ac6f389631e9501e60898f4d0d5e01dc08980750a423cea03ac02b08dd01c601b90cb00df00ac18c8a4280d7039c01b86bf00b72bf47f2404b87c200dc7f283191e9201d422140438cde128c487899f08ce18041968be30909002e00581268077002c01d804f021900ee01f8126801701f401b809700fa00ec005805b00863d2a005c05b00fa002c01d86bf07c219340258f47163e029a025c03b00fa002c02d86bf00f22c7c4948de68077044c02d400b80763d244198ba5007640b401d807d03ba053c35d806f00d619c4025800b1c4901be150805b22a61abc41386bf18361db202dc05b204619cc190882e80b711ac03e80370ce20c8430a825e803b00e403e804700de011400e8fe71c1e3f3c7d686bd001e2e3c737401d808e1afc02d806100de011400e803903e6011c03880dd0c3604545a78b3504c62e4c7f04071808a01c45c980ea80e301140a18d6a80b700e4037804500c2011c709807100b63832038c03900de01140238115018a2cd2037c061008e00e400e807103e601fc037893d037e012430d8b4f0126028c5c9815c814701f458d813c812724f402489ed0226045478f8b931df501fe00e803900e207cc0238e0f001e028c5c98b7480e3011c038804f170d01c6023801d00e2013c6468a7680e3011c0278071022a3234700407189ca011a030c061009e01840388047007201fc5c981b7135101fe00e803903e601c4030800f008e028c04980dd00fe3f82049c93d0125028e7378fd900ff24f4085804880e301840078047007201f402280711fce3f3c7378fad0d7a2e3a038c061003a011c03f8b9300e101fe00e8039008a07cc03e804700fe3f5c7d98d611aba03747f0849502060472049c04902fa35aa03fc045008e007401c84e503e50186023803900c2011403f4061808e00e400e806103e6383c037c0931c1a0094237806f0475024e709817d009204a40194061808e009c08a8c8d0632290c6fe4047807200740238e111c4a38a40228061012638b2030ce310146011403085f3051e387a051c04500c217cc57f8e1f092a371a030c4bf1c5e1ad48508c8d0b2e37ea023c00f00fa011c0278ff103e63f4c7388fdd092a01840fd826504d21e845a7808b07d6046c79240619fba24f402486b517d62eda027cb130089011e5c980470cfe13cc2f9804502c9011e5c9800f00fa011c82d9061162607cc7e98f790ebe2362023c07d008a07ec59a8fd317aa39c201cc01d006e00fc01c80471ffe385c0078a3f00be3fdc5c9804f01d9017e73d8aed200d011e00e801f806e018400f4039803a00e401d803f008e2b1c01f83e10d7a044c0064047807e2ddc01f81dd022a03e45c98586807300ec01f8af0803b))) (q (ReplayFast.packedGroup 6 0x7c03e400d806200840198031006e008c00686b9006a0122006c031006e003c006800b0042004c014853d086a0f047054029806200dc006800b0046004c1fa8049159e1b54808400f801e025c01180290d7200d401b8021013900a601b8b130042008c00983e1022a3dcc3c88028801b003401d802f00422d6c406400d8072003201dc031006e00ea01cc031006e008401186b9013a00d4018c00f012d0086011800f08ca0084037803703dd0086011800f0042008c583800f03a60044018801100260f8401a803915fa17e201cc01312c608ca01acacf00462bf428d40318046004c0968f1d1c16148c35f8962801b008c00983e102260032011c01307c2003c7db8023006e3f4c0058acf201e01bc589831915fa402c70b8799201a17e41008a808047003c7db80371fa62b3c80780130046402c57e8f3301e64032011c00f1f6e00dc0378fd28027008c009800f1f6e00dc7e98ff70be62b3c0844023802600c4011900a8063004c0078fb7006e3f4c16a8ff68047219c40b8013001e3edc01b8fd3159e403c7fb85f3201a008c70b871105b2002c21d88070cb614fc100825117b2054c47c83ab0441008e009800f1f6e00dc5898fd28027161c00780130c7a1192009c023002500b61ed866f07660322011c023003200ac5898319060e0bcc173802502a606d41d0843e804b17ac0e3871a8047003c2324021806e1192009c00f012e00dc0f3400f801e004a00bc4d503422df2009c1bd00423ccc0118ed9002603fc00b8b931005005e18e81250a9a158c0b082f515ee0094499814d0e65004e0118ed9147e004c00b801c802700840118ed9002e385c0098b93028211347c19007171a2362010c0231db200940de8045000a008473d8ff7005a002c06a8a3f1506416c43387a30fba4384843803120164324174803502c6401c79980e5176a083c7c18c47010d00d6337836705ca15fc19140318c8228ac24c9006805b06f402280051fee008c76c8021080600b4805803514a200c4030805f01be08e2018c1bd005a00c201ac1bd023e28fa016c1bd008a00147fb80231db20084102802d147e26240b0816305d201cc0e1866f084100b60de804512ba0012011c0231fee06f40108045000a39ec01a8a3f20b62004020800b07ba00b44ae900b0c8228ac01c866f200d010680781bd008a1a1c0024039837a0114002895d141a18a201ac1bd1fee03540058031037a01140028205086d008e0de8045000a008c51f816105d200d414e8116806b06f4018c11f2015008e0de80451e660f6c0028a8302221f747c180171c2e004c62a90d7200e008c005838d0166402a011c635228d00860de8045000a008c0078f33004204447c1806912522c7c70b4021801e008c20e8a3f0c72008480581210c321ca431f8375063a179a010c00f004206f40228005040a28fc00780351db200c406a816100160ba429980bd022d00d64a08023801e00e47fb80350dca03540b0800b05d23ccc80381bd1aea252c02080231c2d01060de8045000a12441ca876b086a20a425d84bd0a52149c2a3840a80733fdc6ba80350dca06f402280051296035437781610016385c79982e909220e543b58435110e20a427485290a4e174c2054035947e003c00b80219c2e3ccc08880411f05005e0de8045163e0012007c113022a06f402280051dfa1afc00780351bc6005c010807700b2208479c800b09722f9a007c1bd008a001408986bf008e003c79c80310096002c01c8545190a3a8a025c113037a011400286bf001a045477e839b01c5011e0de8045000a00344ae84f91e6900d608981151dfa31545c989291e623a8c2c880351e72035457b831d001605a4452858c806b044c08a8efd18aa3cc42c88b9308723a8a00bc1130d7e00341ed8f310b22005c08a8efd00620084025800b00a63a8c02380350a96103c268839703e20fbc0c540539e7206f402284390009012e79c8f310806068c56b8ea2804306f402280050132012a00bc021002d012e08f8f34801b3cc40068f2c804306f4022808d0009005e08981151dfa044c0208de2801f06f4022800502262c7c6f14005801e03ac0078017000a002c00786bf14a2419c01081f3127e01ec029811300963c7a014c1f300fa00a2029c02103e60014005800f022a2cd4241893f097201ec01acb931282181430486010b3a0a7a010c035000a003c337805300421afc036800b0e0e1bbc6f04053806a224c6b5800e806b003c00bc113001e1afc03e8a830fba1e2c78e89451c89001600b800f09e20014007866f0aca31943c684b9004200d435c86bd13ce02d47954035806a0a6482d88010d4a03543b48f2a800b005c00781f300a600140108f1f00aa012431986bf1e4e39143a68209013e01ea02ac05300423c7c00786bf000a005c2908f271c8a048c4b18de080a706f40078017022a044c12f8b971c8900a608980d6800b003c08981f3001e01f400286bf01ad0016320800f0d7e3c7c06a8f2b02322ea403d8005005203d2023c17f14de020a00bc017006b01f478e80218226003a00bcb8f0d7e003e03e8fd3004239c4132801703e6003c337803504861c7424084491fe100d679280211ce2005c0f9800f0cde01f47e987f30f1642dc54582411fe228d405a402180fa003c00b81f30aca319425c871d01aa0402007c0531fba) (q (ReplayFast.packedGroup 5 0xc1ed91ae8007004400180090e42013c0228319000e01a40fe81ff0a9e132c5cf816a8023011400c83db235e011431e86470c9200640018721009e190c008804d0632001c17388a70275004600c863d0c0217fc0a44009808a0c641098923001e0f341de87210565000e0228b13008a00641e0802b0632000c06d8009002212ac258801507ca05aa00ac02b0632011400c863d13c2452c29b841913d100460228019078200ac1f68b5d030a02ea004c63d0cfa1a243418bcd16b9000e0228b2900060e142e48a1a8007011400c863d136a00ac18c81b51652111c03281390bd2286c25884ab047a15b420c400180060c640048011012e000c2f590d5002a2c4c0008211002e11ec0054017807a085c00d8637002e123c3c0868f0c462b2a00dc00d0d4e0b6c005905b10022e7200bc9d522fa2edc4f78982800318dc00b800103b2075c01282e6800300041184017801a005431b828103ae000410e81f68013025c00183190012005656790d50cfd00260068003012e0c642f5800911360a2c03382f315d20b82004c003012e004418c8027148600245898acf0016435400e843514a2219c4d69067210e02a420589db0a2202040788015206603cc7a840158cde01cc3cb40098012018a008c0970006031c0088015054e004400a85eb0c6e0a040ea8277087d005607d85eb000218dc0e781cd05e602fc11b831917e207dc31182d110d5004600882a7052900462f582f3017e18dc05c4003800604c404b4003812e00dc010801b006e007c0c380230022384400a800300521e34337870700160d9c0cb80170b7a1682014c00f001a00dc7928e7120b620043d380b701d204447bc802906962bdc7f8871d14461da406082610d42064435386370cde2b7c0b8838b0d1900a63cd800c804700dc0b3801f030e01dc01b803317d60124792905b032a26b4830848f00460ba417782f304d61d6431b80cd0cde1a4c0f0828080472d6c03b8037004638440288b49015d008e006803712c62c3c7f6800b0c6242cc07781da8043025c00f818700421afc08a861b169e00dc08983e9176e3bec24780770cae37843378963086a12247938a650015008635f905b2222025c01b851f17d2144c17b823500ba0b9200fc037003e30ac0898e45002a00840198be88043044c01b8c2b0b221afc30d8851022a3bec5a784831c8a14741f48b51080a002a00fc03702ce00dc0108beb00923c9400f87531ce22d440058b0f135a384458e80ae804300dc792801f02223de401b8aff1ce2125417b82e5127a384429d80d901561bac7f6401f806e006e35b86bb00922c947f84013807e0036006800f8036) (ReplayFast.packedGroup 4 0x26000c0028000800701140de80018012025c0008003000e061c00c803700220f6c089811501423bec06a8a31019e002a004c097006e0004001801907b6002451881668013003c0068097006e000400180110be60c7438e80490d6e1b6a003c009000e000404b81d114ad002604b8001000e0044322802c800f000404b80070282128c00c82bf01ee04dc2e28016800f006c00a8001012e0064003800903bd006e04b85f30001005e0008097003218f42f9808e802b00042fa80968023025c00a800b0022000400180370032005c5be85f300920b3c00d8fed022a2f4c7bd401b801a00dc001878d003218f451182611652054c174820101fa06bc7f84017800217cc0008003002a002c00c80370092005c1f68b5d214e10b428f801d006e000c7f8801b1fd900765ae851f07da10b40058019214e00dc001804902263c9c795801b9046250c02b4017802a002c000848f000600dc0c38011002e30443c64017891e000c0c38019006e14c404840158022000404b803700060a1c59a803700060f6c00c8a310f1a00540048186802b006431e9146802300340008003002200fc0fd86bd1f6500460018037035a000c01b8ff10be602b2004c3f70a31000e02285f30005001e00c863d0a32010a001c0450032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39113 : (runProg 6 (evenMask 217) (s39113,get4 s39113 0) p39113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h61 h74 h75 h89 h105 h118 h119 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u61 (R u55 (R u49 Z2692 49) 55) 61)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s39113 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3531,Z7654,(R u65 Z19 65)⟩,⟨Z989,Z5183,Z989,Z989⟩,⟨Z1763,Z5856,Z1763,Z1763⟩,⟨(R u112 Z2474 112),Z6791,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z262,Z3823,Z262,Z262⟩,⟨Z1138,Z5371,Z1138,Z1138⟩,⟨Z1911,Z6062,Z1911,Z1911⟩,⟨(R u118 Z2774 118),(R Z6994 u105 105),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z389,Z4732,Z389,Z389⟩,⟨Z1369,Z5538,Z1369,Z1369⟩,⟨(R u112 Z2065 112),Z6316,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3035,(R Z7193 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z695,Z4888,Z695,Z695⟩,⟨(R u96 Z1556 96),Z5745,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u61 Z2301 61),Z6488,(R u61 Z2301 61),(R u61 Z2301 61)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7425,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R Z7752 u105 105),(R u65 Z117 65)⟩,⟨Z1025,Z5227,Z1025,Z1025⟩,⟨Z1811,Z5879,Z1811,Z1811⟩,⟨(R u113 Z2509 113),Z6846,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z289,Z3859,Z289,Z289⟩,⟨Z1177,Z5400,Z1177,Z1177⟩,⟨(R u118 Z1953 118),Z6116,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z7040 u74 74),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z475,Z4768,Z475,Z475⟩,⟨Z1404,Z5565,Z1404,Z1404⟩,⟨Z2144,Z6356,Z2144,Z2144⟩,⟨Z3074,(R Z7218 u74 74),Z3074,Z3074⟩⟩,⟨⟨(R u75 Z763 75),Z4959,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1601 96),Z5771,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2344 u105 105) u125 125),Z6592,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3378,(R Z7471 u105 105),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z173,Z3663,Z173,Z173⟩,⟨(R (R Z1064 u17 17) u53 53),Z5288,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1834,Z5974,Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z6899,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4012,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1215 32),Z5420,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,Z6160,Z1990,Z1990⟩,⟨Z2946,Z7082,Z2946,Z2946⟩⟩,⟨⟨(R Z588 u11 11),Z4805,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1451 96),Z5646,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2197,Z6404,Z2197,Z2197⟩,⟨(R u61 Z3109 61),(R Z7251 u74 74),(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5072,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5795,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6717,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3436,(R Z7532 u105 105),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z191,Z3762,Z191,Z191⟩,⟨Z1095,Z5333,Z1095,Z1095⟩,⟨Z1864,Z6008,Z1864,Z1864⟩,⟨Z2673,Z6949,Z2673,Z2673⟩⟩,⟨⟨Z350,Z4536,Z350,Z350⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5487,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R Z2027 u119 119),(R (R Z6207 u74 74) u105 105),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2996 u121 121),Z7131,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u9 Z637 9),Z4850,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R Z1516 u125 125),Z5713,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u48 Z2254 48),Z6443,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u118 Z3201 118),(R Z7290 u74 74),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5107,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1712,Z5834,Z1712,Z1712⟩,⟨(R u112 Z2430 112),(R Z6751 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3500,Z7595,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7665,(R u65 Z27 65)⟩,⟨Z1005,Z5189,Z1005,Z1005⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5861,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z6804,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3828,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1142,Z5377,Z1142,Z1142⟩,⟨Z1920,Z6072,Z1920,Z1920⟩,⟨(R u118 Z2780 118),Z7001,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z401,Z4745,Z401,Z401⟩,⟨(R u89 Z1388 89),Z5547,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2073 112),(R Z6322 u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3048 u121 121),(R Z7199 u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z707,Z4902,Z707,Z707⟩,⟨(R u96 Z1560 96),Z5749,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u61 Z2307 61),(R Z6542 u105 105),(R u61 Z2307 61),(R u61 Z2307 61)⟩,⟨Z3326,Z7444,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R Z7776 u105 105),(R u65 Z127 65)⟩,⟨Z1030,Z5234,Z1030,Z1030⟩,⟨Z1815,Z5942,Z1815,Z1815⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z6856 u105 105),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z293,Z3863,Z293,Z293⟩,⟨Z1188,Z5405,Z1188,Z1188⟩,⟨(R u118 Z1960 118),Z6124,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u55 Z2846 55),(R Z7045 u74 74),(R u55 Z2846 55),(R u55 Z2846 55)⟩⟩,⟨⟨(R u75 Z547 75),Z4775,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1420 32),Z5574,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2154,Z6368,Z2154,Z2154⟩,⟨Z3080,(R Z7224 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z774,Z5001,Z774,Z774⟩,⟨(R u96 Z1605 96),Z5777,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,Z6608,Z2348,Z2348⟩,⟨Z3388,Z7489,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z179,Z3672,Z179,Z179⟩,⟨Z1070,Z5303,Z1070,Z1070⟩,⟨Z1846,Z5982,Z1846,Z1846⟩,⟨(R u113 Z2617 113),(R Z6907 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z330,Z4164,Z330,Z330⟩,⟨(R u32 Z1221 32),Z5425,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u55 Z1996 55),(R Z6178 u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2959,(R Z7088 u105 105),Z2959,Z2959⟩⟩,⟨⟨(R u75 Z600 75),Z4815,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1458 96),Z5668,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2223,Z6416,Z2223,Z2223⟩,⟨(R u61 Z3117 61),(R (R Z7258 u74 74) u105 105),(R u61 Z3117 61),(R u61 Z3117 61)⟩⟩,⟨⟨Z921,Z5085,Z921,Z921⟩,⟨(R u96 Z1650 96),Z5815,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z6728,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,(R Z7549 u105 105),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3767,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1119 u54 54),Z5337,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1870,Z6030,Z1870,Z1870⟩,⟨Z2678,Z6956,Z2678,Z2678⟩⟩,⟨⟨Z354,Z4588,Z354,Z354⟩,⟨Z1307,Z5507,Z1307,Z1307⟩,⟨(R u48 Z2032 48),(R Z6224 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3005,Z7139,Z3005,Z3005⟩⟩,⟨⟨Z658,Z4857,Z658,Z658⟩,⟨(R u32 Z1522 32),Z5726,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),Z6458,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u61 (R u55 Z3222 55) 61),Z7402,(R u61 (R u55 Z3222 55) 61),(R u61 (R u55 Z3222 55) 61)⟩⟩,⟨⟨Z967,Z5137,Z967,Z967⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5843,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R Z6756 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3506,(R Z7605 u105 105),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3615,Z7685,(R u65 Z64 65)⟩,⟨Z1016,Z5198,Z1016,Z1016⟩,⟨Z1797,Z5865,Z1797,Z1797⟩,⟨(R u112 Z2482 112),(R Z6811 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z281,Z3832,Z281,Z281⟩,⟨Z1159,Z5381,Z1159,Z1159⟩,⟨Z1925,Z6080,Z1925,Z1925⟩,⟨(R u118 Z2784 118),(R Z7009 u105 105),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4752,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1395,Z5556,Z1395,Z1395⟩,⟨(R u9 Z2087 9),Z6328,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3054,(R Z7205 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z724,Z4920,Z724,Z724⟩,⟨(R u32 Z1575 32),Z5757,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u61 Z2312 61),Z6560,(R u61 Z2312 61),(R u61 Z2312 61)⟩,⟨Z3335,Z7453,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3649,(R Z7797 u105 105),Z141⟩,⟨Z1037,Z5257,Z1037,Z1037⟩,⟨Z1820,Z5956,Z1820,Z1820⟩,⟨(R u113 Z2552 113),(R Z6867 u105 105),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z297,Z3870,Z297,Z297⟩,⟨(R Z1197 u119 119),Z5410,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u118 Z1967 118),Z6136,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2879 118),(R Z7051 u74 74),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u75 Z558 75),Z4785,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1430 32),Z5580,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2179,(R Z6374 u105 105),Z2179,Z2179⟩,⟨Z3098,(R Z7230 u74 74),Z3098,Z3098⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5035,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1628 32),Z5781,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),(R Z6644 u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3394,(R Z7494 u105 105),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z183,Z3704,Z183,Z183⟩,⟨Z1078,Z5309,Z1078,Z1078⟩,⟨Z1852,Z5991,Z1852,Z1852⟩,⟨Z2646,(R Z6911 u74 74),Z2646,Z2646⟩⟩,⟨⟨Z336,Z4288,Z336,Z336⟩,⟨(R u96 Z1236 96),Z5453,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,(R Z6186 u74 74),Z2010,Z2010⟩,⟨(R Z2971 u50 50),(R Z7100 u105 105),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u9 Z619 9),Z4819,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u61 Z1486 61),Z5686,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u75 Z2233 75),(R Z6422 u105 105),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u61 (R Z3126 u53 53) 61),(R (R Z7265 u74 74) u105 105),(R u61 (R Z3126 u53 53) 61),(R u61 (R Z3126 u53 53) 61)⟩⟩,⟨⟨Z927,Z5091,Z927,Z927⟩,⟨(R u96 Z1654 96),Z5826,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z6738,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3464,Z7570,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u118 Z1125 118),Z5353,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6042,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6964 u105 105),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z374,Z4624,Z374,Z374⟩,⟨(R u89 Z1337 89),Z5520,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2044 48),Z6296,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3018,Z7150,Z3018,Z3018⟩⟩,⟨⟨(R Z665 u73 73),Z4867,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1532 32),Z5731,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),(R Z6465 u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3260 u125 125),Z7409,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z972,Z5146,Z972,Z972⟩,⟨Z1751,Z5847,Z1751,Z1751⟩,⟨(R u48 Z2456 48),(R Z6762 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3515,(R Z7616 u105 105),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3619,(R Z7741 u105 105),(R u65 Z71 65)⟩,⟨Z1021,Z5217,Z1021,Z1021⟩,⟨Z1801,Z5869,Z1801,Z1801⟩,⟨(R u112 Z2487 112),Z6823,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z285,Z3854,Z285,Z285⟩,⟨(R u55 Z1164 55),Z5393,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z1946,(R Z6104 u74 74),Z1946,Z1946⟩,⟨(R u55 Z2796 55),(R Z7020 u105 105),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u9 Z460 9),Z4760,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5561,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u9 Z2099 9),Z6344,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3061,(R Z7209 u74 74),Z3061,Z3061⟩⟩,⟨⟨Z748,Z4938,Z748,Z748⟩,⟨(R u32 Z1580 32),Z5766,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2330,(R Z6574 u105 105),Z2330,Z2330⟩,⟨Z3351,Z7459,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z161,Z3656,(R Z7820 u105 105),Z161⟩,⟨Z1041,Z5272,Z1041,Z1041⟩,⟨Z1826,(R Z5962 u74 74),Z1826,Z1826⟩,⟨(R u113 Z2556 113),Z6892,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z3875,Z308,Z308⟩,⟨(R u32 Z1203 32),Z5414,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,(R Z6144 u105 105),Z1977,Z1977⟩,⟨(R u49 Z2901 49),Z7073,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4798,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1444 96),Z5585,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2186 u74 74) u105 105),Z6380,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3103,(R Z7236 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5058,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1642 32),Z5786,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z6668,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3401,Z7523,Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z187,Z3758,Z187,Z187⟩,⟨(R Z1089 u81 81),Z5322,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1857,Z5998,Z1857,Z1857⟩,⟨(R (R Z2651 u50 50) u51 51),Z6937,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z346,Z4404,Z346,Z346⟩,⟨(R u96 Z1244 96),Z5468,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2021,(R Z6200 u74 74),Z2021,Z2021⟩,⟨Z2991,(R Z7111 u105 105),Z2991,Z2991⟩⟩,⟨⟨Z628,Z4825,Z628,Z628⟩,⟨(R u89 Z1503 89),Z5704,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2243 48),Z6428,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,(R (R Z7272 u74 74) u105 105),Z3158,Z3158⟩⟩,⟨⟨(R Z933 u81 81),Z5100,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1658 96),Z5830,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),Z6742,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3491,Z7588,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3800,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u118 Z1131 118),Z5363,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1901,Z6050,Z1901,Z1901⟩,⟨(R u118 Z2764 118),Z6973,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z379,Z4676,Z379,Z379⟩,⟨Z1348,Z5529,Z1348,Z1348⟩,⟨(R u48 Z2050 48),Z6304,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3025 u51 51),(R Z7188 u74 74),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R Z670 u73 73),Z4877,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1546 96),Z5741,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),Z6470,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7416 u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z984 u81 81),Z5160,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1759,Z5851,Z1759,Z1759⟩,⟨(R u48 Z2465 48),Z6784,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3522,Z7649,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3533,Z7657,(R u65 Z20 65)⟩,⟨Z992,Z5184,Z992,Z992⟩,⟨Z1765,Z5857,Z1765,Z1765⟩,⟨(R u112 Z2475 112),Z6793,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z263,Z3824,Z263,Z263⟩,⟨(R u118 Z1139 118),Z5372,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1912,Z6064,Z1912,Z1912⟩,⟨(R u118 Z2775 118),Z6995,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z391,Z4735,Z391,Z391⟩,⟨Z1378,Z5540,Z1378,Z1378⟩,⟨(R u112 Z2067 112),Z6318,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3045,(R Z7194 u74 74),Z3045,Z3045⟩⟩,⟨⟨Z697,Z4896,Z697,Z697⟩,⟨(R u96 Z1557 96),Z5746,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u61 Z2303 61),Z6534,(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7427 u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R Z7769 u105 105),(R u65 Z118 65)⟩,⟨Z1027,Z5229,Z1027,Z1027⟩,⟨Z1812,Z5895,Z1812,Z1812⟩,⟨(R u113 Z2511 113),Z6848,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z290,Z3860,Z290,Z290⟩,⟨Z1180,Z5402,Z1180,Z1180⟩,⟨(R u118 Z1956 118),Z6118,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z7041 u74 74),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z478,Z4769,Z478,Z478⟩,⟨(R u75 Z1406 75),Z5569,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2145,Z6362,Z2145,Z2145⟩,⟨Z3075,(R Z7219 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z765,Z4960,Z765,Z765⟩,⟨(R u96 Z1602 96),Z5774,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2345 u125 125),Z6596,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3380,(R Z7472 u105 105),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z174,Z3665,Z174,Z174⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5291,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1843,Z5976,Z1843,Z1843⟩,⟨(R u113 Z2605 113),(R Z6902 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4020,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1216 32),Z5422,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u55 Z1991 55),Z6162,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2947,Z7083,Z2947,Z2947⟩⟩,⟨⟨(R Z590 u11 11),Z4807,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1452 96),Z5649,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2201,Z6410,Z2201,Z2201⟩,⟨(R u61 Z3111 61),(R Z7254 u74 74),(R u61 Z3111 61),(R u61 Z3111 61)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5073,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z5801,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6718,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3437,(R Z7539 u105 105),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z192,Z3763,Z192,Z192⟩,⟨Z1100,Z5334,Z1100,Z1100⟩,⟨Z1865,Z6018,Z1865,Z1865⟩,⟨Z2675,Z6950,Z2675,Z2675⟩⟩,⟨⟨Z351,Z4560,Z351,Z351⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5499,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2028 u119 119),(R (R Z6208 u74 74) u105 105),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2997 u121 121),Z7135,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z647,Z4852,Z647,Z647⟩,⟨Z1519,Z5714,Z1519,Z1519⟩,⟨(R u48 Z2255 48),Z6444,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u118 Z3202 118),Z7398,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5109,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1723,Z5835,Z1723,Z1723⟩,⟨(R u112 Z2431 112),(R Z6752 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3501,Z7597,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3578,(R Z7667 u105 105),(R u65 Z30 65)⟩,⟨Z1010,Z5191,Z1010,Z1010⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5862,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),Z6806,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3829,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1148,Z5378,Z1148,Z1148⟩,⟨Z1922,(R Z6074 u105 105),Z1922,Z1922⟩,⟨(R u118 Z2781 118),(R Z7002 u105 105),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z403,Z4746,Z403,Z403⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5548,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u112 Z2074 112),(R Z6323 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3049 u121 121),(R Z7200 u74 74),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4903,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1561 96),Z5750,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u61 Z2309 61),(R Z6544 u105 105),(R u61 Z2309 61),(R u61 Z2309 61)⟩,⟨Z3328,Z7445,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3644,(R Z7779 u105 105),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1031,Z5242,Z1031,Z1031⟩,⟨Z1817,Z5946,Z1817,Z1817⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6861,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z294,Z3866,Z294,Z294⟩,⟨Z1191,Z5407,Z1191,Z1191⟩,⟨(R u118 Z1962 118),Z6130,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u55 Z2847 55),(R (R Z7046 u74 74) u105 105),(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨(R u75 Z548 75),Z4778,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1424 32),Z5576,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2156,Z6370,Z2156,Z2156⟩,⟨Z3086,(R Z7225 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z777,Z5007,Z777,Z777⟩,⟨(R u96 Z1606 96),Z5778,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),Z6620,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3390,Z7491,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z180,Z3675,Z180,Z180⟩,⟨Z1071,Z5304,Z1071,Z1071⟩,⟨Z1847,Z5984,Z1847,Z1847⟩,⟨(R Z2626 u119 119),(R Z6908 u74 74),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z332,Z4216,Z332,Z332⟩,⟨(R u96 Z1229 96),Z5427,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u55 Z1997 55),(R Z6182 u74 74),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z2962,Z7093,Z2962,Z2962⟩⟩,⟨⟨Z611,Z4816,Z611,Z611⟩,⟨Z1466,Z5669,Z1466,Z1466⟩,⟨(R u75 Z2224 75),Z6418,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u61 Z3118 61),(R Z7259 u74 74),(R u61 Z3118 61),(R u61 Z3118 61)⟩⟩,⟨⟨Z922,Z5087,Z922,Z922⟩,⟨(R u96 Z1651 96),Z5816,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),Z6729,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,(R Z7550 u105 105),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3769,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1121 u54 54),Z5338,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1871,Z6032,Z1871,Z1871⟩,⟨Z2679,Z6957,Z2679,Z2679⟩⟩,⟨⟨Z356,Z4592,Z356,Z356⟩,⟨Z1327,Z5508,Z1327,Z1327⟩,⟨(R u48 Z2038 48),(R Z6226 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3006,Z7143,Z3006,Z3006⟩⟩,⟨⟨Z659,Z4858,Z659,Z659⟩,⟨(R u32 Z1523 32),Z5727,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),Z6460,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u61 (R u55 Z3225 55) 61),Z7403,(R u61 (R u55 Z3225 55) 61),(R u61 (R u55 Z3225 55) 61)⟩⟩,⟨⟨Z968,Z5139,Z968,Z968⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5844,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R (R Z6757 u74 74) u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3510,Z7606,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3616,Z7733,(R u65 Z65 65)⟩,⟨Z1017,Z5208,Z1017,Z1017⟩,⟨Z1798,Z5866,Z1798,Z1798⟩,⟨(R u112 Z2483 112),Z6816,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z282,Z3842,Z282,Z282⟩,⟨Z1160,Z5387,Z1160,Z1160⟩,⟨Z1929,Z6092,Z1929,Z1929⟩,⟨(R u118 Z2785 118),Z7014,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4754,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u89 Z1397 89),Z5557,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u9 Z2090 9),Z6338,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3055,(R Z7206 u74 74),Z3055,Z3055⟩⟩,⟨⟨(R Z745 u11 11),Z4931,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u32 Z1576 32),Z5760,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2313,Z6564,Z2313,Z2313⟩,⟨Z3337,(R Z7454 u105 105),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z158,Z3651,(R Z7800 u105 105),Z158⟩,⟨Z1038,Z5263,Z1038,Z1038⟩,⟨Z1821,Z5958,Z1821,Z1821⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6884 u74 74),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z298,Z3871,Z298,Z298⟩,⟨(R Z1198 u119 119),Z5411,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1968,Z6138,Z1968,Z1968⟩,⟨(R Z2891 u119 119),Z7068,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4789,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1431 32),Z5581,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2183 u105 105),(R Z6375 u105 105),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3099,(R (R Z7231 u74 74) u105 105),Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5050,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1629 32),Z5782,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),(R Z6648 u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3395,Z7499,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z184,Z3708,Z184,Z184⟩,⟨Z1082,Z5312,Z1082,Z1082⟩,⟨Z1853,Z5992,Z1853,Z1853⟩,⟨Z2647,(R Z6914 u74 74),Z2647,Z2647⟩⟩,⟨⟨Z340,Z4344,Z340,Z340⟩,⟨(R u96 Z1238 96),Z5459,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2014,(R Z6188 u74 74),Z2014,Z2014⟩,⟨Z2984,Z7108,Z2984,Z2984⟩⟩,⟨⟨Z621,Z4820,Z621,Z621⟩,⟨(R u89 Z1497 89),Z5692,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u75 Z2234 75),(R Z6423 u105 105),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u61 (R Z3127 u53 53) 61),(R Z7266 u74 74),(R u61 (R Z3127 u53 53) 61),(R u61 (R Z3127 u53 53) 61)⟩⟩,⟨⟨(R Z930 u81 81),Z5092,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1655 96),Z5827,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),Z6739,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3465,(R Z7571 u105 105),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3793,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1127,Z5359,Z1127,Z1127⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6044,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2726 113),Z6965,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z375,Z4632,Z375,Z375⟩,⟨(R u89 Z1338 89),Z5522,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2045 48),Z6298,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3020 u51 51),(R Z7152 u105 105),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R Z666 u73 73),Z4868,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1533 32),Z5733,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),(R Z6466 u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3261 u119 119) u125 125),Z7411,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z980,Z5147,Z980,Z980⟩,⟨Z1753,Z5848,Z1753,Z1753⟩,⟨(R u48 Z2457 48),Z6779,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3517,Z7630,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3620,Z7746,(R Z87 u74 74)⟩,⟨Z1022,Z5223,Z1022,Z1022⟩,⟨Z1808,Z5870,Z1808,Z1808⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6827,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩⟩,⟨⟨Z286,Z3855,Z286,Z286⟩,⟨Z1165,Z5394,Z1165,Z1165⟩,⟨(R Z1948 u54 54),Z6110,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u55 Z2797 55),Z7034,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u9 Z466 9),Z4762,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u89 Z1401 89),Z5562,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u9 Z2102 9),Z6350,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3066,(R Z7213 u74 74),Z3066,Z3066⟩⟩,⟨⟨(R Z749 u11 11),Z4942,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1582 32),Z5767,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2336,(R Z6576 u105 105),Z2336,Z2336⟩,⟨Z3352,(R Z7461 u105 105),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3658,(R Z7821 u105 105),(R (R Z163 u2 2) u3 3)⟩,⟨Z1042,Z5277,Z1042,Z1042⟩,⟨Z1828,(R Z5964 u74 74),Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z6893,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z309,Z3877,Z309,Z309⟩,⟨(R u32 Z1206 32),Z5415,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1978,Z6146,Z1978,Z1978⟩,⟨(R u61 (R u49 Z2904 49) 61),(R Z7075 u105 105),(R u61 (R u49 Z2904 49) 61),(R u61 (R u49 Z2904 49) 61)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4799,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1445 96),Z5586,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2187 u74 74) u105 105),Z6392,(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3104,(R Z7248 u74 74),Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5062,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1643 96),Z5787,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z6704,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3403,(R Z7524 u105 105),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z188,Z3759,Z188,Z188⟩,⟨(R Z1091 u81 81),Z5330,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1858,Z6000,Z1858,Z1858⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6939 u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z347,Z4512,Z347,Z347⟩,⟨(R u96 Z1245 96),Z5472,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2024 u119 119),(R Z6202 u74 74),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2993 u121 121),Z7128,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u9 Z630 9),Z4837,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u89 Z1504 89),Z5706,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2248 48),Z6440,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u61 Z3164 61),(R (R Z7275 u74 74) u105 105),(R u61 Z3164 61),(R u61 Z3164 61)⟩⟩,⟨⟨(R Z934 u81 81),Z5101,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5831,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2411 48),Z6746,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3495,Z7589,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z244,Z3818,Z244,Z244⟩,⟨Z1133,Z5368,Z1133,Z1133⟩,⟨Z1905,Z6052,Z1905,Z1905⟩,⟨(R u118 Z2768 118),(R Z6975 u105 105),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z380,Z4696,Z380,Z380⟩,⟨Z1351,Z5531,Z1351,Z1351⟩,⟨(R u112 Z2058 112),Z6310,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3031,(R Z7189 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z676,Z4878,Z676,Z676⟩,⟨(R u96 Z1547 96),Z5742,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),Z6472,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7417,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z985 u81 81),Z5164,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1760,Z5852,Z1760,Z1760⟩,⟨(R u48 Z2471 48),(R Z6786 u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3524,Z7650,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3564,Z7658,(R u65 Z23 65)⟩,⟨Z993,Z5185,Z993,Z993⟩,⟨Z1770,Z5859,Z1770,Z1770⟩,⟨(R u112 Z2476 112),Z6798,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z267,Z3825,Z267,Z267⟩,⟨(R u118 Z1140 118),Z5374,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1918,Z6066,Z1918,Z1918⟩,⟨(R u118 Z2776 118),Z6998,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z392,Z4736,Z392,Z392⟩,⟨(R (R Z1381 u11 11) u25 25),Z5541,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u112 Z2070 112),Z6320,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3046 u121 121),(R (R Z7195 u74 74) u105 105),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z705,Z4897,Z705,Z705⟩,⟨(R u96 Z1558 96),Z5747,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u61 Z2305 61),Z6536,(R u61 Z2305 61),(R u61 Z2305 61)⟩,⟨Z3320,Z7428,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3639,Z7770,(R u75 (R u65 Z125 65) 75)⟩,⟨Z1028,Z5230,Z1028,Z1028⟩,⟨Z1813,Z5907,Z1813,Z1813⟩,⟨(R u113 Z2513 113),(R Z6849 u105 105),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z291,Z3861,Z291,Z291⟩,⟨Z1185,Z5403,Z1185,Z1185⟩,⟨Z1957,Z6120,Z1957,Z1957⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z7043 u74 74),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨(R u75 Z544 75),Z4770,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1418 32),Z5570,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2146,Z6364,Z2146,Z2146⟩,⟨Z3077,(R (R Z7220 u74 74) u105 105),Z3077,Z3077⟩⟩,⟨⟨(R u75 Z767 75),Z4971,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1603 96),Z5775,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z6604 u105 105),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3384,Z7476,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z177,Z3668,Z177,Z177⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5293,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1844,Z5978,Z1844,Z1844⟩,⟨(R u113 Z2615 113),(R Z6904 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4032,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1218 32),Z5423,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u55 Z1993 55),Z6164,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2950,Z7085,Z2950,Z2950⟩⟩,⟨⟨Z591,Z4812,Z591,Z591⟩,⟨(R u96 Z1456 96),Z5652,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,Z6412,Z2203,Z2203⟩,⟨(R u61 Z3112 61),(R Z7255 u74 74),(R u61 Z3112 61),(R u61 Z3112 61)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5074,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5810,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z6721,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3451,Z7544,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z193,Z3764,Z193,Z193⟩,⟨Z1101,Z5335,Z1101,Z1101⟩,⟨Z1866,Z6020,Z1866,Z1866⟩,⟨Z2676,(R Z6952 u105 105),Z2676,Z2676⟩⟩,⟨⟨Z352,Z4572,Z352,Z352⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5502,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2029 u119 119),(R Z6210 u74 74),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2999,Z7137,Z2999,Z2999⟩⟩,⟨⟨Z652,Z4853,Z652,Z652⟩,⟨(R u32 Z1520 32),Z5720,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),Z6454,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3207 u125 125),Z7399,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5110,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5836,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R Z6754 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3503,(R Z7598 u105 105),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3613,(R Z7670 u105 105),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1014,Z5192,Z1014,Z1014⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5863,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6808,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z276,Z3830,Z276,Z276⟩,⟨Z1149,Z5379,Z1149,Z1149⟩,⟨Z1923,(R Z6076 u105 105),Z1923,Z1923⟩,⟨(R u118 Z2782 118),Z7006,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z404,Z4750,Z404,Z404⟩,⟨(R u89 Z1390 89),Z5550,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2076 112),(R Z6324 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3051 u121 121),(R Z7202 u74 74),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z721,Z4906,Z721,Z721⟩,⟨(R u32 Z1573 32),Z5751,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2310,Z6546,Z2310,Z2310⟩,⟨Z3331,(R Z7446 u105 105),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3645,(R Z7780 u105 105),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1035,Z5248,Z1035,Z1035⟩,⟨Z1818,Z5954,Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R Z6863 u105 105),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z295,Z3868,Z295,Z295⟩,⟨Z1195,Z5408,Z1195,Z1195⟩,⟨Z1963,Z6132,Z1963,Z1963⟩,⟨(R Z2866 u54 54),(R Z7047 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u75 Z555 75),Z4779,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u32 Z1425 32),Z5577,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2159,Z6372,Z2159,Z2159⟩,⟨Z3087,(R Z7228 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5028,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1607 96),Z5779,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),Z6624,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3392,Z7492,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z181,Z3677,Z181,Z181⟩,⟨Z1076,Z5305,Z1076,Z1076⟩,⟨Z1848,Z5989,Z1848,Z1848⟩,⟨Z2628,(R Z6909 u74 74),Z2628,Z2628⟩⟩,⟨⟨Z333,Z4224,Z333,Z333⟩,⟨(R u96 Z1232 96),Z5430,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2004,(R Z6184 u74 74),Z2004,Z2004⟩,⟨Z2965,Z7097,Z2965,Z2965⟩⟩,⟨⟨(R Z617 u74 74),Z4817,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u61 Z1475 61),Z5671,(R u61 Z1475 61),(R u61 Z1475 61)⟩,⟨(R u75 Z2225 75),Z6420,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u61 Z3121 61),(R Z7262 u74 74),(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z923,Z5088,Z923,Z923⟩,⟨(R u96 Z1652 96),Z5823,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),(R Z6731 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3460,Z7568,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3771,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1122,Z5339,Z1122,Z1122⟩,⟨Z1873,(R Z6034 u74 74),Z1873,Z1873⟩,⟨Z2680,Z6961,Z2680,Z2680⟩⟩,⟨⟨Z357,Z4596,Z357,Z357⟩,⟨(R Z1330 u25 25),Z5513,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2039 48),(R Z6228 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3009,(R Z7145 u105 105),Z3009,Z3009⟩⟩,⟨⟨Z660,Z4859,Z660,Z660⟩,⟨(R u32 Z1530 32),Z5728,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2273 112),Z6462,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u61 (R u55 Z3226 55) 61),(R Z7404 u105 105),(R u61 (R u55 Z3226 55) 61),(R u61 (R u55 Z3226 55) 61)⟩⟩,⟨⟨Z969,Z5142,Z969,Z969⟩,⟨Z1749,Z5845,Z1749,Z1749⟩,⟨(R u112 Z2436 112),(R Z6758 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3512,(R Z7612 u105 105),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3617,(R Z7734 u105 105),(R u65 Z67 65)⟩,⟨Z1018,Z5211,Z1018,Z1018⟩,⟨Z1799,Z5867,Z1799,Z1799⟩,⟨(R u112 Z2484 112),Z6820,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z283,Z3849,Z283,Z283⟩,⟨(R u55 Z1161 55),Z5389,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z1931,Z6096,Z1931,Z1931⟩,⟨(R u118 Z2786 118),(R Z7016 u105 105),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4757,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5558,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u9 Z2093 9),Z6340,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3056,(R Z7207 u74 74),Z3056,Z3056⟩⟩,⟨⟨(R Z746 u11 11),Z4932,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1577 32),Z5764,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u61 Z2314 61),Z6570,(R u61 Z2314 61),(R u61 Z2314 61)⟩,⟨Z3339,Z7455,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z159,Z3652,(R Z7801 u105 105),Z159⟩,⟨Z1039,Z5267,Z1039,Z1039⟩,⟨Z1822,Z5960,Z1822,Z1822⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6888,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z299,Z3872,Z299,Z299⟩,⟨(R Z1199 u119 119),Z5412,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u118 Z1969 118),Z6140,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 Z2895 49),Z7069,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4790,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1432 32),Z5582,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z6376 u105 105),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3100,(R Z7232 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5053,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1633 32),Z5784,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2362 48),Z6664,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3397,Z7502,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z185,Z3719,Z185,Z185⟩,⟨Z1083,Z5313,Z1083,Z1083⟩,⟨Z1854,Z5994,Z1854,Z1854⟩,⟨Z2648,(R Z6915 u74 74),Z2648,Z2648⟩⟩,⟨⟨Z341,Z4392,Z341,Z341⟩,⟨(R u96 Z1241 96),Z5463,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2016,(R Z6194 u74 74),Z2016,Z2016⟩,⟨Z2985,Z7109,Z2985,Z2985⟩⟩,⟨⟨Z622,Z4821,Z622,Z622⟩,⟨(R u89 Z1498 89),Z5701,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u75 Z2235 75),(R Z6424 u105 105),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u61 (R Z3130 u53 53) 61),(R Z7269 u74 74),(R u61 (R Z3130 u53 53) 61),(R u61 (R Z3130 u53 53) 61)⟩⟩,⟨⟨(R Z931 u81 81),Z5093,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1656 96),Z5828,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),Z6740,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3488,Z7572,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3794,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u118 Z1128 118),Z5360,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6046,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2762 118),Z6968,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z377,Z4656,Z377,Z377⟩,⟨(R u89 Z1340 89),Z5524,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2047 48),Z6300,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3021 u51 51),(R Z7155 u105 105),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R Z667 u73 73),Z4870,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1534 32),Z5738,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),(R Z6467 u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3264,Z7414,Z3264,Z3264⟩⟩,⟨⟨Z982,Z5148,Z982,Z982⟩,⟨Z1756,Z5849,Z1756,Z1756⟩,⟨(R u48 Z2461 48),Z6780,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3519,Z7643,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3632,(R Z7748 u105 105),(R u65 Z115 65)⟩,⟨Z1023,Z5224,Z1023,Z1023⟩,⟨Z1809,Z5871,Z1809,Z1809⟩,⟨(R u113 Z2506 113),Z6839,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z287,Z3856,Z287,Z287⟩,⟨(R u55 Z1167 55),Z5396,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z1950 u54 54),Z6112,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u55 Z2807 55),(R Z7038 u74 74),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z471,Z4763,Z471,Z471⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5563,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R Z2104 u33 33),Z6352,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3067,(R Z7215 u74 74),Z3067,Z3067⟩⟩,⟨⟨(R u75 Z761 75),Z4952,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1599 96),Z5769,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2342 u105 105) u125 125),Z6578,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3357,Z7465,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3660,(R Z7830 u105 105),(R (R Z164 u2 2) u3 3)⟩,⟨Z1044,Z5280,Z1044,Z1044⟩,⟨Z1830,Z5970,Z1830,Z1830⟩,⟨(R u113 Z2558 113),(R Z6894 u105 105),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z310,Z3878,Z310,Z310⟩,⟨(R u32 Z1209 32),Z5416,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1988,Z6148,Z1988,Z1988⟩,⟨(R u49 Z2907 49),Z7076,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z565,Z4803,Z565,Z565⟩,⟨(R u96 Z1446 96),Z5624,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2188 u74 74),Z6396,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u61 Z3106 61),(R Z7249 u74 74),(R u61 Z3106 61),(R u61 Z3106 61)⟩⟩,⟨⟨Z883,Z5065,Z883,Z883⟩,⟨(R u96 Z1644 96),Z5788,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),Z6713,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3433,Z7525,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z189,Z3760,Z189,Z189⟩,⟨(R Z1093 u81 81),Z5331,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1859,(R Z6002 u105 105),Z1859,Z1859⟩,⟨Z2664,Z6940,Z2664,Z2664⟩⟩,⟨⟨Z348,Z4516,Z348,Z348⟩,⟨(R u96 Z1247 96),Z5483,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2025,(R (R Z6205 u74 74) u105 105),Z2025,Z2025⟩,⟨(R Z2994 u121 121),Z7129,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u9 Z631 9),Z4839,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1506,Z5707,Z1506,Z1506⟩,⟨(R u48 Z2249 48),Z6441,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u61 Z3165 61),(R (R Z7276 u74 74) u105 105),(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨Z936,Z5104,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5832,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2428 112),(R Z6749 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3496,(R Z7590 u105 105),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z247,Z3820,Z247,Z247⟩,⟨(R u118 Z1134 118),Z5369,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1906,Z6054,Z1906,Z1906⟩,⟨(R u118 Z2769 118),Z6976,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z382,Z4708,Z382,Z382⟩,⟨(R Z1359 u74 74),Z5534,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2061 112),Z6312,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3032,(R Z7190 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z678,Z4882,Z678,Z678⟩,⟨(R u96 Z1548 96),Z5743,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),Z6484,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7421,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z986 u81 81),Z5167,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1761,Z5854,Z1761,Z1761⟩,⟨(R u112 Z2472 112),Z6787,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3525,Z7652,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3569,(R Z7660 u105 105),(R u65 Z24 65)⟩,⟨Z999,Z5186,Z999,Z999⟩,⟨(R (R Z1786 u33 33) u51 51),Z5860,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R Z6799 u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3827,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u118 Z1141 118),Z5376,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1919,Z6068,Z1919,Z1919⟩,⟨(R u118 Z2779 118),Z6999,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z400,Z4737,Z400,Z400⟩,⟨(R (R Z1383 u11 11) u25 25),Z5543,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u112 Z2071 112),(R Z6321 u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3047 u121 121),(R Z7196 u74 74),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z706,Z4900,Z706,Z706⟩,⟨(R u96 Z1559 96),Z5748,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2306,Z6540,Z2306,Z2306⟩,⟨Z3322,Z7432,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,Z7774,(R u65 Z126 65)⟩,⟨Z1029,Z5231,Z1029,Z1029⟩,⟨Z1814,Z5930,Z1814,Z1814⟩,⟨(R u113 Z2516 113),Z6854,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z292,Z3862,Z292,Z292⟩,⟨Z1186,Z5404,Z1186,Z1186⟩,⟨(R u118 Z1958 118),Z6122,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2840,(R Z7044 u74 74),Z2840,Z2840⟩⟩,⟨⟨(R u75 Z545 75),Z4774,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1419 32),Z5573,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2151,Z6366,Z2151,Z2151⟩,⟨Z3078,(R Z7221 u74 74),Z3078,Z3078⟩⟩,⟨⟨(R u75 Z769 75),Z4978,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1604 96),Z5776,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2347 u105 105) u125 125),Z6606,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3385,Z7477,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z178,Z3670,Z178,Z178⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5298,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1845,Z5980,Z1845,Z1845⟩,⟨(R u113 Z2616 113),(R Z6905 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,Z4096,Z329,Z329⟩,⟨(R u32 Z1219 32),Z5424,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u55 Z1994 55),(R Z6174 u74 74),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2958,Z7087,Z2958,Z2958⟩⟩,⟨⟨(R u75 Z599 75),Z4814,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1457 96),Z5658,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2212 u11 11),Z6414,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u61 Z3115 61),(R Z7257 u74 74),(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z920,Z5078,Z920,Z920⟩,⟨(R u96 Z1649 96),Z5813,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),(R Z6724 u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3452,(R Z7546 u105 105),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3765,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1117 u54 54),Z5336,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1869,Z6024,Z1869,Z1869⟩,⟨Z2677,Z6953,Z2677,Z2677⟩⟩,⟨⟨Z353,Z4576,Z353,Z353⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5505,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2030,(R Z6212 u74 74),Z2030,Z2030⟩,⟨Z3002,(R Z7138 u105 105),Z3002,Z3002⟩⟩,⟨⟨Z654,Z4854,Z654,Z654⟩,⟨(R u32 Z1521 32),Z5724,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),Z6456,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3211,Z7401,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5114,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5837,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R Z6755 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3505,Z7603,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3614,(R Z7671 u105 105),(R u65 Z62 65)⟩,⟨Z1015,Z5193,Z1015,Z1015⟩,⟨Z1796,Z5864,Z1796,Z1796⟩,⟨(R u112 Z2481 112),Z6809,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z277,Z3831,Z277,Z277⟩,⟨(R u55 Z1152 55),Z5380,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z1924,Z6078,Z1924,Z1924⟩,⟨(R u118 Z2783 118),Z7007,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z405,Z4751,Z405,Z405⟩,⟨(R u75 Z1394 75),Z5555,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2086,Z6326,Z2086,Z2086⟩,⟨Z3052,(R Z7203 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z723 u74 74),Z4916,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1574 32),Z5752,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u61 Z2311 61),Z6548,(R u61 Z2311 61),(R u61 Z2311 61)⟩,⟨Z3333,Z7451,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,Z7794,(R u65 Z130 65)⟩,⟨Z1036,Z5253,Z1036,Z1036⟩,⟨Z1819,Z5955,Z1819,Z1819⟩,⟨(R u113 Z2551 113),(R Z6866 u105 105),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z296,Z3869,Z296,Z296⟩,⟨(R Z1196 u119 119),Z5409,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u118 Z1966 118),Z6134,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2878 118),(R Z7050 u74 74),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u75 Z557 75),Z4784,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1426 32),Z5579,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2176,(R Z6373 u105 105),Z2176,Z2176⟩,⟨Z3092,(R Z7229 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5030,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1608 96),Z5780,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2359 48),(R Z6632 u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3393,Z7493,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z182,Z3703,Z182,Z182⟩,⟨Z1077,Z5306,Z1077,Z1077⟩,⟨Z1850,Z5990,Z1850,Z1850⟩,⟨Z2645,(R (R Z6910 u74 74) u105 105),Z2645,Z2645⟩⟩,⟨⟨Z335,Z4236,Z335,Z335⟩,⟨(R u96 Z1235 96),Z5436,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2007,(R Z6185 u74 74),Z2007,Z2007⟩,⟨(R Z2970 u50 50),Z7099,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z618,Z4818,Z618,Z618⟩,⟨(R u61 Z1481 61),Z5679,(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨Z2232,(R Z6421 u105 105),Z2232,Z2232⟩,⟨(R u61 Z3124 61),(R Z7263 u74 74),(R u61 Z3124 61),(R u61 Z3124 61)⟩⟩,⟨⟨Z926,Z5089,Z926,Z926⟩,⟨(R u96 Z1653 96),Z5824,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z6734,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3462,Z7569,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3773,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1124,Z5351,Z1124,Z1124⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6036 u74 74),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6962,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z359,Z4620,Z359,Z359⟩,⟨(R u89 Z1335 89),Z5514,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2041 48),Z6294,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3011,Z7146,Z3011,Z3011⟩⟩,⟨⟨Z664,Z4860,Z664,Z664⟩,⟨(R u32 Z1531 32),Z5730,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),Z6464,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3259 u119 119) u125 125),Z7405,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z971,Z5143,Z971,Z971⟩,⟨Z1750,Z5846,Z1750,Z1750⟩,⟨(R u112 Z2437 112),(R Z6761 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3514,(R Z7615 u105 105),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3618,Z7739,(R u65 Z68 65)⟩,⟨Z1019,Z5213,Z1019,Z1019⟩,⟨Z1800,Z5868,Z1800,Z1800⟩,⟨(R u112 Z2485 112),(R Z6822 u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z284,Z3852,Z284,Z284⟩,⟨(R u55 Z1163 55),Z5392,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z1933,(R Z6102 u74 74),Z1933,Z1933⟩,⟨(R u55 Z2795 55),(R Z7019 u105 105),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z4758,(R (R (R u9 Z429 9) u11 11) u25 25),(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R u89 Z1399 89),Z5560,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u9 Z2096 9),Z6342,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3060,(R (R Z7208 u74 74) u105 105),Z3060,Z3060⟩⟩,⟨⟨(R Z747 u11 11),Z4937,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1578 32),Z5765,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u61 Z2315 61),Z6572,(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨Z3341,Z7458,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z160,Z3654,Z7806,Z160⟩,⟨Z1040,Z5269,Z1040,Z1040⟩,⟨Z1824,(R Z5961 u74 74),Z1824,Z1824⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6891,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R Z1200 u119 119),Z5413,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1972,(R Z6142 u105 105),Z1972,Z1972⟩,⟨(R u61 (R u49 Z2898 49) 61),Z7072,(R u61 (R u49 Z2898 49) 61),(R u61 (R u49 Z2898 49) 61)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4794,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1440 96),Z5583,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2185 u74 74) u105 105),Z6378,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3101,(R Z7235 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5056,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1636 32),Z5785,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2363 48),Z6666,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3399,(R Z7505 u105 105),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z186,Z3756,Z186,Z186⟩,⟨Z1088,Z5318,Z1088,Z1088⟩,⟨Z1856,Z5996,Z1856,Z1856⟩,⟨(R (R Z2650 u50 50) u51 51),Z6933,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z342,Z4396,Z342,Z342⟩,⟨(R u96 Z1242 96),Z5464,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2018,(R Z6196 u74 74),Z2018,Z2018⟩,⟨Z2988,Z7110,Z2988,Z2988⟩⟩,⟨⟨(R u9 Z625 9),Z4822,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1500,Z5702,Z1500,Z1500⟩,⟨(R Z2236 u105 105),Z6426,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u61 (R Z3131 u53 53) 61),(R Z7270 u74 74),(R u61 (R Z3131 u53 53) 61),(R u61 (R Z3131 u53 53) 61)⟩⟩,⟨⟨(R Z932 u81 81),Z5095,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1657 96),Z5829,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),(R Z6741 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3489,Z7576,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3799,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u118 Z1130 118),Z5362,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1899,Z6048,Z1899,Z1899⟩,⟨(R u118 Z2763 118),Z6969,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z378,Z4664,Z378,Z378⟩,⟨(R u89 Z1342 89),Z5526,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2048 48),Z6302,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3023 u51 51),(R Z7156 u105 105),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R Z669 u73 73),Z4875,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1535 32),Z5740,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),(R Z6468 u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7415,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z983 u81 81),Z5156,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1757,Z5850,Z1757,Z1757⟩,⟨(R u48 Z2462 48),Z6781,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3521,(R Z7645 u105 105),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3633,(R Z7751 u105 105),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1024,Z5225,Z1024,Z1024⟩,⟨Z1810,Z5872,Z1810,Z1810⟩,⟨(R u113 Z2507 113),(R Z6841 u105 105),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z288,Z3858,Z288,Z288⟩,⟨Z1175,Z5399,Z1175,Z1175⟩,⟨Z1951,Z6114,Z1951,Z1951⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R Z7039 u74 74),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩⟩,⟨⟨Z472,Z4767,Z472,Z472⟩,⟨(R u75 Z1403 75),Z5564,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2136,Z6354,Z2136,Z2136⟩,⟨Z3073,(R Z7217 u74 74),Z3073,Z3073⟩⟩,⟨⟨(R u75 Z762 75),Z4953,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1600 96),Z5770,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2343 u105 105),Z6580,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3359,(R Z7468 u105 105),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3661,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5287,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1832,Z5972,Z1832,Z1832⟩,⟨(R u113 Z2603 113),Z6895,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z320,Z3881,Z320,Z320⟩,⟨(R u32 Z1210 32),Z5417,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u55 Z1989 55),Z6158,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u61 (R u49 Z2910 49) 61),Z7080,(R u61 (R u49 Z2910 49) 61),(R u61 (R u49 Z2910 49) 61)⟩⟩,⟨⟨Z579,Z4804,Z579,Z579⟩,⟨(R u96 Z1450 96),Z5631,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z6402,Z2189,Z2189⟩,⟨(R u61 Z3108 61),(R (R Z7250 u74 74) u105 105),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5068,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1645 96),Z5791,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),(R Z6714 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3434,Z7529,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z190,Z3761,Z190,Z190⟩,⟨(R Z1094 u81 81),Z5332,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1860,Z6006,Z1860,Z1860⟩,⟨Z2670,Z6944,Z2670,Z2670⟩⟩,⟨⟨Z349,Z4528,Z349,Z349⟩,⟨(R u89 Z1281 89),Z5484,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2026 u119 119),(R (R Z6206 u74 74) u105 105),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z2995 u121 121),(R Z7130 u105 105),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z634,Z4848,Z634,Z634⟩,⟨(R u89 Z1509 89),Z5712,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2253 48),Z6442,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3184 u54 54),(R Z7280 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z941,Z5106,Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5833,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2429 112),(R Z6750 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3498,Z7594,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z261,Z3821,Z261,Z261⟩,⟨(R u118 Z1137 118),Z5370,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1907,Z6056,Z1907,Z1907⟩,⟨(R u118 Z2770 118),Z6992,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z386,Z4720,Z386,Z386⟩,⟨Z1360,Z5537,Z1360,Z1360⟩,⟨(R u112 Z2064 112),Z6314,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3034,(R Z7192 u74 74),Z3034,Z3034⟩⟩,⟨⟨Z694,Z4884,Z694,Z694⟩,⟨(R u96 Z1549 96),Z5744,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,Z6486,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7424,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z988 u81 81),Z5171,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1762,Z5855,Z1762,Z1762⟩,⟨(R u112 Z2473 112),Z6790,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3528,(R Z7653 u105 105),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39113 ok39113)
