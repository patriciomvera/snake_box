import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s36116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 1062931982679588886) (lf 57349)) (node (lf 89464347790445215167578120) (lf 954875282128011340) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 99135754527527676485861384) (lf 9372026955618059157562) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1712289) (lf 8707502788712033533960) (lf 1712289) (lf 1712289))) (node (node (lf 81000834017446539126980612) (lf 3178861) (lf 8781713118765142343716) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 9371729694952907980816) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 141296371941384) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 9224416946743304585224) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 15944596496389) (lf 819744752580083736) (lf 1126030756914511922) (lf 15944596496389)) (node (lf 94300641405253634983526424) (lf 9150296715071022415900) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1777877) (lf 1157552657516003348) (lf 1777877) (lf 1777877)) (node (lf 69827377979451) (lf 1044912087283597324) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119859250970780) (lf 918828892922937388) (lf 119859250970780) (lf 119859250970780)) (node (lf 516157) (lf 8855401018067335692328) (lf 516157) (lf 516157)) (node (lf 8389369947) (lf 909834887673495620) (lf 8389369947) (lf 8389369947)) (node (lf 3482023) (lf 8781695092272004923406) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 882787998256103446) (lf 1543577607)) (node (lf 3959808045) (lf 1144030864524427348) (lf 3959808045) (lf 3959808045)) (node (lf 8560262142083443769540) (lf 9372081006510169096264) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361843598065704) (lf 7305586267904576503816) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 918828892453732493) (lf 3252619) (lf 1062957271447273510) (lf 918828892453732493)) (node (lf 11879686289) (lf 7526974227183351070744) (lf 11879686289) (lf 11879686289)) (node (lf 122609439695047) (lf 141296639819788) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279995991998988336) (lf 666609714020384780) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1237015) (lf 810737553593761820) (lf 1071964471373447236) (lf 1237015)) (node (lf 8254873651) (lf 9298077833243826683932) (lf 8254873651) (lf 8254873651)) (node (lf 14564384967) (lf 90170758316068) (lf 14564384967) (lf 14564384967)) (node (lf 2072701) (lf 7305586271203111387150) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 963865988708352046) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 9298059827641410191404) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 1157552660871446598) (lf 14832738461) (lf 14832738461)) (node (lf 3440913) (lf 738671706104954900) (lf 3440913) (lf 3440913)))) (node (node (node (lf 79790579942186610048679940) (lf 3293515) (lf 1044925280483065892) (lf 79790579942186610048679940)) (node (lf 97318390243469) (lf 6346364587667236257808) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053955576194228362) (lf 9150666042126304673878) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16040943819) (lf 74770146443272) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124972175) (lf 3539325) (lf 1126027458379579430) (lf 113810124972175)) (node (lf 12416622757) (lf 9371657641756916432920) (lf 12416622757) (lf 12416622757)) (node (lf 5436465225) (lf 725160913396727822) (lf 5436465225) (lf 5436465225)) (node (lf 1007735) (lf 8781388846397831544844) (lf 1007735) (lf 1007735))) (node (node (lf 117659959230615) (lf 819744752982736926) (lf 8781713139655863271498) (lf 117659959230615)) (node (lf 12685107381) (lf 7527046288075924013086) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 1157562554194542628) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186097745982) (lf 909805195020779534) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270365) (lf 1135006073083625524) (lf 270365) (lf 270365)) (node (lf 1459208065542299652) (lf 9371864819434403758126) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967070927) (lf 141300801126474) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 909808493555761172) (lf 3490077) (lf 3490077)))) (node (node (node (lf 122891) (lf 3490139) (lf 8781532974780047196196) (lf 122891)) (node (lf 3154436111) (lf 6862900443329807499280) (lf 3154436111) (lf 3154436111)) (node (lf 130305886871749) (lf 1157506477221642248) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 1125974681821003784) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 82209907429036952849055752) (lf 900809545336029200) (lf 1071965570347876402) (lf 82209907429036952849055752)) (node (lf 104465954168982) (lf 7896134288639582126104) (lf 104465954168982) (lf 104465954168982)) (node (lf 16174948553) (lf 1157554856136638478) (lf 16174948553) (lf 16174948553)) (node (lf 66528440148023) (lf 1062926485121548300) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7969714099905612644488) (lf 837761900606865448) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228309023) (lf 7822257243650597011486) (lf 4228309023) (lf 4228309023)) (node (lf 12765696389844770185290) (lf 137447141064737) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 2105593) (lf 8560172033800502018062) (lf 2105593) (lf 2105593))) (node (node (lf 810742502202319010) (lf 954865386523361338) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 127007486189767) (lf 9371783759039157452854) (lf 127007486189767) (lf 127007486189767)) (node (lf 729169) (lf 6051162634893771505672) (lf 729169) (lf 729169)) (node (lf 3260711) (lf 909808496508747796) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1327242) (lf 3227961) (lf 882787994900512790) (lf 1327242)) (node (lf 128104984289445) (lf 1117004868713644108) (lf 128104984289445) (lf 128104984289445)) (node (lf 110514274869385) (lf 9298077857433082495048) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 5534689829625983565832) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787531) (lf 3342701) (lf 1125990074984349732) (lf 112709673787531)) (node (lf 7583703087) (lf 9150485859658302554128) (lf 7583703087) (lf 7583703087)) (node (lf 43435743043599) (lf 725160913262510092) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773255855) (lf 5534662810227242549260) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46731190509573) (lf 927831143637172248) (lf 891820486278299716) (lf 46731190509573)) (node (lf 16711622839) (lf 7895981168451274506268) (lf 16711622839) (lf 16711622839)) (node (lf 1745093) (lf 738672804677034006) (lf 1745093) (lf 1745093)) (node (lf 8523833435) (lf 1071933685047869452) (lf 8523833435) (lf 8523833435))) (node (node (lf 51129237020685) (lf 981879287706239020) (lf 51129237020685) (lf 51129237020685)) (node (lf 1056831) (lf 9372026945722454507560) (lf 1056831) (lf 1056831)) (node (lf 6241820701) (lf 1157554859760517188) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 1062927585304739854) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 9224263832052555104278) (lf 2617368583)) (node (lf 163831125229578) (lf 1135024764781297750) (lf 163831125229578) (lf 163831125229578)) (node (lf 8560262142083443769480) (lf 9150666036628746534988) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803241) (lf 675614718815289352) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 25839664226311) (lf 3449251) (lf 909835981346619430) (lf 25839664226311)) (node (lf 16174686353) (lf 6198817661073102192664) (lf 16174686353) (lf 16174686353)) (node (lf 131405532717199) (lf 891801246301208588) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107217) (lf 666609718583787532) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47832447000599) (lf 918823944650850332) (lf 8707773038774536716358) (lf 47832447000599)) (node (lf 137451705696443) (lf 7896161312436369653788) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967038103) (lf 882795697723179044) (lf 14967038103) (lf 14967038103)) (node (lf 14020102025498287898684) (lf 738668406764765198) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 10551960982613844549646) (lf 1135002774548742190) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1515697) (lf 9371864818334892130348) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 1157555959406379078) (lf 6376087639) (lf 6376087639)) (node (lf 3277077) (lf 8707601874500905631764) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110511187435657) (lf 3457357) (lf 882795691481907236) (lf 110511187435657)) (node (lf 130304812884133) (lf 7895891089861657165840) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132458688581) (lf 9298276037806919712880) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930605) (lf 1044909887320277000) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783713206245908618) (lf 3473791) (lf 1126030756914511910) (lf 783713206245908618)) (node (lf 12148056213) (lf 7895963151853741735960) (lf 12148056213) (lf 12148056213)) (node (lf 7583965261) (lf 738678859104550926) (lf 7583965261) (lf 7583965261)) (node (lf 16980582581) (lf 882782497342275596) (lf 16980582581) (lf 16980582581))) (node (node (lf 13745439023113) (lf 927831144039825438) (lf 1062977063327989864) (lf 13745439023113)) (node (lf 12685058221) (lf 8855211861385427648542) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 107762944606246) (lf 14564384969) (lf 14564384969)) (node (lf 140204578693311) (lf 78073244729358) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1319069) (lf 918834390481076278) (lf 1319069) (lf 1319069)) (node (lf 116561924391109) (lf 9371873826633658515502) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587351) (lf 1071984262045827105) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 81371779710996) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1155211) (lf 3318163) (lf 8560181053094384680996) (lf 1155211)) (node (lf 7449468943) (lf 7895918111459421437968) (lf 7449468943) (lf 7449468943)) (node (lf 130305886871693) (lf 74775448043528) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930401964) (lf 9224254817156718952456) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 114908697059465) (lf 963859940119330832) (lf 1062960569982206002) (lf 114908697059465)) (node (lf 104465954168982) (lf 9372026936926361485336) (lf 104465954168982) (lf 104465954168982)) (node (lf 14698602709) (lf 88520216461326) (lf 14698602709) (lf 14698602709)) (node (lf 69826975031351) (lf 7305793435686459179020) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10671595659) (lf 954855490918711336) (lf 10671595659) (lf 10671595659)) (node (lf 8523341855) (lf 9372026940224896368670) (lf 8523341855) (lf 8523341855)) (node (lf 1810651) (lf 141300532297778) (lf 1810651) (lf 1810651)) (node (lf 3195139) (lf 9224254820455253835790) (lf 3195139) (lf 3195139))) (node (node (lf 30239724216359) (lf 1135009371618508858) (lf 30239724216359) (lf 30239724216359)) (node (lf 126458200129735) (lf 9371864823832450269238) (lf 126458200129735) (lf 126458200129735)) (node (lf 1827033) (lf 8559919828922833928200) (lf 1827033) (lf 1827033)) (node (lf 3424553) (lf 1125981278891327508) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 4630585349) (lf 3350935) (lf 1071939182068645910) (lf 4630585349)) (node (lf 128104984289417) (lf 1080977171206242382) (lf 128104984289417) (lf 128104984289417)) (node (lf 119310502125705) (lf 8855401035659521736776) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 7231790284410349322248) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293082253) (lf 3309935) (lf 127550328553510) (lf 95118293082253)) (node (lf 3288670225) (lf 9372026932528314974224) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465358) (lf 1157507577001721868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9372026984762365821102) (lf 7305550241306580729868) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 99516339658901) (lf 1080953530968047640) (lf 909834884787814468) (lf 99516339658901)) (node (lf 12416524441) (lf 7895990175650529263644) (lf 12416524441) (lf 12416524441)) (node (lf 14564368533) (lf 141297310908438) (lf 14564368533) (lf 14564368533)) (node (lf 140204713140411) (lf 666610813532012558) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10478164998020239958028) (lf 1144008874291871788) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 466977) (lf 7527055302971760164908) (lf 466977) (lf 466977)) (node (lf 14832853205) (lf 1126007667169984545) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 1125977980356444174) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 1062931983351250966) (lf 4765048839)) (node (lf 4094009381) (lf 1117024659922944112) (lf 4094009381) (lf 4094009381)) (node (lf 43435877294091) (lf 9372081008709192351820) (lf 43435877294091) (lf 43435877294091)) (node (lf 1117024664621465768) (lf 7231862342004387381256) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 43433863667727) (lf 3187075) (lf 108859570569254) (lf 43433863667727)) (node (lf 3959873587) (lf 6862900447727854010392) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297862) (lf 1062926485121409036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856721) (lf 675616917838544908) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84023517546408279848181766) (lf 981874339434151964) (lf 8781695123058330501190) (lf 84023517546408279848181766)) (node (lf 4094124061) (lf 9372026939125384740892) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 1044925284308811812) (lf 1777753) (lf 1777753)) (node (lf 9445872513899808129212) (lf 7453223274187839537166) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14966579351) (lf 900818892459933748) (lf 14966579351) (lf 14966579351)) (node (lf 2105521) (lf 9298122878036193493036) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 1157562556476244038) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 882786895388786708) (lf 3424537) (lf 3424537)))) (node (node (node (lf 109961364504713) (lf 3457359) (lf 1062939679261081636) (lf 109961364504713)) (node (lf 1062952877965025444) (lf 7600761199080276983824) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928551661581) (lf 88519813898248) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639371844329504812) (lf 1125974681820905480) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 927837191354310794) (lf 734172510832263184) (lf 1044942872669356082) (lf 927837191354310794)) (node (lf 65424767508519) (lf 7600842268271616311320) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965201) (lf 882783596853862414) (lf 7583965201) (lf 7583965201)) (node (lf 16913465524) (lf 1062926485121449996) (lf 16913465524) (lf 16913465524))) (node (node (lf 84628054252200188107210760) (lf 1080953531370700830) (lf 1071986461606002796) (lf 84628054252200188107210760)) (node (lf 16980091053) (lf 7600842271570151194654) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 111061479538726) (lf 16711885013) (lf 16711885013)) (node (lf 1153061708313116862) (lf 909805195020877838) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1351717) (lf 981884785264377910) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9372026949020989390894) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 1157555961956515948) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 8560172037099036901396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1663115) (lf 3440993) (lf 8560199067492894195748) (lf 1663115)) (node (lf 131403519221903) (lf 9371702673355143708688) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 1157532865501102088) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 9224263824355973709832) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114910844559501) (lf 1134996725959720976) (lf 1062977062656868402) (lf 114910844559501)) (node (lf 3825655849) (lf 6346391615862070296604) (lf 3825655849) (lf 3825655849)) (node (lf 1786068) (lf 88520618459156) (lf 1786068) (lf 1786068)) (node (lf 13872528070709319761976) (lf 882782500697964556) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 14698127499) (lf 1116985077504344104) (lf 14698127499) (lf 14698127499)) (node (lf 17114325179) (lf 9150404808059149271080) (lf 17114325179) (lf 17114325179)) (node (lf 14967070923) (lf 141302814277682) (lf 14967070923) (lf 14967070923)) (node (lf 3260675) (lf 891790799464349710) (lf 3260675) (lf 3260675))) (node (node (lf 1384489) (lf 954873083104755784) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 9371909859828724056118) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810649) (lf 5534662808028219293704) (lf 1810649) (lf 1810649)) (node (lf 3162411) (lf 7305649325995941199894) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 2483200005) (lf 3473729) (lf 7453367393773962166294) (lf 2483200005)) (node (lf 1044931881915941000) (lf 963886879429279828) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 119310502109321) (lf 9298239987019668127816) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 9224038644374604775432) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 774704907479523466) (lf 3441009) (lf 137447141163046) (lf 774704907479523466)) (node (lf 11879702697) (lf 6346382606463792283672) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300559) (lf 88520081588236) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946281) (lf 639588120819515404) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 98966516727957) (lf 734173611149213724) (lf 9224416979728653418564) (lf 98966516727957)) (node (lf 1531963) (lf 9371783744745506291740) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 1157555956185153558) (lf 1761367) (lf 1761367)) (node (lf 1144052860663447738) (lf 666610818095415310) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 14832345237) (lf 900815593925050414) (lf 14832345237) (lf 14832345237)) (node (lf 1564857) (lf 9371729710346070769708) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 909835981346619425) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 8559964871516177481748) (lf 3293455) (lf 3293455)))) (node (node (node (lf 22541666230281) (lf 3539273) (lf 1125982378402955286) (lf 22541666230281)) (node (lf 7315365933) (lf 1144050655733727352) (lf 7315365933) (lf 7315365933)) (node (lf 120410416455883) (lf 9372026966613175435342) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960235) (lf 8707601867903835865096) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365067) (lf 3416479) (lf 111058593857574) (lf 87420906365067)) (node (lf 29140480991253) (lf 8043492068447412797464) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125265038) (lf 88520082243596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014928) (lf 7305649320498383061004) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118209782161559) (lf 756694358199435294) (lf 1071965570885075014) (lf 118209782161559)) (node (lf 8389107765) (lf 6715371534432717832222) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 1071946882073083940) (lf 5973401625) (lf 5973401625)) (node (lf 69826975227999) (lf 738668412133474318) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 122608365592727) (lf 963869287243235380) (lf 122608365592727) (lf 122608365592727)) (node (lf 46734412161093) (lf 7600878309163263246382) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 1157554860163170378) (lf 6375989279) (lf 6375989279)) (node (lf 3375389) (lf 81371779612692) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1138699) (lf 3490133) (lf 7305793448880598712356) (lf 1138699)) (node (lf 8707709976289488437388) (lf 6346391609265000529936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 630578723279699976) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 1044909887320375304) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898505) (lf 783715955024183312) (lf 1126007667169984562) (lf 44531361898505)) (node (lf 65424633258007) (lf 7896026202248525037592) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027448465) (lf 909815644944941070) (lf 14027448465) (lf 14027448465)) (node (lf 138555109834932) (lf 882782497342373900) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 101715094462601) (lf 774711505823563816) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228341807) (lf 7896017198347805163550) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 130852689133606) (lf 16711884953) (lf 16711884953)) (node (lf 1056889) (lf 78073244827662) (lf 1056889) (lf 1056889))) (node (node (lf 1315075283132653572) (lf 1144014371850010678) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1468216364308684806) (lf 9371765743541136310324) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1056863) (lf 141303217045614) (lf 1056863) (lf 1056863)) (node (lf 3326245) (lf 9224254823753788719124) (lf 3326245) (lf 3326245)))) (node (node (node (lf 24740957921293) (lf 3539297) (lf 9224281854147646013476) (lf 24740957921293)) (node (lf 130853696299150) (lf 9371720687753653223440) (lf 130853696299150) (lf 130853696299150)) (node (lf 8707800064226900869260) (lf 1044923633363648520) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1648379043718479918) (lf 909801899438981128) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7674638256168252850316) (lf 756694357796782104) (lf 1071986461069115442) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 7526983236581629083676) (lf 8120639541) (lf 8120639541)) (node (lf 12544200349672429617172) (lf 1157532866306408468) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1153058409375531192) (lf 891789699952721932) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14698373279) (lf 810742501865848876) (lf 14698373279) (lf 14698373279)) (node (lf 12819226783) (lf 9298059825442386935848) (lf 12819226783) (lf 12819226783)) (node (lf 2056411) (lf 17247944754) (lf 2056411) (lf 2056411)) (node (lf 3326211) (lf 8781559984283183562766) (lf 3326211) (lf 3326211))) (node (node (lf 31338833174537) (lf 1117002669690388552) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 9372062982216054931510) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777873) (lf 7231763262812585050120) (lf 1777873) (lf 1777873)) (node (lf 3326251) (lf 82466727837718) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 1071939182068547606) (lf 90117)) (node (lf 89464347826477860678582280) (lf 963882481382768716) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455614661) (lf 9372062984415078187066) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 8781289765007005958152) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 81000834017453136196747268) (lf 3195245) (lf 1062939679932645412) (lf 81000834017453136196747268)) (node (lf 3288719405) (lf 7379517363785671557136) (lf 3288719405) (lf 3288719405)) (node (lf 44535523139655) (lf 639588115115261964) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203907735759) (lf 1071931486024613896) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 29139004497941) (lf 837759151089598488) (lf 137447141720114) (lf 29139004497941)) (node (lf 12416639157) (lf 9371657643955939688476) (lf 12416639157) (lf 12416639157)) (node (lf 14564368533) (lf 1071945231933227028) (lf 14564368533) (lf 14564368533)) (node (lf 8389615707) (lf 8781713105571002810380) (lf 8389615707) (lf 8389615707))) (node (node (lf 119859250954378) (lf 927836092177694764) (lf 119859250954378) (lf 119859250954378)) (node (lf 516153) (lf 9150548923247225389096) (lf 516153) (lf 516153)) (node (lf 6241869853) (lf 1044942876494856260) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 1044913186795225102) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 9224254824853300346902) (lf 2617319431)) (node (lf 3959791627) (lf 981902377450422358) (lf 3959791627) (lf 3959791627)) (node (lf 7969930299079227113608) (lf 8855365009061525962828) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 8559964864919107715080) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3375481) (lf 1071964470836232230) (lf 1171471)) (node (lf 16174686381) (lf 7600761203478323494936) (lf 16174686381) (lf 16174686381)) (node (lf 131405532717255) (lf 882782497342234636) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991730552880) (lf 7231790286609372577804) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 17044108140551) (lf 819744752848519196) (lf 9224444001326417690692) (lf 17044108140551)) (node (lf 11585104751533025091634) (lf 9371864809538799108124) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564384919) (lf 141298250334244) (lf 14564384919) (lf 14564384919)) (node (lf 14020102025499227553884) (lf 8781325797102559870990) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10551816850933027094542) (lf 981880387217866798) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1548465) (lf 9371846803936382615596) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 1062958370958917665) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 7231862348601457147924) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760533807327459983364) (lf 3342667) (lf 1062939679260983332) (lf 79791760533807327459983364)) (node (lf 130304007577765) (lf 6420151563962208682000) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053962173263995018) (lf 9372026971011221946454) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16846250187) (lf 882780298319020040) (lf 16846250187) (lf 16846250187))) (node (node (lf 113811198713999) (lf 3359103) (lf 1071986461069115430) (lf 113811198713999)) (node (lf 12416622741) (lf 6715371531134182948888) (lf 12416622741) (lf 12416622741)) (node (lf 7583965263) (lf 725162012908371982) (lf 7583965263) (lf 7583965263)) (node (lf 974899) (lf 738667312621846540) (lf 974899) (lf 974899))) (node (node (lf 963870386419859607) (lf 837759151492251678) (lf 1071967769908330570) (lf 963870386419859607)) (node (lf 12685107373) (lf 7600833264370896437278) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 10804936742) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711701987074490430) (lf 1044913185855160334) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 270361) (lf 1144013272338382900) (lf 270361) (lf 270361)) (node (lf 1459212463588810756) (lf 8043708253324154880046) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587355) (lf 1126010968322555978) (lf 17114587355) (lf 17114587355)) (node (lf 3522845) (lf 1044916484390141972) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033287691) (lf 3539291) (lf 882795694837497892) (lf 5033287691)) (node (lf 7449468967) (lf 7379409277394614468624) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 725162012505718792) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399416012) (lf 8560172030501967134728) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 79724190736521) (lf 918823943845543952) (lf 108859570569266) (lf 79724190736521)) (node (lf 12752191671) (lf 7896161310237346398232) (lf 12752191671) (lf 12752191671)) (node (lf 14027399313) (lf 1071934784021995534) (lf 14027399313) (lf 14027399313)) (node (lf 8523800663) (lf 1071933684510507020) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576596) (lf 900812295390167080) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341879) (lf 7600977379558972555294) (lf 8523341879) (lf 8523341879)) (node (lf 1558312547454246986) (lf 141304022384678) (lf 1558312547454246986) (lf 1558312547454246986)) (node (lf 2105585) (lf 8707745986390446866446) (lf 2105585) (lf 2105585))) (node (node (lf 94569275629730) (lf 963872585778118714) (lf 94569275629730) (lf 94569275629730)) (node (lf 127008023060679) (lf 8855337975369133785142) (lf 127008023060679) (lf 127008023060679)) (node (lf 729121) (lf 630578717172793352) (lf 729121) (lf 729121)) (node (lf 3309863) (lf 8781713109969049321492) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 872488965) (lf 3359035) (lf 891795194289471510) (lf 872488965)) (node (lf 101716168319113) (lf 1135019267223158860) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035271) (lf 9371864833728054919240) (lf 128107132035271) (lf 128107132035271)) (node (lf 15705358498) (lf 6051198663690790535176) (lf 15705358498) (lf 15705358498))) (node (node (lf 95118293049483) (lf 3211631) (lf 107756703334438) (lf 95118293049483)) (node (lf 3288703017) (lf 7600977371862391160848) (lf 3288703017) (lf 3288703017)) (node (lf 61029271330891) (lf 666609719321985036) (lf 61029271330891) (lf 61029271330891)) (node (lf 9372026984762366017742) (lf 6051171644292049518604) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801187861) (lf 954852741401444376) (lf 9224263857341322543172) (lf 46732801187861)) (node (lf 12416622761) (lf 9371720694350722990108) (lf 12416622761) (lf 12416622761)) (node (lf 14295802005) (lf 88520752676886) (lf 14295802005) (lf 14295802005)) (node (lf 8523833403) (lf 9224443970540092112908) (lf 8523833403) (lf 8523833403))) (node (node (lf 10478020867438799912972) (lf 1080958479508570156) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 499761) (lf 9298275998224501112872) (lf 499761) (lf 499761)) (node (lf 8389369933) (lf 1071964470836232225) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 9224434964440348983310) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 909809596020375574) (lf 4764852231)) (node (lf 1417261) (lf 1144031964036055126) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 9372026965513663807564) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 9224047651573859532808) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 25840603766799) (lf 3473785) (lf 1044943972181000230) (lf 25840603766799)) (node (lf 32439284441139) (lf 6346391613663047041048) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439662223) (lf 909815644810723340) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192107185) (lf 9224038646573628030988) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 47832447049751) (lf 927831143905607708) (lf 909835984299442246) (lf 47832447049751)) (node (lf 1548349) (lf 9298113862040845713436) (lf 1548349) (lf 1548349)) (node (lf 14430036119) (lf 891802896977936420) (lf 14430036119) (lf 14430036119)) (node (lf 16980599021) (lf 738668407570071566) (lf 16980599021) (lf 16980599021))) (node (node (lf 86441664369572614550765582) (lf 1144009973803499566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 8855364991469339918380) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 108862456643654) (lf 6376087631) (lf 6376087631)) (node (lf 3277079) (lf 738671710668357652) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110512261177481) (lf 3490125) (lf 891802890870865956) (lf 110512261177481)) (node (lf 130303739076749) (lf 8043465042451602014224) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 9372063014101892137072) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 1062924286098194440) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927828394321764490) (lf 3506559) (lf 137447141720102) (lf 927828394321764490)) (node (lf 846777897163456660) (lf 7527046284777389129752) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5436448785) (lf 88520215805966) (lf 5436448785) (lf 5436448785)) (node (lf 16711852213) (lf 891789696731234316) (lf 16711852213) (lf 16711852213))) (node (node (lf 31337759301653) (lf 954852741804097566) (lf 9224435013918372233320) (lf 31337759301653)) (node (lf 12685058205) (lf 9297933719155262193694) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 141300398063654) (lf 16711885015) (lf 16711885015)) (node (lf 1153061709118554334) (lf 1125977980355788814) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1319065) (lf 927841589735833654) (lf 1319065) (lf 1319065)) (node (lf 13691846853) (lf 7896161322331974303790) (lf 13691846853) (lf 13691846853)) (node (lf 14967038111) (lf 1157555961688080488) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 1125981278890770452) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13624254603) (lf 3342687) (lf 8707755005684329529380) (lf 13624254603)) (node (lf 61026049777679) (lf 8043492064049366286352) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 88519813251080) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135039063399170220) (lf 8560181037701221892104) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 114910844559503) (lf 981874338628845584) (lf 1071967769371164722) (lf 114910844559503)) (node (lf 12752183446) (lf 9372062965723380514840) (lf 12752183446) (lf 12752183446)) (node (lf 14631485652) (lf 141296774594574) (lf 14631485652) (lf 14631485652)) (node (lf 13872528070710259417176) (lf 7453367388276404027404) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 12550660253) (lf 963862690173468712) (lf 12550660253) (lf 12550660253)) (node (lf 12819325111) (lf 7379517376979811090472) (lf 12819325111) (lf 12819325111)) (node (lf 14967070923) (lf 111061479538738) (lf 14967070923) (lf 14967070923)) (node (lf 3219847) (lf 8560181040999756775438) (lf 3219847) (lf 3219847))) (node (node (lf 1324083581899038726) (lf 1144016570873266234) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 126458200178887) (lf 9371873831031705026614) (lf 126458200178887) (lf 126458200178887)) (node (lf 1827025) (lf 8707493781512778776584) (lf 1827025) (lf 1827025)) (node (lf 3457321) (lf 738672804811276310) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1409392645) (lf 3375425) (lf 82471291338774) (lf 1409392645)) (node (lf 128105521160329) (lf 1117005968225271886) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 9150548940839411433544) (lf 128106595147913) (lf 128106595147913)) (node (lf 130857454854342) (lf 7305577260705321746440) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 112710479126669) (lf 3342703) (lf 129749620244518) (lf 112710479126669)) (node (lf 7583703081) (lf 9372062961325334003728) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644900102929432590) (lf 738667307118895116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762097385646) (lf 7453124193896525578252) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108525703317) (lf 1116982327987077144) (lf 9224281871739832057924) (lf 117108525703317)) (node (lf 16711622825) (lf 9371729701549977747484) (lf 16711622825) (lf 16711622825)) (node (lf 14832804037) (lf 891801246972297238) (lf 14832804037) (lf 14832804037)) (node (lf 139105067032763) (lf 7231790287708884205582) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736230924) (lf 810743601377476654) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 401441) (lf 7600842279266732589100) (lf 401441) (lf 401441)) (node (lf 14832853197) (lf 1126007669787672644) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 6051207677487115059220) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3408201) (lf 9224434968838395494422) (lf 1122313)) (node (lf 3020201997) (lf 1135039058432458864) (lf 3020201997) (lf 3020201997)) (node (lf 1486230763086635018) (lf 7896161339924160348238) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1080992019110232232) (lf 7305649318299359805448) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 81604190059559036492267526) (lf 3219847) (lf 1126008766681628710) (lf 81604190059559036492267526)) (node (lf 1482805) (lf 7379409281792660979736) (lf 1482805) (lf 1482805)) (node (lf 8191291231262545068174) (lf 1062938032141598732) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057856689) (lf 738667307253137420) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10256777044239291965446) (lf 1116982328255512604) (lf 1044943973120802886) (lf 10256777044239291965446)) (node (lf 8389107771) (lf 9372062967922403770396) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 1157552658589745188) (lf 5973401685) (lf 5973401685)) (node (lf 2089087) (lf 8560027918612425900046) (lf 2089087) (lf 2089087))) (node (node (lf 12819095695) (lf 918833290969448500) (lf 12819095695) (lf 12819095695)) (node (lf 2105505) (lf 9372026947921477763116) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 1044946175029739594) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 891794094777745428) (lf 3473689) (lf 3473689)))) (node (node (node (lf 109962438246537) (lf 3375445) (lf 1071946878650040356) (lf 109962438246537)) (node (lf 1062946280693858444) (lf 7822122127965194256400) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114947140) (lf 108862456733766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788193594314162220) (lf 882780298319118344) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 1187857) (lf 734173610343907344) (lf 1062957271447273522) (lf 1187857)) (node (lf 34638307680295) (lf 6715425574329711493144) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448525) (lf 882794047180668942) (lf 14027448525) (lf 14027448525)) (node (lf 138555109834932) (lf 1071933684510408716) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 84628054252200188107194376) (lf 1116982328389730334) (lf 1126029657402949740) (lf 84628054252200188107194376)) (node (lf 16980091037) (lf 7822203200455068467230) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 127554154201126) (lf 14564368537) (lf 14564368537)) (node (lf 2105473) (lf 1044913185855258638) (lf 2105473) (lf 2105473))) (node (node (lf 29140078370853) (lf 1080963977066709046) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 9298276001523035996206) (lf 47834058006599) (lf 47834058006599)) (node (lf 9371950412022486253726) (lf 141303082827884) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195173) (lf 8707745989688981749780) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1155085) (lf 3473761) (lf 8707773020082839044132) (lf 1155085)) (node (lf 131404458745999) (lf 6420241635954756255760) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629901) (lf 891801246032773128) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856700463) (lf 8560199052099731406856) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114910844559497) (lf 1144003925214478352) (lf 1071984262045827122) (lf 114910844559497)) (node (lf 3825655833) (lf 6420178592157042720796) (lf 3825655833) (lf 3825655833)) (node (lf 1786070) (lf 141297176592404) (lf 1786070) (lf 1786070)) (node (lf 16712016089) (lf 9224254819355742208012) (lf 16712016089) (lf 16712016089))) (node (node (lf 14698373277) (lf 1134999476013858856) (lf 14698373277) (lf 14698373277)) (node (lf 12819292335) (lf 9371765736944066543656) (lf 12819292335) (lf 12819292335)) (node (lf 16846151899) (lf 141303082745906) (lf 16846151899) (lf 16846151899)) (node (lf 3285391) (lf 9224263827654508593166) (lf 3285391) (lf 3285391))) (node (node (lf 31338833174565) (lf 963880282359513160) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 9371927874227233570870) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810641) (lf 6051171642093026263048) (lf 1810641) (lf 1810641)) (node (lf 3195179) (lf 8560027923010472411158) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 4630683653) (lf 3506497) (lf 8560172038198548529174) (lf 4630683653)) (node (lf 1044936279962452104) (lf 1080980469741125716) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595131529) (lf 9372026963314640552008) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 6051207670890045292552) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918820095555379338) (lf 3457393) (lf 891820483057057830) (lf 918820095555379338)) (node (lf 11879702673) (lf 6420169582758764707864) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967751) (lf 141296639721484) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695761) (lf 9224011624975863758860) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 116558702772373) (lf 756694358065217564) (lf 8781713136357328388164) (lf 116558702772373)) (node (lf 4094124083) (lf 7896107269240841109532) (lf 4094124083) (lf 4094124083)) (node (lf 52232641372183) (lf 88520753332246) (lf 52232641372183) (lf 52232641372183)) (node (lf 1144052860663316666) (lf 6051207674188580175886) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12684861581) (lf 918829992434565166) (lf 12684861581) (lf 12684861581)) (node (lf 1564849) (lf 9371765739143089799212) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 909835987185123398) (lf 16980353237) (lf 16980353237)) (node (lf 3326223) (lf 675621315885056020) (lf 3326223) (lf 3326223)))) (node (node (node (lf 40133852274697) (lf 3162443) (lf 90163309232164) (lf 40133852274697)) (node (lf 7315234829) (lf 1144052854756982908) (lf 7315234829) (lf 7315234829)) (node (lf 113813212455051) (lf 9298122900026426048596) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846266603) (lf 8781388844198808289288) (lf 16846266603) (lf 16846266603))) (node (node (lf 96216999387275) (lf 3441021) (lf 1062977062656868390) (lf 96216999387275)) (node (lf 11363464596172608782356) (lf 8855148807692109463576) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8781650092016033906830) (lf 141296640376844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107209818288) (lf 7453223273088327909388) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118209782210711) (lf 774708756708950046) (lf 9224444002425929318470) (lf 118209782210711)) (node (lf 4094009373) (lf 7895963155152276619294) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 141298250989604) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634747998) (lf 78068681326606) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8191210140627843072142) (lf 981883685752750132) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 42336097181701) (lf 9371765740242601426990) (lf 42336097181701) (lf 42336097181701)) (node (lf 8523603999) (lf 1071967772794011722) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 1125981278890672148) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006739467) (lf 3539285) (lf 7453367401470543560740) (lf 1006739467)) (node (lf 1433647) (lf 6420178585559972954128) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 1157502079175065608) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091597) (lf 1062924286098292744) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 82209907356971112272592904) (lf 810737552788455440) (lf 909835981346619442) (lf 82209907356971112272592904)) (node (lf 34638307581975) (lf 9371765728147973521432) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027432137) (lf 1157536164438687758) (lf 14027432137) (lf 14027432137)) (node (lf 8523817079) (lf 891789696731332620) (lf 8523817079) (lf 8523817079))) (node (node (lf 119307280507017) (lf 783718705078321192) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228341791) (lf 7822239229252087496734) (lf 4228341791) (lf 4228341791)) (node (lf 9150562459341049888920) (lf 141303216980006) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056881) (lf 1125977980355887118) (lf 1056881) (lf 1056881))) (node (node (lf 1315079681179164676) (lf 900822190994817082) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1468220762355195910) (lf 9371864822732938641460) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 778273) (lf 141304022384758) (lf 778273) (lf 778273)) (node (lf 3162407) (lf 891794097999233044) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42333143965709) (lf 3178857) (lf 8707908128071660404772) (lf 42333143965709)) (node (lf 1071961176731410574) (lf 7527055287578597376016) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8707854109071898132620) (lf 1157552656710696968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1648386740299874350) (lf 8707908112678497615880) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7674638256168252850312) (lf 774708756306296856) (lf 129750291808306) (lf 7674638256168252850312)) (node (lf 3825541145) (lf 7600770212876601507868) (lf 3825541145) (lf 3825541145)) (node (lf 1531274456747122708) (lf 891801246838079508) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 2056315) (lf 8707773006888699510796) (lf 2056315) (lf 2056315))) (node (node (lf 14698373259) (lf 819749701120606252) (lf 14698373259) (lf 14698373259)) (node (lf 17114325167) (lf 9371846801737359360040) (lf 17114325167) (lf 17114325167)) (node (lf 16846119115) (lf 141304022384690) (lf 16846119115) (lf 16846119115)) (node (lf 3350935) (lf 909805197973864462) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 1135017068199903304) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 9372080996614564446262) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105561) (lf 7305550239107557474312) (lf 2105561) (lf 2105561)) (node (lf 3391789) (lf 882787994900414486) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 141837671120900) (lf 3391797) (lf 82471291240470) (lf 141837671120900)) (node (lf 89464347826477860678565896) (lf 981896879892283468) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502125765) (lf 8855355999663247949896) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925351) (lf 639585921796259848) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720907) (lf 3244397) (lf 9224434976534976888868) (lf 86321394720907)) (node (lf 3288719401) (lf 7896026197850478526480) (lf 3288719401) (lf 3288719401)) (node (lf 44535523139599) (lf 725157614727577612) (lf 44535523139599) (lf 44535523139599)) (node (lf 140203907735727) (lf 9224443968341068857352) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46731190542357) (lf 900809545872900120) (lf 8707755023276515573828) (lf 46731190542357)) (node (lf 12416639145) (lf 7895963154052764991516) (lf 12416639145) (lf 12416639145)) (node (lf 14832804037) (lf 88520619114516) (lf 14832804037) (lf 14832804037)) (node (lf 8389615675) (lf 1062926485793112076) (lf 8389615675) (lf 8389615675))) (node (node (lf 119859250970762) (lf 954857689941966892) (lf 119859250970762) (lf 119859250970762)) (node (lf 516145) (lf 9298122875837170237480) (lf 516145) (lf 516145)) (node (lf 6241820749) (lf 1157552660737228868) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 9224416950041839468558) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 8560181045397803286550) (lf 4764803079)) (node (lf 163830319906826) (lf 1080981569252753494) (lf 163830319906826) (lf 163830319906826)) (node (lf 8560226109437932765320) (lf 9298086866831360507980) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404841) (lf 8707538817509052563464) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 17043571204107) (lf 3408249) (lf 107760058925094) (lf 17043571204107)) (node (lf 11879653521) (lf 7895909108658213191704) (lf 11879653521) (lf 11879653521)) (node (lf 113813078204559) (lf 882794047046451212) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279994892218925104) (lf 7305577262904345001996) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 30238650343447) (lf 837759151358033948) (lf 1126007667170394180) (lf 30238650343447)) (node (lf 16845873339) (lf 7896134290838605381660) (lf 16845873339) (lf 16845873339)) (node (lf 119311441649815) (lf 90163309215777) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020102025499227422780) (lf 675618017350172686) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10551960966121102950414) (lf 1080959579020197934) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1548449) (lf 7600977387255553949740) (lf 1548449) (lf 1548449)) (node (lf 9298154428528259072156) (lf 1157554859894734918) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3490065) (lf 7305649324896429572116) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79791760605869319544422404) (lf 3391821) (lf 1071946878649942052) (lf 79791760605869319544422404)) (node (lf 130304007577741) (lf 6862873421732043227152) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053962173398212746) (lf 9372081014206750490710) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1941613) (lf 891787497707978760) (lf 1941613) (lf 1941613))) (node (node (lf 113811198697611) (lf 3383707) (lf 129750291808294) (lf 113811198697611)) (node (lf 12685058213) (lf 7379454317788934766616) (lf 12685058213) (lf 12685058213)) (node (lf 5436465169) (lf 1157507577135939598) (lf 5436465169) (lf 5436465169)) (node (lf 1007667) (lf 9224110704167666089996) (lf 1007667) (lf 1007667))) (node (node (lf 117659959279767) (lf 900809546275553310) (lf 1126010965705277514) (lf 117659959279767)) (node (lf 12685107357) (lf 7822194193255813709854) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 17247387686) (lf 8120901657) (lf 8120901657)) (node (lf 140204578824415) (lf 1062927584633077774) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 270353) (lf 837769597188259894) (lf 270353) (lf 270353)) (node (lf 1459212463857246212) (lf 8855364992568851546158) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967070879) (lf 1157562556744679498) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 1062930883168059412) (lf 3359007) (lf 3359007)))) (node (node (node (lf 614411) (lf 3162463) (lf 9224254832549881741348) (lf 614411)) (node (lf 4228243471) (lf 7526983229984559317008) (lf 4228243471) (lf 4228243471)) (node (lf 130306960629963) (lf 738678858701897736) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399415980) (lf 8707745983091911983112) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 114908697059469) (lf 927831143100301328) (lf 1126008766681628722) (lf 114908697059469)) (node (lf 104465954168982) (lf 9298122867041077215256) (lf 104465954168982) (lf 104465954168982)) (node (lf 16174948497) (lf 1071945231530573838) (lf 16174948497) (lf 16174948497)) (node (lf 8523800631) (lf 76973733199884) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822190145161576584) (lf 918826693899681832) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228243487) (lf 7896161313535881281566) (lf 4228243487) (lf 4228243487)) (node (lf 14832853195) (lf 107762944606258) (lf 14832853195) (lf 14832853195)) (node (lf 3162371) (lf 8781532962685419290638) (lf 3162371) (lf 3162371))) (node (node (lf 98967322140834) (lf 1080966176089964602) (lf 98967322140834) (lf 98967322140834)) (node (lf 117661570236615) (lf 9150485880549023481910) (lf 117661570236615) (lf 117661570236615)) (node (lf 663585) (lf 630578717978099720) (lf 663585) (lf 663585)) (node (lf 3326247) (lf 1071938083094380564) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1409359877) (lf 3391803) (lf 909809593067388950) (lf 1409359877)) (node (lf 128105521160357) (lf 1144026466477916236) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614601) (lf 8855365006862502707272) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 666607514191822856) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 3244399) (lf 108856349179942) (lf 112710479093899)) (node (lf 3288702993) (lf 9371864802941729341456) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556239) (lf 1157506477490077708) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372026984762366017710) (lf 639588115450806284) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10182836931263069331460) (lf 963859940656201752) (lf 8560199085085080240196) (lf 10182836931263069331460)) (node (lf 12416622745) (lf 7527055294175667142684) (lf 12416622745) (lf 12416622745)) (node (lf 1745045) (lf 141297310810134) (lf 1745045) (lf 1745045)) (node (lf 69827243499579) (lf 1125976880844816396) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10478164982626875768844) (lf 1116987276527599660) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 499745) (lf 9372062974519473537064) (lf 499745) (lf 499745)) (node (lf 6241755165) (lf 1157555959272161348) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 1071934784559497230) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617434119) (lf 3227975) (lf 1044917584841736214) (lf 2617434119)) (node (lf 3288702989) (lf 1135026963804553306) (lf 3288702989) (lf 3288702989)) (node (lf 1663051) (lf 9298276018015710412876) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 738665108229881864) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 43432789811215) (lf 3506553) (lf 1062958370958917670) (lf 43432789811215)) (node (lf 3691421747) (lf 6420178589958019465240) (lf 3691421747) (lf 3691421747)) (node (lf 131405532684431) (lf 1157536164304470028) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192074449) (lf 675616912469835788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10256632915856673923078) (lf 954852741669879836) (lf 9224281872839343685702) (lf 10256632915856673923078)) (node (lf 4094124085) (lf 9298122869240100470812) (lf 4094124085) (lf 4094124085)) (node (lf 122609976533143) (lf 1157533966891794468) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980599005) (lf 7231862345302922264590) (lf 16980599005) (lf 16980599005))) (node (node (lf 10671546511) (lf 819754099167117364) (lf 10671546511) (lf 10671546511)) (node (lf 2105529) (lf 9371873825534146887724) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 141300532691014) (lf 8523604059) (lf 8523604059)) (node (lf 3375385) (lf 9224110708565712601108) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261243017) (lf 3408207) (lf 909817289648783396) (lf 110512261243017)) (node (lf 130304812884109) (lf 5829873768000938803216) (lf 130304812884109) (lf 130304812884109)) (node (lf 42336231399437) (lf 9372081028500401651824) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 1071931485487153160) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927837190414786698) (lf 3539327) (lf 891820483057057842) (lf 927837190414786698)) (node (lf 1499191) (lf 7895981166252251250712) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 141296773939214) (lf 7583965257) (lf 7583965257)) (node (lf 16980287669) (lf 909804095509151756) (lf 16980287669) (lf 16980287669))) (node (node (lf 48929945346069) (lf 963859941058854942) (lf 1071984262582747240) (lf 48929945346069)) (node (lf 16980091061) (lf 7379481342685233922078) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 108862456250406) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118423230) (lf 882783596854001678) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1319057) (lf 954863187500105782) (lf 1319057) (lf 1319057)) (node (lf 14228717765) (lf 9150666020136072118318) (lf 14228717765) (lf 14228717765)) (node (lf 17114587343) (lf 141302814392424) (lf 17114587343) (lf 17114587343)) (node (lf 3490079) (lf 7305793440084505690132) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1171595) (lf 3375457) (lf 8781541981979301953572) (lf 1171595)) (node (lf 61027123585039) (lf 8855148803294062952464) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912724033677) (lf 74775448141832) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 8781541966586139164680) (lf 1957999) (lf 1957999))) (node (node (lf 97316510998665) (lf 1080953530431176720) (lf 111058593857586) (lf 97316510998665)) (node (lf 1515577) (lf 9372080980121890029592) (lf 1515577) (lf 1515577)) (node (lf 14631485652) (lf 1125988427059118094) (lf 14631485652) (lf 14631485652)) (node (lf 13872528070710259286072) (lf 8707745985290935238668) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14698143901) (lf 981877088682983464) (lf 14698143901) (lf 14698143901)) (node (lf 12819325103) (lf 7896026211044618059816) (lf 12819325103) (lf 12819325103)) (node (lf 16846151899) (lf 141300800766002) (lf 16846151899) (lf 16846151899)) (node (lf 3227907) (lf 8707754993589701623822) (lf 3227907) (lf 3227907))) (node (node (lf 1324087979945549830) (lf 918844286085726280) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1646665) (lf 7896161326730020814902) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 630578722541502472) (lf 2105567) (lf 2105567)) (node (lf 3506473) (lf 738672805616582678) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 2483134469) (lf 3408193) (lf 1125982378402398230) (lf 2483134469)) (node (lf 828759099802157192) (lf 1135020366734786638) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 128107132035269) (lf 9298122893429356281928) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 8559955857719852957704) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 3375473) (lf 130849266090022) (lf 112711552868493)) (node (lf 7583703057) (lf 9372080975723843518480) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300615) (lf 738678858970333196) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372022478413690945710) (lf 8707502790911056789516) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136316053) (lf 1134996726496591896) (lf 8781695121958818873412) (lf 117110136316053)) (node (lf 16711622809) (lf 7896026204447548293148) (lf 16711622809) (lf 16711622809)) (node (lf 121510330671253) (lf 1157533965952270358) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204578660539) (lf 7305577264003856629774) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10537312397) (lf 819750800632234030) (lf 10537312397) (lf 10537312397)) (node (lf 96718788214909369626001440) (lf 8855220876281263800364) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 1126007667640188996) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 675621310516346900) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133315338247) (lf 3424585) (lf 1071939182606008342) (lf 40133315338247)) (node (lf 7315234853) (lf 1144046257687216240) (lf 7315234853) (lf 7315234853)) (node (lf 1486237360156401674) (lf 9150666037728258162766) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1117020816129196200) (lf 7453223270889304653832) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 81605370723237347941498886) (lf 3375485) (lf 1062960569982205990) (lf 81605370723237347941498886)) (node (lf 31339638579237) (lf 7600770210677578252312) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781587041621250719886) (lf 1157554856002420748) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057660081) (lf 738667308058443788) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615985504407) (lf 1134996726765027356) (lf 8781713137456840015942) (lf 100615985504407)) (node (lf 4094074925) (lf 9372080982320913285148) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 1062939679260966945) (lf 5973401673) (lf 5973401673)) (node (lf 69827243729007) (lf 8707601871202370748430) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 14966579343) (lf 927840490224205876) (lf 14966579343) (lf 14966579343)) (node (lf 9445588753034933305504) (lf 9298276000423524368428) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 1157552661139882058) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 1044916484390043668) (lf 3490073) (lf 3490073)))) (node (node (node (lf 109962438312073) (lf 3391829) (lf 90167872733220) (lf 109962438312073)) (node (lf 1062952877965025420) (lf 9371648630159615164432) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 100344827939109294114947084) (lf 17247944737) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639378441399271468) (lf 891787497708077064) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 9346855575561) (lf 756694357259911184) (lf 1071964470836232242) (lf 9346855575561)) (node (lf 30239992635415) (lf 7896017195049270280216) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027448521) (lf 891801246435426318) (lf 14027448521) (lf 14027448521)) (node (lf 16644735156) (lf 76973733101580) (lf 16644735156) (lf 16644735156))) (node (node (lf 84122774184073) (lf 1134996726899245086) (lf 1126030756914577518) (lf 84122774184073)) (node (lf 1564735) (lf 8855220868584682405918) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 141302814277670) (lf 16711885001) (lf 16711885001)) (node (lf 1056895) (lf 1062927584633176078) (lf 1056895) (lf 1056895))) (node (node (lf 10773132750418941878276) (lf 1116992774085738550) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 43435608825863) (lf 9372080992216517935150) (lf 43435608825863) (lf 43435608825863)) (node (lf 778333) (lf 1157562559026380908) (lf 778333) (lf 778333)) (node (lf 3227941) (lf 8781532965983954173972) (lf 3227941) (lf 3227941)))) (node (node (node (lf 15944059559947) (lf 3490145) (lf 8781559996377811468324) (lf 15944059559947)) (node (lf 104465417232526) (lf 7527046280379342618640) (lf 104465417232526) (lf 104465417232526)) (node (lf 8707854109071898132676) (lf 1157533965012746248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438094895) (lf 8707773004689676255240) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 6493974569610265067656) (lf 734172511369134104) (lf 127551268519986) (lf 6493974569610265067656)) (node (lf 8120639543) (lf 6715326497336932417564) (lf 8120639543) (lf 8120639543)) (node (lf 1744981) (lf 88520618557460) (lf 1744981) (lf 1744981)) (node (lf 16712016057) (lf 7453376395475658784780) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550660235) (lf 1144006675268616232) (lf 12550660235) (lf 12550660235)) (node (lf 12819292319) (lf 7527172394363048755240) (lf 12819292319) (lf 12819292319)) (node (lf 16846119115) (lf 130852689133618) (lf 16846119115) (lf 16846119115)) (node (lf 3293443) (lf 8560199055398266290190) (lf 3293443) (lf 3293443))) (node (node (lf 22542605918217) (lf 981894680869027912) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 9150666024534118629430) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 639585916427550728) (lf 2105565) (lf 2105565)) (node (lf 3244331) (lf 8781388851895389683734) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 4630814725) (lf 3522881) (lf 8707745990788493377558) (lf 4630814725)) (node (lf 1044936280432255112) (lf 1117009266760155220) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 128107132035209) (lf 9298276015816687157320) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 675614713446580232) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918828891648401546) (lf 3482023) (lf 909834881834975270) (lf 918828891648401546)) (node (lf 16174686383) (lf 6862891440528599253016) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 88520081686540) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695729) (lf 6051198665889813790732) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 116560313385109) (lf 774708756574732316) (lf 1062957272118689860) (lf 116560313385109)) (node (lf 8254890043) (lf 9150485866255372320796) (lf 8254890043) (lf 8254890043)) (node (lf 65427317907479) (lf 141297311465494) (lf 65427317907479) (lf 65427317907479)) (node (lf 1135045110511911098) (lf 675618011981463566) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 14832345229) (lf 927837191689322542) (lf 14832345229) (lf 14832345229)) (node (lf 1564833) (lf 7527172396562072010796) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 1157536168196784198) (lf 14832803997) (lf 14832803997)) (node (lf 3375377) (lf 9224047658170929299476) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926016521) (lf 3195211) (lf 882795691481808932) (lf 40134926016521)) (node (lf 59926403915789) (lf 5756068777307456864272) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053962173398221003) (lf 9371909876321398472788) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15906726091) (lf 738665113598590984) (lf 15906726091) (lf 15906726091))) (node (node (lf 113809185431691) (lf 3473789) (lf 1071984262045827110) (lf 113809185431691)) (node (lf 11363464596172608667668) (lf 9150296712871999160344) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1712209) (lf 1125988426924900364) (lf 1712209) (lf 1712209)) (node (lf 9445818464106941382832) (lf 8560027917512914272268) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 100066162573463) (lf 783715955963707422) (lf 1126008766682021958) (lf 100066162573463)) (node (lf 8389107757) (lf 8043537107742221467678) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 1125990074983677985) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634747966) (lf 882783596853903374) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1318945) (lf 1080962877555081268) (lf 1318945) (lf 1318945)) (node (lf 1459212463857270853) (lf 7600896323561772761134) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 105785658223678075989245982) (lf 1157555959674814538) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440925) (lf 882786895388885012) (lf 3440925) (lf 3440925)))) (node (node (node (lf 106507) (lf 3359067) (lf 8560172045895129923620) (lf 106507)) (node (lf 3288719399) (lf 6641539514444890226704) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 725157614459142152) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091565) (lf 1071931485487251464) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 82209907429036952849072140) (lf 819744752043212816) (lf 1044943972181000242) (lf 82209907429036952849072140)) (node (lf 65425170161703) (lf 7896107267041817853976) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948557) (lf 1157552657113350158) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511255) (lf 909804095509250060) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 119309428007063) (lf 810740302842593320) (lf 119309428007063) (lf 119309428007063)) (node (lf 8523341883) (lf 7379535385880762466334) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 10805493798) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 7305793436785970806798) (lf 2105599) (lf 2105599))) (node (node (lf 1315079681447600132) (lf 918836589504331834) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1468220762757849094) (lf 9372026952319524274228) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 761937) (lf 5239505895649074839560) (lf 761937) (lf 761937)) (node (lf 3211559) (lf 9224263830953043476500) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42334217707533) (lf 3211625) (lf 8781695104366632828964) (lf 42334217707533)) (node (lf 1071961176731410574) (lf 7600842263873569800208) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8707854107422429315212) (lf 1157554855733985288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090831) (lf 8781695088973470040072) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7674638256168252833928) (lf 783715955561054232) (lf 1126029657402867762) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 7895918118056491204636) (lf 8120639529) (lf 8120639529)) (node (lf 12544200349672429617172) (lf 1157533965818052628) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8523849851) (lf 9224281840953506480140) (lf 8523849851) (lf 8523849851))) (node (node (lf 102265185861770) (lf 837764099630121004) (lf 102265185861770) (lf 102265185861770)) (node (lf 17114325151) (lf 9371864816135868874792) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 891820489163980868) (lf 6241869909) (lf 6241869909)) (node (lf 3416479) (lf 9224281842053018107918) (lf 3416479) (lf 3416479))) (node (node (lf 26940786647049) (lf 1144024267454660680) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135164195684672269221896) (lf 9371864826031473524794) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1777825) (lf 7453124191697502322696) (lf 1777825) (lf 1777825)) (node (lf 3457325) (lf 891795194289373206) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1335435) (lf 3424565) (lf 1125982378402299926) (lf 1335435)) (node (lf 97318121808009) (lf 1080976071694614604) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 9150503904843137646664) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892515) (lf 9224011622776840503304) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743115) (lf 3309933) (lf 1071946879187402788) (lf 95117487743115)) (node (lf 3288719377) (lf 9371765723749927010320) (lf 3288719377) (lf 3288719377)) (node (lf 61028197556295) (lf 1157503178955145228) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507191861423) (lf 1125974681821560840) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46732801155093) (lf 918823944382414872) (lf 8781541999571487998020) (lf 46732801155093)) (node (lf 12416639129) (lf 9371702679952213475356) (lf 12416639129) (lf 12416639129)) (node (lf 1810645) (lf 1125988427461771284) (lf 1810645) (lf 1810645)) (node (lf 68727731871803) (lf 9224434963340837355532) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1286173) (lf 963864889196724268) (lf 1286173) (lf 1286173)) (node (lf 516129) (lf 9298239969427482083368) (lf 516129) (lf 516129)) (node (lf 8389369941) (lf 1062957275004371012) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 8781713106670514438158) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3342661) (lf 891795197510860822) (lf 1543626759)) (node (lf 163831125213194) (lf 1117010366271782998) (lf 163831125213194) (lf 163831125213194)) (node (lf 8560262138234951729288) (lf 9298113888429124780108) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 8781325793804024987656) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 17043571204103) (lf 3424633) (lf 1126007667169984550) (lf 17043571204103)) (node (lf 16174686377) (lf 8043483061248158040088) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 1157532865769537548) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192107241) (lf 8707529812508821061644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47830836387863) (lf 900809546141335580) (lf 8560199086184591867974) (lf 47830836387863)) (node (lf 16845889723) (lf 9371873816738053865500) (lf 16845889723) (lf 16845889723)) (node (lf 14967038151) (lf 882795691481792545) (lf 14967038151) (lf 14967038151)) (node (lf 114852675792889672121417788) (lf 9224047654872394416142) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10551960982613844549654) (lf 1116988376039227438) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 2105533) (lf 8855355984270085161004) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 1071965573770756166) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 8560027921910960783380) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92919001391241) (lf 3440973) (lf 90167872634916) (lf 92919001391241)) (node (lf 103915460010125) (lf 7600743184681767469072) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 9372026973210245202010) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 909801896485896200) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198828687) (lf 3441023) (lf 130849803452454) (lf 113811198828687)) (node (lf 12685058197) (lf 7822176175558769311768) (lf 12685058197) (lf 12685058197)) (node (lf 5436448841) (lf 738668406630522894) (lf 5436448841) (lf 5436448841)) (node (lf 16980582613) (lf 76969169698828) (lf 16980582613) (lf 16980582613))) (node (node (lf 1253401) (lf 918823944785068062) (lf 8781713156148537688168) (lf 1253401)) (node (lf 16980091067) (lf 7895981169550786134046) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 107756703236129) (lf 14564384981) (lf 14564384981)) (node (lf 140204578824383) (lf 1071934784022036494) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1319071) (lf 900819991971561526) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 9298086850338686091310) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 1157554862176436328) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 1071938082557018132) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597722763) (lf 3293535) (lf 7453376408669798318116) (lf 9597722763)) (node (lf 7449600047) (lf 7822131135164449013776) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849485) (lf 88519813152776) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080994218401956012) (lf 882780301674709000) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 97316511015049) (lf 954852740864573456) (lf 1044946171204288562) (lf 97316511015049)) (node (lf 12349530262) (lf 9371909843336049639448) (lf 12349530262) (lf 12349530262)) (node (lf 8855378520966094717072) (lf 1157555955648282638) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7986667575) (lf 1125976880844259340) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822190145161560200) (lf 927833893154439208) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8523341871) (lf 9298122870339612098590) (lf 8523341871) (lf 8523341871)) (node (lf 16846135515) (lf 108862456250418) (lf 16846135515) (lf 16846135515)) (node (lf 3187075) (lf 882783600209592334) (lf 3187075) (lf 3187075))) (node (node (lf 98967590576290) (lf 1116994973108994106) (lf 98967590576290) (lf 98967590576290)) (node (lf 126457663258823) (lf 9371846809433940754486) (lf 126457663258823) (lf 126457663258823)) (node (lf 106390194915959185433296928) (lf 7231754255613330292744) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408169) (lf 9224443974938138624020) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 2483101701) (lf 3473723) (lf 1062931982679687190) (lf 2483101701)) (node (lf 128104447385737) (lf 981897979403911246) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906183) (lf 7896161336625625464904) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 666607514997129224) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835723) (lf 3285391) (lf 111055640870950) (lf 112711552835723)) (node (lf 7583703085) (lf 9298122862643030704144) (lf 7583703085) (lf 7583703085)) (node (lf 61028197523471) (lf 675616918576742412) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855513644349823500462) (lf 639588116256112652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981059645284720644) (lf 981874339165716504) (lf 8781560013969997512772) (lf 10182981059645284720644)) (node (lf 16711622837) (lf 7600842270470639566876) (lf 16711622837) (lf 16711622837)) (node (lf 119311307415701) (lf 88520752775190) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204713140443) (lf 6051198666989325418510) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10478164998020239958036) (lf 1135001675037114412) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 466993) (lf 9372080988917983051816) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 141300398473284) (lf 8389369885) (lf 8389369885)) (node (lf 3293453) (lf 9224443971639603740686) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 9224416954439885979670) (lf 4764917767)) (node (lf 7315267629) (lf 1144034163059310682) (lf 7315267629) (lf 7315267629)) (node (lf 50033081294923) (lf 9372062994310682837068) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465800) (lf 738665109035188232) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 43433863553039) (lf 3539321) (lf 1071965570347876390) (lf 43433863553039)) (node (lf 3959857203) (lf 6641539518842936737816) (lf 3959857203) (lf 3959857203)) (node (lf 131406606491791) (lf 1157552656979132428) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507191877809) (lf 8707538819708075819020) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256777044238889312262) (lf 963859940924637212) (lf 8707908146763358076998) (lf 10256777044238889312262)) (node (lf 4094124077) (lf 9371909845535072895004) (lf 4094124077) (lf 4094124077)) (node (lf 999917878962077846) (lf 909817295487451172) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16980598973) (lf 7305649321597894688782) (lf 16980598973) (lf 16980598973))) (node (node (lf 12819095703) (lf 837768497676632116) (lf 12819095703) (lf 12819095703)) (node (lf 1450145) (lf 7896161321232462676012) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 1126008769299300422) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 81367216209940) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92369178460297) (lf 3440975) (lf 1044925280483164196) (lf 92369178460297)) (node (lf 846773498580074636) (lf 6420169578360718196752) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928551710733) (lf 9372081032898448162936) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639378441600868396) (lf 74774709846024) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 927837191354318991) (lf 734170311808974864) (lf 909834881834975282) (lf 927837191354318991)) (node (lf 31339772796967) (lf 8043555118842196099096) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436416017) (lf 88520215904270) (lf 5436416017) (lf 5436416017)) (node (lf 16913465556) (lf 1044912086343532556) (lf 16913465556) (lf 16913465556))) (node (node (lf 84628054252200188107210772) (lf 981874339568369694) (lf 1126027458379694184) (lf 84628054252200188107210772)) (node (lf 12684992669) (lf 7527055295275178770462) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 141300532297766) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099197104318) (lf 891790796242960398) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351843) (lf 963870386754863158) (lf 1351843) (lf 1351843)) (node (lf 14228750533) (lf 9298239972726016966702) (lf 14228750533) (lf 14228750533)) (node (lf 14966972575) (lf 1157562558757945448) (lf 14966972575) (lf 14966972575)) (node (lf 3522847) (lf 7453367392674450538516) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624270987) (lf 3408225) (lf 891802894092255268) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 9297870661063897497616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323533) (lf 882794046778015752) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574799) (lf 891787500929466376) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697043081) (lf 1116982327450206224) (lf 1126010965704917042) (lf 114908697043081)) (node (lf 3825655861) (lf 6198817663272125448220) (lf 3825655861) (lf 3825655861)) (node (lf 1753300) (lf 1157562552718147598) (lf 1753300) (lf 1753300)) (node (lf 113643749955258445145505848) (lf 8781532961585907662860) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550643851) (lf 1080956280485314600) (lf 12550643851) (lf 12550643851)) (node (lf 12819325087) (lf 8855256902879259574312) (lf 12819325087) (lf 12819325087)) (node (lf 1827035) (lf 127554154201138) (lf 1827035) (lf 1827035)) (node (lf 3252619) (lf 8781541969884674048014) (lf 3252619) (lf 3252619))) (node (node (lf 1324087980348203014) (lf 927851485340483656) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 44535120453701) (lf 9371900852629469298742) (lf 44535120453701) (lf 44535120453701)) (node (lf 1826977) (lf 9224002615577585745928) (lf 1826977) (lf 1826977)) (node (lf 3522857) (lf 7231862349700968775702) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 4630618117) (lf 3440961) (lf 7305793441184017317910) (lf 4630618117)) (node (lf 1044936280432255140) (lf 1144027565989544014) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 114912455598217) (lf 9150666034429723279432) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 666607519560531976) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552966797) (lf 3408241) (lf 7919255590) (lf 112711552966797)) (node (lf 11879702701) (lf 5829873772398985314328) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967755) (lf 1157515273583230988) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 8781289767206029213708) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 1144003925751349272) (lf 1044942873609175108) (lf 117110136348821)) (node (lf 9150418326558640242840) (lf 9371765730346996776988) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14295802005) (lf 909815645481811990) (lf 14295802005) (lf 14295802005)) (node (lf 1144052860663447770) (lf 8781316789903305113614) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 12684861589) (lf 837765199141748782) (lf 12684861589) (lf 12684861589)) (node (lf 1564861) (lf 9297942734051098345516) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 1157562556342026308) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 675621311321653268) (lf 3260687) (lf 3260687)))) (node (node (node (lf 40133852209159) (lf 3490121) (lf 9224443976037650251798) (lf 40133852209159)) (node (lf 4094009357) (lf 1135043456478969976) (lf 4094009357) (lf 4094009357)) (node (lf 1486237360290619402) (lf 9298239990318203011150) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1117024664621220008) (lf 8560027915313891016712) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 81605370723245044522893318) (lf 3391869) (lf 1071967769371164710) (lf 81605370723245044522893318)) (node (lf 33538661834789) (lf 7895918115857467949080) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125297806) (lf 1157555955514064908) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132506789224625) (lf 7231862344203410636812) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118208171548823) (lf 1144003926019784732) (lf 1062958371630317638) (lf 118208171548823)) (node (lf 4094074909) (lf 6346436652957855711262) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 1157554857613033508) (lf 8120901719) (lf 8120901719)) (node (lf 69827243728991) (lf 8781388847497343172622) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 14966841503) (lf 954862087988478004) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 9372080991117006307372) (lf 1613893) (lf 1613893)) (node (lf 8523604047) (lf 1062960573539254346) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 1071938082556919828) (lf 3522841) (lf 3522841)))) (node (node (node (lf 900812294652559497) (lf 3424597) (lf 1125990074983792676) (lf 900812294652559497)) (node (lf 1062952877763625100) (lf 6198817656675055681552) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114897932) (lf 725156514947497992) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 909801896485994504) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361898509) (lf 774708755769425936) (lf 107760058925106) (lf 44531361898509)) (node (lf 65424633258023) (lf 7379517368183718068248) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948559) (lf 1157533965415399438) (lf 16174948559) (lf 16174948559)) (node (lf 16913170612) (lf 1125976880844161036) (lf 16913170612) (lf 16913170612))) (node (node (lf 119307280507029) (lf 1144003926154002462) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228341815) (lf 6715425577628246376478) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 141303082745894) (lf 14564270233) (lf 14564270233)) (node (lf 1056893) (lf 1071934784022134798) (lf 1056893) (lf 1056893))) (node (node (lf 1315079681447624741) (lf 1135007172595253302) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 47833655336967) (lf 7896026217641687826484) (lf 47833655336967) (lf 47833655336967)) (node (lf 778329) (lf 130852689199214) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 882786898744475668) (lf 3309861) (lf 3309861)))) (node (node (node (lf 15944059559941) (lf 3514795) (lf 909817292601770020) (lf 15944059559941)) (node (lf 130854635831471) (lf 7600833256674315042832) (lf 130854635831471) (lf 130854635831471)) (node (lf 8117504253868195217548) (lf 909815644542287880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648386740367253582) (lf 8781559980984648679432) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 7674566190327676371080) (lf 734173610880778264) (lf 1126027458379579442) (lf 7674566190327676371080)) (node (lf 3825639449) (lf 7379409283991684235292) (lf 3825639449) (lf 3825639449)) (node (lf 48933972254741) (lf 882794047583322132) (lf 48933972254741) (lf 48933972254741)) (node (lf 16711884985) (lf 8707754992490189996044) (lf 16711884985) (lf 16711884985))) (node (node (lf 14698143883) (lf 783720904101576748) (lf 14698143883) (lf 14698143883)) (node (lf 17114325175) (lf 7896107275837910876200) (lf 17114325175) (lf 17114325175)) (node (lf 1794251) (lf 141303216980018) (lf 1794251) (lf 1794251)) (node (lf 3318163) (lf 8707773007988211138574) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241189) (lf 1080973872671359048) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 9372026953419035902006) (lf 57729796874311) (lf 57729796874311)) (node (lf 1810593) (lf 639585917232857096) (lf 1810593) (lf 1810593)) (node (lf 3309867) (lf 738672810179985430) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1006706695) (lf 3547567) (lf 8781532967083465801750) (lf 1006706695)) (node (lf 8560118009301034107016) (lf 1135023665269669972) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906121) (lf 9372062992111659581512) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621357445551554600) (lf 675614714251886600) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 918828892453707914) (lf 3506545) (lf 1044942872669356070) (lf 918828892453707914)) (node (lf 11879686313) (lf 7379400274593406222360) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967695) (lf 76974471397388) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279995991999184944) (lf 666609713215078412) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 116560313417877) (lf 783715955829489692) (lf 9224434994127162933316) (lf 116560313417877)) (node (lf 4228341811) (lf 7822338307344378200092) (lf 4228341811) (lf 4228341811)) (node (lf 65426780905495) (lf 1125982378402258966) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052309766652090) (lf 675618012786769934) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 8117414157133615890572) (lf 954858789453594670) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105535) (lf 9150485875051465343020) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 1044943976006484038) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 738671705299648532) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926082057) (lf 3244363) (lf 909817289648685092) (lf 40134926082057)) (node (lf 90673421238059478307602444) (lf 5829855753602429288464) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 981897982156300426) (lf 9372026969911710318676) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16846282987) (lf 9224110701968642834440) (lf 16846282987) (lf 16846282987))) (node (node (lf 96217938927759) (lf 3506557) (lf 127551268519974) (lf 96217938927759)) (node (lf 101716973625493) (lf 9297870665461944008728) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436465229) (lf 1157562552583929868) (lf 5436465229) (lf 5436465229)) (node (lf 9445818463007429755056) (lf 8707601870102859120652) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117658348617879) (lf 810737553727979550) (lf 8781695125257353756746) (lf 117658348617879)) (node (lf 8389107741) (lf 7379472335485979164702) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 1125990077601628196) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186634616894) (lf 891790796242862094) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270367) (lf 1116991674574110772) (lf 270367) (lf 270367)) (node (lf 11953868503918762827780) (lf 8855355985369596788782) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14967070935) (lf 111061479899210) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 891794094777843732) (lf 3473693) (lf 3473693)))) (node (node (node (lf 5033271307) (lf 3391835) (lf 8707745998485074772004) (lf 5033271307)) (node (lf 4228243495) (lf 6715326490739862650896) (lf 4228243495) (lf 4228243495)) (node (lf 121509793849541) (lf 725160912994074632) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057627309) (lf 74774709944328) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 82209907429036952849072136) (lf 837759150552727568) (lf 1062958370958917682) (lf 82209907429036952849072136)) (node (lf 65424633159703) (lf 9371864807339775852568) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432081) (lf 1062938032275816462) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 1044912086343630860) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119307280490633) (lf 819747502097350696) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309039) (lf 7527109338470707314718) (lf 4228309039) (lf 4228309039)) (node (lf 1558312547588472923) (lf 17247944742) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 2105597) (lf 7453367389375915655182) (lf 2105597) (lf 2105597))) (node (node (lf 99517413531813) (lf 927843788759089210) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393167559) (lf 9372080995515052818484) (lf 118211393167559) (lf 118211393167559)) (node (lf 761889) (lf 5460866824533992112136) (lf 761889) (lf 761889)) (node (lf 3227943) (lf 8781559987581718446100) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42334217805837) (lf 3309929) (lf 1044925281423130660) (lf 42334217805837)) (node (lf 130854635823246) (lf 8855220860888101011472) (lf 130854635823246) (lf 130854635823246)) (node (lf 8707854109071898083468) (lf 1071945231127920648) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735783) (lf 1044909888260341768) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1220629) (lf 810737553325326360) (lf 130849803452466) (lf 1220629)) (node (lf 8120639513) (lf 8855148809891132719132) (lf 8120639513) (lf 8120639513)) (node (lf 14564368581) (lf 909815645347594260) (lf 14564368581) (lf 14564368581)) (node (lf 69827377979483) (lf 8707908114877520871436) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 119857371906186) (lf 900814494413422636) (lf 119857371906186) (lf 119857371906186)) (node (lf 9371806279240076607646) (lf 7896161319033439420456) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869901) (lf 1157533969039278148) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 8707908115977032499214) (lf 3449251) (lf 3449251))) (node (node (lf 57727112224777) (lf 927853684363739212) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 9298239979323086733370) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105553) (lf 8559928836122088685576) (lf 2105553) (lf 2105553)) (node (lf 3506477) (lf 1044917583901671446) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p36116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef45f7876317ee0a4c11f86630c8a27642ff85fb0bc214dc2a086a517e22f9c44c83c70efe182c3f483e3040a00cc21147d18eba1d8c5fb82930ec22fe417e875f047e198c33287fb0c8a1d4c2ff83b30762229c455877f0f0222643f586a5040a13440198a87012a03f23bbc53d0b0e1bc427d921711490ef60ea87630ebe08fc331866504561fec3ae8bef077a143468043bd8eba2fbc3b084470ebe1d8c31b83ed078e0ef43b3c2b30da10ef61de919f19f10ef61de801d104e46dc0ee41d58ec61d7c11f8663088e199411587fb0eba27643b083b1075a0e9c1cf81f10d9e1b44305919f09ea142415981df0fb2183c3b381d519fa33cc01881d7188207b23b3c3b1075a0e9c1cf8d3b24c21b0469f41d5803207543e887d70ece1ddc3ed8825078a352c8d88d7e8fb334cc6c28d0100321f640ea51778fae2f8643488248fb31f648e583c48ff708fc3ae876117f21d8c5fb875f0c2a18645b987fb0cc91ff645488ba8f6f1e143db47fb8ec21d7c1d883ad0da2077c10b423f8ec21d7c1d683a724e246845f081d10c7a19143ae876317ee1d7c5fd875300e6092c5cd828f067a08fc3fd87fd0efa1e0444b88bd0e521774350917724dd2f868b792710c7618f430286450eba1d845fc876317ee1d7c5fd87530bfe17d41d983a7033e2c5c2c7833f0e5222dc3be88970d9e2f8491f866b17d2077c2648b73052618643525271a4e649c25f0c75d073e0e9c1948be10ec22fe43b18bf717ce18bc30b92759ae20c846e752738ec21d7c16486d0a4e334dc31e87630ec21d7c2ff85f507620e9c127866b08ee145c3674d378eba27649224693996a08cc69b46918d261814348526f8eba1d8c5fb85ff0bda0ec41cf866d04f612dc5dd867317d549b60318432a4d737441318d56a4d301b40c252678ec61d7c31c8662a4cb0ca40c252638c220faa3c3c8b10f0d49863af875d238315e438b47e58fca47041ed525f8d8a35ca92ec52b07d5496e0368008a4b31d742e686029a830a7c6a045a98eb214dc2d485e6a4af48640c9525582de0022929c069013949462f391e3118621b2920c1c90b2e4902927c373245d49360b88008a49707241a2836b076949261b982e0a48f02bc0568aaca48b01a4004524383be0b2a920c5c10c05488626a85c12472488430184390a9e0f3a35fc76309c21afa653cca5194e0ed291fc3c7247b166423b523b8ec61afa91cc5910b260f3a91bc439096548d655a80ab15a148ce40a8394a4631a6433c522f853209d2910c4d52442180a916c54909dd48ae2a6855309dd204e4098394a4530ea4913c39904e948960ef821ea447073c10a5221880a12ca90fc2d51f714876034809895d71d543ac8aea90f31e1443c521b8efe229a90cc5e70f7622e443751fba3f6062a27cc5e709f221bc90bc8b910a921d63c188750bcd48562f484b28fff162c326823f08ae1ffc425c8771095484e1ca91e31027204c461c8c51185201645c8804a423155437c520f8c7619a2906c5170235482e64b8c950769482614f834903be093a6a0c1df042934fe69f8d410769481e0e581650bf60ed2902c193057a1ef4901c8a9100d48061a4829f076947fe26d83c7085547f631d860aa3f71f041ca8783103533ce6788cf3076947e60e381cb155147de0e78008a3df04648f7811ea3eb18fc8f551f38a1213c28f8c31123df154c0b2c1cb02c91e4e3c988b3107947b63ee883ca3d7184430551e991421e528f3c50d09e11dae415876b107a10ca405c8c51015479631f860a8e871d542db8742a3c71d543a151e191721eea8efc75b0d461eae1ca889b113a20623b9c2d5025a1eac3b987e103d947763f88881916222028edc22523b346543f951d78fe608928eac2c903cd474e3f08bd5911e1eaa5e0c7630ebe1d745ea8bd10c8e2f028e8c82f07b1473e8cd84368edb1db4002518f80ca10dc8c78228a39b01841308228988346943ed47f98ec61d84620477b8ef61fe28e5c77b104d47263fb91c7800a1dd63bb8774a38b461c1ec51c38fca0f748e0c77b106146fe4598792a37b14ac0a251bb80621d8c3b0862f0c620fb40f883d903d620be41788690fc546e61f683f30796363a5fac7630ec2186c30e8bf49883186c30e8c40907f228441f47f5803a07723b7c7f503b21dbc3ea51b78ef61f628dac1dd236746943f85179800a45e40ee51b1806207b28d7c263044946b6014826b03dd46ae6ec84871b5946a616a8d1ca34f142436751a591621f428d1c7610ebe0eb41d386d1233e0b2a8d0c2cb0da11e2e458878aa33f1d843af850d0d9d467621a919b800a20fc8ccc8a10ed9465e0718067019946563ee81eaa327019421a5191803a07625e7c841086d2e5e3b1875f179e2e5a8c7c7f7108321a4420518d890e462e21b918987ba461e8b6883ca30b10d41e2883b104322c441051838a120f3a8c0c4e90d9d45fe1d6839f05c52f3e3b1875f0c9619345e74d6d9b821b0c6b64b97972e191c5ca517d83b645ee00291798fa222c43b251778c1245d60338008a2e7112c1e2517183de4594114516f8ec21d7c368516d916620aa8b5c8a10fe945a629584f29a2b00b40188d14a2cf07bc8b2c7f30fbb22cc3ee5163890e0f728b0c2631a31457e1318dcaa2bb00c40f7515b87620e7c13a5159899a0a4c30d86a2a2af17fc2fd83df0841) (ReplayFast.packedGroup 6 0x1ff63fe885697e71df442a84fc97e3054c44d819297d705540a04b7d810e00225b9c48b07f62dca546c7630ebe1d745468b7d18992e6e6b98dd3075a0e7c5cd4be98c3a2e220f2c1cf03c92dee30c8b7a97cf00f463d4bdb8ebe1d743b08c4f0ec631342ff85fb0856308430b803b18f52ea63b0875f0eba313c3708c44822f045c3674b7d8c962eda546c7630eba2a325b9c3f51b412c8e3b187610c6e1d746258ae91712306c30e803f18f52b7e6bc91a91abd2a36323864d1765061e0c391a28fdf106c1e547e7a2ee076a13ec3b1030e1d743f7875f18621d8c61583a704b22ea4324869284db07049024187830e01a43ae8a0d0011061e3f783b1074e09543ae8761185e1d8c61581870c2e302c30c8b7d04da2a343f78a0d0ebe30c42fa83b3074e2ea43248cb500f22c8c8ea819e84db17fc1d983b1009603f20c3cb730eba1d9c5ed81d10ec230bc3b185f507660e9c164819f1646061c5be86370c62183417e875d0ebe30c41d385f50766067c591833f0b1e07042fd83ad17ce2a3413680330072059c56f426d8ec61d7461584d105261d7c618875307620e7c10287e70fd21df43bf88b70f42205c44c872901be0e5435180a304da09f45e04be78ec61d7461582930ec230bc3a985ff07660ec407e80330092081456f87eb0a8a1e0445586f0830f1d743b38bdb16e61fbc3af8c310ec630ac2ff83b30762077c1078ba901fa061c5464b9b9736355a3b3c7610ebe1d9a5ecc6c10e492e6e17182d701192dce1d387ef07621d743b18c2b0ebe30c46e3864904aa2ea258bc5370de11fbe3b0875d185e1d8c615875f074e0e7c33587ef22de198c302863b241218c45be83290c3249d45fe4adb87822a1e8bb81d88fdf45bc039875f0ec619ac12586450eba1d841d683a70d9e1fbc59181170595226e3dd88b90f5d1fbe3ae875f18621d4c0e0858f067e1ca445f87830f8206423ecc78111351b661d883a700121a7c0ef8053010e095234fc3b1074e09420c3c1870456192403c80a11969122e63a8c7107e631ea22ac7630ec2077c31b41d58f0a1fba046c75d0ec62fdc3b08bf9011a2f9c30b84cd0ebe2fec4ec875303aa2e6c1478649067a1a9444b877d116e1ca42c78581162e49345f941d589161d843af8763011a1b4431b8bef03aa1d741d883ad074e35040ef803304b2115456d811505951156039875d0ec62fdc3b08bf9011a2f9c30b8541099a1d4c17f86f1114e1dfc22a81c30f422c5c0488a87052a038222ac0730eba1d8c5fb876117f202345f386170a821d7c5fd87530bc211543238a87012a2fa2245cbef09ea1d743b18bf70ec22fe40468be70c2e15040ea875f17f617fc2fa8dc70c92191c5cd8be9091611fc0398095012e2a1c58b845505fa0bfc17c8b7315b62f640ef81150fb1122e3ae876317ee1d7c5fd81d50ec22fe40468be70c2e371c3238be90c922e6c5f78541075a0e9c28b848b00e6025404b8a87162e115436882fd24862dca245c75d0ec62fdc3b08bf9011a2f9c30b875f17f607546e3864917360ec41d38254811b1d742458be9011a00cc2ff83b3076234dc07e8cf3150d14760358008891707542ff85f517de0f1c23f81d50bfe17d41e3847500d61d744ec800888ab1d7c3ae8bfb067e163c0e2876117f21d4c3788cfd114902360ea875d0ec22fe43b18bf70ebe2fec2ff85fb07620eb434f86150c322dcc0468c7d0856087c324864717362fa40ef83c70db102363ae876317ee1d845fc869f0c322dcc30a81d50ebe2fec3a98cf91a7601340258adb150e070c2a284d1011a2fa42c5864719e601cc070879f0f421e8c3d2877d0efe1e043c188450f6221cc44f845708aa05442f386a1076e122c5f5915717e214746e94cf38eba1d8c5fb875f17f6191c0ea83b1074e32d403e8255173502363ae876317ee1d845fc869f0c322dcc0258a87009a2b6c67c81d513b217fc2fa808d08f620960388008811b1d743b18bf709a2070c4ec807301c21e7c3be87bb104a2c5c0468008904b1d7c3ae8bfb0b1e0cfc0c8469f83aa1d743b18bf70ebe2fec2ff85f50d3e19243238b9b17d22fbc679847f00e6025404b8a87162e071414a858f067e20943cf8cfd8efa1eec0c84bef8ec21d7c367482580e6025454381c510491a7e0ea875d0ec22fe43b18bf70ea631f46e38413083633e434f88990efe229c69d8cfd17de14f43784cfd8eba1d845fc81d518fa34ec6e3841308361d8c5fb8cf90d3e22643bf87e91b1236941f684f519fa14dc2a28adb009a2dcc101820500620074938c3db24df0f0c8e5c821105134ee17e82ff16e6013456d4cfd83aa31f46e3841308361d743b18bf719f21a7c44c877f114e1d845fc87530de11a7e0ea875d0ec62fdc3a985ff0bea17b4352869f0992130c268866d17d22fac543847f01c612e267cc293052a2dcc0258a8699e707543ae876317ee1d7c5fd83c717d2191c63e841b1b8d209626880e08ff70a5426886a48fa30ce439445e1867e163c3788729077b229411fc8b9116d07560ea81d12345075611f80ff0eba1d8c5fb81d516e60a4c3b08bf905fa1fec32287530bf60ecc1d687d10de217842a286a515b622640b3877f00661fa4102423f8eba1d845fc81d516e60bf43af87fb17f61d4c3bb83bd0fa21bc43a9875f0eba2fec3b08bf90ff607545b982fd0eee)) (q (ReplayFast.packedGroup 6 0x1eec3be88a50eba1d8c01980d7187e087c574875f189a163c19f87611896151417f875317b21bb21c7c1c1071d087e1c180c502421d7c3ae8763189a0cfc2c781c11a761d8462587530bfe17ec2fa83b307620eb41d38163022a03fc5ee818f0f7a1f043bf8783100e22fc10f872903a2191412c843a81af1d743b0876318961d7c62680c502420cfc2c785fb07660eb406b853d03820bfc082838f82a6226c0c7438380e20e0a06bc0d715d10e0e3ae8763146a002206cc33f0b1e1c941de86ec818b1d7c3ae8763189a0cfc2c78753018a1df445b8cfd01b234ec3b1875d07620eb41d3839f04b22ecc1c78383046a482a1c1c38f0eba1d8c69d83a70762036412c8382871f1d743b180c50efa22dc3af8c4d067e163c3a9872881b303143be88b70ebe1d743b18c4d067e163c3a98cfd071e0364062877d10aa1d7c3ae8763189a163c69d8a350ec2312c2ff85f507620e9c29b847f076e0f1c61f853d09fa0414574804d04aa078a29bc0c50efa061c45b875f0eba1d8c626833f0b1e34ec3a983b1074e1ca412a8a8c871f03143be88b70ebe1d743b18c4d067e163c69d87610ea617fc2fa838f0e5219141e6847f030e2a3436981df0a6d16a632285ff0bea0ec41d3807104aa10ee23d8a8d030d0e3e062877d116e1d7c3ae8763189a163c69d8a350ea60ec41d3853708762f743e88645001201b41c78255176514de06c8d3b0ec61d7451a85ff07660ec4029925b01f110ee062877d116e1d7c3ae8763189a0cfc2c78d3b0ea617fc2fa81df0e521914546827d0a1211fa1c7c75d0ec634ec2ff83b3076203e45488079193634dc643438384762eca10fc2f9057906960ef805281b31d8c3ae80c50efa069461f85ff07620ecc69d80fd152222dc3dd875f189a0cfc2c787530bf60eb43948645070603fc0b38ae902062f7410f80d908560f1c0c3807b151a316c0ef80391711087e3ae876307660eb42fd80ff02ce2ba40818bdd0bfe0ec469d80fd1522306c591821f03be01e45d943838eba1d8c2ff83b1076634ec07e8a910ebe31342c781c10bea2dcc03d827d08fe0f1c60d85170eba1d8c2ff83b1076634ec07e8a910bf60eb40b38c6100762ba20d2c75d0ec617fc1d883b31a7603f454888b710aa1eec3af8c4d067e163c0e0876118961d4c2fa853d0e5219140d28b7309fa01ec1db847f04f906963b1875d0bf60ecc1d680ff020a069210fc75d0ec617fc1d883b31a7603f4548875f189a0cfc2c781c10bf60eb40c98c5b01fe00ec0d2c16715d103663ae87630bfe0ec41d98d3b01fa2a44062877d0f761d7c626833f0b1e070406c83c7030e01ec0c840d98eba1d8c2ff83b1076634ec07e8a91018a1df445b87bb0ebe313419f858f0ec21d4c2fd85f50846183c31880d900f201ec5d9827d03be11fc5ee86450fa103660e085fb07660eb4648819301fe059c295917f028103163af875d0ec6313419f81c11a761d8462587530bfe17ec1d983b10f5e22943b38bdd018a2ba42a282ff02a2053c019810501fa30fc548803900762e2460d80d903a2077c5d98079034a457c21541a5851a0edc1e3818709961ffa06cc75307620eb48af821e818b03141d983ad0bf6035e8cf8162818b229469d875d0ec21d8c62587530bfe0ecc1d891a9188614dc0628a9101fa469c0238049171218dc17e8caf23461bba062c75d0ec21d8c62591a9188614dc43787c70ebe31342c781c11a761d4c062838305fa0bd45c4808d0b5204d40aa8b690b6a179c0d580d901ae316a062c8a50eba1d8c3b38bdd0ec2312c8d48c430a6e21bc3e3875f189a163c0e08d3b0ea603140aa86ed0dc2023409a8b690b6a179c8d181a501b2316a062c81503821d7c3ae8763189a0cfc3a988a50ec2312c29b838f072a21bc2d483b3075a17ec0b380d30eba1d8c51a805300121d743b08763189614dc3af8c4d0b1e070469d87530bfe17b46008b690b6a0d942f38bd10996131413e8c3919e6031421d8409096530063b1875d026a02341ab8175180116a61d983ad0bf6059c3ae87610ec6312c29b886f0ebe31342c781c1146a1d4c0268c1b099e179c2d485b5188e2da40bb8008871f1d8c3ae83ad074e0e3c148828d17122ecc0ef82cb0eba1d843b18c4b0ea6055460586f0a3531d743b188150ebe313419f81c10ec2312c3a9813702722da404682f506c246a41ca4c0b8c2a302a8d4c75d0ec61d9c5ee87c7038234ec2ff83b3076246a454880f90146068a8d4cd3b0ec61d74148828d171248245d951a7808e01245bd51a390de1f1c3af875d0ec631342c781c11a761d8462587530bfe0ecc1d886e1011a04d45b485b50bce069405180d701f22a425f8c1c317e145de3b0875f234d1ec645487b0902f205c1ca4d378ec61d741d8839f0146098469b515f8c2a1bc28abc1c302a603843d888a90f4121663c188589b6b09a46ad4d3b8ec61d7451a92449a6f09d45e84cfd8c8a1ca267cd219032133ce2ff85f500e211da63ec8ad18f721dc3da4c75a2be3552638cd4f04c636a2617c06f00112f9e30d8be6985736846da84871b952fa609c816496e70cfc0c9448b96e6122c6bf83f91b092dee3b1875d16f6185c5f44b7b8ec61d745bd8c1a98170ec41d6922497fb1d8c3b0875f0c5e181433247a397ee21b23c0c7810f45218e3c2886297f322545fbc8c50f89) (q (ReplayFast.packedGroup 6 0x17d423d8763174a2eac5c9867116252cce03485ff085a17d430287630ebe199423d83b1160e028c1cf8a8704f612345998b13162e09845c84b33891a356a598c42d00da2c9e2ff85ed150e12da583c06d160d2c8e16681ee960f2c1c0388cda96330fcc1e04b0780da2c1a58bccb704763742589ccb7089e3742585ccbf089e3752583caed085a0ec41cf8a8704f6339c03486050ec61d7c3328ce1085a17fc2fa8ccd08f6321c131823b089e2e42576c069085a17fc2fa87630ebe18141d8821f874e087a574c01301012a2e33a86730189087e12a821f0cc529ee53d8a8b01622992549ccbf0c0a1d8c3af85ff0bea199423d8dd5089e2a4a54ac6050ebe1d7438c817b0e2d2a4e0c387630ebe308c3378ba50c923092543c5ff0bda2a1c30884b2952330245ce864918092a3605b8795800a46643ca4a878ec61d741d8839f04ea1a42540c03b051a01e48ab4a798eb60a4c30d86a494e30a8407c4a558cf210cc42088909477170c3a8442789ca0aa407d4425884a17e421348b786a61cc23e2c4d3246d0e2e0d487c5118a1e743dc80dd07160642455c4db0b26180a351c75b0d45229e0e581370375226e27180f8833f07240cf48638542095242ac33f0e4d20565fb87ac8a6f16043ab85af037e0ccc383835b0a6e1c9a403c139060e1b623f6c5490b8e135430147eb8c721a523e7c6270c52014a3dac3b9098e115a3d1c5e70f4606aa1fec53b07720ff23d3c1a70abe218c3e747a583820cec03c81928ecf1d5c2c387288db315340b1427d8bfe17d41d883a704aa11ec13e453d8fca07b228dca870785118e231806b01350e0e3d3881f10710bf6082858917e1096644f818990ee1e92046c29509a20372044c08d0c2a467c3af875d0ec2313c3a983b30bf617d42f683ad074e0e7c04480330a36104c0c4819f166a070412c8aed05fe151437888ad10ee1ed40a881210a5e0ba440342598ebe1d741d3919f0bea0ecc0c4819f166a070404680890a36106c01986150ec2313c51d85ff0092013454a8b8f0d9e0bf4004825900f630c4038923e84b3031426882950ea617fc2fa83b1074e03843d288770fda227c10287fb03a2191412c847f0705146e0468089233e1d7c3b08763075a0e9c31b820f234102263af875d1476146c04485fb0bfe122e8bb842281131d7c3ae8761189e0ecc1d6919f0bf6059c57682ff011a18543a985450de222b443b87b50ec617b41cf8c210c6e18bc30786d11a822ff41718b9b17f62a3461880890a5e14f2044c75f0eba1d846278aed0a8a0bfc0e18a3b076617fc1d8812102a200ec54a80fd01120022046c3a7233e17d41d9808d033e0626034875f0eba28ec004408d8eba1d7c8cf8a3b076617fc2fd83b1075a45dc0c4816708562bb46108bdb09162a54046917501f506268bb875d0ebe1d846278a3b018a17fc2fd81890c2e3084210851ba48a02320c4c75f0eba28ec922875f0eba1d8462786d90a8a0bfc0198b3503821d4c37888ad10ee1ed40a88121114e22a4438919f22ee361468085ff0bf617b40468caf084236840c48c2107de179c28d852f18891b6601991770ebe1d7459a81c1233e1d8462780c50ea60ecc2ff85fb075a2bb40b186d908420124026808d152a2e3c039829509a2186417e80e10f4a14ac43b8c45115a2c5a36cc75d0ebe00cc8bb876717be2cd43b08c4f147603143a985ff0bea308426686170a8220545c7829305fa1bc445388ab1152227444c87eb0d4a081432286d9176e2a3411e8c31195e147423a48158eba1d7c5768bdf1476011c0048a950ebe1d740348caf241201e45db48078a7a2fea3ffc2351a651f062c78b730efa1ca2046d19f011a1f023e3c52b027d0e0e3b1875f0706061a3e0c0090f770eb41d381cf059645ba3d5c409079514f63af875d175214f4622478589ea1b3a3c1c1c305fe15140a78c7d0de11dfe2c7833f0e52063c3bec8bf0b5321dc3e0453d8252347229bc8c1035211563c287ce84fb1d8c3af81870cd62a3413e443b8f561a920d2c6110d15023606287630ec21d7c2ff85f50bda0ecc1d883a7073e16a4038806d01f2467c0cf81a5030e132413e916f0cd6482433192670c0a18ec25b827b065218c48bf808d0876071414a845500f6326c65082d71975115606287610ebe1d745998b3516322c1c5938b1305ea0ccc1ab86190ce6477a21dc0c50ec21d745498a71150218640f48d5484fb1d741d883a7196a095413e8a5500fe29e213ec07b00fa2c2a0d2c5f5076601c42ff83b100da03e43b187610ebe11ec5f7923f04fa19940d286d084fb17fc2f686050c7212dc1f341a587620e9c127920908aa06948bf808d04fa2dec6aa8dcd05ae35c213ec0c50ec21d7460f8a9317ce2e3206bc40900a103163ae8763076634ec2fa83a7018a2cc48cf819e818b34ec3ae87630bfe0ecc1d883ad074e0e7c062812101ae03f49038a9115d209f40c3807b18b605248cf8c8c870719ac5468cb484fb17fc69d83830bea087e8bb847681af0e0c3ae87631a7617fc2fa803301ae30fc10f827d0a1211da10fc1c10ebe1d743b18c4d0b1e0cfc21d81911a760ec41d3807f176609543ae87630ebe31342c7833f0066035c61f821f15d21d84625854505fe03140908753075a0e7c3228729116e1df445286ed05ca023416c82df1a8910ee3e08783117e) (ReplayFast.packedGroup 6 0x363e1a782509b0b14241e647a78b5e1e9a62dcc5b078922ce1f688b29af70b5c70f456d8aba146427945678ace15b43014d7985861b526bbcc5b078135c626b86ba9ad31a6430f419d82fe07240ce86028f331e643fb4d4588360f326a0c32d103934ee3c888269a6f0a6c13b4d3385be00b40f74d1d8ef60892688c4090799343620183e69a03183c20383e6981707d46054cfd84d20892679c4d30795326e3078c9a99c31f341ca4cdb8aba10da65dd21b118d32be130802903dd0b768b3822485a30b74168881c995b00c41ed4ca190a2179a64dc40707d132361e683cb0a8e16643014c61a366089262dc8210009313e1718c4d860e04fa625c23503b931261308224988f07c40f14c43805612248c48432987f05240068021025f04bc5ea877098731f643514c25864a3092618c63f0e3e1c743a3872f0769309619383b49847168c1a9819e914b2294610c23f0e49307e00691c6983708d46084c1385661b52459c8b307cd30460ff8c0b801e07625e4c78f0fed2a0612d822494ff18fc30888a8918b08ec22786549173073c92248b3890210ca3b5c02b09121dac1ed48b18ed245b41ed489d80562272454c1cf0c1522862278432913b12241ee488f8a2e0f3a1c5c1c107151e9e0df87a6910b070492b487d838247ea43dc4cf150121de33a8a7e81b31d5c06c47c183821f02136c33704d917863ab85e090e70c1492442fd8a7e0bf23bfc1c10efd1dde3ab877690e3491c91a486982f646ea430c07117911e0e3ac878287fb131c1fe47b58b0a1ed242ac75710a91f463ac87d0903f0c2c90046f18eb21bc2377c7590ddd1bae3ac86ea832307040c8418f8382063a0c5c1c1031506360e0818c832707040c9473f8eaa1cfa3a0c7550e811cee3aa873a8e7b1d5439e40db838a036a376c7590dd903860e280e081bb071406e46a58eb61a920a9c1c302a5053e0e1814e82a3070c0a847258eae1c92394c7570e511c8e3ab87228e4f1d5c39346a18eb61a823e1c81f0f8520de43b8860902321dc41b47cd90ee1f323bcc8110ef11e464088790901321a4404478f90d21e3a428c89d10a1212644e884890af22a442b4835915220d242fc8b910bd211645c8844901b22e4406485d918a21723d4c88f0f5121be45088848f1b22843c6486d916621f23c4c8b30f1121ae458887a8bcf21cc2f3486790e2179a432c86f0bcd206e43685e68b7b21ac2de481990ca16f2404c8670b790e5640d83948ecb20641ca430190120c02002c76500091de63bc80048ed31da40024c018ec605ec3ae868a834f06fc0d341a9837e06a20d1c1bf0345037e0e280de835706fc0d54bb78c862eda53cc4cd14f1229e2e588a68f8b17043e24a3b8eba28ea5fec761242122de3af88b694e30734538489b839a226a36cc1cb0db11d9e19c8766811b071404647fb8eb61fea5fdc30b1a812fd626d923e81fb073407e40f7839a03da07ac1cd01e903ee0e680fa81f3073407c41bb838e06ea35ec7630d791aee3b186ba8d731d8c35c48798eb645620b3c1cb02cd05860e5816082c7072c0b147518eba1d4237cc7610df1078e0e781e283c3073c0f041e7839e079a3a7c75d0e9d1d363ae874c8e971d743a547318ebe1cc2213c1cd084d201e0e588068fd322a43f4481d872a179c43c881c97cf0e5440f881c97cb06b40654b5580ce038c04e44bb835a49a225ac06d16a909fe25d85eb096909e613c839b04fd2f8e3618d68900323144004bdfa2da1f4a29ec0310a792f76015918a8ee31dc40024bdba4de0f625ecc01d07852ede3af875d176d1e6e408879a8f3321a43cc4bd183f607b25e4c57708892f0e00e83c4976f15ec38b4b3396662edc6d44bc18ec61d7c5e28649178d2ece1308db48ff31d843fc8bb2977b0f745bdd16d0fe52cce246848f1b391fe63b08b7b0ff22cca5dbc4891b792e1e5c38dd897672dec609861916ed2ea6446882c974b00c48e8915c97272e4c416488d914222325cdc1ef0eeb00143ba87e2966b00c459a4b958e6a2e4e450888d0cf52e3e6ec851f1a312dee3b18b7a9707120412d869082f705ec5c0c60700112b7e5c18d0d15be0b646a24aed8ec61d843af8aec96f72e043fc8c1096e71d843ae80c516f62dcc30d8c1e958b05245624b8d835a05125c4c3dd1057001441588b30ed12e1e3618d7696df1d8c3b08b6f17ea2f8c30c8be497072b7c16b82df1a212dc654a8dce96df1d8c3b08b6f16e2185c5b54b738ec21d745bd8b8c96d31cd433d4b55835a0342445c8b311152cd68e181ee9667185c5c14b31a2ee363a593ca95160f376c3618d7a95db31245c3861d18312a5636086c51af12a4e386870701112a1e385870501110ece6e884871b49087e223919282f70ec458380a3073e0ecc13d817b0c0a1d8c3af85ff0bea01a40388cad164e36f4134821f0cca11ec6dc8bc104761bfa10fc071076217fc03486050ec61d7c2fa821e94ff19bc53f80ad16a91bfe5ca866f17250ece58380a300e22a1a0bdcb07014618143b1875f0eba0ec41cf842d16622a1c13d8069152a05ec5768665166609f458b826915262f245e386ff178509f63ae8b35175905ee58380a307620ecc2ff806901f22a541cf842d150e09ec59886050ec61d7c0b8817b15da199413e8b33166a2c5c5498b6904d22ef25b4c2210e022f1a59ac5ff085a)))) (q (q (ReplayFast.packedGroup 6 0x49ac416868d0c7e45ac41f8b831ba92e1e68e864717892de66668bb296eb356c68c8b73971e14f416f8dd896df01b45f24b31910220ea58ec23b1a392c5e1d883ad074e0e7c58b844f194e112c58bd1c11b12113465a4b0788962b6a37fc5ff0bda0ec41cf84b704f61bfa1c1c38307fd2bb600e83c08fff47043ff8dc69513018405a4a87832a047a062c86f0ca10226062864701111eee0fa853c8f331e6405b476b8076455a39dc2691a3909f68e083b1074e095413e8bc1047609a465b469d87620e9c8e08255091a2c5c53a80af17211a6e244802b238a49b21fbd1c1185a0fdc30a91c10ec61d7c2ff85fb0bea1a6c8bb847508421a74325864d18311a763b1875f180a1924604469b9ada019430a85ff0bf61a6c8bb84208d371a6c3b083f70ebe1b445438b071b591a6e1fb87610ebe1b445438b071ada1d8c2ff85ed0d361cec60c86fd0d3a19b424384b118191a763b1817b13ee182c34e8c0507962bb4225863f1b191cee1fb87610ebe1b4454391c107620e9c34c86190e762e849588b788e772c1c3b0875f0da247041d883a70dfa191c34e8b9d25622dd234ec7610ebe1b3c8e0817b0bfe17d423a85170f76182c5b78dda8d3747043b187610ebe0ec41d38c17173e307434d86990d3a095437e864700e6301c04b8095163a2a242c7833f0e4a22d445e88c30f021cec06e85b30ed52c1e8e087630ec21d7c2ff85f50db6305c60e864722ee11d46034a87a3821d741d883a716e64ac45d143f798420fdc371c63f24c10fde37183f70bfe17b42588b871ada2a1c8d5848717c52a1e8e087630ec230d434c8c2c8dc72a1c3718b0695db47046ea844707962bb2371c6e31b8230dc1fb83ed238205ec3b187610bfe17d45988c55233e45dc2258bcd0f7611d40c38c290c1619c45b7c63f1bb11b8e1f686e307da4aa430a85ff0bda0ec41d68c03042e12dc3fcc1cf24b51b8e1d6839f16e61b943718b6f0ff214ac1744bb39766339a5e6c7630ec21d7c5e98bcd0c8e192495484811a393156032817b0ec21d7c3ae825b22b60fa41f3860b090218fc62a82290632460438d4c558fe61fdc44588412522112c91891771b1930de8e08c2d9ba61b0c6b94c0382f61d8c3ae863f18061a2a1fbc3f70c2e187454383ed160e185461685ff0bda4aa4601925b096d30865438b06980705ec3b1875d07620e7c256863f04ea1a325f7d1c107620eb41d3839f1baa08d469f475398422192349c693046a08ec64b43f78c2e031454383f70db6376a1fbc75f17de15743ae8617018a1c5c31f86db0bfe17b42588617018a2fbc2d68541150e1d8c3af875318aa37046d68dd9235601941fb91b9186e111c2c08a5510ea0d9c465873e97df185430b861d185a031454391c102f617fc2fa85ed0db62fbc6ed8dc11b5a01941fc8c810c1646e431f844708f6376425891ab14aa096c134919719d52fbe30b80c50db63704032817b0c2a185c30e8c2d0c16031436d8a8707da376c5f7863f180530b63b183b1075a073c10b896e980737649548481086e210c3bd875f0eba300c38d83190452098c6af4c0382f613a41f44aed9b8a112c6cb4a8795da031437e8a8697ff070419d807f19f12a1e3af876315da1bec1d3839f150e0ca45ff4bb5850e4ab2576caed0c2e1bec3b0875d074e0e7c54386fd0652300a576c61715da2ed492f864b0bfe17d48e0875f0ec230b292fd1c124bd30b6616929908e92e0e94987630eba01941128b83086d2ed63af8761176a47041d883a70da24ac60ef8250a55f0b5c59a52ad8352037c955c7810f952e2e0fb81ea95db0fb43b0875f15da186c30b8b8aa55305ec1f34d7f9afe21a46a552a7878220843f84adb803a2b6a68ec0651a394a9631c860a9a3b3474219515b82f61d8c3ae83b1073e18248ad8277095a1a2a951c1f723154a86135802903d54a7e4b789750ce2256a94ec9ab0cde26928e0c75d0ebe2c9c31d91c0a52b01948c887d7252a1f52942c5ff07624a1294dc7fb04b202325e7cbcf0fed4a661db92978d822cc294ac84122d610dc949ca93044d4a460328432a51f1dd40f64cd7891a121c66b4ccd84d2098c6664bbf96f6089237fc7630eba1bfa5d6c7d911912eae31d88a8973319bc5df46ff97561bfc5cc4bab95161d8c3ae8bab0ce22eb2946c05d04494a2e3448750a5130c2437c528785364a1692280f8a5070d3c12a5281853a1aea93fc405079949f62bc84f0a4f720ac1ec527986e60c1c1715277853603f293ac0d3010149ce2438432a4cf08fc9195257911a20fc8b58065091a09a46e88224a493112c1e28435248f13d42ae84f0a4874724113523f89ea13ba60fc021183d48de306860aa46b1464912c57909e5484616f8f1e988f08ac623520b8af21c7a903c61107cd48168e48224a403137491d51fb889e112c76c51d1889e112c76451bb800a20848b951a98aa6058a8d3c2a30d75468e10781e4a333486c378518b805a07b28c4c8130e8145fe34782a90199083610682c1858207928b7c4df14e1457e11d8080a2b3083c20986329a3b34744214dd18866192c33c4dcd8ef6224a6dcc52b24ba0fa426a8db89b7b0f1427a84f09b730fa4279840f0acd36d627884ef0a42159a6d4d17b03b1363e6c7809a9b43102c1f342eb8faa45ac11342e785d60e641734d9d80363e8210fc55d043d) (ReplayFast.packedGroup 6 0x1b1464e4cb780ca01746554cb5839a071c06447b9831e069c5fb87b8902f1ec440b4ca78b760da40d44c97867e1c92648c19107ee03725b5c3a5073a0ca256bcc9d0d8632e2541c1cd03962dac56b8039150532361fd83f318e5302626c8c08990f092c0f344bb80da06b425d817d1903165c0cf4c7588260f9a638c04f00aa138c5384a6994d2049452442579aa20b7c68b425384a60e8c12b4c55805612245c44c378606079261ac055009e152427183b098630a5426886a290cf132c2c288668ddb0bfc3764c2d8ba206ea124c5c509e5091e2a7854707d1090e1248243075909061208247075930ae2258a54985301bc2528440984b2f3435e84e500a5308632084a9088104360a4810c981b303460ecc1d091a123c86d4c1da1d612248704c198b2a1cc260bc7310dad30367ab8f4f090e3d42604c29b018603e2603c5c30e2a1d325dbc37b176d3016345869518070a7491d4c0187ce0fac301c5bf0c052fbe34c865097cb16840cf4be38b3a067a5e9c20b03c92f3627086bc979343741fa90d0978f078c1a481e488fb134c25b447988fa17cc23c4bc58b9a1d3a5e0c3f507812ede2e6928a976717042e384f2974f15d427946038a92180a5d1c48d086d2e86411883f24d92e7e1ba813b0b9606ea3c9c4370f2602da5cec29f06860eb25ccc0610ef12e5e194817c956f07340e381cb15c229240568ab6971f135c343829d0d792e1e30286690cca137435e44198a160f3c1e684ef09e210642df86029707151c5bcc5c707612dd62ba844296e71f748b68031195a1b840f6451b803a146a5b8c2d5251d2db634580c30d192d562a586f8967314340b14b338c7e48da593c35705de48ca58bc28f0d41063603d818c96271724585c3770e992c1e1a886610e612b7e2ac831502cd2b0e15480fc952b15242ab8140951715640b148ab8476457c5e4928c90d3181c318481f8d4e18343f687ff86f61a2a3f6c60d0d4e1a3a3f3c5930b3213c23b1c09f01360a8407d475f8d4e199a044c0891b711d760448c308e370224646419d81120672371c0891b69159e04485668d3f02246124603811222aa2ffc0890fd917d604492208bdb022492043b58112207a1d9c08924950ec60448602875b0ed4044c089176e2c9a1d3c02b07b105ee00e87e70785022659380890af21d72044c00900da0ecc60183b302f602242ff85ed096e49721cfc97312de19244ac40898d3e0eb40448c371ada47042ff85f50bda0ec41d3839f00d201b423d8c9104aa06ec9428cc5089e1b8a37fc3690e811a7e00383ac8d3b16ec1b4881c8113048404483ad8ebe0eb41cf869f00120b8456f89d689172bf40928aa484fb15e40bf40898766001c044848b00d21c6c03692850ec6300c1d883a72382095461b85ff0bda0e7c25b827b04fa321c673823b0dfd09f68e085ff0bea11ec61b8d6d0d3a09f23b1c3b1074e470412a85ff0bea11ec61b83b31ada17b41cf844f190e300c25b827b04fa2c4c5458b970ec62a2c5cc475d8ebe1d7430487168ff305cc38c471b986e2a546b691c10bfe17d41d883a700d201b412a847b01f22c2c65f8cef0dc708ec5a08a750d2702b40558d1c8917048454a875f0eba17b41cf81bb00da1b8c349816b02da1c6c004848b039e2fbc4c747bf8c121c5c0bc87188ec3038c0284693a2ee1b8c09085ed073e06ec03691c10bfe17d423a91c10ebe002424581cf131e027c34946e3824217b41cf81bb00da1a7e61b8763075a0e7c004848b05c22b7c4bd864913a5122e8e08009039e1a7a046c191011a0fde3c087be830f0cfc2c781910b5222fc39240898bfe17d48e08c37011245dc23a40898112061a1d9c3f70ff20eca1fbc48b1ada1d8c3ae85ff0bda0ec41cf84b304ea1a4458343b3874e0ec48e0825107ee35b40bd87630ec217fc2fa83ad01461b8c1d986310c5e2ccc10a8033083611d45aa8b170d262e4453a8187174e0a2433884d10d46096406f43b387ee0ecc5b846e38766122c1fb8d6d2382096c37188691b8e1ffc6e78d1d08964a5a434d1c102f61d8c3b083b1075a18c4317886903e208546d28d2d1b62106c11a92951afd1b8e3ae83b1073e09dc0bd876309021a2c304925a87671b8c56187f9091601b41fb85ff0bda0ec41cf84b104ee12d40668d1516661ffc1d94b3382f61d8c3b083b1075a18c4317804b04292b0e2458d6d0bfe17b42598ac3160f2c1c59983b1073e09d48e087630ebe2de44348bc5178e36943248b86966735b466b8b3319cd2c1e1d8839f04ea17fc2f684b307ee35b48e08dc7185631d45e08b0689170fdc2458d54960f372c8e08dc707620e7c66e827b04d22e0a561c63f180117ee12d8d1c891735b40bd87630ec217fc2fd86310c5e2b0c107848a958747046ab876302f61d8431783ed0c6207c41d883ad1a46085411a841b160e352a29ec51f05be14f2549cb3916da049c56143b396ea35b41fb83b300ca05ec3b187610ebe1d742ff85ed09622e0c63a8c710c6218bc0f883ed16e60f64416916b107e089c21b83190aba2a4c38d8d6296e745841318b7297071d8c3af8b87178d2dd61fb8d6d00ca05ec3b187610eba12043488c2b0c6218bc0f883ed16ea353c63891da96eb121c5ba43b3a3821d8c3ae8dc71b4a2e0c240869107652e0e3b1817b0ec218bc1f691c11aae01943ae886907b2)) (q (ReplayFast.packedGroup 6 0x47248e653638d8640aa9b0c26b016d4d7e8df80b6a6bb0b7c7e4517785e245da9adcfa10d863eaa9acd03b0d86411a9abd04d26ab1b0c83b5353a0964d46361906ea69f1b0c79c534da3ba1942239c46f08e54d2e11a8224a6931b143619152a68f1b0c86253458d863e229a1c3a102c51f4e3e98d689167112c45953418d8642e299fc6c31e914cf63618f8ca67709a4114485b8d863f823e1c7c310b54ce63ba92a0a66f12ac24e83b09ac70ac46b153358fae22ce5f0884111662bb2999c39b04a14cc602e8edca603471c980532f818a0f12996c48d14a94cae11a92049b5300b46d45205804e339e134920498530dcc13a4c01985212946738c00a6530b548d65327804e2e62600cc010889471601783f9029207ec0224da983ee36a25eec48917b9465e34c9232908f100441a884698fb465c63e8150886747142195325908649ca991c01d002e3aea990c01707e635da98fd3151d6d4c4e00b9312a63b08ec1134d3b9a76020a98dc01500ba08cc8bc531984664b34951d1790fee0abc11347dba54607dc3ed91a526154c5e0fb8daca62b00540098fa299bb07dc66e8b8aa627006c74e4fd3a626005c0098fd2a6273bb400d8ea6a623013c44d8054906f20dc45f47b78f6e230258cc4511631075e8d281d69b3b00746ce530f8af61112986c6c322414c2e00c82b903b54c260128d76a60f0ae48bc530580363eaa981c0191fad4c063fb8c48a5ff123c5c452fda3d202da97dc23518914be601580311e79312e00c8c4aa5470b5495142fd86620bf297bc3f31c6d4bd60f8804ea5e71b1472852f18d8a3a02977c6c30d8a4222976d04f03f640ea975c6c51c7d4ba614f8250a5bf009496f52e78d863dc256dc051009e0fb40f88adaa5cb1b0c7b34c4b8572312a971cf5b25c31b0c3628f909eb73d6c3608f58a5bf0fd41ec40c5818a208a96ec3f517b548ce33c923317154b6e14d83ac90d700b4435526b801e0064708486b84c6481230fc3f3234a2084435919124d6192c30f447388e60ec296cc19502354b5e2258e00a5ab0a8c154809ca5a70d2412852d1861a15340b252cf8392073404c52cd805e471a34ec1bf0d391f560ee865510de1f52965c41d00a54b1e23a809e9bb70dac1d6446788ba119a6abc3f51bb52f5e206805096f306ec5cb4b59888a355c5bc4b57904e0f0a569cbd716ae049c5694ad5a58e2d640928ad4a5931aac34552c7825604a455752c581360d3c04e52c3890e3dda960c37903754afe0e581c902314af614d80faa5770d0c05052b986f61d3a95bc455115d4ad6126824507594ace2a680549aff128c2228d7f0881103e207852507d14ac62c8859908854ab62e1868aa5530fcc65652998aea2dd45c1cb8308894a5e20983e882f70fd40fa817a88cf119c1d85295853a09d2949c86f10451a763aa869c99c3070c670443b838a10ea6dcc1c51b714a3e1b582e498ab018c62a479980c21e625b8c02d16e12ce62a68b38915701744554bff8b1a2ffa044c60f01110676034819c8ecb0d5c3b25177838a45da433c1c510cd2c9e1968b26a2bf01748af4c4380c6310a3aecdc70eb921ee2a1887a8f830cfc3e046318c1a18c2925c295249546e614491b89b5b00546d64c37860a30da696c1cf1a5906362c6818c8eff1d5c3bf51978a8a465a6eac4d11ba9325e2c78c968437145c1e6421984360ea410c46ed8a8a1bb23f6c6390fd9207e31c881e96eb190c5ba528b84764a328eac03103d54566307915890ab163c42a519f86e2467a673c06f19cd31d63078c749a470df46914c2d86fa30b2561c4e515852a2e18a8a8a980f0dc46034b078b3e2c1a45bc5a3116d2dce0e791d48c432dcc310528589b203e2318c6a70c6149ae1f98aeca4c3123c1358b34a4bf0e6c1d482e0a497134406e82591ba9490628f83daa46722343ef52218a82185c3775217852e09d28e0c24b03c546ee14486a28ecb0cb41778764a37319cc35151b59ed63e042438f74a3570ea41d182caa33f1c542e1874ea32f0bfc3775177865e0a345f344fd82a613f490b87aea2c3005c62d443b852a134421d515b80d6110a6edc02507b5376631c92369a2f12a468b4dd5852a1a820c8c77d03210fde1fb80e09ba747249464dcf8b021c1c2b04dcb841e078a6dcc2fb1b71371e0e381c9030137162448dc184c2347239dc48d0e751bfe2dd86fe914b22943784db980720a4440bc81702a536d603980e09b631e043b24ce1824a0bcc67081aa9b5b08cc0ec4c4980c231226d2c60724b52bde0e081c5037e29340248af69b2f0c3408a855302cd363613486789b130a8407e4d7fa4c6180c9034d7380621de23c9c48d04d61e4a6b6c3e909aa0faa6b1d1b5044d29c653884d909ca1a426afc351052e093a6adc63b0e3d1e663cc82289aaf110c26984449aab01948dd4d4f8c761cac38e4c1187f607fc608861f0fa721b43e94d4b8d02135c35e4bc180222f0269fc01f091a473a696c2531301348e2e8874c9a3315dc2794b8389a61f9c2798b8309e1345e32084449a2b18042fb847519f307340e4809a99df0eac0e3839d03960b8c09e4ceb839a071c0654ce7839a071c25280ca99bb31040ec4cd783ea2b6a666c7050ca932fe2bb8cbe998b01940308cd8997f01640e381c900ca09f465f47c7838e072c3e34cbf9b861b146b54cbd997a) (q (ReplayFast.packedGroup 6 0x6541039255250602cc52c41318be604440df81c514ba013453788d302aa065c0ca80ff026249540598a5902df0a7c12741318bbe0e441c681c5037e295c0988a591926074ca0e872882630c1c172404d8be604440aa8197032a0c1c0e281bf02de04c452c821b009a0794172c24f04470e6c172421b838a06fc0b7813114b217cc0898a67022205540cb81950bca178c0198a6304360f340f2829f19464a0c03688730cc2296c6688a648437093c12982a3053e19143308a6d14ae29e4532861b113e0ee44088400826317cc0b78155060e4a3c059c22b038a17cc08981bf02222974469815503860b3453082210446296c4398a5703c2074c6848ca3249a01b4663802701661e5c5ea81310a3213b20b7c5f3022604440cb8199032a0c1c0de81bf008e01245a181e110662cdc10d816f167e2d3210dc1bd060e01240af815516ba137c1d8821b251e061210dc57104362d1a59fc1bf02de01c41e68b5f168e2d3a59bc37325b520ce0248047022606640ca80ff0bca178c2ef81bf0066349c038806d27fe2cdc59f8b451692186c5a5840117e620ca5a5c3b707722d045a3c4df08ed2d0e150941b049d17cea0f8c2328420124a0f85f31a4a201c0df859d033e0e8c1a79419168e2d2c59f806d01f24ffc94284df169219ac5a183e51682191c1e98da29a4b17cca0f8807037e34940cf834f127649342754d25900e50325a9c2a1049d17cea108047060e08ac2f9834b03c60b2a2f9c3071a4a5084023822b03c20124a0f81bf033e2f942f9859d07922d7c5ae800702de01b49438b4d169f2d3c1dc8b529a7b353c69e4d25872e0b8a59ec22b03c206fc19087071a4a074c49c924d16795086a0f8807038a06fca10834506a629840df81c514de234c2ef838d249a29ac3839423106f20dc39254238bbe176c383855ea843067c640859d09d5507e0e281bf283e0c1ca109423033606f407683b3075a0dcc0df8069248a351c110893ca84706fc49d9244a84307140df8091283f234c9224d27837e0444a0c8ca3069e0a84048804703ca093a651c1c5037e234c0044b5d845606fc023804903c20f245af8b5d16c20ee44a3800896c3252c0044b5d928a00225a6cb5d04422d325afcca30466349a5a9cb6104422d4a5a7cb4f04422d7a649c2350476324aa0ec8bb24060af2a0dc04702220792a0cc93b0011351e4a1800899a30ee466882611a8d505e14d8274a82b088455647d1809e0c148c543bd8fa20ef4378541389be024c2d0847aa82322dc36b540f826a0b929ffc4e527fd50362cb84eca8170b2c36a518b869e0eb414f82a1009d1f86204821a825b00b40968bd50fc2462a283c50709e12fa61838be8a8130d940d4540780ba004c3b44ddb8606376a9a6c029274d07ae13181ea98e34d341124ad582aa31c2569cad515a54fee20a8632a16b16442e183b083b7003c0fa81db188331048ea4115822a058a84ed0b5213a114476652b1a5624feaa02c88b16d1203e3ec880ea8071a54348860d2475500627286bca7ff0aa407c53fd8a1213ba5c1c6051706110a9fdc54716b14fe62c885470b7e0ec29fbc4d907cd4fd6367834d05954f769ee83cca7e7282c6968649140d4fc602f844d08694fbe31a93ed8c5e0a9c91153eb8dee15649f4c14127cf04fc9f2c37505c54f8e194836f02fd4f86003819502fd4f7e2e4871ea7bb0f3c30184f0a7b7170c27953d98b820ec29ebc60706160c3c31a53d5936226d41e989b8a7a705f42e28182a7a326944bb864913514a6602d91ac8f770fd43dd4ce186c233828e2c00d23892f760318bdc9633005c58c443b8eb610ea3c9c0630f2544069c491008c87190c94c47c18eae1f0298ac017262946e626191b896eb01c45ba530f80e24c3a207c60f081d4a5e3079296970301bc5c053cf832a05f29e6c2e713294f2e19090b2a7931cac38b4c0183f62dc25c0cb811801498e2519262a78f021c0294c0180de3002907c72b241d4f1616b8caea7871a9c31753c186161b525d4d23117520f62790c0291e414efe331867f0e2d4ef63958664a77708ac66e530f8c864c3a9dcc2df195d04b60df81c302594e7e9cf8ee4a76f13749dac2a70d752d5e6b98b56a7671cac3315195a32a1da29d8c1f70a354ebe2e4874a94771cac6a78719170e0e6c51d53ad860a0b8a9d5c37d0ea14ea602a8051054a085a9bac4f526e946b63ba91aca6ff1cac9bf8d4ea74f1dd465753a58e561b5a9d1c02917314e862268ed097a3008c5e84e9380ba3a4a9cfc1f123814e76190918ea6cb00a4190806126c934fe0318d3ea73740143618ff8a7330a849695397a682423a9cac0e31c514e4e9c9877082870b340a1530180c24c029c9cbd5026538fe1908e3e88ab1154466538f84c6471c3f187f7271d476e1648b7303ca08ac0f891daa723098c9c7c225188e07aa9c6c39d07560b929c5ce0f0d86385a9c4c6c30d8a45529c3c6c3210d4e163628f8ea70743cc361914ca1ef43dc36090f4a70343bc36090eca6ff1c5c9bec3710ea14dee16281e6a6f31b5c367830f16a935fe3208d7ea6ef210c8c9537585661b5a9b9c6c30d8a3fa29b8d0550d82415a9b7c6c11f914db680986c120294dae84c86c1212d440687f86c122014da6032936784c62e6e01682d517354ce60fb802926714c0601493008d130dec3448bc4a6cb) (ReplayFast.packedGroup 6 0x2a0406447858052009c685468183fe07ec69043ff874a0ebc1ff85f70c020edc23b824f0cfb073c41245fb8036005c64443ff87fe023c0e381c90bf609f432ccb6b1b8d17ee12583b70aee34522f9c2c9257d17966468c7907ea367a28ac3291b8d0ffe28a8447074a0ebc12884690cbe0ffa28ac5f70c020edc2168477011e11d432f86610cb2092c1158447073a14542f292170be612042fd8d211b8233222fdc22b003a4a4441d91a5104207749ba83c48be710b466285fd07561fb434786110df217cc00e85fb044e0c646e3855d0f0a46122fdc01d0fee1fc45f091a5078a077427a8c128be734846648dc51a5517962fb8601076e10b423b808f039a071c06584470c0217dc1db842d08ee023c11584810bf632d22f1c0650bbf466c9484515839a071c1d7839d04ee032411585e30a2a177a2f1cd390e7633222efc42d198a177c39d8c7f1ab2302c8d98c488bbf339462e8ccb04c631846054515845614522d1c263090e34721ffc22b1a5e0ffc28ac1cd03962b6a1ffcc771a5e0eac1d782151aa2335c1f683fb07ea36cc1ff8d9a85bb144408d40038006000416e450f8a1e14541d8459b8b46067a2b8c3110db115861f99270892711348c243ff8c1e18ca1c9c6f916aa0e462a884ee822b154c08a4387854a03f21c1cf411e8e121c79f42bb8a8e166c1d8421b87320e5c16542058b6e1d5414a866f2425080e186811102c50786388874c83ab1c44691417585de0aac15d416982261b6205dc541007a18741c180de817310bc2bf8865010b217c2b0404d817202140b4804d038207140df8a4d123205d405d800882ef0f4c1ff4175838201340df80b9038a29340238aef02d203a4073891915ee028c2f285e307260e442ed803315e605d457f821b109e05dc0ea820503c1075648c80a307fe20e40ea820304c6124c0f0c38715f505de183861502ee078435e8afd15f619b41c6c3d30925086e0df81c1009a00cc05c816915ee0714526804715de17942f18835071a086c57d438d838206fc48c81c5149a0e1e05e800884f72a2c36a41e1923218540f0421b840a0ffc30a861d16021564944420587a62bf409c82e682eb07040df8af31232071452685e50bc60e4c1c883870bb6186c0ba820304c61a8c44a88c3001202f457d85df16060e3410d41758c361fa444c91b910f22bec336867116060ddc2e6875082d302e402685e5072607040e281bf006605d40b48a4d15ee011c9ff8aef15fe186c13d8afb250a30241508af315e208143f4889910f21a94134823b190508161c98391040608141308233190509ee30d81c5037e070452685e50bc615c458183770bbe46e443c8af30cda0a6c13d45df86ee0c1c44f881107fe0f4c57e813905d115c630d85e507260e1c2ed866f04361a8c44a88c3071b1b048f1421b8bca0e4c1c385db0cde1a8c5d6874083c31af4340867d0c1505d602680b9010a05d20bbc6150c3a2d545804175837e070448c924482d3021405cc04d017207040e181bf152e2e7c55288f5038a28f4004816915320a8404380f9250a226c26f8aa307ca2a7c55083d300e205dc6cc842f154d05a60e181c1009a23d40df8a97017200240e28a3d02ea138c0f080f9053605a20f0c1c10386013447a924482eb070c0e0804d11ea06fc54b80b9001201549278169953608840ba8a9c817307040e1804d038a28f40df8a97017223d400440678e561b42026c04d06ea019c0b481ad05c105a610d81e1009a070c1c683a3068a30a40b482e4871b0134033821b03c20dd40e181bd02d60eb40b4812d03320a6c14c804e80cf086c0f08067009a0ea4182931102d6013c05f80b903860b9609681998332002210dc1e100ce01341ba81bd069e086c8c542238c0a198a10dc3a9186e093a0f0c04d010b0dd404240b3992634d41198cb080cf01341ba8067010b0c1ca0740678386071404280e300ce233c0044085809a0dd40de80b301da02140cd83ac810b0134059816b010a02440e1812d001248a40ccc8fb044223f2096c903001102ce0268375038606f40e287d1009e29049278a43044205ac522404d838601340df81c5147e02cc0488aab01da038c47b9255156208846148aac816707140df81c3009a28fc47b81e115560a840cc81c3037e01340598c37038a28fc0f08aab054206f41a783ad06ee2b041d98ab1166e2ab443188f703e2012c107924d15662ae4386812d24b604fc9ff928514e22d5455d8ab5157a19cc30b8dc8825b0b346ad8d61025a347a0f0c1bf0386013447b81e124aa2ac4111941483c308ac0598c37038a06fc0e1804d147e23dc0de81e106962cdc556822124aa2ac2059c1bf0386013447b80b302622aac649821b068a0d4c1a58ab1157e2abc1108aad04462aa40e98d35249a2cf469e4223a4b6493a10dc04d037e070c47b9255009a06fc0e180b302622aac0e28a3f11ee06f45588221155a2cdc182819983322acc92d889a83330fb402a4131869e093a059c1c5037e070c0268a3f05420a6c5558aad04422ac40df81c3009a23dc92a404d860e17cc0aa82230be601340ca819728362d4c41981bd060e2cdc02481130222057c0cc81bf07662d3459f8b5d030a137c2f680d101f101362f98111026207941c685df0be604440df81c514ba0134537839101fe04c40e882bd240622ec394864511a6))))) (q (q (q (ReplayFast.packedGroup 6 0x49459d4a458c1e47f229ec08f1ab20b7c6eb410d80ee0434047448b8d8a33d2231c3ed0a7a33a203bc077024607240e682e988c62912084ccff091a340a080c2df19d101de0918cef0bfa17bc0e681cb02120404009800b14be317c06b852f0026002c62f81cb0246073406b8cfb011e122c03b851f1a0901de67783ab073a0ba40e681c9162a01dc542448b811e07340e381c9039604ac245807714d104060808ca90396048c0e680d718ae00345314101824604045314257908249ca080cc9907a2023c67785fd0bde0eac0e4839d03960ba465c852f0a3e0b7c58a810115b1042612b81090a12048a084c08f19de0eac0e381c9073a299464c8c9d05c20b5457a810916b5095e091808f039a071c0e4801314ea1e1467a825719e129d6677938c94cb048c531c7851911297e3c281239072048a3e8c2df23611a4e2238c5a8bf729ec0474123824607340e486010bee291423b425785aa2bd403b8a5e8247298c5ba8003024636043e88ca50bf6095c53181cd241e361c2278a750d26204466945fb8246298c11d920f1b0d048e091801d002e20e43e885fb192a000c5b947d1839a07243e841239072048c0e681c900060284655808f039a07240508a63038e09f493e806d09ea321490780271aaa32ca091ca6514c6048c22684511b6e000c9074a6580e632da091ca630246071c0e48a5980da09f212bca6514b1048e53181230006483c001808f004e1db48b580050f16095c6db823b044a457c0558a5884af000c04780270ef2210c94891930902157412b8dc704b60c64537412399b2023c0018123005a332a091c7791086464c907855d19be371c11d8319024529960e681c7039229f457c807914c929f60e681c7039201fc03e8a4c8c47188c37c4a7b8042009c62e4a7780de308252cc1cd038e07245a08af100f62962539c0b114dd048e04781c70396089c5658b4102461fda175c05d04660bac6d64a7184d229be8e4822894db07340e381cb016202bc51f4a678c7247aa091c123238d298e1d2839d0652371c65f855d011e071c0e4817d107220440348003197a298c5338d651ad6333c22680272339299e0478dc70aba1b146c98dc319da1134993937694c7005c00a80131a522dcc67b4a6184c225da52ec7f7110e33341134a5b84660892528c02b238d293e00181e28f2b1e5405a4a458006487251ec3ed0799205640a81a29143017c450408f99de023a44acdaf0d8236aa3f2d15d00621f9243bc0310eea4752431c26122ce4732340c8630d02354a431c1f503f634c212bc1cd038e072412b8a7b10c62e4403c8b0c90c702ac0578b6290bf32fc2ae9193086e120412b44b7896e473241cc0710cad204603686568bcb17946a847d1800602823c2c1c9039648322f9c44f04c22c7212bc1cd038e095c2f9878500fe29640588a728f0b07340e381c9149e02c452645f3838e072403e80ad00f62bc212bc25700f6204212bc1cd039229dc03f8a5083bf12341348b68828731dc0a48cfe819f330c62e8c3f1981000e67788390006023e68786c31a35000e1d5839d05c2000c2fe85ef019e14bc047800304ae17f41d581cd0c020ebc0e5814303ca087402893fd0841050e2f98059045607340e581df009e1e140a18cfb18e6367c0068c0082870b540e581cd009e050c431806d18b9050e16a85fd0c0210a45418d8502851e162fe86010852072c6b38c6b1ade33d41fc81fb1589033e12b808f000608ac2f980cf0c1a217a2f2c4891995050e2f28d8307f231ba067c0590286071c0e580cf027e21dc28c8d511ab2353444e8269177d033e0e681c70bde180425883af073a09dc067805902861f443c28895147a09841348d58947b01640e681c7039608945688a7d16a21fcc8b683a707ba0fb401d812700a2318a44ac3af073a09dc0e481cb1b4e09a467d8d13161e2b4408092048fa322546cd87d11b4d2256244848f1b7521de0e381cb027a0b34431cc49096f45946574143839a071c2f7860109620ebc1ce8277019e33546728cd919961f4413184b70286475a25bcce5096e330242fc3a5075e1fb403482549073350c3618d5c828700c40e381cb22da1f741ee915d0a32050a419c319038e07240be482b8aba05fa408c1c703922c3c0558afa8f8f20ac1d34257a3ee023a001c0030456095c0518cc50f8e35646ba8261044a1fcc3ee93c51bad1f1e3e3808e8fdb18e445442578006023c12b87c78c22073c1d283af0cae01a4952825484af07340e383af073a09dc672806d0191000e12b822b0fda32dc3e3865700da332c6678cc304c60b540018b9a8fdb22e404744b7896e330a32bc1c703920e941ce827d172d12de13182250fe61f743fb81cd039600b460f81eb25ea317212bc6010cda023c1d787c704ae1af48d3860f0cae22a212bc39d0bde19b43a882690c02028c25b83af04ee0eac0e381cb05d2095c5688b511772049468d8d0b05ae343a12bc3ab073a0ba40e681c7091a21dc6df825717751f46243848d19a91e5e5e7822487ff098466e408f811e0ebc1d2824f00d233e2047c3ff075e0e94128824f08e2023c223879718de36040328d49075607341d781cb00a2013c1f68217082635f4018869b0866334c2408cea8f2f0ffc1d783a5049e09442388d8100ca34a4047822b039a071c0078d4900464c048e38cd30fee) (ReplayFast.packedGroup 6 0x34b252fc9850216247252cc01d22e5293e04d82a104a1178629f82ff0bc1292e0e7829f149529360e78a4b8686093a520c311000e027c04d829f008e488a51ec65f04a522560838152877b0be41de465d86a2073c32e885f8546094241cc0070c1219a404f8ee0906712fc21784908fcf0a5c13b45078fce141a415c26103ea256a40ec00706824f8a408c1cf046a3adc2258eba8c87277450687010b4a08ec40845a5839e165411990848b2f3b842b4c6c51e0d141e28385970c8615a42d245978c86165c27845a9872a16a40c74811839e08d476247d1a23e0c8486945959e0e0c8477045078b2a141a3e3c92d077224a23c2c07900f6260238dc6330df11b8e01e80e08d3f00743ea4691839e0a8c32f92d28d0318240e782530cc60a8c12740b98b5612fc05c46598d0e09da32bc007039e026c9cc809e8c8716442834601839e08cc82f844d20e517fe0e791aa8823073c30385f10bd2091c208854b0a921534292898d12fe23ec173897b0bfe072c02882a52782085a208c607048e49fc0e7898707d215542088557131a086447d89590daa190c54a897b0c021b840948619204238a46088ff68c87181c1f4855706064f9c1734603a5b20b2a300c55711f615544c68987152a25ec3708129205917fe0e7821912b2187401f85fd9c9239fc16b8e588bf70a5406f45f78a16000a043c15515aa021c02745f5800e47d20a1c5c10b2213fc1218109028633ca2f7c1ad027d17960bf83450651103e307925d22d214ac20785c11ada15a4084456780ca01747664133805a0b540f791d3026515860aa813e8a7b134c20a83ca8a2b171c1e584d307c1143e284800289db1dbc113448b839e372c1078b7d0827104c0294485805209843cc4199833204b43c189e6833312140cc82210f062632242c8fd0f06269a239c3b10886024c08d44678c0e10349fb8bd688c715742764003800613ba20cd1c323a910264f6860a8007000c9ee43e180061c6a1dac0030a1d0aee00182ba8763000c95843af80062d621d6c00317050eae00190b4874b000c9fc439d8006376a174c0032315099600184728487000c99b42418006190a11bc00308cd08b60018d7e843b000c95a41e5800609020e6c0030485072e0018c348393000c30141c7800610620dec003173902260018088833b000c37141818006159a0a6c0030d3d052e00185fe8287000c2fa412380064962086c0030769042600183b08203000c1d640d7880611641e540cf802e1582050c06f1a2d023e04a8d8880ef078c0f283cb079a197c365863680b300ac3e34043827e0c1c0b340418006102429583e507d2033c1e691690fce134c27f93d88007048c0e481cd05d2048c0e481cb241a010c03680a100e2000c56b805900ee048c04781cd039604240808cd9021a366c06b8c7702860354520876904661e24697804103e2293a086c077008601b405080590ef220c403885ef0c020f4425981090202000c0478cef0bfa07340e58dbf0a5e147c9208a6307da01440a1410180ee010c03680a100b21de442191c70fee048c080807100062b5c223808f039a071c0e481cb23264a442ae81810632089c1148237046608b40a58cc903ce293c15981f1021a317406b805119aa118c2f2410d808601b4050805900ee1da43c487710f522b5c0478149021a01e4020414b8b56048c04781cd038e06f40e481cb090a122413280b1015e29b4526814b029205342c1881d18a6035c62841098bee0404300804300e211ec03680a1000e111c03b8cff19822e644219291091204245338cfa808720cc0e381c904fa040441c8077011e010c01780590ef2210c56b84470cb2157421a808f005e016403b91c70fee1f8c11382331a5e293c0f88dbf0fa23542021c1c7039220ac0214101a306048a050c123011e07340e5802f0141016665f81c7039201640bf4043808604046b380430202146436292251b5d040632b80710006048c28c8c9b0396073406b8cef07560ebc1ce821d03c61a041708a5e819f0f841e540439072010a050c0270bf6035c66a40438086071c0e48a590142048c3c28cf50d863412050c04319de17f42f780a10a5e4892050c0ff198a048c0478cef039a072c06b80a10202033a050c1cb0246073406b85fb198a000c0ce83190141067603b8779108603fc0e681c70af206741d2843714de02bc535419d811e050c0ce43a58ef2210c5398436814315e46e340439022225409187850086341c09187850915010e66280030396048c0e680d70bf61e1404780a119b2050c0ce8043195601a496740438396048c0e680d718ee023c3c2814300ee0354524876909d21e2451e8042833b17f42f781cd038e072430081cb033a2a9c5258acf00f232aa050c3a5073a145404780770396048c0e680d70bf633143bc88430006217c0a48c3f0006331403b81cb0246073406b85fb0ef2210c42f808f03920ebc1ce9193086e111c24080a104ea298c348853d1a7e04060808cca94c707340e481cb154a29245668ab700f23212348c611024617bc30083af073a13a43a687eb0d2248ec20383c890bf072c09181cd01ae07241d7839d18ba464c22380a118ae09d442f4a5f94be298a532c2750d29297e52f808e8d031a0463c8c6503ee319a531c08f038e072c5494a5f94be04ac09491f894bf023c0e381cb1592)) (q (ReplayFast.packedGroup 6 0x182427284df1222241c33186470c36452487882d7217509b655589050a0e073c557890b0212139426f8911120e186c1dc909f1cc607d482e418b8c0e1bdc37a842115560f9c0e78313061e0c2418a82ed07420ea41cc89af04560944127809100e6025457c832904da1b1c55784ef0a5e048417e8acf0a6e053c3d791e1100a062c4928ab7065a05d20c5c337031514de29f854313e10bf64ae89b1124226dc01f82fc84db19145558d850c0e0f9c28386090dae198c27284270d7a04240518537074a0eac2e28141024e1a5412d87b904da26c49ea87da84db09b408189d715aa27a23dcc60707ce249c49587da8a6f13cc2e587b9145a14dc48cc1030f8114de49289310a6e246257cc5070c121cac33184e50d7a04240c087450e2d26be37b86f508422aac6c2860707ce141c3048313061e0c2418a83a1073226bc912857924fa1b1c38b85c9021214bc3a884e5027a06b4914868e935f0ca457c89ad12ba26bc4d8803f15ea2bdc58181f7161b0b5c73f4b038642394257ccaf912be258c4b082ab1602394c72a83f31cb12c065e483f907f6433257fc1cf1c5e412c1fc904e95f3073c57c897d138a276c0e9803f1c5e2bee71e82d71c592be60e78af915e200fc155897f03a64bb257ccaf503a625ec1558af79c8207dc72c4af5839e38fc7174aab8a0e138c555842895e70b5416b8f9a95e3257c01f89c684db163c081826d0f8238247ca8f99046a008c0078cdc8fb7073c56d8af1007e391472a8e131c661f6c7354af192be04a44b54aef92fe041c0e98a80824f049c4e781251299049e093812912812b6e80b902507f6388256ac2ab1f2d24ae493892f07a624aa567c107020624b2516c9bb127e14dc4d747b993ae270448a8a2d12aa27a449a858306c2049419881030f71108637a86f706260c54027805509c62b3c56a850908412b6628381cf00e6093c0cf88fb00fe23d256bc0c324512b562838055009e138c555caab02112b46283810915561082567c6f70a0e0c541898055009e138c565caaf02112b1685286c321152afe47c81e911f90bf647f82fd135d2ade4bd809112452ace4bb8091123d115618f85bb08a923361828ab288ab0c840d384550e7d21de2da85bb14551a9e0e781110595146e5d9851a8c9f08d468e451b8a3615bc279451b837201940038609039e181c2df85cb0b92032c068829b04b6146c016887720aa233418c836d0bca08a413b87170fe61fc434587210fba220434b8b8b21ea1a9c87d82350c9d2336003818490ef00b4032800705aa45c418c81848a3706e42e5852900ca181c28d83e710ee409a2f2c00706da17920dcc0070c12181c0dc85bf0b9617244668ab704f123360dc85c9119a18243038695158a3dc47ac8f8d07ce14b41318abe958b181c30481b90b921a544668261133a123489c90ff07ce14b455fc51b05ce2af616a899483732334304860707d63dc413081b9133a123489c93db0d2906e6466860707d63dc4130802921c6073c83785e900ca001c3048279245206e4173902705aa2a8c4e78ef909e6170c2e2868b12820a74093827512020db49e78162919b2af412d82790cda2b140dc8abf119a01940e78f591e723c947b3801d17352b1613c80070c12181c2df85cb0b922ade345829d04ea0db40c248cd919a13ca0dcc2790c12181c55b85d103722b0694a868a919b122412d80310b4e01942ae85c30b8a463c21b8a17153e25241ad883d10861d548f182e7237e1f743bd88cd139602d48ea917718912afe2848aae957b18243038abf04c2098c55e4abf8c12181c4ce8489090e2af67c686950b924f6a55dc50d09dd140e28184ee957317fc0e7821b04ed2ade3048607156b04fc54f81450d2a0c1c559c37705c52ac62a3927c955b273c1e989c69553141c30383e9240e171c24d8108953f04fc93c814490ef401401881cf1fee001c06880cb04b62a8c43b93951d61146e54f8aa70a0e146c0848aaf155a01945538507153e146c0848aaf09ea401481381cf1fee0fb45544aaf89de16fc2784aa9803a2d5a28dd005039e3fdc1f685eb09c6136c29784ef09ea2aa428d8e29082e107481093b12059146e27184db155213d480281cf1fee0fb40fa851b155b14248104aa9839e3fdc003822b046602747584a9f954e40140e78ff70a0e001c3038aa91556042426a8d0d09c6138426d840d08164084714902d043200440fa88d512de2594226844b1d622a7c9dd809c9557181c29383eb0b8213ca554d0050a0e181c01480231e4a38a4121840d07d6149c0844aa78a9e48b243bc1f5001e21da551c233002a374a550c62d04311c9e265858b01ba1c9c11f879e953f0984131924a953b073c10c8507000e011c188815b042e042414f84d301392a6e0e7803303ea08644ae4a998216041c47a445d800e182422e8441152f136404d4a5f94be25e2549c1cf061a4fd2542c60709b613743174a83839e0864303855706224fb2540c1cf1f3e3e8c7058fa707f607ec4b14425839e109453e8a831c6238cc1f98a809507073c53e81fb207a0fec540c9f90c3227da53ec96f12e2185c4b14a7b853e488a53ac1cf25a609441a886d094e70d1c1944a6d93d619d44cb485f839e217a535cfa904763a72527c007039e094c1a18a4e8efb1df40c74a698d062f12289c513079d298e322823d089e) (q (ReplayFast.packedGroup 6 0x2ecc08442bd87320bb418a8309061e0c4c37b86f5084204b40c585eb09b2135426b845705fa0af4554875113fa28d44ec85378c3617f215ec6f508420e64176831506120c3c18986f7025a062c26c84d508ae0bf441b84d3079614dc15b82bd13fa276455585fc8a6f073c71e8e2d13d20b5c4e34457825a134c26c84bd062a115c48342bd873217ac3a8866d025a2edc26a84d30796135c26c84210dea0c2417682fd0a6e0af407f8729145a271a29bc12d09aa134c1e584d90bae150c29b850d0abd0af617e81530f5e1ecc40287d9057a17644e3887913a5176617e85fd155607dc470899918d20d7c6dc418b8a0e073c4af88f912ba25d40e181230b9a2edc3a884d909aa126c26b84d312b623544b1896f07960d7c1438543007627a43ad85fd15aa0ae415b8816825b0c4c18783990316169c09689670b6e16c42d5897512d61afc4b6412d8316169c1878399025a26d42db85b10b56270c4dc86bf137504b61cc82ed062a0c2418783130dea10840c5812d0dee141c2d381090bb227d42db87c093eb20dc4e582ab0e52277c08c817302d6283c2d789488f83062c2d585b106120c4c37a86f70a0e169c084839905da0c541878421025a17643e0826d84da1ca23e0c9d113b2273c35fc74d0e1e176e27486d68bb3073c01f803903fa10ac2db85ab0bb2138c57889fd13ea0aac60389da8bb3237447988eb0556301c46f442b93de138c47243c783f60b5c83f41fda5da07d40ff9090825b176c2ec85d50b4e001c0e7890111fe23e448485b70b56245c487874d180e1c3c37d812d122a0aac1ab832d106e1c9497688c103fa2f9a0c5c4210dea1bdc0e78313061e0c2418a83a10752062c1e3890111fe23e44678909098a115c48386bf11f60944127809708e211bc08c842b0e521ee601e89048d7f0c541e3818b1212233c2628457120e0c4c47c830f11fe0c2448084210dea1bdc0e7860703a61afc36b91ff07ce241401e8afb15fd1afe1898315078e23e418788ff0316242446784c508ae241c184890108421bd437b86c7023a1afc394cab7106d1afe283803d120a136c565457d9f3e07ec7d34457862a233c18988f9061e23fc184890108421bd42838007039e0bb41d083a90732111c22b86c7023a242c56c857d11f602740e9819f15323a722bec007039e094432e86450e562444194812d05560d5c1968837087607fc9764457919e0a440e281cf05da0e841d489150eae0ce42c5845711f60944127864500e61ca445e88c10f022f9c06e835f014648a447e4457888e001c30481cf0456074c03e864d013a19a475f43c78316108437a86f7039e0c4c1878309062a0bb41d083a90f721afc4af895d12ce235426287c1049e256419a828d078e259403e857d0d8e25cc22b864d1da23b8416b8f048afb2574283811d12d2067c29f81070b0a246c6458884878f141c30384db021210ac21483c707d625a40e485cb0b9214fc4b6893912ea15f434e47c186261afc4b3818b11aa13143dc84210dea1bdc3e08af712c91f06039831311aa0c3c4ae830912be070c21086f50dee001c0e782ed07420ea41cc8447013a094422b86c70e5619744b4832912de14fc2c289610eb60a5457c44578c8a111c304866308ae25ca35fc7c10f72062c21086f50dee001c30481cf061e0c2417683a107520e6401c88dd11b6239435f807315ee238c04e84bf04a2191458686c711e2198c22bc3390b161384394842b117a0edc4248456961b236c0e186d711ce1cac32e853f0b0a0ca447688df0eb60a4c57cc3571a812bde26d842b078e000a35fc8db0a0e073c12788d703a64bb415588df06524c3c35f88e309b62fd49d2847a8d7f235c0e78447241e1afc476864b20f607ec82147c18f72062c187831504da1f02321c9810c86282a577c1f71c692b462178dce8f83108437a86f706260c3c18482ed07420ea43e086c715a2257c4ae8969156e041c7074ad1839e20dc5688ab715de27340838e1503ee382a568c8370a0e26b446d89b5135e26dc26282911c9e383429f82d9020a054449087b3033e1e046da47c18a0e001c30481cf0dae142456884db09c211043318251013a067c48c88370f8226bc4d98e4723a2392a3e0cab7139223744eb892313a61e1408186470f812466304866312ba25cc4b2896f12b2246c323860112312ade0e78aef05ae2adc71e4aef839e38b415c8e0c906f073c41b47b99b0a1ee24d7c1cf135a25742fe82d703ee38f23dcc60707ce062c21086f5039e0c4c1878309135e157c3dc8a2d12be235401d89e90bfa2b5415c8ab71c192b5672983f31ca92ade15c82d71c2d1ee60e789ad12ba0bf43dc89e915562c347244aab83ee390c1f98e44945b073c17e87b913d20ae470a89f183ee38324f4ce3325ee38c22afc4210dea073c189830f0612271c4b189b105fa157c4ed82ab106f2bdc717455f861e26c4189896308421bd40e783a107520e64194855f0d8e1cac4f8825115dd157e37d89b113f60ce42bc89f50b0220dc2af49af861e0c54136493192ce258c1e9896a85fb00e401f88e083170c3c18a818b04db143408e418b88421bd437b8507000e18243038313061e0c2418a83a107322aac1f38d850316241448088ff11f209b436382fd02121ee4155812d06524894495c56f0fb7172438b47b995fe2c0457b42fd922a) (ReplayFast.packedGroup 6 0x19e6030934a8a3f147c16f92608a7b123c950826b0fbe223433c4407880e14f2384c7090cf521961348cfd1b9a48c23dbc1f503fe3ed2229c58508a51d9e26788648a7f14fc3db876694a707140e08a5288a7131c229477f82161dfa58fcb2b163e161c2c48b20963f2cac58f858f184d2cae2c2858b0b1a2caa229c3b908a532362cf8c8c99231d1437c83a90d79323632d8474991304b437c4c858a9613ba184c103020a26da0e9c1470612074a641c2a7042d31fe5798f9698f318243038c050d7131de26087550b6e212244acc7313d20fec1fa90688a7f14fc44a4c739c6241740fd903c93e338544f88e0a98df0ee42c284fc98d737846f481f71bc513e6263858509f131a63aa9188958f14ec2a18ac6862b156418a86f898cf19fc3a848498b0a14ec2f388490f69319663187c11c99318e0fa81f71cf9318602e822698bf3bec11a8eba98331d542d986e924a11c4e3898c1898bb3a7c5ba8ed6806b00d414380a901bd315e1568d6298a715242a593c298a313740844c3f88b2042261ac3f312c5308631d93c8983f01bc1204c1b8a4e304e282810887ef0a341fb4c11849611bc9074c098e26176a600c3f324de4aa227ec53f09f92ff626a84e301952f1e24c84408a7b0fa41f3853d0f550f6e1e183da977f13645df4b73978e0952045cb7305921434045811e97f337b43618de49753123c5d44bf589be199a5f9c01b00224e2a5f2cbe50036005c0088dde97cb2f94708800b1d452f96009800d1bcd2e8e2fc92148b23018c5d1424789de0fac6b685c10b22091c0844bd787ea4c22593c32d05562c9c406832297ab0374955835a8ffb1c943fe84fa979f0a342c783f6979b0db40de439d86820e725e4c5c109a604223d5c5c707c1166694b8d450f5631d42a385990b8e14f4084406b80d609025e2c397074609d232ac4510476195237bc0612675144637b85111af12dee0c2817f068a2f921d3ccfd091e2dec1d34bc188a22f025dfc0c325792eee14c922704292ed6131928c975b1234226926c876b0f2c1e684d307692e7e6ab91cb17811eee16b87ba973b107402847d588a208f43ea4b9782fe0e140c141a58d1e2d740d243c38a3248fc1e14b918aba36f234dc44b0d352e0e36286c322492df6815852b22552dd6286927c96d7153408d4b6981d2032a3d2c13503750fde3d2807907ed177612a8bab049d175605583650baa17745da438d89820e325b1c0c1185907862e481e093eb0c4410a473fa37202c41b289f48ddf16b41b186df0e7e32ec37741ab86c216e40d54b5f80760bcc2a1815095a72bcc5698f9496bb0dec3a64b5b8cc6357c33345f5994e2fe4618422d8bea08b25acc34702012d5e267854300760bdc081915696a330c412c85fa86270c4c0804b4f8b6e130443a44c98eaa19c426492508c570a9c3158bcc89f314ec1dc84f8969b189c5fe42f985f21bc2442c07b11092d162e18b4496970e5c3a84b498642442a5a3c6f302110d6e1ad81a8968b1c3c3a64b438b3e196c9008d4508fd2d0609282f302a1219e18a855902c90ff6433883507f90e161b781ba87030e141c08c90967f166459ec4db0211023e26f808e96770d1495d438d8b620e320f0c37103c12cde3ad835d0cde1c042db91888bf713442fd4b1d963a41ac11d8eb8963b08d41198ef6912b0bdc44a4b0f8a9a0422586c107099e0bdc3b54aff8226059a2f6c4d30bd92bee1a0836d02012be611d88c50e0e089a3e9c1ff0fa6306a57bc011002e378256cc6e913412b562aa84d502111ee60f4899285fb0bf43dc88ce95a70b6490f4a9b895620da149ca9b1af638a2145c2930516262a55fc99d142219c450b4a6d981a0aac53642e5800e0b92554c13d0b96050254dc4ab05be397a516cabf1201283e46587cd194d27d65fc81aa9377013c2718054902f181c3568632900b23f401c88d88f8342f40ff90448f6702bc1c147af92022bc401c84e311b91ca613189948deb274c94d88dc88af182430386ad0d1d10a630486070d5a1a2a0e9c8d5009e259c47c895f000e04f449c80cb024a02b46f8418b86521c5437d80b912d904b62838313062a1bdc09681d311f2062c2af842189b21354184c8d5057b00ec4b1418b86260c540e988f9031604b421086f70a0e0c242148109097a136415e84d50a86258a214c8f912be173c2e3813d024e25ac3748e28857b074c18988d5061e257418a88f9025a108430481cf05da0e841d484d709a625bc14a826d04a2093c33180730d8e455c083896884db25944b788d5000e182404e89590cce01f43258dea83a7062c09684210dea1bdc189830f06120c5417683a107520af421484bd09b2135426b845705fa09b417e8837039e23744e389d30522150c30d8e3703a60ae44bd915700e6093a35fc2b91c6d12ae16c82d51c9d10a628381090b9e171c09e8429120223dc486812b0a6d10a628381090b8e173c09385370bb200e457888dd085212ac07d45d9839e17647114537839e14dc2fe85d99c3607dc70e4537839e07f429b8feb0baf07fc7ff453783ea0f1a15ec507039e26b447f82bd0212173c2e3813d15a626e437490051fee2a6c71442bd89b2135426b82fd136214dc4de418b825a108437a86f706260c3c184831505da0e640c585d709b2135426b8457057a0bf44d889bd0a6e26b22ebc5070abf)))) (q (q (ReplayFast.packedGroup 6 0x32d45f88cb3155625fc20489ef196e2662555c1cf007a14dc44a8aab18d631947358e7b1c9239cc11e84510b45331e0e7861d112a331611a8e7a9967073c4b5895912ce32cc4b14cc3853a09da660c0cd185932fe03e864b249532ee0e78cba997b05ac38e4cbb8622014410c4cb99316191c4c7480389ca200a65bc07d015e204474a4cb5839e23a446b88e511c232ce1e98b1c8253050447488dd11aa04a44674cb191a2061c4784cad852e0a7c22b84d5102d05d646e88db11be0cb40ba4ca19392281c4ee8ca1136530e60c38c970f0a22f461c88ec9007182430384d918ee02fc34741d5800e0754387818282eb0d5c0ba82ab1006202c1914ca18eb62c9e1ab8b269923187485f4c778c12181c26c94170d1d12463c088510fb20374248844f1ba931a61698db0989b07d45a84c45906615fc6504c3d893e001c3048607019a13943474c3b839e0b5482a81f721e91df664b858f0ef92da600381cf053208545b4827498670a6413b4b4f969e3c72469cc33127a02bc4694c33816202b446c4c15839e400c7fa81f51c4d074e0e988f88c5304b40e786288f9f139409681cf17e21f3c64146298c52320a607c1f71e6d1ece0038609128224f40f48c0f09c6135426d88d3129211043d94c0f92a2181c4a286330c362ca47a14bf189ca13840294bed8c12181c3a381010d5e03cc34784d500a52f3e82381ff217d2f2e00380c909b203425d8c68f0ea12ebe01e8c6a970b160c2bf892896ff182426984d70cc52d9e1fa896295271b540af8a9296cb146c7bd4b4f84c63c8a597c00704ee09e414d80ca8bb3073c9d445d78bb2175c59747238e46049c47b45d783ea175a597c1cf0bb23fac0fd8ff295c7153c36a415782ae154c5714b2d8c0e18d42708868964b073c59281fb03fe3ca2594c26104d242f2592c1cf1e6607d47a14b11964a2c4479d4b2584c209a484a4b15800e2c5258dc27913412c5607480c89623098c7ab4b098e1e0612582c1150d9d045e0e7834b022e0b2a57ec20315cf044c36b46dd8dba1b844ec4ae594721ba44ea4ae395261b52570d2111e752b76272868a959b146c8154a499492051215bc11302fd0ad615a82b718d12b261a082ca949331343fe45338a6629244f94abf877214da552c1f51e8d2a860e78aa08c9b192c3268a32951f13640294a57957e4a7433a86731469294e7c38e9708a23d92524c53b0a6a2862523c49f021124d62c5858d1269290e0e78451102231ac01e88d6947f282c4c08bcf125128ee3ad8759146114de0e788950a6e07fc0fa909e8a6f073c45f8e62825304a429b49f18c1617744b2896712d2258c4ba807318ed27a61bd836d0e31230670286c31bed22fe55589e891771af4438c5f90df11cfe2dc873e90b317249be48578e3a170c38c4853837e071452b47fd86d60b8a3dbc37d01a117c66fa8dff03ee37ca2bdc2fd0bb10b1e610872b0c761c649d282c70d9e0c3c2bd814d079a09142f847679bea39342478e448afb27c43db857c8e9302ac7c0472383421464093812b120117c62f885f908ed1b8e15186bc8d6716ec27c46ab838a14d43b3469d8b2616fc0844623912a2aac72445738bd21be219ec871148e28fc0588a42858f0b1c28c84ee858f483c31d872b0cca137436793a5061e0b1c2b98593067a04242e187190682188c34e433da41e18ec395866509ba1b3c9d286fb0a621bcc2ac854b067a0e8c1a583410d7a1c6433f860b14321ff44868105125d0cf69d2872b0d9e18ec33282c70ae60c3c19e869d97560b2a19ec72b0d9e152c2aa85590de614c4907863b0cca13749d2830f0c8a1bec51d871902e61aac0808d4b073a2bec35e836f0cda0cf461d8c3d175e2f2c6078ae3165230cc5f68b65067e0a0c2c7869c867b216442986b3165a2cbc58d8aa516122c445928b1515fa0cf4141869d89820bcc34e46b38382041456e8ae715ca2b843aa8723169e22fa355c281054e0a7415486ab10b21acc60a8bb115ca2e145478b2d05f600fc03c833b020a2fc2359c7570e4622ec45e88c110ae1e0427d86b3154a2c245828b1103860cf417d8be706ce2cba359c10515ba2b345248ac900f2133c37146ab9876294c61e8baf16fe2f2c5718b290eae0cf417d836724ce21522b9c30f0c7630846a783710682040435986ab0df217a49bf42c78c761cac33286cf274a0c3c16387490a6215cc6108d4f06e2040435986f88ae71d24907863b0e56199426e85310b2615cc0844749a74a0b1c07f8749241e18ec395866509ba1b3c6488593190a042242cc5890b0e2cb2429c4fb10a6216446188bf0e462d9c37f8c44947718ec3958665180e19fc51d4c91a74a0b1c31d872b0cca1b3c1878c211a9e0dc408086ab0ea11d26907863b0e56199426e86cf274a0c3c2f48cad18421d2464886b3020132b62f4863b0e56199436793a5061e1bec2df87fd0c46182a3feca191452261c19e85870ff932ae14784cd0d4932a601f8ca598e6398c0fb8e4299470fd46564c9d9d1608ec79a4c998dee09a4a0287f2822b0c3408a4c958456372a649c18109d5312600b801b003a3ab47f58f950117022c8fb4c2787e635a2396c0310e592cae1308c490052476203bc20f083601da590c195243916762bb8071087e128424a84f109e62e5c2a3859d02111cb60f59165176911ee395872d08f5) (ReplayFast.packedGroup 6 0x48942e585070a92042406c81ad0db213840ba814b0c12181c13c81d50d1535061a386d0997b2ec46588d1311e2479c2cd4cb182ea1b649128ca189d21b525d8d225000e141c2e585490212136c04d8ceb000e48942e585070a92042426d809d09c203640a5837d0c12172c30381ad242e2ec254cc289052a23620bac609000e141c912814b0b96152408484db09c2073c3038175013602741a78cef19e6094414b868f0ea233aa0bad2250a0e172c2a4810909b6138467781749233260c4c5866f132105d654c83a3039e094c09686d9244a036409b8609000e141c0a585cb0a92042426d844109c21bec37c841d082a18b40ba927d16ea1b1c0cf807f12322fe401c8cb0953304b491280d90c12141c0a585cb0a920424270860719420df43a88a99020132860e78253244a172c28385490212136c270814b000e1824303868b1a6e033452b8a6119d601fa530c1cf04a63a5c6788a611da52a6634781ad178929ae38784f092f31b3408d46d996ea03640d681af244a1824283814b0b96152408484e10c0e17fc13a868f0db21d443df46d98d9a49f20bac1cf04a623ec47c8907146e233a06cc1cf01b20e8c1d4817516ea0b2a0bad2250b96141c06c814b073606ec13881750ea2145e3df83258d8e49f2184ca99061224820f0c1cf0afa29ac4ac4175800e48942e5850701b2052c1cd81bb04e2033461983a902ea072c5ba86d882eb48942e585070a9204242708a3b000e136c06c814b073606ec687809d0c12199c13880cd18660ea41d18281088204ec37d81651a2a0784650832502da067c48a80ff023a05d428b8a3712f225f4593897a946f01f44088cca864b001c2bc818283c348942a480d907520594283814b0b960e6c0dd8271000e03346198109165a138451d84db1a1e02743048667039e1bec0bc816b122a01fc8f7857d1996334c6788609000e141c0a585cb0a92042426d844109c214bc9d58403102228344ff866f140d036691285cb0a0e152408484db09c212f40a5813b000e18240e786070df614bc206840b1a7203341bc8d370af21a2c6a081e1064a05ac0a68663025a0944368807f025a28ec003809b0c12198c0e78219061a345448a80d9199603fc324864d147e00e447140d9861a04b451b81870a8a036405c4915997a259a0c3c915030e23d26a0d27d0af2073c10c813b000e182438e81830d8e344c0808d3d0d9a0c5a69ec11302c134e691285cb0c1230b41c2920a9a6f0de413b413ba44a04ec1734d35800e137c04c84789a63181c24e83e69a5f151c36a46bf839e1afc41b4d2b839e181c9118219054e18ba694c033007e00ec4ae88db054a488a693c65d19dd34964e589950cea2762690c5530ab21b5268fc1cf05961cbc3674d1b91ea23ec03c88ce9a2f48ac0844d15838a070c4674d1386a623c2687c00705420a5c0664d0b9d620b547724271800e1824303827122fd28de51b818712653426154940086132a6418488fe9a0f1824303868b04f2295c7db8f171f8e2c0616b84b68373431c0dc9142857b0bf446a82bd11f127060e78b0103fa258a2f0c9bf11fe27044db85e112413416130895a9a07246c0c3897281b304b417681cf0afa175c54d81fd02920b6448988f501b2245205cc9d513a227243ac80b913952b3e28081088c93244447d86491229287e6688964914b04b4176892d143e28742c788a495332a64567890a99ff3354368472d8e5a45320eac1d50da11ad6357829d0d6933ee39587be99f33194631904503f641f267bc609037a0a7c38c8351020133d67c0913f226212245948d1c99e7073c1cb933299e3073c76082351e052ebe3258a0d0ce2266a394cf051da23b8416b872880ff2ebc03f898094d7073c5354cef8c124eca676c48924f533ae304816d02d61c7a210c4d509b2014c21088f88e5b073c89990bf20fe39fc78081f504661cb2674c0c704f133964fe89f715cb19c44cc4a279322262c33889768dbb1b745728a2699bf0de469b4425839e31940e7842520f91b7636e8a2b0dbe273a66cc375275930ce1bc8c3294633364518861b13f1336630c861d13ed335e0e782fd18c62bbc2438e451cd607dc7194aef839e39cc5778e4698c7073c71d8c631c991086269842104d9331e01f8cc6997b25c446a88f912ca25b42a28cbc8333001c0cc4cd5800e1c3c388818299a724744bc810311f533464b7864b12b101fe5d7807f1239333e7bb8f63089a3a525d7cccf00f22eba667c8d100fa24a2535ca6b046608d475340b3839e02ca666c8dd0556237a65ec1c5017126f613f8a1113a627944de82ab18192afe1e788e311c22afc4734cb987ea07d485548f18c1205b465e46238c12111c33181cf0c0e0f2c31980530c4627dc4e389fb1332191c0f490bb1c9607fc82146238c12111c33181cf0a6e23c451988ed134a274c01e81e90c4528ce30d8647225e0fd473d48f1946623c44eb89a90c3600f40f48e48975f01fc4714a9183e2014c3038633039e332c3268a91175e238a326c64d1971332e0e78ed11d7e07d46f54785885e262203fc78500fe235a664cc5f090e3c0a046c785011928fe51f88e2996f235c01d88fa996b073c1528047042905de29a81769967038414a828713491df619f877c8d6b001c27284d7019a137427083cb0c1211043038d6d25aa0a8c35a82a70d6e)) (q (ReplayFast.packedGroup 6 0x152c2988007088a04ec28386070df61a541638763013e02e40e5865d021a295c1848fc71fca0b5c7db42c7a44a151c2a485f90a0e0b1c23a45fd8bba1b5217bc54705ed10960e7835116a502e648081c3017103ae9128ab101d5040e30386090d2a0f9c0e7862f14ae0864212895f12e229f44ba86df229903ae04c80bf018204ec91285cb0a0e042427184df09ca03ac07280e91a6230f41e5810314ae17f4096864903660402324d2250c121cbc38c8717068230222fec1cf0c0e18bc10c842512ea257c4b88a7d0dbe1cb2081c099244a172c2838109017e30f49d540d9800e04040a68d130305026691285cb0a0e036404c81370a9a04240819225013204dc69c41039a6214ba06dc0db25361e7c4fb8a1b140e21143da40998132040c32481870bf9192636688f08bfb026467584f10e1e1b3a2eec60727ae4fba2c1c1cf1c6e398c73d801d0faa06546f4451780a20f1c17e8a310bfa1bd2081c10324f90bb63178cba8207489404c85cb02060aec675837d02d60d4c06c813b0a0e1cac36382ed08df2dd40cf42ed86a6014468a8007039e1bec0ca846f013a13745428a3b04320c5c080828105da0bf42be883714621afc4d78e4888df014468a81cf0c0e19741288297147618bc140829f05da0bf42be8a310d7e39243dc89ac85db257c4ae8b2712c1040e478809981b2014491285cb000e040c04d809905da11bc36b92250a0e181c2a3810909ba1b4409684cd94f61c6a237c2ed000e040c04c822b0136111c03980d900a204ec91285cb0c12073c303865d06a219841288281053e0a5c319846f0a8e0aec363823708da134c1f38d0f0d1e335452b842514fa33d2237c6070c66046402881cf061215f447c895f12de258c46a8ac705e613343b542ed800e040c04c809b05da1b243308a7512f217fa176c691244a172c28386090c0e061c3df837d0d9e151c08484d305da485c19dc68f27550bde2a586ce85db073c23784d31a1e4b4a0eac1090a8e152c36a4133a44a141c304872b24fa483c332854718a1040e06c80510276073c099812d030e04640818901119e23d447f82ef066e0bb4115828d00f2075417e88f90c52085410c82991222185447e875b06be21f421d83090d8e1922176c10301b204cc0c38051039e23ec1768cfb04a5040e06c8133030e4894028813b0206145c176d2250b96141c2a58109097a04b406c80070c12073c37d837d0ea2335437c866d0dae185440b86ad14f6085433282410a1224744c7828108f230e20c3c6cb24f9040e2e585070a96042425e812d00a2345408189b1135a248446d8d2905e601e462c833a820704b402881870206249c03c88e08207172c283854b021208ac03f84d309ba0bdc08c84bd1a2a21ec2a1810300762adc42a4103866a234447688e502061d6c48a8ccd02f223ac2c185ab032348640c74187866a0bdc08c8051039e064443d81d5007e00ec46a88d1042a040c140818683ab073c42a8de10572377a0c8c33505ee271c49388e102060a340c3cc8b122a3a7c169887c82670364028813b039e181c37d813303aa06446958219054e0e8418586150bba04643c1818713f224144e3892711c226c403c8103122a162c74f41878276036437d813303aa06440288d2b0616073c10c8615054e181c1d085dd0f06061c48988ef12661ebc4df828d16ad061e09d80d900a21bec09981d5032234ac176830b039e086430a82a70c0e0e842ee878310f6046468a87590a821f044c688cf1a3623fc1468b27120605e448786ef122e33540c3498d839e00ec46888db020624542c58e9f04663e7a48ac1cf1d4208cc7d0487b9202237449189ad020621ea3e0c89910aa15043ac8d150f82233c47a84cf067522660e78e2d0466378a42ac1cf1c5e08cc6f247c185aa0b5c63e4783823201444bd898d12fe334c47d8cb71c1a383c2c5c2d50f0506460288d15039e25c44af896311f2235448d875905fe00ec267833b12b20644129433b86760a3403c80e11bc631a46f241918c8a197432f897312ca162c19f885500f606420eac13301b2014430481cf0c0e07c417e863502ea07543d7861d124e238403d8079081228f44bf47af839e23bc499807b00f2282451e898c8db3275430e89c683ab0364028860703e218d417e8175026604ec0e78e370466075446e892312f601ec51e89c883ab0364028860703e218d417e85fc82670364028813b244a068428c81cf0c0e18bc0ea8645078e0bf451888371c9238dc0f986d90f5e29e409988991226240490d82d724411ebe09d85fd138d04ce2a18a790266227c46e8c7b05aa054236cc13b0bfa274a099c54314f2227c0c48c7b0bf605441308132878f01440e786070c5e08644af896311f2235453e896f00761fec7248e59113e0b5463d8b5e83ab01440e786070c5e086412981d512c623e44ac88d514fa246c01d80791bd107560e782530c0e18bc02882fd106e05d45188e7b047625ec71b823b00ba005462b4175839e31aa06cc13b244a172c28380070c12073c30386fb0296152408484e109b6036409b817514762ec46588cbd03060754331866716b61c44525868f14ae072c596891518c631943e087af078e07f20eac0d9035a1b649128cbd176205d430485070296172c2a4810909b613840e7860704a601fc0ea868f14c233fc52b41d5997a) (q (ReplayFast.packedGroup 6 0x6ac31941c98062106205cc0970c2a062c1a8865d0132001c0e780cb04f21a4405c8a571e6e3d1c7ab81c919e609441d4829f05c63e3416b88dd13a631344af41c98e56062a05cc18b0cba489428385c9021202e4273866119e61d4205cc507244a062c2e481090cba136c91285c901721d4204bc18b06a2073c04b81ab853e188a04bc18b0d7e1bd42d7818b0cba023c1158099244a001c3f383fd084a014c0d58097039205fa0d5c6f50fce062c32e822b0b5e0ff40478099084a013c0768a57000e01cc91285070c12026c22081ab0212169c0ca88070a4e109401981e90e4e1e745fb872d133a252405594088e5b001c06481cf11a60e0c6078f8083d3001c06488d903d22392393ccb3098a134450841ab8c12001c220808f01361f9c0c5865d06a2014c02780ed14ae0fb40198099019201cc91281cf0df612f4206927d0226201c3d98cef04a20ea459c812103561e7465988d9085607a646e81e911a60e0a387c8db0856333460641ab91862fdc37f89d9142e234c0d543fd8132001c06492250a0e052c2e3805302120bdc269870f07fa2c9413488d9007a26621fec3cb000e03240e7871b14621b1c393895111da281c4fb8a35143616ec45f87550a760f441fe47278c362b944fe471b839e0bac71b8e491cc60074980470fa44a171c3a846f58316197404c8507000e182430386f5095e485c076868c895f032c2578a468deb062c35fc72b19e5197e37f873d12a61b7c4a045af83160d4432e808f00e6073c46a85af0c8f0a5c311c72b04a116be4b784d1052a026449c86fb12b602ac06e879d11862fdc311870f12da16bca044623a53e1bfc4ba45419e86098c7c043399c023dfc1fd8f628317023c03980990a0e001c0e786fb0ec6042431184dd25aa135c270809b01960d3c12886450d521ac413c865f06720e6465d8647184a1094429897312ca25c44b189670d7e1d5c2a0818a8d7f24e446a895b12e625944b0828701560ccc39343398c46023c00385070ec6042426e809b069e197c04c84d70196073c96a82510d5209e4358864500e61bec08b8217184a109449c88d512b625cc4b2895d050e02ac19c8726884b001c065827905ee109459288c08cbf141c3b18109039e023c00384dd25aa094435886a9025a22ea311c5070ec6042404780730132001c30486070df6197c6798623012e1c6c26980cb242e1a3c35f812d0ea233dc52b80530c660bdc68146bf89a6181c304868f039e2a143d7829f1976085a311c08f0ec6197c67980070136188c3a886478c121fe438b46238132001c0e7808f0ec6197c04d834f04a20a5c064829f07520a046798507021201cc91286090c0e1bec656868f0d1a052c24d8bed05c62d542978117027a059c0898647157e1e0c31189470156266a323c93911aa256c4b9896512de257405583390c8e1c9a32fc60904ca198a047c0990a0e001c30481cf0c0e094c35f865f0cc21d8c047872d0dea04245bf80cb0d1e27a490b472d8dea1cb2047c6bf039e094c330871b244a1d243df808f25661cb23dfc7490d7e073c12986610e361d8c91285070c121efc269847708721c5c9be871c8f7f001c04c80cb04f21afc0e782530cc21c6c32f92250c0e18cc3d787b9825a2d5238dd2250a921c6a3d7c14d00a621a400380c9084a1e0c4ad896f0ce6259a23bc3e108ed1e0e51882ea8ec74894304892a8e93073c12986bf0cc21824525829f10ae1c645a5824e8e5b073c12986bf0cc2141c30482a109be293442b81088e374894283860909b607243ed81088deb2ac491246ef839e176402883a116a51afe35f865d05462934304871d244a13a493e46bf839e33bc129469191a6252447280ab13390cf609e80070192073c60a833d06763cda19ec8d3067a252409289ca8c93250c46f80ab132d1096469826913390cee5528e0285ef073c67c42eb964a37fa0a6c6070c66014c0e7814d1462319483e414d8c0e18cc00380c9127223544ad8a7d0e9103b604c80070e222c22075c253084a198a05cccef19e502662bc80eb013248942e585070172136408485470a9615340a6811b01da03ec163c5ff0da9053628392250b96026407580b909b20364084860919d6024c5b1915b0a4a2e8a076c507244a172c04c80eb0172136406c80ed021215340e5854b0a8e001c0c193c1029903c617b810881b304242a682c68173026491285cb0a0e02e43df837d01b20424401875081b302e417b9224817303ac05c809906fa489445385cb0a0e03c427284270552042415d81cb01b204ee2a593c081e302e4075809906fa505c91286090b96181c19d40b98c12001c22280eb013204ec91285cb0a0e1c7c1b794170172042427184df09ca0f2c17580f101de0534096810285d70264075836f282e139452b84e309be0f2c30383e70c121a5491288a7063233ac09d85cb0a32141c0e784250cce2984324814d01ea04b40e5862f03e20c2c9c181190daa4c5427a869119a62c7435f86ef05d64112377cc011eca2c0486a46bfa18e300489046919a0e3f92324c4e509be1824212866714ae138c1e586070d2a03cc15281030c661b24363811d06123f8c5408a631fbd02e604c80eb0c121c7c1b79417244a229c2e585070bf202e4163c0f901ee0a940e540b999d603ac91286090e3e0dbc4538547023615242e585f907c2) (ReplayFast.packedGroup 6 0x12bc1098085070e024c1c444298c12181c34586950a0e001c0e78783085248a4641475d8132489428380070b921d1c46681090eba0a645db827516d22ff46988311027a14ba3aec507244a17240848609039e181c3ae868f08ae13842728cbb19051d7604c8507244a172408488cd0e8e001c26c84d3093614bc09e83110f6604043ae827c8f7b006400d931e8ebb0d142bc875c8f6700dc003809d0a0e0e8c2378099000e09f20dfc1bf038623da3cbc155033d1c9e28380070c12181c08487830ea21c9a3c1c49f15ba12ba3a8c36d245d15162a38b6a897f073c2eb8a9b024a07f4489890505b20b54648442f810a0e264a38a0d141e1bfa042c085071206a43e587cd10a2232c3a08a17106628ba042c949129e15fc419842f010a21321c4c1bf07120da41b08a17147228bc4ec84bf188a0c1c2a289168e931144455473d8b8e1724345433592ee0cd44c9472d80a62fc40748c768e4f1a3426b86948e37026491280070b7e05fa38bc763068e024237ac9b50cea264a371c0c304f1198613482631d1917860e78299042a0e6413b458b84c2411222ec93b0156235a20cc97711b201f44cd433780a6072c26c8b0e849b13945fa41e984c63d920c9c1cf1e523cac0788abd1e3503c60e781e91e6d025e2a484e30211024691286090b7e4f7a047c02905aa218a01bd2250a0e18240478097012a024401b854909c60932071c2d705b2400a033c941139602c44ca4037812e0a840e7803701e20cdc07185d900aa0e84185806704a1038e04780970122025401b80ef01e20cdc07192250a0e1824303854d148204242e385c90ec6064c32e868f14ae1afc9c143378f724892078c08f012e00dc07780950122489428386090c0e03c4317854b049b04242df85c90ec61c7c3958a4e81e3023c04b803701de4894283865d0ec603c210ecc0d1622267201bc1cf0c0e00dc10e821914f6188c1cc83a1025a330c9e1885e843b023c04b8037177e064c07292250a0e181c10e86330c6a19742a587630211087601b8609043a1f9c679872b13d108760478097006e2efc0c980e5012a0f2c04892250a0e1824303821d1236258c4b2824d16da172408485470a96153408d89690d7e23e408283b91fa109360478097012200dc10e891b03822efc0c980e5012a0a8491286090c0e197491d86850c8a093438b83a513e1087604b8bbf032609cc04780e50542489430483370cba48ec342821d0e2e04b41dec3a50d9d0cde047809701ca024404a92250a0e18240e7860716da172408485470a9a046c2be830919de195a0c9c41904f100de0478097012a0f2c150822b0132489428c8609039e181c01b842701f61174311863309b20f9c34780b9133226944ad88950c3614dc65c871a817309a417b8967016224e201bc08f012e024404a82a100e602649128507000e073c30386fb179603442e381090a8e152c2a6811b006e02e431a81930afa0c243678d270cad064e08d83cb123625a447c896312ca04141dc8fd11c220cdc1fc84ad1f9902e62a685470236152c29883cb039e086453d8bfb0172188c30a83090cba1aec58f86450bc20cdc0c989f9077a27ea19bc58b1f61064e58f87c7066e064c45287bd0772486c17c8a088b17098c7ea40378122046c04a83cb0456073c559899b1332267c4d388fd077204147d18fb11c223ef4007803f006e256c66e8a7b0b160c144ca445d812a0f2c04882a1045618240e78607084e03ec26c845d07ce1a3c0a685af133226741c1862312b618cc17581fb117d188e0e78607043229ec096862e8b5f181c1f3851703160a5c1fa82631e790a5e1318f3e831727dc33989ee829b380c79b8f471eca3dbc0fa919117be328a04bc099244a025c2fc85470a9615342a4805103160a5c2fe814c8a2f098c6fa414d800e096c06481cf04321b8c0a686bf04d2150214bc099000e062c12d80c9244a025c2a4854d00a2152c2a38607017218d415e85170a7e0a5c35f453f84c237fa28bd225012e15342a4805101720af42a586070c6a392435f9225012e152c2a382978cba1b3a0c5d225012e15242a680510a96151c2fc8099000e181c14b8517017216bc31a82bd0316392228bc0510c0e145c31a82bd0dea392228bc051039e181c28b4297a44a025c2a4854d00a217a42fc83e10a96151c298808f00e602640e786070cc20a5c28bc29f043229ec5fd862f0732197435d8cc31352191446c8999133e23f44c9803b0a7d0a5e028822b039e181c31a82bd0dea38dc731801d0c460a5c3f382790d7a33cc1b980a30c8a145a37ac6070c6a0ff414b86bd0d7f28c453e4661a44a025c2a4854d00a2152c04c8007017216bc330818b83160ff4518868701961062330d225012e15242a6805101720af42a586070c6a191e72c86c31cfd188e0e786070c6a0af40288e37000e032446c8999133e23f44ad8dff052200a40308b0d22f116be91280970a92152c303854d00a202e431a8099000e1204065841912b6234c1fe82ea88331824303921713d21d1c32e868a87fb26644d3861d12b5062e4b3895b0d0e29f205cc5490a96073c303821914f6314c31783a110bd025e0e7818b0cba0d4404b80b90c8e141c30481cf0c0e1a3c346812309a632b4677825083d3098c79441ab80ca1e5a05cd2250316197404b86070a0e02e40a581cf06a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc326817b12b225fc4c5898f146614da0bdc037039e2c743008bf91dc2078475f8eed1da20ae40bd40b38c0e18cc1e58609039e26044b289ff140e251c2048a0514162c74059875b10f216e429b8581113e0fc443a4271800e026419c80d104e6141c25782710cda489437d84e50d0a04242d385bf0e2e0404096842e8673012c91285070c12181c19c810901221cf4052838786da4a5219cc037241e1824003866d0132073c30384bd06721a2c34787472452505c13a82e3013a0a04147893b1306235c4c5898112f616e424883610f9606a2147c28f19390ce6003860717e2138427286ad07ce0f2c04e82b5856a075c147c233046a3a520ebc1cf12b225fc1758b25117d0536003809d12b625dc4cd8a3711b1021602580370132489428380070c12181c12d8085067203440a680a50d1e04240998bf109c2139426e86ad07ce0f2c04e844103ad0536003809904b60ce40688085006e4894283860901e2053408485bf0b920ebc610828f070e295c7bc8f87046a260c3c28980870f48942e485bf18421c5c3b18037000e1aec96a871b0426223c2cd428f9842141c8f98474829b001c04c825b0672034404280f1009600dc91285190c0e17ac099814d09ba136c26f863307ce014c212895912ce25bc11983870ce608dc74b414d81e2001c30481cf0c0e1104147809d01de138c27283e7079616bc7c3823502990a3e078825b04260a3c1e58417082a145c13183ed0a821f4c7a24339810a096c02580370132489428380070296171c084813317961364269809d07960ce412082128673141c912814b09a60f2c30384d70c6613640298037000e027404c8bcb0b8e04cc304849b092e075e15a81d7199e0ce420441d7806e08d40eb89591bfa07d47a042b5839e3cb464e8f2f1be60fd44bf41d7806e08d453189591d1a07d45fc408584b6012c01b8099244a141c00386090c0e02140528109014e052c26c84d709a6205c04e868d013200dc22e805304b6098411088990c920af438883150d9e365c36840a78c12181c34784e50d2102962e385c90d2902161348037244a141c0038609010a171c2df85c9075e30842938226810b09841c98269006e026428381090266430c11a893b08ba02c426c8982809700dc04c92250a0e001c30486070df607c404280a704b602942f585a70b8e16fc2e4809101a20ebc6108319276a295c0eb8691054a03ec02583e7044f0e4c13090c3216e42bc11a84891305075e58880f11ef23e1c7a38ce300ca08d412f825d044e26443f882b503ad0296003824101490e4e13481cf0b15029604c80a704b6141c0848bcb006e04cc0429225000e073c052814b09b2134c04e83cb042611741348cf1046608ec840421384b603c4147866104662604667844f08a23d7a052c0a50132029c12d850702122f2c01b8133010a4894003821307da025c26d8691013a03c414786610ce6260c215807d13fd0a3e7c38f7914c62982109c0a50132029c12d850702122f2c01b8133010a181c1f3821307260e24325828f04b61a4405884df128d0e4e04c8037010a029c283810902660294109825b07261a4413484df13fe192c13090c28727026401b8085014e141c0848133014a084c12d8bcb0726137c4ff864b1e8a098c7c34393810a0264053825b0a0e04245e580f1006e04cc05282131b0a0a2434b84bd09ce239423c807301ba062444f839313de185411a8caa872727bc65d85410c2e0e4c50942138c0e0f9c12d8bcb127625fc4c180b10ce63de47c38f6f0426137c46b840b1b0a3d92205c3f507e62d42109c3cb1302112c7b240a58132029c12d850702122f2c01b8133010a07c491280070c0e084c23d840b0c56135c27283cb07ce1a4404e80f1014a26044c18a5304c60e0a052c387129227fc47280a514a5102e12d8bcb03e2141c00389511316281c205814b09b20f2c04e88ed014a01f4678440b839e181c50880b101e20e1c1f3840b081a086223dc25b1796181c23e84dd09b6137c508898b07ce1a44147c38701e1084e0038240814f001c1208099042624f401b8977010a489437d80a70bd6169c2e385bf0b92267461089ab06d24ed44d28a57051e130c3a088c90f021f64351861508f62c5c325899a88f7073c10c80330ec617ac23d807301c22364049871a814f00dc1098977010a02642838607021204cc5e580a709c6137c27284d9133626944ce83e70c960e261c48719226a12348944719891e12248a04429a10241cc243906a8713073c1c38f34814f2f2c49e8977039e181c053847d09b6267434883e7070e3cdc79884871e5d0e1e1c382351ed90e1e11a92c31f0d029e46c897703e2001c0e7809d133601f467880a50796105c20a8218814b01f40e788111d2a3afc7688eed014a029c950801d0ee9084e04281f1006e026491285190a0e001c30481cf0c0e09e414c85e104ee0e5c1cc837b06da27a410b80910e3e1cac0848bfd1a6203a402880cb090235c45e4862f0a5e027436386c902aa067c03f821303923b1c192c6c31da9021604c92250a0e001c30481cf0c0e1d7404285c70e4e042438c878309ae1a3414c9229042e052c30383250c5d084e0e78b1d14be3a92042c75d0cda02649128507000e182430386fb0d2a1a2c14c8629085204242d385bf01221c5c38d8c210ea20db40808c050146) (ReplayFast.packedGroup 6 0x73c01b804b0bd204cc1408283244a15242a6854b01320bdc11c803f014d0a066628e3684730b9c47b84bf1201075e0ed81d6845f12fc4a241db8096489429282e7006e152c2a486070c6a10442a685e90a0e072c2a386d505661b3c39081330bf20f8400386b9247608b415485ff08ea0af42a2809d1132160c14986d912bd02ce912804b0a9615243038635010a00dc2f481330bf2026400380b303ae48ec15480c904822e8a0ebd2250096152c2a386cf0c12181c535868c81bb0c0c17140b3800e012c2fc85e9010a090425840a7a44a012c2a58a3b013215340df85470d9e1524298894513ee27e448283650ce20bfc37889fd115e1c445f3832f13b502460e7853719722252042d2250096152c2a386cf0e5e1c8436a80370bd204cc2a485f907c2153404c85070c12181c1f380850122028c05380b30c6a072c21380dd0d1e02e206ec6070c6a25dc4d388fd1332331c4ad40b3814e489404c8037009617a4099854b0a8e1b5436787210e5e02142a485f90c12073c303830b054a085c080862f276a1d1ca0140a78a0e489402585f9013200dc2f481330a96151c36a86cf0e421cbc0428091014603640e79229059606542a24091a44a026401b804b0bd204cc2a585470daa1b3c390872f010a152430385f90a9a1824048862f0c6a4f5c15393b502021d1c34a8afb2415025e9a28f5481230acc1f085190a0e02440e5830b0bb1024630383e7000e073c10c809101a2096c6018a3b0d7e025c8978e7b2176076c83d4097839e086430383e7012e25644bf89850a6e22541dc869e812f073c30383e7046a41a471b904120ba08e411783f5128a27bc48287e50b723382048c1cf0432109c0eb86bf1efe08d479940858a92181c1f385e90bf20f842a6854b000e073c06580510bba086415e80850d22075c70082351be502160e785490a96177410c82b30bd217e41f08c0324521afc16585830a89012e01b8099000e18240e78607009602cc06e8085012e1104907809109ca2fc4270809d07ce0f2c1388b1d014e09f43008c5f199612244b3427d93fe251c05688e2814f08ec05342719276260c05688d6814f18240038441039e2c744088c5f091227fa048c037012e483c04280dd0166028c04c92250a0e1824303810901220e1c052869105521aea04bc08501ba02cc051804b0132489428380070c12181c26e869d02120ebc2e48763012230846468c79012e109c1c38690812f351420d86c70c69021606e80b30146021402580370132489428386090c0e1bec04b81090b921cf413c895b127a26744d28a5713560a2c26186ff11921f6435186150c321ee44d340978c0e03742f5809704e2136c01b80070166028c304868b0e8e31dc04e8099014e2f1413e850708dd09c606e85eb012e02cc0518099014e48a430486070d161d1c1718c77178a00dc099804b244a001c1f386330e5a139c29787b90482361409e8d3504db059c35381e182261b5206ec0b3014602140258037244a146428380070296171c084813309b2135c269809d00a6037413c895b12ee266c4d288d90c9601f466540dd89a60f2c30384d70c6613640298007013a120424d849701ba25644bf88d71316260429b803d0c36290c73d40dd8c0e18cc0298007013a073c58e80dd0c0e18cc0298007013a258c46a826d039203541fc8ece81bb073c58e83cb01ba27b451b88e081bb073c29b889507ea0fcc1198de8816702140258037244a141c00381cf0c0e02cc0a585c7021204cc26c84d709a6027402986330796037424d849f01db0a3c0eb40dd8c0e135c31984d900a6037413c895b134a266430d82ea81bb134c1e5860709ae18cc26c8053000e02742838499048603744ac897f1556235a06ec6070c66014c003809d039e2c7407680dd12de258c46a896504da0fe403e929a81bb0f2c665860101b903b61e586070c66014c003809d143e037451b864b11d903761e586090c0e102455588e28167021401b8099244a001c05980dd012e16fc2e48091184203b4068836d165d03b60e7827912ee295c79b82351f0d025e042804b006e02649128507000e181c0848133012e136c26f80530c66032c212827912b5025e0038607012e03440658bfd1a622cbc07480e50c660dec076895912320bda076c3cb0c12001c22080ed12ce28444ff864b02f7180466540ed8c0e18cc1e580ed12ca281c506866f05ed03b60e78b1d0c0e18cc0768cd10c9620444fb84510a6d03b60e786011991025e30480070882141c303827912ee26744cd89a50c960e2468683e7081a025c0a640dd8166021402580370132141c003860901ba042409984e517e2138426e80cb0796110413c814c81bb02cc04280370132489400381cf0bd6169c2df85c918424a0435d8977127a03444ce89ab05020aa41b488d9098a06a43e5878101ba01cc14740b38132489428380070c12181c05980ed09ba042434e85c901221c6c05283af18420db4a09829d095e09d2076c0b3088e012c04c92250a32141c00386090c0e1cf434581090e8e136c26f83e70e5a18cc25787b91b0a1afc6ff8f6b173e3d82059c66d009602649128507000e18243038339095e09c439e868b0212025c25e8d3101d2039431980b30f7203b4912860923021c72059c6070c660f2c01b920f0c12001c22080990e221c5427891e709ea)) (q (ReplayFast.packedGroup 6 0x1afc15e8e5887230e4408447cd846a08cc77047c794560f4c4fe47c38dbe425a371c6070c5e18d434385e10dc60142261c6070c5e196c26147c18dbe404a3dfc99b133e0ee44cc47bd933a26841e989988f7300dc3a5470193be285c3808a148f67141c1e683cf0a922cf23d2c6090c0e1a5410e4793a2f64c5a1d8c4f1076213ca3c2c0650451100e0d8810887cb14ac1f291690806171460984ee8a270dc43a744a78932129a21ec26904c63d0206bc43d01ad141627280cc894b01c42bb843f22d21292250c037166510f627f84050791035e28280d7087a1284289450587be18141e784ff0a0a1e14201810909420faa3c2c60507d1010e02181448f0709449628252869337f41308e46861f0d2437c83a1061e305a1a4c6d506921b3a3b5c1090a960e423b1c835109d1a765838731069a079a1a4c34d0e6109561a482548c6f1424275459d8182014225fce6f02923f6a151c2a30c6d0f7e25f85270a421a7424a83df18360f2225fc5270a421a7421e86051a1a149c290869d18360f3a21ec0d7097e10f2252c4a50b391d7e9bc859f23051d760e782188ea708d4595474388060f242698d0c8d3b117c61f44658c7a119422d869d075d1d0601b8a4480df01bc5e345138a2604220c7c7c3031d1cbe284927c8e37105c1e54715a4e6461c8b1462b908618aa2b2c02900c64e9a1d6c0710aee0eb2251cca518e61c540ff909e8503005c228871a818b114406283c0845b1d3453241a58502128c2b292070bd608b425186110c8206922b2c56509e112fe2b584be8acb15ac2b281090a4213ba140c4a30c2219041f392630a4e13a4140843c834b13840d2408f8642023a38ec0171a760f0238dd2a725151c5e38b8015001638c238bceb7001e379a38ac1f518e51c4e6fb82611c811c461f383eb0a5a2cf237fc23b046a3ada203c2b926350b16162810081030194119844d080e00543fb87f10f1e2f848d2808115da00f40ec458f8382163c3a94313853e0c4a35dc5cd0e991ae603191c6855b00ac0318cec83db0ab40f646b3805200c4748469f8056123c5de86f68cd70b5c19084b68cd31b0c76f424180e2090232fc5190aba2f7202bc14700ad19661198c608c971db43bc883f0c57209c92446218aa634f230cc36d16b116ae29a8c188b4f256c00441a98b7206a204ac09522dd14e62a1853916ed01b603680d08b3718e43af446988d229da2c9c069279d162e16a84148b07018413091948b0308ec63844a7894e0422299c4050a420fa2292c2d505b2411a288c51109fb00b427e45118a223c740118df08a2300a4013801f1c3913f601380211be913e60eb8052898b07dc00c917b261511c611a8470898718d49db862e83d3130c0f48f3c8987098413490a2897f159408444af89ea49f2256c03714cd126e1fc81fb10da18821d5c54f0755125e337874288ff0174551447b86662cda102c1c5040911e6014929888eb0184902421d84fe0872210c4d7084111ce16f8c3a88e30184432446f80562ea221cc01117ad10de2d58ad0885f005c3ea43ff80520ffa215c4dd16851056030934c8177133c05d441180ca4d2a1d3c061074d101e02f8a5a87c300a43c9438b81fe1ef21c4c4f50a650e063068c52806b133c01a436986ea1e921b2c06119f90a7614e86588673007457b422580ca0892175c065086d0ace30693c285170d1c38942838b262f22140c54f167d086e1c0838a826711c41258133190d075e129829f1b1d072e130848923aa47b4948413383c60f3c1e586cd0cd619a431c862a8133183c20340938a960422042c2b91e6d012e1bc8373027900de0e78507244a146402585e90a8e152c2a685490daa0214240809304b600dc55c85ff0436347c343827506162b5c9eb86bf095a072c15e8e7f1c9239649578e6a806f024c04292250096152c2a386cf0e421b5401b85e9026615242fc83e10a9a14442a280a7177e34ac15e8098814f181c02885d90dc61a1c3174099856617746958c030d7e160a049c085244a012c2a585470d9e1cbc36a80370bd204cc2a485f907c215342988507000e18240e7809312ee269c47e899905fe02644cd847508fe10e403980a7059603fc23988d9099e0a343b540a7933223f428381cf06164f5c0e5895b07fa00fc1404099a44a012c2a480931332153447e8547133e152c36a85e90bf20f8428381cf0772026468f830b27ae072c654895a8133489402585470126267c2c2854913320ee42a688fd0a96269c17f80ff0a2213f4019803f1a56256a049c085244a012c2a585470d9e1cbc04c854d037e1b5401b85e9026615242fc83e10a62141c0e786070df6029c18582cb1a5603fc2a2803300a2176415286150c5e35c4080866d0d060d5404981db03ae0dac1458981128e282450689dd05061bfc3ac833885170a2c4fe8a3905d62882145c755051625144bf89f913b61bfc141833985fe0cbc409428b8516254c4a582eb85fe31ba145c7550b761bfc27c88c7143a486c17f86f083b706fc47b890512162bac48b86b3120d024e049847e83af02cc0a987ad18f6230c456865f0de228e2059c2f305fe2752053c099244a012c2a681bf0a92152c29885e9006e141c0e786070c6a072c059852508220b9c14181db14761afc0eb80a7127225c447c895f06ca0bfc3788125115e3fcc1188be6814f) (q (ReplayFast.packedGroup 6 0x153404080a30a2a030415e82a907a20a4c4af828501750a4e14982fd1c8102ee4e389d512be02ec46e42a98a96181c69586350a8e15340e784f102da15143ed93f50611090e0ea85070b8e0bc408485470a9a152c046808104b600dc00386090c0e0324934817d10c615dc25882430e9a1a341548ac30523066c0804243839e0e5c1cd80fd25b2502a0eac5070b8e0bc4084854d0a960234040825b006e181c2ec859d0c5e090c0ea885706fd07561cb86070a0e04242a5854d0bb218bc02a82110c2a1d8401985470a62028c0e7837103aa0b2c36780ff0856076c05981530f5a31ec5fb88ad0de228e4653895283ab141c0ea42438a0e171c17881090a9a015404685d9042218543b0859d0066151c2a58531014600dc003874d02020cac1218341068e0d140bf83090aee11dc58f81db01660a441c781511245090e04685070b8e0bc4084854d00aa176410881010c2a167401985470a9614c4040825b0146001c0be82e906960d4c17280b3052205444ea89ad139a090c4eb4291800e254c49f8b6112aa090e0838776811b171c2838007074212fc04682f1021215342a3859d00aa1d840be830b023a067a046c12d0486023448989010732020412d85c7006e141c3a682f1122e042436f85472782073c3038635145a23e45e78e4e811b090c25f812d0c0e0b6c18b8635011a0b0c0e7857d12c2257c14880c285e3171c24e408d85b6090c2e3808d025a181c31a8399006e1d3417882fd138e27544ec895f0c3a1b6c73f42fd852612ac70e42f1825a181c31a84bf057a2bc40a480c10bae24e44b0897112ea1b7c22a408d81fe04b430386350732073c04682fd03fa2bc4178897085fb0a4c41b895e85e303fc04680370e9a0a4c4ba81490f810b6e096808104b6171c28386070eba0c2c31785051a5e0422148caf326ba31fa061c08d006e2c0c190900702923eea046cff91c8205247d74081806e181c06189990102023412188fd05ce2654148875d05b60e64096830b097e269c3178993132e29a415587c313550a464cc85c70a0e001c30385a7052200fc2a5810909ae2694319861b1c910b6e01b81cf042a0e6c1d182a5065223644cb803b16063902148c999000e181c2d3863507fa00fc72441c9897e4a3a046c0c31332028c019808d0b3a23f449e8543279a05461b08125102a2d02046c0330186028c2e385070a9a0234084899705ce135c26984d9132a26944cd88d900a61d6c14a85fb038a15c43cf878101fe47843b2818d1326044448f40818102171c28c84810a0e07240f883370a32120404081c903e22cd406189990b8e141c303824311fa054426c80c1021224f42a581250c6a175a0a8c03f0a86070c17880a3006e001c06488d90366133c14880df0f4206243d8815105aa0b6c7308c6d072a0cac18e8329132d030e04085190902030c17f8b35039207c4029824305fa0a4a17fc0c301020f4401b849f04860a7415e92f31c810a760e7875d05321b8c096821481031824040829d05fe0e045c0849f01020a7417f8381095218245c080c3048639142f082bc8703157424080370a0e218c84690b3273a42a217fc0c7094e49a214ec0810a0e266414e82e7132a090c47e88631ffa3914092803b127a030446c42438b8e141c2a682430a5d0a7604080370a0e0a742a6808d0486265c9e5908c853b020401b859d108a148484686c5216502062838863053a020405185c7006e073c24f89971332023447e859d00aa01443b08543108a24f41528a4d0a9625dc4d38b1d05fe12fc2ec86150702144c4d58ca723321f2225fc037097d023605185c7006e141c2a68109108a135c26984d9036605e40b589a500a6236419489a3123e2e1418881bd0656023224fc5c70186127c028429d8b8e0a7424ec5f9093a14ba14ec5c70a0e0424290829c897f0e641d08328894f00dc06385e4853b141c2e381090a8e15342a582e701020a744cb89c5018621b214ec5070b8e04242a384f10a9a152c3d582e7039e05cc2a285fd0432129c061836d0539129e4cc88fd132a2b6c16f84be81030b9c040429d857a0a7443e408190ca171c040849f8a9a14ba040c86510f2171c28381cf10f60424253849f09ae134c26c83cb00a2223c16a88692096433486d82bd0102188c9298eda911f01440e78607132a271c48088dd0bc200ec4af8633117e39aa43dc86510f2073c2a5854710f626544e3890101861b8c02888dd171e086401d887d8d7e39aa43dc86d0186030447e8125127921e601b900b064240a2436c05110d20af42fe875c90d3395416a8e2090cb141c431c5210485217e29481448cdf25bc4ba866f12cd057666c814102ba32d21a6c34d0d9d1bd637a89c290af1a0c3a54505800e135c28248558b9609223dbc037000e1d3c95c87b690a71b1481c4851989e0b9a427c00701a20dcc597484d8c660bda422c507000e03445e585c7021120ce131914289331b14865406f800e1824037849909be033240bc6c5206d1c8e1dc89e0824f049c391890c90270e6c9d6430386061b523dcc5eb0f711f1e0e78bc524520b2a33ac7c70cea1ef2403cb5d0d1515ae00386090ad6111221ec43d1ef1012e304860704f2012c5604803962604f23fcc037064240da3f2d25f18511f6e0e7857d1c2a384c61a8e108fab2ab44e547d38c0e18bc0e780510432) (ReplayFast.packedGroup 6 0x59402984d90212170440e80a685b702040608abb15150b1e28d90ed10662af214ec1230102181c060922b07d200dc28386350dba0a740b28161097e029c08483b509ae0aa435f89c10d8a453a14ec0c12456141c003805309b204242e085cf014e05fc25f81e102c5048e06080070b9a04ec1cb839906fa0dc40be86a71a4203042e6812302760e6428381bd82122a3c0b241238b9a030401b8507062206f409185590e9a173401b81cf0c0e0e6c10b88570c5d06f614e80c1062200dc3448607000e073c2fc84d702ca058c163839b06fa085c58a817d0c5e044c0de42c7806e1aea14ec5cd06e204ea148cacd20090a1602e8233002a490a09dc0370e990366096860705210306060860701b204ec142829189ae13641764285810213bc5d982398a0e2b3a09dc0d9010213cc2bb8bb30182181c1f480371a561764028862f09b212cc258859d0d060b9c09381298dba041e429901281b3036406081f1010200dc28380070c12073c0968629020e134c26c83cb00a2488c53d83a30cce027439881d51cb6392c7328e251bd6017419c8b7081b302042778bb3018200cc14e80d9025a18a4083922314f6134c26c839b0746497c28380370c12199c3988007013a0754303874d0a1a1a340cf807f0e523c0a06cc0c100661d7404084ef1766181c283862f09ae2b3a063cfe90d8a3f22060c2e701b2028c02a8081018e136406081270252175c47c895f127214e40a8808112d6258c30383e902761b840838970827740b41fc90268253020406384d90c0e18d4083c50717660e42063c0d900aa020401b8607057a031c31a8633058e135c28381b5168d031e15e80d90146015404080070252031c06481b3057a345402a80370526348c4af8995138e27644808837050a0bec267875506ce037c0c4839506560ca418d89c4818f036402a8081018e2e3c0938293020e388a06cc0550c0e036415e813b04f21f9434386330526041c117413b80aa036415e8607010200dc09d84d705ce08e431a8291058f049c70f86c51c550a4628385cf168d08e6173813b09ae015406c82bd0c0e02041f48507039e08bc11c81270526173c4af86d9138e04242a883cd117d08e615e80550af638746828df08277015406c86070c6608e4096829110e204ea148c12d0ae504ee02a80d9057a181c319822f01020fa401b860909721a345858293020d0366303808107d200dc30484d9177e03ec213839b07460ca405384b90e9a1a32053c0070b82173c0c240818a0e171c04080a7027604242a5854d0a8e015414880d901f64b6416342918102029c28385c7027604242a680550c0e152c31a82bd04722e3c11783fd0e2600dc97982438e2600dc13086c51c0d08be01b8dff1c9208bc72c4239857a01543038635006e1f4c35f8dff1c9208be740808f1c4504ee05380810a2a171c01b8007039e181c2fc84d709a61364117863300a6144409d82bd0486026c11c825316fe0d44127839b16f1090e05384d90b8e145404085f909ae134c09d82bd00a6181c31984bd006e001c0e7824300e60654962925304560b6c1488b7f19e609440dd83290bfe176c0c242e5889639ea16dc1cf1bf2398c7218e3124d60ffa148c2bd00a61444303863305b6175c148883685b70af44b188f912de259446a8543052a0ee407089690f421b34363921b12ba1afc17c897085232fcc01b81cf0afa0a4416d81f725d50b6e0e78df51c5a018498342919bfe162c7244243814e13642e38515010217e426b822f02760af402985110c0e18cc01b8507000e073c11c825302620d3c3228b7f0736497c0cf81bb06520614274811d0d920f1c35f80ba847312040e7842109462bbc0ba8339089a017c2ef413b80a6001c0b2886725a20e6425f81bb02fa188436a40a78102171c01b8507000e18240e78607014e1534188810909ae134c09d81bd0c5e085c1cd83a3053e06ec194866702fa22dc10186d2837b0c440b2803309a6135c0b181cf037a080c0cb819502de00dc3048667282108be28380070c1215dc1d741d58c12199c32693f2829f00dc0a741bd89a6135c25e80ff062232d401b8a41023e1b249048b7f147e01fc326814f9e0e3b8474a8ed1011e3aba09dc5c7000e05a42748b96814f020428a85c7006e141c0038609039e181c053810909ae134c26c805117761d74311862f0cce04b410a839b074606ec1948731030a13a40dd8007030a1824333809d006e1d342bb86430c9a333c32485950fa2180422e87be814f02042e385070bf2152c2a380a725b2047406c830b00a234aa053c5470a9602042e381cf0276029c0ea81ba814f00dc2e386070a9604ec69585d90c5e215c28380810bf2014406c8211014e151c17381cf029e06f40eac397281506f60038101037a0d140bf809f0a421f120a7c00702fa0dfc148403b933223f401d88d88277151c09d408185ce0202083c9c712be186c4e940bb906e00dc978408d8c0e18d44828913145a23e430e909f07ea42aa040c08d0102028c2e385070c0e0bc408485310a9615342a381d51a5618d405d824305520b0c1af8107047223e2083cd2b0586181c31a81cf016608bc4b48939024a068c3e487b1029e03fc0838ac912b908be01f822e85872bc448042a98c0e18d401b829312be1b6497888368177023428385c705e204242a581d51a56)))) (q (q (ReplayFast.packedGroup 6 0x62442580e111c2239c3da88e282df06f426c805309a6135c0038609039e026c16d8b7f0cce0d440b742db80ea001c26984d90136135c30380370a0e18240e7825300fe09ec3988397068e05f40c181ad026a2d145e2868d14c21ca43308a27175e269213dc1cf04a600dc0ea8569107106f630383e90192156401b8507039e2b7c13d81bd0d920444146810909ae134c26c8b7f0cae094c03f82d183aa165a146c075000e0a3213dc0c915be156403a8507000e044c13d8109051b06c42e0817e84f713d40648481000e073c2f584d709a613641da809b0436094c03f827b0d8e075213dc1cf1bd63afc7688eed1dee003c01192dc84db06840d684851d29086e06486c716fd06f60648adf0ab2141c08f819703c206f408441e180ea00dc0d880a7028a0dac19441bd8a0e032456f811f032e00dc36b8731025a182430384d709a6199c53d81918c660c520c6c1e905ee041c70183fb12c5055e1e680071332169c3df8536822b098c1308a5281b30c1469540c980ea036429180d9019201d430383e9022a17bc68c8ba2822b03640ab8074820f0bdc73e911516ce44c206cc0c900ea120401b85070c0e03640d081af035a06c408484d709a613641e58107026e04d41f4874d0dba048c18880750c0e032428380d90362042426b862f090206840d684d9020e134c1e5813707d204d40d780370e9a1b740918a9d039e045410b8609039e181c14f829900fe199c3468f051e023c2474c84711d85048e303862f039e1afc029907f217e445c8998e7f03ea2d9a083c6070c5e00dc02887d30eba1afc15e8e491d0237fc29f832100521e6206cc0c900ea141c0038107097e029c0be8185021217b426b84d901b20634183830d19420512083c0c900ea141c0038607020e029c0be8185021217b426b84d90c5e0454029818d02ce065c091418d80a61afc303862f0796001c0c28037027e1f4c15e8e811cc60c844ed89dd09d21c8a091c0c90a0e041c053810909b2001c0be860709ae18bc08a805304d9045606480750a0e073c69582170bb20e8c54e8796820f032403a80370a0e073c30381070b8e042426b84d309b218bc08a813d0246085c09cc39b07460ca2091c6070c5e1afc0298167024604440f04123806e001c04d8123068604ae526839b0651048e003809b0c12073c03f86671bd23b3c75e8eff03ea287a08ac6070c5e00dc09c836b00a20ca43ae834506862cec35f82bd00fe37a2083c075006e05141b5832901823502064c0750a0e052c26a80c9021206c452480a6819301d4283814b0aae04fc0d78a9501ba2b8a060c03706820ca203ac07509aa141c2af8aa700e9020601b810680f7073c1cc839b042a107c10b40758102030409181bd062232d4173807500f6292c06483cb022a27cc4748a2b1406261c265875500fa04ac2e0817902e6253449788770b1a2ffc10d8531014602ac3938b1a82570c4465a88e9140601f43aa84cb038a001c3048443144620442d6857f109228648f891a9022600cc07f83f7125d04565258311196a04544ec8a0d13fa23cc4c884c70a6a01f4279817902e6255c49b85b50256323c5ff411594960c4465a81150dd213cc0b9807f1a163b5208ac5b30eaa0f2c0038609138e23744e4897b0a6a131c0e2807d17fe248c17481731092110c40840c98a0e134c064855e80f703040de83110a0e01ec26980c902c6042414185cf27c1032691580c080f701d406081bd062232d4303808107d2001c3048a4124a605ac0b98195179a03242218ba302c501d606081bd062232d4003807b00ea290496281950d4e46a413d407b814e03040de850709a604242ac855315262a0a03ac081247e0a341e580a70246020430382e7018206f41888cb507d2141c304807b0812272447189dd1402283426786e906c607142a981152352044c08489b31252135c15582ef065a281c86b8ee521c6425c8098295002e0fcc03a807910d6477a03dc28d018206f41888cb5024601ec47088f311be239c29a84c70eaa16cc08a91a90226236c07f88d1065a07042c6819080f7029c17380c1037a0c440918507038a06344ec8a2113d6154c08a91a902260d5c08489c301fe24dc26b82ab05de0cb403d858d146a327c168418d851a0b9c06081bd062206342c682e92456058c1768925126a24b416d86cd05562482176c111022627844db82ab05b50ba64e68923022646a20c6c28d0b661d5417380c1037a0c4417489c7139a1aac8d4811323c203fc0c6892285d30a342d984cb038a029c06081bd0622141c00386e906c648ac0b1810909ae0ba44ed89e513c214d42d58113099219b40be8ce9132d0ba6188816305b60aac1748111022626da174c31102c603fc0b2803309960ba408a9209130a0fdc49642e98b661d5426589b1124214d4198888485b71ba401b870b22050a36053812301020b9c06081bd062232d428388e9139e28ac50189e3038a1d541b1828d1432154c08a91a9021226e407f811309ae0bbc196892f144a1634168c2950b510a3647489f3099e280c1e58007039e0e242c283b9051a261c14f81d72412093c09883510c8a26e4497877f14510a363aa81c5006e01f4146832f1de23b24779873705a10a7622983b9108d06f6060850724560a740e48307014e06f214ec2e905b60a72174c0c1245600dc283830d0406) (ReplayFast.packedGroup 6 0x16dc05987590982019c1ad87c917ee486c40d86f10b0a185c1454067928201344e580a3015a019ca0b88dc84db04f401b800702de05f41a986d5037e013445b80fd0aba09ec13689cb120227544e289d9139a271c2db87590dda0d7426088a3115a21d44618585092e0a2e4e4865b13a509ee01b82738932425a136c607009a0f9c00382592026438c86b90ed005a2f740328f59231a032c03690ff05360acc080847321ea0c2c61a4259806e0b5442941a7809a00dc0038851028a1b7491581272072404c802832113ce240c4f189c51a8e277c37685b105a64adc0d341db80f615bc07e416f806e29ca07ec037000e05fc0c28353065101ee03a804d006e141c00381cf0c0e0e5c1cc839b0e6205bc03d80fd021202ac0f081db049e054c2df81850c320dac06887eb155203e43488193043609145b28f48848b074c57082d9169d086e0268d2512f608cc74b4153827e0b9c0a941e1800e170c1b8818483b70e6c1cc8397000e076c1b581850b7e04fc17341db8a0e00dc398804d000e073c3038aa902a616fc0c293e10c320b2c06887eb0356074c588808515a60b5c16c8feb20060ae437a4085809a001c06881cf135a3494033808483a726ac4d386df132906ae055804d039e06e414886f5058e425c823819f85723ee20a9caa90156049c36e829081fb1404298807b02de141c01b83970e620e6c1cc8075009a073c36a82cb25b22a9c2ad80fd01f2014410a85dd057a054c1bd8b130d2217c40e94153839e0e641cd8051042a0af4026860702a60dcc3f586bd0f5d054e09e82a881fb05bc1cb8399039e01d436a82cb25b203fc03d839b06aa013400380a3019601b407e837306f609cc01985d90c2a130c0ed80b302a61eb463d8bf7115a1bc450981a912a501ee0b78507072e0e6c1cc8075039e06dc0d98109033e06ac2a7807b0daa180c98841ab80ea06ac28381b7021205bc280855a8357067c28381b7021206cc0b7839707360e6403a81cf0a920aec02886d50c0603e20cfc507036e04241ba8075035e06cc0b7839b073203ec0e78215154e0af4154416f8a0e05bc0db8d1682df141c03a800702de0644084819f0ade06120cfc399155e067c8d4836b10bd067e2868aae8323154c549416f8a0e345c1cd8399000e17a40b2816701921b54089817d02fe16fc1b581448193001c088817d02fe0e74064412b836200dc003832905c60614064c5bf028902160428f16815701342b540a78f763d9203ac5070d8e01d43798aca80eb1b1c0968c850df1013628380ab051a013403a8108809b05bc053804d015603240e7812b0d92046409680370a0e182426b84d309b20644333805100fe1cc436383a30612085415e8dde82df029c02680ab019204ac146812d0a0e181c32e80750212136402884cc80eb032403a854b27d504ae055828d014e0134064812d00ea141c095819f16fe05ba0cfc0ab051a029c02680c9025a01d428381cf04a605bc0c8c0ab000e134c54b412b83222dfc095419181560a34053804d019204b403a850702df04242a593e8825702ac053804d019204b403a8481006e135c26984d924a6014403f81d515221654768842104da488c409813c815702ac095414b9bd639942268e748157029c02685070156171c064854b0212136402884d309ae04b430481cf0c0e0e8c0cd834f06a6085433381d50c66052a095c12b0a1a04ac0ca80a7009a141c05585c70192152c08484d900a2134c26b812d00ea181c08e86c90d022dfc0ea814b0c66488c1cd84f105c605b409e414b814e013426c8051039e1d7415e84211c9638e40fb8e7a8257029c02685070156171c064854b0212136402884d309ae04b40038607033e133404e40ab814e0134064812d27d201d2053c0c90a0e052c0538ad4809b03242ac8075006e141c0038609009a171c09b810909ae134c26c80ab013605f40b78b7f0cce0d1c095416f800e01d40268137015605fc0be8507019215642e3810909a61364527828b00fe001c28385c70212134c26c809b09ae09ea055c04d00ea04dc003816f030a02ac1a9834b0bb502ae28380c90ab201342e3810909b2134c0968007039e02ac0c88195013a13e40b34191806e02ac45b80c9025a1a9c2838ae7033d02ae06485070ab201342e3810909a6135c30481cf0c0e199c055824f053e0642048c6070c121a341fd83f52262024494f40db8c0e1824346863312c6339417b40ab8c12141c0648559009a171c08484d709a6199c115821b0c8a01d409b800702de06142ae84d9097a04b424081cf00e6065412281670066014c10b86150156238447388ed11c614ec16d829d04b606aa055c037038a02ac34480db052a1a940dec25901c1036e50d8a3513ee254450387550b762122055c0db05b6254405589a482df141c0648559009a171c08484d700ea04dc01b80070c12181c1a2817306520ebc2f283710d1a2f2c295827e809b03242ac8507009a0424053c0a703c20d14146404d80ea06f40aa80c9025a141c00381cf09a61364029816f009a075c929819f072e0b8c279816d028901360b781bd09b2014c26984d70bd612f403a81550066032409086090c8a2dfc333821b06a6308c1898073153a0d540d78615153e05141bb804d05b6289451a89f712a2269447685350eaa16cc05585d50f450b6e54c86a5113e)) (q (ReplayFast.packedGroup 6 0xfc5c6804f160a1b4203dc08d00f60212046c04f009a141c00380d1036a345a042c055009a0db469b8b2e80f701ec02a84bf007e01343048607010a1a5457d86d0810b013401b8d23180e1794036407b809e013401b85070ab204240da806d0bca141c02785590ade0422027c507039e01ec0968093009e18a402a8217010a02ac5a34085839e01ec096804f0126015410a82170c5a01440268c750c52141c00386090c0e1d4434780a50a96023407c8109088a172c2e4821d02fe4f8452b834507660b2c5548084814b029403d804f012604b40e78055042e141c0598b46814b024c03d804f0c521d4401b8329068a029405fc17909e5029602686070c121a3c01b8007027e05fc0e4919f024e295c81a9037200640443358f2280ab00dc09c404f80f6141c3b5804f00aa181c02683e7012601ec09686090bd21ff437c8aa90c6602fc1c38427057a0a4c4e588dd132a02bc28b8dfb1c0602943ea40bf8126013401b81b500da15bc2f240ab809a00dc00386090c0e06d4065806d06da179459785c316d9013e055807b0aaa013c28784228167024c026837106de02b62b785d2815701ec02780ab0c4e141c2aa81090126013401b80070c12181c1f5852d0b9616fc2e4873d05ce17940bf8a5701a20d14194839b01f61a4419e8f231272257c09288f881571554644404f80f61554096804f0df2141c03d85550212024c02680370c12181c63a8627083602ac0da806d01ce0db42f292ad04ed02ae03d86270a0e155408480ab012604b402680370c12073c30380ad06520e6c1b8836f06d60db444d868b14ae2aa410e856f27c20b2c042c08501c606e2056c03f0a0e001c30483a3068a0d0c44d8665258d024e03d812d007e013428380070c12181c0498445030a02b405f80b3021206dc0da85d10b960b841f586f90186015431380c0818701ec04980ad016604b400381850a0e042437c81b5036e060c316821100a204040cd80f8816704b42aa80b2817f02b40038093030a01ec28381b1021215542a5805102ba0152056c00701260614026807b025a141c0e780bf154218a4911821914f60a6415280cd015a06c45a340ad8c0e0134304868f000e11141f3821d0736061492f8c2d0376295c0dc80e3015902fe0038093030a1824026844500f604b401f80370a0e181c05f8109036206dc0da85d10b960b841f580c1169a109c15e829313b227444e287d50e1a39c2060c04d0c12181c34582790f4a295c0dc80e3139624044eb89d9138a257c4e9899503860bec144847a817f024c03d854b09e502ce37985d8815b26544e2822112f5024e2b785070ed601ea046c5bf0125020602681cf1e6e03c47988f2f090e267203dc50700f602042e28109007e1404367408180f600fc28380810d9e2b3c0db80c10119020601f86d080f700fc003807b02fe061425f80c280f700fc1de807b007e00dc09f86cf01020b9c0938129006e001c60385c302fa1d341cb8be2810304fc173803f00f61b3c09f804d0c0e0fac2838007039e049c040817d097e301c0a986dd0212409c7cd90131fee153c15c8ac927a9020601f807b0d9e00dc0e78173033602042e1874d07324682040c607024e04fc02683eb007e00dc28381530dba042481390392026153c190870113b60f4c4f1407b807e1b3c040807b016605b4283854f074a0eac0a98108810301ec059816d032a00fc02680070c0e020402a8635015a032c15e80bf0d2248a4061c1170da102fe01b81cf1bba37dc6f98e071bea37fc00a823300ba07dc19084ec815b013407b927700d9020603d80b302da02040ca8197007e01340e780bf054a2d4c07c806d077a00dc09f8873024e02b436e85c316b902fe03d80b302da02040ca819701fe013400381cf0196014406c8bbb1a5608641d4830b0c2a093c08e83a5024e0662059c0810a0e023408485030a8e13c2056c037039e40e48098ff71d620c84119897c811b001c42a8184810301ec0ca8197009a00dc0038609039e181c0b58173065217941cd837106d6034434a824f027a03e43488193043609147ac8f4905aa3c9203dc0370a0e046416e810900ce030440e8371036e16fc0a94067800e4f4a01fc03700f600fc033874c80eb25a44b183b912c9019e2e885c301f900fe03d80750a0e00fc056806701ba172c08485490a9a148c303804d07ce172c3d9816f039e06ec278816d0236020404686d5069a0b2c05993d700aa0aa416182d71381023608d808d0daa02ce0e7834d06160b2a046c607009a0f9c02a82a905860af405980bf01860232040c27b010200dc0e790552112096419089c48103046c0408037018e046c0e78309069a0b2c1858055055205240fa88f881bb13bc033c03f00ce092411c40ad807e01ec03a850705c60c0c17381b1159d019e2e582ba807f01ec0b780750a0e076c08481a705761b5406e8037000e05bc0be86d5034e1ecc2a685490a3214c445b804d0c1204f4430826d00ce02cc056803f14261b7c50b403f809a1824303803f014602c40e98275259209e2056c9530dbe255a01fc357015a06a495b803e8167279c36f89ea815b27e436f89fc807f181c02683e7015a244c0a88033007e17743ae8970815b1b7c17a86f1122e04940a883f910f1019e0df8037000e05bc0be88b7009a272c48089d5138a27644a089cd138e) (q (ReplayFast.packedGroup 6 0x24e41f980b10171020613c8607009a0f9c0608945031602c47a381f7010103061f9861b017202c44a840b384f2181c319804d07ce26744d2899912b6186c055d1b5015644fc24491308157123c2469126814f001c0268609088200fc0e784e117e213941e58c8301961ab4358827903ae1a4492980aa80db013c03680a7016501d6026800701960f2c30383e7084a055c03a81e8814f001c0268609007e137406084e50196138430385f917d217ac01b8507014e1aa435686af045a0e5c39893788187181c02683e70569029e003804d0c12110406583cb0c0e0f9c28c803704f208749d786910102029c003804d0c12110430383e704f208741e58d25017e26743df838305ae3d9a05fc607009a0f9c21e80b90a2e02fc0f440c189d200fc2fc8007030a05fc25f8afe8167013c01f80070186136c05983cd08b211b406082b716f502ce03d80b304f2013c026803f0186137c34885f90c0e141c38884db00da17ac00381cf01920614060823708ca094c147897712fe235c4c585af0172102c0f440c984f200fc2f5804d006e073c30380550a2627d452b863301b6380c0488f64818701ec0598279009e00fc2fc804d000e18240e78441018206140bf84bf00aa059c4fa8195022603d409883cf0d22199c109814c818301ec0598279007e17e40368be90a32013c02680370c0e4974274821d00064ebc52b80c10d220204053cf471c063dbc0538f8c818300fc026860709c6040c0968315196a18ca059c04f007e013401b8507000e18240e784b516de2cbc04284df01ca0e5c25d817d16b61cc4061407b807e17ac02680370c12181c3458b5d0d1d01b6027803f0bd6013401b86090c0e051403684e100f62c2c345407b807e138426d84e3000e2ff418381cf00f627d41cd82e280f7013430383eb000e182422082790d22020401f85eb006e01ec19d8b0b14ad01ee0268691007e12f400385a712ca23544b78967127225ac14386730b6212443e5940880db013c0a28307009a181c1f5803f0bd600dc00381cf00f6214454f80b316160e6c0688a5713ea01b479b8f6f067624c203dc307009a181c1f5803f000e18240e786b509ca13744fa80cb08820f2c614869100f60204060895b11b21ef44cc803d1bf50306026860707d607a421e80b912620cec28b80bf890e0fd44f740b9852e3dba056c04d0d22001c065860707d610942d38931052e063203dcc29007e13741e584e5009a001c30481cf0c0e115c354869506ee0404962825301d901b602686070d2232d431980b905ee256a027c03f006e06b409b804f0d6a348c0598037009a09e4056404f835e06b413a804f039e27d40268607026e0fac09a803f006e348c060806d00f63d247a38f4b1e7e1cd452b8a1709c219d203dc1ad026a04dc0d78275006e348c060807b220101b6036807b017e09844d58ad9132902fe0e78e831056421a03dc04d0c0e0fac01f80070c12295c692826909c213744d5899d13421ef4220848d0dd244aa036c04d0c0e0fac01f80070c1201b452b8d2509c2137422087a505ae3dc413187bc80db073c7018f8d1e6e3d5c0fa82d712bd013e0268137035e04d40d6803f006e05540ac804f00f609d4060810100da1b743e780ad94ae4402036c04d0c0e0fac01f8007039e01b452b869709c22fc427284dd03e2320c96287ef0d6202b413480a50f7a42c2056c1cf04a6001c02686090882181c1f58f7104261ef2052c1cf04a609a429e8b1d12ed01b601b81cf00d901ee303803f009a00dc30481cf0d6a1a2c13c8a5700ce0c5436e806d9fca431c8aa8f8d21fe421c00c936480cf00fc07982112595013e01f85eb027500fe283804f00f60294056803f028a056c201403f814a01b4027850700ce2a2c01f8c2d017e064408440bf8bd24d0c064403f807e01ec30380ad009e019c545806d009a141c30486950dba02fc0848163061a06aa05fd22b009d00fe0278067151601b401f87c70da1019e28380a5009e057c084800701b2019c2b7817e80cf141c052804f02be042406c806700f602fa06cc04f007e030a064c037000e07842e19264815b02b417340c382222b9a056c04d0186013c052807b0a0e056c09a80ad0211031e01b93848187013c18380a50a0e001c1bb82e102b604d408485c3030a05fc02a83b281570a3c1098976814b01ec0278507014a154c08480ab0362051402183070ffa044c03340ab8aa618840b284bf00cd0296027803f014a219c36740a580f6013c01f85070156155c08481b1028a0c1c3fe8067014a1b3a055c04f007e141c055839b07460ea409581090ab21b3a055c3cd00da013c01f8507039e27d407d80c30156156456f81090dae06c406440c380f601b402686090c0e2ad4060c04d006e182430381b1035e08b2059c04d006e1824303868f0d16348c54f40ab8c0e18d4026807b07d601b4027803704f21af43d781231a4604d436e40a5809e00fc56f81110dad024e52b938480f7141c027854d021214a402785070a9a04242e580070b7e061425f817f068a1a9c01f81690dad01b6027804d006e141c003807b0a9a04242e585bf00da17940c2408d82ca058425f859280f7013c01f804d0a0e01ec04685590212019c0da806d153e2bf4545408d809a001c049808d03660342046c09306e60232049c04f011a0c1c9f28850811b) (ReplayFast.packedGroup 6 0x107404884e509ba2fc4358805108821fbc0f881d7028e494c03a8269042502460268039007e096c22b85eb006e02443a58092812300e401f841d0c0e18cc0f8804d04b6115c2f5803700a2051c03a808d8e96295a03ac04d04b600fc01c8457162201242f58037008e1a440d0838501021fe403a83212191020602689df015e237a03ac047004e013412d803f0072115c3b98b10808f013412d803f0072115c0638b108073096c02686090c0e00e4027868f008d013e01f81cf09c213945f880510622320a023cb110072096c024803f0bf217ac0268037039e011c26d84df00a2014c188821702c60e6c92f829f03761d3c590869114ae03c45a78f4705aa086a023c039007e00dc283860900ea013c02384e301de26ec2ec86ef06160e84096824d01b101d6003804d0c121104588803904b6012401f8c2d14ae01d427383ed082e10340f480c70726007413090af055a42da03ac25b009a01246168a57007e001c30484410c0e138c07783e70796034412682270425011e01c803f009e138c1e58046809f0134588825b006e1a4406386c504c63d2a01cc25b009200fc02680070c12073c10c804f011a01d404084e309b6110401c8691084a03c421e8b4f12ca25bc4b3800f086219cc7a38b71162100e601f808109b6138c12d804f00ea02340e78219009217e42f5804d0c1206ec616839914ae059417b80c111aa494c333895900720a3a040c25b009e01d404681cf0432012401f85f90bd6013404084df057a0594433839903761eba040c607009a0f9c12d804f00ea02340e782190092001c3048441079602040f48c2d0122036a03ac08d039e0864024803f0bf217ac00384e109ca137415e83cb02ca0e6425f81bb030a02b42748074811b073c10c8049007e17e402686090c0e1a3c35486af0d2a138427284dd185a0af41e5869102ca023406183a1049d013e12d803f009a1824303871301ba027c34784e109ba013a04fc049006e380c7268e85011e389a027c607009a0f9c024822f000e18240e7844107960d241218e431c5a39146fa801d00970fcc1564049807e01340e786070092027c27084e509ba0f9c1e5805116de013c3568219057a012c06480ed01ea258c46a8967015e37ec1f98df881eb03b401f809f09ca01242708051009a2dbc003860909ba11040e7804f0d5a086415e804b01920d2435483cb0c0e0f9c25188bf13de23844f680af25ad03b602580c9007e027c272804909c2073c028804f0d5a086415e804d16de14fc724404b809e013401f809f09ca2dbc02486850095032601f809f09ca012427081cf00a2013c3568219057a1aa4003804d0c12137422083cb0c0e0f9c47e895b133626646548aef117e0b92027c007009a182401f809f09ba11042728b6f0092138402883cb0c0e0f9c0e782790192013c15e80dd133a256c66b86b10d6e1e0c0a640dd84d2145a027c0c9009a00fc04f84e516de001c30484dd0882181c27083e704f20874027804900a20a9c9118305061612fc69286f5055629b44ef40c9807e027c27284e10092014401b8507019218a4153875d24460c2c35883a101b10326026803f013e13945b78279000e182426e844100921384028860707ce0af47018e6d1cee032424488e4814f032446a409f807e17e402681cf0c0e01ec02780a709c6137c1f383cb012603b452b809f01a203bc10c810719121afa04fc04d00f6013c0768a57096a029c04980070c1200fc26f84410c0e138c1f38037039e093406e809f01de22dc10c82f7073e02cc1138f8681db029c03d8049009a09e466f884f0279037601f80a70c120934024807b009e024c003804d09be110427183cb01ba26ec075c2f701cf25944ac8a1f0c0233c206ec03f014e1824126807b009e024c01b8507039e0a9410b83a1025a0c2c06cc7310da1024e026803f0c0e138c0e786330c5e0a94096821501d2024a068c03f09be18240e780ea8193013401c899d12b6201473684891ced00e602680af1212259c01c82611c99030613c804d000e073c060805104320bdc15e88d512ce169c0578e02818309e40268037000e073c060821905ee23544b385a7015e4e1458840c1800e0134304803f09b611041f684bd039e00cc4dd84670172043414f81d7042e19141d084bf060a093c4de870f00e60a540de86a0814f01ec02780a6817300fc0e783990736488c5ce8216809f00fc2f580370e9e0df402740a7809a01ec5b7809384f2295c01b910080db23ec46b803912b1013e0248037100604fa024c03f009a1824303804f00da056402484db09ba137c02980930d161a3c1bd8b688127029c0268007009e00fc02484df019617e430385070e22137426d81210bd6073c13c8691012608dc22d8253051e260c49d897712fe262c39f81e907e602e2049c03f0092137c027804d000e032c13c86910bf2181c283871109ba00dc049821c814f00fc02484db1b090126036803f0e36013c0368159014e001c02686090882055401f8037008e2ff4024840d018209e410e86910127024c3dc803e8183013401b80070c12181c345868f178a0dec1949217030a05f49298c80808f001c0268609088200fc30384e701d2011c040868b0d1e0dec39640818c0e18cc02680b303d2020450889ef12ce186c5948540810302cc3038633009a0f9c055808112c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab4358806f04a6106201ec021007e011c20e8067015e185401980490bf217ac25e804d000e137426f803d014603340658d370cda14bc03f8b5111c2239403c88e880ff008401f841d0c2a00cc25e804d13ee28445128079871a1d8c0bb403d807e1374010804700ce01343048607007a008401f8047083a137c02884dd00ce18540398039009217e42f5804d006e18240e78607134a2364347805506aa0e5c127897700f2247c1018993066a0234036c03911b2071454c8021006600fc2f584bd009a2d448ef869105de0da44ca40558c0e013401f84dd0c121a3c26f803911b226940108033009217ac01b81bb0e9e1a4452b8b50808f008401c8049007e17ac0268037000e18240e78607009e00ec26d84df00a2014c18882170736015414c8997019a1a3c0dd874f0d22295c7ab83211f1d00ee0238073004200e401f804d0c12073c303803b13362d6c03680f301d200f203dc7ff04f101b60398d2d039e094c0268037000e01fc45b8a0b00da032c0b5816d13ba281438385a480db34b401c899b009200fc2f5804d039e4b0413e828e808f01cc0108039009200fc2f5804d006e001c30481cf0c0e111c220804701a2094c273866316b610341a880cd0d1e0874127839b00aa497c0dd874f132e26543488a570ff20b547a34047888e00ec003804d0c1211040398021006600fc01b8667008e139c03f8417116e18044c7898311ae262c03680a3019617ec0b5816d0f3a25f44c4885d086d01b601c8977000e013430484470882012401f85eb199e4b0413840478c12111c333803b000e01342208021007200fc30384e301e603a41e5860112ee00f613c87ff04e900ee0398021009200fc2f580370a0e001c0e7864504a6075439888b7068e0e5c03f817d01d206ea010c049007e01340038609039e00ec02384e109ca137435686a90d5e11041e5807d013a008401e806d089e114484e905b0e2e443437f901900ba36a2036c03d004200fc02384e509ba00ec35786a900fa08ec4c0403d807e011c272800709ba00ec35786a900fa02740e786ad04321384304860700da238c4b28409007a05d2036c021007e011c272800709ba00ec35786a900fa02740e786ad043213841e5804d0c12110430383e7102225fc4ac8a430a6d008601f804709ca001c26e803b0d5e1aa403e809d009a182422081cf0d5a086427083cb0c0e0f9c010404780f600ea010c02112c625944ac814b0c022c741fa8eec804300e40248037039e175c03684a30672332c02e8047004211fc5378321210901b60e781fd106d011e41b80490bae00dc05d804705aa4bca023c03725e600e401b802d03ee2bd48b8403b807e17ac02680370a0e001c3048607008e024401d80810c664fec27184db0882024c13c80852572032c0d98d370fce0e8c92986670e620754321814b00da18047818ccb0cdd024e003804d0c1200fc023803b0c0e020431984db0882138c04880af007217ac01b895b019a201410e808d013d020601d80470122185401f85e10102138c061408180722694024803f0bd6013401b80070172236406681bb0e9e24f43488a570bea26aa01dc047012202bc01c803f009a001c30481cf0d2e138427284dd0d621adc03783cb08822674066803b043a027c3b3807d029a494c4bb81f1014a0a3a03ec007039e1e0a023c039007e01340038609039e181c10c804709c2139426e83e707961104037899d11b2256c4cc80cd007a22fc055406f807e1394026800704f2330c0d980ca808f073c10c8039009200fc2fc85eb009a00dc003804700de0bdc2d388d512ce25bc13c80852572028c06581b312c225d469b87e706ba0ea492f895902ca257c65f832f11f2259417984db040a0af40718e5c80df073c10c8039007e17ac0268037000e01bc2d392b90cdd01be02381cf0432012401f85f9009a109403a8d370752059403784db057a191c37c86be80df013403a82791a6e343c01f85eb006e4ae448c83a3010a141c0038609039e181c22092530cce01bc3988d0d03aa190c665807d046610a44724075809201340038cc114ad01be003804d0c12110401c803f0bd600dc28392530cce053469b808525720e8c48c873100dd011e0e78219007200fc2f5804d006e001c30484e309be11041e580b30f6e0394068824d008e295c337891919be02140be88b700df07540bd8642808f00fc30481cf043200e42718007009a137c22080b301ca034412683cb01d500e601f85eb009a001c30481cf04b600e461e85050f6e0334072806f14ae138c26f80e901a20f2c126804700ea08640734075807200fc003825b009a033461e85eb0f6e14140494047807200fc003825b009a033407484e30a0a30f42f587b714ae181c0f8884c8073096c024803f0bd6013401b803908ae2c4403a8091015a027c0578047072602fc27180a70d2207d41c290c90642020205fc091009200fc2f5804d017e030c34880b90375030e01f860709ca0a94317812d244502fe01f86070c66139415e40a7809200fc2f5804d000e182427184db0d2211040dd80b9014d011e0568046815f00fc02686071b4102b601c804d04b600fc22b85eb006e02341348075009a096c01f803908ae001c30484e109ba11041e580be8123012401f85f902ca219c1888b2c80eb013412d803f0072115c0038609039e) (ReplayFast.packedGroup 6 0x4ac07b80650262183c3618037051e4c1c78c41319d22101c78a412b809e049e130806101e700a453782b1082903ae3618ea881d314ac912404f809e03ac046800f0032005407440eb802a0074066c08d1db103260468ef0809f090402780c9019a3d447aa8f5303ee019411a81d90fae2f84420927d249214247a640cd8052033402780c90482439c93e84f521e203ac5f08a590a124342076c48d0aba473a064c04f01923d4c93e84f5244a14642bc8131095a1cbc7a78c011e99036e31d920f277a111c34b8a548193032402780db005209841ff8b8b04561f8c3ef884122d61e1418c8d4f043e483a06dd2250a3215e406d84ad0e5601e461090dd0e8e1d146338c43088e088a06dc64501e643ca064c04f04823d4406d90e6809f128409b812b0482013c1e88c0d01923d5c7aa8263046a193c0768447089637dc3f78f4c819300c430a826101921bec87c92250a32049c44e404f826e04ac0278f571e9e3d54307806504c608d420887f70fe246946058df70b3222cc7a6404f825604dc1208139009e018c09d92fb046a1fc43bd91a5181604f43158e52827b4bec3fb860f00c631d40468481116617cc76c413b81e643e209cd0df181a17cc0468eda826f128409ac579244a04c66a78859184104b634b8d8c8257090491285191ea200a437d82610256436c09690e925f61fcc8b683dd09423072096d0db1ea21854322809321d6303409383dc82571d0420790e9201a43b4092c125277104a60c38630824f20b48f4916b111a123c37b83651b1a2a2433d835d04621fec4078322824b459497d4123891a49b208ecf51048203da070c4a10a123d9204bc0310162192c0708093012d046e00781f5004601f208cc52b1575045e78f86c31e49044e3618f508223479c32f8aba821b20bc96f404f8c1e013a083d01f01264072081c52b0ac103ce24680f281d7098401487e30fee03aa07ed0eb0d86450a07dce570d8639e207cc63f0c22020207bc6c31ef503ce131802900c24c0407993a30b061da499c804904620d8444981f3237e363421d8a8881eb08ec5da40f380c200a41308a8c81e3018453840ef9d72004c7d240ed83ea310460540eb971619e4878405787da015a074cde5038e3a82073c6691e01039627a8c0081c712bc62d40e1a67a3d5a06ec1f70ea5036e0fb80d081b31b0c81340d18052160a066c1f70b05032e16b847880f70054119807b03b9032611a9300818f15748b440c38a12344205ed1e7017a2aea060c05f014902fe2238432817b14642ae918c817708d495140b981320132059cbdb07b213d441684f1107e336a058c487015f2e242b691ce815b15b417540ab804e192a053c00f03fe007c8be40a59ae64c92003c00714cd028e0039236813f001c412409d800e30ba04dc00723c9024e0038dd88123001c92d408d800e4912042c00722e9002600380088103001c305407f83ee01f68e3917d0fc607b203dd1b3235d013e284874303390136026804e80f3001c9524075972a1f7a037c3fb004635da023c52b008d01b6226916080cf01943254055841e31d42459159082602f49ff405189ea49c2027c637230614cc14183ea809b149c29085090ebe1d0c0844049805246b2023c24722d100fe5f5856106ea0b8c15f8bd2807b458c2438b9280770fcc34d4039800e147201bc00723f900860589408800f001c01b8021007e00f426d84df00a6137401d8039009217ac02686090c0e011c1cd82990376269434788d900ea1a449254047807e17ac01e85f9009e0994023802109b6137c02880530622137401c804d0c12073c10b8101049e18545428355103e199413c86c9134a01d44c9833500d9013e0238037004200fc01e84db09be014402485f900a60c440b1803b039e053c9748b20806f008401f803d09b6137c02984dd007200dc2838645000e011c398804f05320a7c9e8404f8a0e191401b8007008e1cc4010803f007a136c26f805100a60c4426e8039009a18240e786070202094403d93d0808f008401f803d09b6137c02880530622073c1cb83a3178a085c30a8054800f008401f803d09b6137c0298607009a13742f58037000e182406680cb100e30ca01ec0370c12011c303804d007a1a3c345837b007e17ac3a6403d808e00ec010803f009a00dc28380070c1200f413c80e901960de469b87e707460274333873105a100f60278047007600840198039009200fc2fc84bd009a001c4d2806711b2033454c80e10312227c01e806f0136065403a80c10d42058c32283a900f901d601c89a515322364026899d007600fc2f584bd006e295c03a8513127a1a444cb85b917a901be033803d007600e446c803f097a00840198047134a2a640708189113e17ac02680370c12073c12986450cc637541a88a57049e0e6c3a7403d807e0084023804d09ce105c00380cd0072266c30484410076012404e86670079019e0268039133a011c4d2804f000e1824220803b0042012401f860709c603bc07480d1049a0f9c530814f0d3202aa027c047000e013430484410076008401c8049007e10743f784e701de03a4068824d029e09e44bb88111335011e003804d0c12110401d80210072012401f81cf09c213945f8804f0d5a1ac403783cb03ae14144cd809d007b25dc408814e807700e401f81cf00e6011c01e803b09ca)) (q (ReplayFast.packedGroup 6 0x15406980470092018c03f80e9206a123413580db04564c02063c6c3018e0154069804700521ae42b2889101d24044246826b0dca19ea063c19100a90126069804700aa10b4063814b021e012203cd0ff00f2404a024c06300521de40a788430092048c818844b2041043e069805700aa018c01486b90fc6053c994819321ad031e069804700aa10b40a5810f01d2018c01480c68297460c2848161079a49fc26d83e31925043e069805505be00a4361818681a7011c53f8056818f1b0c804864b201d01e6063826b005216441f0883d03421f7459191bc809300a4031876d23d2012408782cd034246f2023c079008e01548b4855d00c600a43bc88430b224402021c52b0082000e2798043000501e6069818b26d9011e30880d3029618440698055005201e405c80470d7205cc3f193c5204105ce03180290d72192c3f193c52061049661b93e481a70154069812500c600a43bc819505be43fc881826b02e506560318055009244020c9c06300521de442186b90fc6064c65782df21fe2eb49cf92a0832700a4031864b076e061c16f90fa824b0484031819500a903b69808c4701a1034e02a80d301da00a405c812521ad03b65c180b98c2202e2069c05501da06441db806300aa00a4308866d01a5064601481258d721f8c9dc40ed80aa00a4308806300ae1fb432586c3011e454a02bc05500ae013c0768f2b00aa015c02780ed269d043e0318029091a4d82076c055021e015c0278063005204940c88ff7210e03b48b44191809e03a43618fec824b01540878057009e018c092805500ae043c16f8063009e01243619052824b41540c99086821f03e402b407f84c22e6a02bc07f1eb6049403f80550322181430790f726e2015401481f72202123413592a12466465c66e87e30d2e043c115884100ad06460318029008e4db4880826b0322440c3bc81728323018c0bac2df0091049603f93710c2201e4031807f00aa04940ba90fa824b184402380790d82405409290fc82eb05d497d80c30fee22cc86b407fa5c201540c88063005201fc97741918322183c0af419582ba4e240c9c26b17350646023818b831601520c6cff7011e42220c5c58b02b902d622580b4830f018c02490f90c9643520bad0551cbe43ec11a81f50ede4bea0b9c48d1086224c3848590828711ac1e440438bee050c27f83e50085034e069864b21ad053e890864b22a1052e023936c80af015c333410fa1fa1b0487d40d3a1fe01e487d409789ea118a02ac0ab02b6025c02a40a78d86429204bc02701d24e6a02ac15b00c601543bc8843012e029c8458a7f2306015c84a40a780aa056c04b80630ef2210c53f86c3214a029c863409782b6015404b80630c961de44218a7f0d86431c8628123175a111c76a824b241d02d65d083c0814f460c02bc44702450156055935900aa015c0b980a721160134061814b1c8234fc2ae863707c63612053c0630d8642940618e4f0bee067c053405780ae02ae99f8f3a80af4d640ad8057012e03a40a7409780c61ae43258891212612b404b90950d2e12346c640578156056c02a92250a56015c013939a80af2dd403186b90c961de43b887d7104e1ea436190c51f7249f425682b9261613d404b80a703e22f640878d0900ae393a055c05502e50226361936a80ab02ac02a8089016a02640b240b581a602d42078ff881a702ac02a84fd00ca192c055805509fa01943bc8893016a3cec84c90972126034c0ef909481a702ac30787ec816b02ac02a81590113022404c87410942144405a8ffb1e7a42840f490a300c61ae49938475091a22444218dd0816b02ac02a80890a2212843a080650ef21db4325884323d240047a290c304d211d42468123175a02d411584471da2034c929405580aa0022055c15b013202243a080ab24fa13d40a7908b1aaa424a055c15b01124e6c032815b0e8202640ba9043207a02ac794417582b61d0425086c3218a3d240ba90c683070cfc2c7406f802201ba062c017018905fe284875e82fb167c34e417b803a4c4a010c5b9004105e619c871682ef18ec9de404f83a2013a0bac061265505ce848816f8d8642fa0b6c6c121ad05ae9a78f2a82d33e243608f8a82cf430436090be82cb429c36090a482c7418464c906282c30534026415f8d8a1b0c8a7415d8d8a1b0c81c415ba6d6056636286c32195055e36290c082ab3b9c3608ee482a739843608e5e82a3435c36090d8829f3cec0138ff8829b326c680852708fa460a0a5c611212905264438bee80fb07dc03e414596fa489209fc44d264104f60428f008277403407490da8273021476f4131802a01743c940bf890202fa095c01d00323f3a086c6c31ccd013e048804e80fb019403e40f7a61a4352070c85b1f8103260188487021a07aa04bc63b24fa1cac27a86930cc501ee3bc8843089a4fc49238c5a809f1cbc01b8015003a013c36180c8806f1cbc0278241025603dc0328037006201ec93e8b751e26131405880e11ec101ee01b8241009e04ac07b86c300f6489493e851909ea30047c1407b80ca025a01bc12b006e4b9402740378482013c09580f7006e00b4973808d02722dd40328233089a1b0c78c82b9026201ec3088f8c827303a474440378482013c09580f7006e2dd403286c31e3213147c14037811a2dd401b4131a66a1fd201bc241009e) (q (ReplayFast.packedGroup 6 0x5b60079351001e412a0b2c3f5004a05720b1c6c5225905860178015263105365f78b3124e5051600a80191d49007e228805d1aed002e00f800a82070fcc1ed40c18896030201ec5770761002e02d800a801f003c8299387001f05340488165028a0f440b0842d04fe121c287800f04d200f40b1827905ce2ee4292903b0a3e415201ec2690af213cc28c869f113a00f418c882d0e661c7c92b8102801f051403280b1017a003a0b2c50f02c20244090814d02ca05ac0b1c26900561bec0328487244a146434f918d0e2a458c01e835d0892058a0b2c6fb00ca121c796802b04d215e427985190d3e463438a9163007a0d742bf8163905a1e9c97e414d8122053401592e2829b143c0b084870122058c03280d5017a006c6ce8fad064205320b1d04920ca3cb4190816280a313cc02884f082c3027c9ab415da44a49f4028c51900a1053e9779370829b3eac787848f1931052e01592fe828b00ac0178f1a81ab0194058400b801603543ca4143889e004c2f1413b80ba049400591c88227002c089412580ba4c7208fc05d0026047a091c26322b9047e8e4928a823b021475c411984824dc208bc7892389044e01283f91161043e228826104760a04638861b165502a6054879122bd03ce13080f282130ac453741038c76417a07cc6990b0103ae00e80171d65035e88b8bd11ccd034e8e893a08173005c0098fbc80f7005c03d40998d86431a044c017092501361538b86806f081c0f140038122000c01b857722d1011e3608ee6806f000c68c800300e20eb425285770a42149c5cb85a10212125426d83e6800700dc0018f7b006e000c0894037806e000c04480eb006f03e40a58037009a026201bc003009a0f440a2803714fe01340238029006e000c41980b900c2476a05cd11121da450c7f0806100364d9a026c0eb009a000c069800307a202e4361813a817302e4023803700061b0c875826b005201848ed8fc1003605d205cc0030d86433a04cc0030113451436290ec808f011c087404d94fe00de01b804d01ae090404c404d809a000c83b8003022e01360448037009e013406b809988c2117c04c8102809b00dc05c8037029a022401b804f009a14249fe817f0a42149c1f1810902860c3a08bc6c32099022601b8089022e0f7c5d38272822f0224087c0032171022601b804707be2e9c04441038a123614202830e81d7000c06940478006011a069c6c10d8643ba065d065002e3b1201bc003006e069406590ed019600dc0d28003209a423c02780d2819700dc0658003034a4d52065c037019600dc00181a52681032e362804f034a032a069c6c121dd032e00180ca806f027c01b8003019b4e0436280cb8d86451201bc24100060234066811d006e41d482690771d76032c81f40378006033401b9396819b4c8c775801520b5011e361908e801b3edc00d90a2800f001c00680131bc9001e707800b1d41000e00180f90006001c216814a800f001c02380d3019a006c00b808d1d4103360698047000e3ef400980cc81a7011c003808d01a6006c00b80ea81a7001c023808d0d86031e77880131fad01e67d880131d9101d603a801d260901d69819062808f2dd40014043a07a0054764403f97e6390c0068fb08007000c971400f801e3cb400c8f12801f007400d8f0e8007000c45c8007001e000c021804700ea01e429580c71db2004c01f8fbc818f01d45c180798036005c45c807881871b047e54079818601e475040c380f23aac3358ea880f314ac081812517d501d60b288b9002e01e43628ed6808f000c00388b900ea1b040634041808e390c0058ec88007001c0078003008204640469315071605ec7514003801e14ac0018007011a05e2007c00f25c5022e087800880ff31247fd400f811a003c0458007018601fc3608ee7002e436203fd0d7002e3b9203ccec70026005c7d787e12115003e0458007001e3984005800d00223b9c7e5807921b1003e007842d01a601fc04580070d82435c0088e5e81a7022c00386c11cbe002c772408b801e001c06986c5022e1b0c06191250036022c9b941178d8a001c36180c31e1a005c892410f8a1a479c1648171023d034e0078007085a1b14069810f00ff04cc03f410f81d200445c140d381a603a63618e8681a7031c005800d0bee3aaa063c0c71cd2005c6f740c780160044779407f817201fa03ac0751cce005c6f640758016004477840478022011a02bd0a5002e3b52023c0171bc5003e003804702ba3fb400e800f0032402470f87e11f2d011e003804702b6015c063905320ae4154246826b00ea34ca063c057003a003c06390d901863982063c00f00ae031c36080c31cbd031e00e816c80af015c97740798a162a1c96c92d109dd015e00a80558d8a1b0c0468f0c808f02e40238b8302a1011e0238007003a005c02a808d1d69015600e86c30319011e003804702a200749b840479706001c00e8017011a3aca003c07901d2011c003811680931f8c3fb9390800f015401680470092001c0638f591eae019416f877504c607ba024c05700f20154016842d01a601940a5804881a701540238057018f1b0c9b48f8c80af015c53f807880ff460c284814d02fa49fc9bc84eb24720c3a03cc0471eb6011c9704049808e3d343258f54808f011c39780c700aa034c02b804921ae064c03c4049818e) (ReplayFast.packedGroup 6 0x7940cf81e704120b12067c09b0c7e1cac93e824b18221994280867f03023082026c63b0e562eac8e0824b009a1992056c1951f1d02960cd9036808f0984023406d891220c442180ad1139011e24480fe8067023402280a5008e128409a80330a1e433405280470942438486f8edb000e098c6e5820f00da0a0415083ed00a50296019818d02e5011e02280330a1e3b6c86d90cd02e243940038129008e49f427a80890aba30846a78371006f07349bd8036808f00cc28790cd21b63b6c02f8091021d00ce0228033008e43ac28790cf1dba00c40c140478a1e00cc023818b000e433c76e803101c643a493e80a509ea439c91a80ce81c700c422884a12642439a023c0cd0067011401980ed0116143c0248031008e017c22680e30116143c0248033008e00cc02f80ed089a06ac88040478062045c7714033806603b4287804681ff072c6238d1c808f022c0248031008e01ee02f803100f5011e0498ee51dbe0fcc0ae804681db143c045804901da0432019c0450a1e022c024803301da02447aa40338a1e47ec09d808b0092001c019805f1ae6210c21a8031238e1fdc44480ff021104ee045804900623b640c5864b1dc104a610582c0812b106c1078dcb0fde0254029411f88aa4d7a08bc065271d04360488f4c821308ec98080311ae6001408f924311121e2c12f88c50ca2020c574833f0bf60c8c406879e8203113c0a640238062008c70940f38e0a049206bc0132599031e02e8ef4806f04040e680368173083c9e38dca80df04040f28036809302e4750801b1db10116001850f0d86022c0228049021a04a406340498d8a1b0c02482411e190126024824100ba03cc01886c50d863e4489280d7028a29dc037914e81af03cc362810901223e3a024c6c501ae01741208048808b1b0c0458045022e031c045812980363aa208bc08b021b005c06340f581ea3a9400d8ee881eb005c0098fcc80db083c5b98dca808b011407986c30122035c01892e11ef63a640368f6681af024407992e680db12bc036407780ee083c6e591a30836351412a86cb054502961078129234501be2239320809301840488e9a808b02440b6400780de001c022850f1ca50116003806f0a1e0432003c04500de143c00380032199001e045800700463b6402e91c71f7a501c02490d502a2435c250849b21a10116287800301162f9403780a5008a09043628ef300ba035a022c08b17ca1b0c011866d170644247eb8ef10282501c88b8117008902960458be5004601bc0d791c70fee1f8c002878b0ef2222442186c50d86029406b819902a603d40848d8b1faa446c887823b0276047c158831f063609745e8814682a7008c0d7863b02a6184c04041999dd20424777415381162f948e380490281035e36291230212442a052cbe5004606bc8e387e30d8a1b0c0cc80a50942447477880d7056204ea052c023035e471c3f180050f161de44449113223e02947798fd91b2a364422788c5047604ec08f815301060ccc64b831f04ba499a0cccbe5004606bc8e387e30d86024c77880d705aa01120c5c0652661051e0a38153859e07e48d84147889e2284041848323be194c3ab9267192d051632081138c1a22a2052d1051dd22d2409d4045804601748e387e3000a1e1c88b902101ae44240fd811307f20b3428c80a5008905062509120814b051c0a0406f814a01bc0a280031ca9051636180031cdd01be0a280a502a6000c1208edb21b60174226806f21ba062c25090e082a7000c0a280a504821b0c77c86c322560174011807a828b0294091c0e901f7000c0b940e980060632052c14517f205140458bf3024603a402e80fb1cae113401880a5264239742508e5881f72fcc361805d0062042407d8e83089a12849908e7e821300c48e387e30211048e12080e982a61b14074410984c604240914145833205140aa86c50d863c320ccc08b17e601741fa8031033222c441383c2812f11349f88097077d06be032805d1dd5043e86e8edb1e9e043c86f401f802e007a0d6cbe1108206920d5c03104ae01220d4c05f00f5069e032801725161dec315413982723d4a0d2c017089a2e449f8419f83ca078a07ad105220e03d4774419980ba005c6b9418b804600449c74183802e01749c74165806200b479040e580ba03920a2c01102c9034e1db80d28113017c04440eb8eae060a065c1790195010e075804281df0514077416d80c2062a0b5c00f20d903fe02e8af881cb08ec52e407580ea05aa051d28b23ba195203ac50f000605b4001935300ea053c12093570c7e028c07286c320c6420c01d907e81cb4124827803b20a101d60a7809326b209049ab848904c2018407280f30d86066407f807481cb4154824904f07e62e945ba927d0dce3674072419d80063fc20cdd033012640ba0a5c061029502ce1f980b2833304449ad4103904e20c40814197891e11c201ec0710c7a00f202dc05b029506567c280931f15041e083901a83272f049498654816b12241fa80b483231b147c5418d8d8a1b0c89e418b80ca3a4a096c77b06c903e622880f881b718ec246826900c2036c11583650e761fcc223888b025a4eca07cc06104d203e20c3c01d002a3ba20bfc6c5205105f60b08efc82f3007400a8ef282c301740b040bba38e02ea0bac6c32271036600180d882e743940b8c6c121c5)))) (q (q (ReplayFast.packedGroup 6 0x12c7fa9003009e205a03fc01d024d012e36286c30026090481c4027804e012c00380c28097009c0618027033a000c02540278cda009c04580070a1e01fa045c00f003a006404580a900fd009e01386c50d86019c052809a815b4e5c60f815a814b0274815409b81fe3c9a033c061005609a4064848f0ed203c4449811f0cf5009e04080d9085a019c01380b301b200c4027801d00fa02ec06a86c50149009e0338003004e312406c842d01aa004c801406781b210b404d8067015a02ce009800e815b036401880650032131405d850f0276041a04dc09b1ff602a62fb8f948137022c7f785f71f25022e02786c501c1019e2878ffa809b000c2fb90588003058c0004043a68e424a01dc0c900d9000604680430116001c28780030252159c04880ab009a034c00090ad21763f4c244802b0165000601d80030002038c31580a9034d00ee2878003007603d4033403b891200ec7da81431d9d0136001909b1f623b2485092f90912050a022d08d1c8202d4849404380660462009c04d00860554045800700ca143c022801321163ebc084801b21261de404981032121004e021850f0026001c0534013808601340aa800700260562022c003004d004e04580070a1e000c91285790c7e49f404d85010a5e1d1438f8327015a004c5f9801b008a3a7a056d2250a3231546d280fe80870134001804326a6010c00180ad009e00cc5ba908d02263eca056c1230087143c001811d004e02b400e8043019e013c36280cb811a032a013c091004d02b608e850f015a033c09c8033170504e603291c70fae143c09c804f16ea42846258fb0827302ec095c6c5223d02ee03280ba819f00f484540ad80ca1de433681a900ce040c09580cf094202b401e9092815b056c09386c5015a021478340cfa1e242ec36180ce825706a4049806d02721b0c09e404d800604a49cb803d028e143c0949397007a0594362812b009a2dd4046817d20f104ae82d804f2225013601e850f0d8a0134027812b024e05847be80851df90136018807520f20134250857920e20fcc0284165a72e4d8c01e4163800e0576250815a82ab001c0444027804e0594055413f80061b1409f4153a13612dc7ae4151809e054209ec13d1f0505462878b82829b07dc1f9861f184e20a443f92a917c2146491f8bd8828f419c0278162828b0904074414180063d3a09fc04f024e3dca057c489015d04ee01880b0826f023476740638056018c325407d80fa00f201bc0370705038e35980e2826b005c3a44133a6ce00f2014d3690079009e0148026824f049c01e408f811e00f2094c007272d045e134802b090e0e9c68e83bb017d033e362804f229d022600181168103001c9cd404b809e05fa021c08d008500ce09b80030a1e09040408117272e00cc845804b2076033c0948ec68097090400e80910095020604880ec806715e4019927d244a14040404033821e143c044856702662dd40098579026a49f46a780330632390c0129243045605dc90784dd247904d60998089272e043c094c44d244a2eac28c8c430251004e00980171f6104ce0449397021e143c37d8ec917563174912851900363154094cda5015502261929397023a022428780a6811349f427a844d17860224411855d22d6353c18c8658823b024403a40cfa4fa48942a38579010318ec39580811a9e30842e4885904ca033a08cc00702b5045e85886c321190456361803c821f000c0874113803242b43628c4b216646dc0898241272d044e85680650e5e18ac84d410f8d8642c205ac011016900de01b90a9091a42ba01bc48f091242da019c0370065043607f92e28213006c03341018d3208ec2288017265d03fe05580ed800e013c03a40e39d9600ac746404ba122423c846804b1e7503867ce85f72045033e30293be808f007402340c980562e62063c6c50079030e0018ffc817f018467340278056009c7fe405f80be08f4080403d800600f2037c0851e29011e03a8017023900f601e8047009e05ca023c03d000e412a01ec08d00de00c4023801d017e030c06380710aee00f41d884f10c8213d402e801d076e11fc08a8c5a818f3a3c01e87cd2601030e0378047013a02fa060c18f09f502fe027803102aa013c0d480cc80df01bc03dc007010a01d2037c0070232011c0038eb500f64132026c08502f5012603280c6808f143c0039049009e0542022c12903ca4dec037403798420dc46a74033825200da011c6c121c9001e04f8033000e022c0704007800601140238007049647040118bab0c4a05da011c08b0066011c02280930046001c1258dcb238207c409986c51fba3f647f380c91c31008e0458033008e001c12580451b96008c07191c103e204cc7df8fbd1c1e019406483f51f8e166c05f881e808b01140038047009a00cc0459372808b022c0198007008e01347e5808b00664dba003c003008a022c0198fbf1d42011c003804900ee372c7de822b089a168c7e386390225012604580331f7e00c4750805f1f86012409f8fbc8093022c0198fc90d821cbc7e54047811600cc070808d008a00cc0458fc50a1e0124001808b00663efc7de844b010a011c7884049811600cc2878fbd009203040018fbe8183022c7508fc51f92022c01880cf1f8603047e384a10185033e02f844b264100ce0018032809b033c02640e3841a) (ReplayFast.packedGroup 6 0x11440808bef09ea221c27881ad0aee436a009c0110006063400886c30026002c0018c1f002e44cc8849137225602142258ef9047606b40a44019809e41ba009c011002603fc00b86c304d2018400580032266442489b80f90d323be4035912b08964cb200bc011000605d2009c0e90023004c007850f000e004456240138026004400580170a1e427c850819701560214764805f0159005e008800b007a024428786c5009e447c88c80dd1ed1004e28780f70023006401c80130022003c11a801d0036005c00f81570062024498080bb1ee9007e027816e8023005c0088007026d006e00b803d2121006600b801101cd005e00b80130022006401e8ec68033006476980070122003c03f8e968033006419240178072005a00cc007029a003a00bc085021a0fcc009869b01fa09a423740138026001c00640138016003c00e8013008607dc027800b007a024406881908027002c85d8091024e3dfa008c013002200140059092802700f4008c005002e1b1400883f3000a002c00b80730026090404880ff02da1c6402c4013800a002c9a440118016004c8a592250a320042009c00b0012451a008c00b0cda016c00480911efd0016228801700ba08ec00880130e3a020c1f783f30f1e1fdc443928b024a195432883330b0e0a2400286a3112e08fc3828724800b161c39087f7251604941ac833309ea08ec02e866d235e039439288b509de202c191800526f1004e00884f500ba114400b81c10b12004c0c980a30caa220c443888910de222c3c78be10ef6457c58c83c1024a0a1c1f883ef06620d6400c810b020a035c2178a51238e35cc06f83d507ae1e743d081890f022fdc400880b24361fa40d1826f040213c42ae801b0cee1d5438583950bce0c8c39c82b10dd60c0200dc75b0ce220242f340138b1208ec02e8451002e004c3be8c9709ee22f421c878100360f04062801f104600ac3c685fb22bd006e64b88bd0fb21e0445a885d17ee017422884390476005c1f783f301d6006c09a915f0f1a1e3c3c5876d0fee221c41d802b005e0f541eb81250ca222841ac91bb0ac6068c3388818803708ec02e801b0fee1fc452888810bf6194200dc23b00ba4a2c143803501be471c1b2888718621942009c23b08a2005c00d915f00261944444877b01e5006e3c787f701e5004e19f87570b12070402e8451002e0a54268801317820f041f88705024a1fcc3fb916b0ef6222c00c80d70eda29441ea83d701be102c3ce87810e061bf45fb85e70cf616f413381a2803316240604013904645ac0794011847601742288017078a4cbc41188270f1a45ac437915f0106049432a829509a21c1464b88bd0f02032421c80de801b010c005c00d0016000c871803300450036005803301d1002e005803302b6001c0a7400b801a00f4008800d0062143c00986c3055e024c98d800a80271b0c01882850126002e36280310066453c8928f0d003a004c234800a80231b14006850f002200c401981310122004c0468ef2802700c4019801d024e01f404f8f7c8023002404880330d8a446403f8f84801b00cc0ad400b809e057c03e80cc801300240028007001e0074093804f2712043436186c5000a001c007804f0012007401880d5013a4512002c09f000a00ac0054005802200140078009272e00340098519003202ac042801b0eda0354458878d1c9a3b4c1f68dcb041e1134029822b24e9006e1db86c300ad0066621844b0d86056c02180db218d004e002800f272e003404880ab015e02ac002800f00120edc00d8abb007e3edc6e5822b022d0046002800f001a0024001802500220fd43bc8843104e49ec458851900264e5c01b80d5012e0214769401380120fd40128011000a003c00688b10a322e9c0ad40058012026400e80050242012c005c091015500262878091001602ac0158009001e07a423f8012801700240a8800e80130014003800b001200640428077014d00666e5822b041e001c04380ab012a00ac85180bf074e01e41f680b88017001c005800d80c20194055809d0251002e28780071c860094851800d015607a4247800b00270234764400d800e02140568041016100160028145004e001400680190a1e001c2bb801300e2090401682d502361b1427884f309ea1464065877917362dc45c4812f11624e4c41381f7090213042a18021087e1f2422388351786100200cc0050482017402a401380ea0284007400d800a09040ad4005800a043c0028027001a004c00c8085027d006602782d5000e000c0238019010a00a42fb806f011e3f72014c0031692054a009c07b001b009c00280030092003409986c5000e000c014804f002605aa014c003002644ea006c0070006011c07785f7030e0132002c005004e001c2878013001e1b140068085009e004c013803b024e00a47be403b809e143c00380ca8053013c09380291f1d00363628007001e013c017817902c23bf406a8f0a800b4e5c0328027005e143c009800d000a1db4058803b104220fc85180ab010a0694769400d805e143c9cb8065001a428c05e848700f2021405581e900da1e6c3bd80b700ce1bda006c02f272e019400b801b001a02f42438e9f010a02ac03682690f361dec11480b700cf01a40ad8319034215e40c2400d802e143c0068ed302220214086404b8d86019a013c081004e)) (q (ReplayFast.packedGroup 3 0x2400c801b000642540079397015a01ac5d380ab1d8e146400a814a801f000c00c8011002600240059093046a425400b800f0155005e096806c8007006c00f80ff0026006400880090016424c001850f00d6005a00fc01300320044004800b2126003e287908b000a021476340038026003c00c80110012002c0019095272e09a4036850f0ef6422c1128c950089006e0ad80198022004c004803c802f3b1c002908a8027000c044803d000e1b0c00c818c8023143c00880030026005c86690dd0006438400590df0d3202140a0806104d203ec03590db181a30aa00bc0130022002c00190df219a3b6c87090dd0476) (q (ReplayFast.packedGroup 2 0x5a42878091000603b4000800b007a049c00e812a800700140ae8002800b00142878ac4800b000404880ab003a0224015800507e601440068063272e15d40ad40058112000400e80910156002c85d800500c63b3c9cb806b02cd00060488075000e000433e93968003024403a8003085a0002001c0110026) (ReplayFast.packedGroup 1 0x6001400080c7046a0244076850f000e0454980801d2249001e048810c800b0244005800301da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36116 : (runProg 6 (evenMask 217) (s36116,get4 s36116 0) p36116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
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
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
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
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h66 h67 h77 h83 h85 h89 h105 h114 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u105 (R u77 (R u65 Z450 65) 77) 105)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s36116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R Z7327 u83 83),(R u1 Z3 1)⟩,⟨Z1012,Z4594,Z1012,Z1012⟩,⟨Z1844,Z5749,Z1844,Z1844⟩,⟨(R u112 Z2485 112),Z6743,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z270,Z3810,Z7557,Z270⟩,⟨Z1201,Z4825,Z1201,Z1201⟩,⟨Z1977,(R Z6024 u123 123),Z1977,Z1977⟩,⟨Z2819,Z6873,Z2819,Z2819⟩⟩,⟨⟨Z470,Z4074,(R Z7729 u89 89),Z470⟩,⟨Z1437,Z5070,Z1437,Z1437⟩,⟨(R u122 (R u105 Z2165 105) 122),Z6212,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨Z3109,(R Z7025 u123 123),Z3109,Z3109⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4334,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1627 32),Z5404,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2351 48),Z6538,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3335,Z7159,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R Z7360 u123 123),(R u1 Z90 1)⟩,⟨(R u21 Z1044 21),Z4670,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1865,Z5788,Z1865,Z1865⟩,⟨(R (R Z2652 u50 50) u51 51),Z6770,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z299 u66 66),Z3854,(R Z7592 u83 83),(R Z299 u66 66)⟩,⟨(R u96 Z1241 96),Z4912,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2014,(R Z6060 u89 89),Z2014,Z2014⟩,⟨Z2864,(R Z6906 u89 89),Z2864,Z2864⟩⟩,⟨⟨Z512,Z4138,(R Z7764 u123 123),Z512⟩,⟨(R u21 Z1484 21),Z5163,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u105 Z2217 105),(R Z6350 u83 83),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3158,Z7059,Z3158,Z3158⟩⟩,⟨⟨Z724,Z4398,Z724,Z724⟩,⟨(R u96 Z1648 96),Z5471,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),Z6580,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3394,(R Z7204 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z162,Z3668,(R Z7495 u83 83),Z162⟩,⟨Z1133,Z4736,Z1133,Z1133⟩,⟨(R Z1920 u97 97),Z5857,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2719 113),(R (R Z6807 u83 83) u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z335,Z3879,(R Z7622 u83 83),Z335⟩,⟨(R u122 Z1348 122),Z4936,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2035 48),Z6102,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 (R u49 Z2904 49) 57),Z6955,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4206,Z7808,(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1546 96),Z5213,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),Z6400,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3235,(R Z7099 u83 83),Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4462,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5558,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R Z6624 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,(R Z7240 u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3739,Z7527,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1160 21),Z4773,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1956,Z5964,Z1956,Z1956⟩,⟨Z2780,(R Z6838 u89 89),Z2780,Z2780⟩⟩,⟨⟨Z379,Z4010,(R Z7701 u89 89),Z379⟩,⟨(R (R Z1407 u83 83) u89 89),Z5030,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 Z2073 112),Z6152,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3009,(R Z6987 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z613,Z4270,Z613,Z613⟩,⟨(R u32 Z1578 32),Z5261,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2319 u13 13),(R Z6445 u83 83),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7131,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z931 u114 114),Z4526,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1797,Z5662,Z1797,Z1797⟩,⟨(R u48 Z2465 48),Z6717,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3503,(R Z7270 u123 123),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z3583,(R Z7343 u89 89),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨Z1028,Z4610,Z1028,Z1028⟩,⟨Z1848,Z5759,Z1848,Z1848⟩,⟨(R u113 Z2517 113),Z6748,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z277,Z3817,(R Z7566 u123 123),Z277⟩,⟨(R u32 Z1210 32),Z4865,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1990,Z6034,Z1990,Z1990⟩,⟨Z2833,Z6885,Z2833,Z2833⟩⟩,⟨⟨Z477,Z4090,(R Z7739 u123 123),Z477⟩,⟨(R u96 Z1446 96),Z5096,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z6237,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨(R u57 Z3117 57),(R Z7032 u123 123),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z689,Z4350,Z689,Z689⟩,⟨(R u32 Z1631 32),Z5414,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2361 48),Z6552,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3352,(R Z7165 u123 123),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,Z7369,(R u1 Z100 1)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4686,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1869,Z5811,Z1869,Z1869⟩,⟨Z2672,(R Z6777 u123 123),Z2672,Z2672⟩⟩,⟨⟨Z306,Z3861,(R Z7597 u83 83),Z306⟩,⟨(R u96 Z1247 96),Z4921,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2019,Z6066,Z2019,Z2019⟩,⟨Z2869,(R Z6915 u123 123),Z2869,Z2869⟩⟩,⟨⟨Z522,Z4154,Z7771,Z522⟩,⟨(R (R Z1514 u85 85) u89 89),Z5172,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u105 Z2228 105),Z6362,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R Z3184 u58 58),(R Z7082 u83 83),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R Z748 u13 13),Z4414,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1652 96),Z5480,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),Z6588,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3417,Z7210,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z185,Z3675,(R Z7512 u89 89),Z185⟩,⟨Z1139,Z4745,Z1139,Z1139⟩,⟨Z1929,Z5869,Z1929,Z1929⟩,⟨Z2749,(R Z6812 u83 83),Z2749,Z2749⟩⟩,⟨⟨(R Z347 u67 67),Z3884,(R Z7629 u83 83),(R Z347 u67 67)⟩,⟨(R u122 Z1353 122),Z4946,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2044 48),Z6114,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 Z2985 122),(R Z6961 u83 83),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z567,Z4222,(R Z7835 u123 123),Z567⟩,⟨(R u96 Z1556 96),Z5218,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),(R Z6410 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3253,(R (R Z7105 u83 83) u123 123),Z3253,Z3253⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4478,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5565,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2433 112),Z6657,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3463,(R (R Z7246 u89 89) u123 123),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3756,Z7533,(R u77 (R u65 Z225 65) 77)⟩,⟨(R u21 Z1164 21),Z4778,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1960,(R Z5979 u83 83),Z1960,Z1960⟩,⟨(R Z2785 u114 114),Z6847,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z386,Z4026,(R Z7707 u89 89),Z386⟩,⟨(R (R Z1411 u83 83) u123 123),Z5053,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R u105 Z2110 105),(R Z6162 u123 123),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3018,Z6992,Z3018,Z3018⟩⟩,⟨⟨(R u77 Z646 77),Z4286,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1582 32),Z5309,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u105 (R u77 Z2328 77) 105),(R Z6500 u89 89),(R u105 (R u77 Z2328 77) 105),(R u105 (R u77 Z2328 77) 105)⟩,⟨Z3319,Z7136,Z3319,Z3319⟩⟩,⟨⟨Z941,Z4546,Z941,Z941⟩,⟨(R (R Z1815 u67 67) u97 97),Z5679,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2473 112),Z6725,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3510,(R Z7292 u123 123),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7349 u89 89),(R u1 Z39 1)⟩,⟨Z1034,Z4634,Z1034,Z1034⟩,⟨Z1853,Z5775,Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z6754,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z287,Z3824,(R (R Z7582 u83 83) u89 89),Z287⟩,⟨(R u32 Z1218 32),Z4900,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2001,Z6040,Z2001,Z2001⟩,⟨Z2837,Z6892,Z2837,Z2837⟩⟩,⟨⟨Z497,Z4106,(R Z7746 u123 123),Z497⟩,⟨(R u96 Z1456 96),Z5109,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 Z2178 122),(R Z6252 u89 89),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3135,(R Z7042 u89 89),Z3135,Z3135⟩⟩,⟨⟨(R Z695 u13 13),Z4366,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1637 32),Z5422,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2375 112),Z6565,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3380,(R Z7172 u123 123),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R Z7390 u123 123),(R u1 Z104 1)⟩,⟨(R u21 Z1100 21),Z4710,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1875,Z5816,Z1875,Z1875⟩,⟨(R Z2676 u114 114),Z6796,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z320,Z3866,(R (R Z7603 u83 83) u123 123),Z320⟩,⟨(R u57 Z1267 57),Z4926,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2024,Z6081,Z2024,Z2024⟩,⟨Z2878,(R Z6930 u123 123),Z2878,Z2878⟩⟩,⟨⟨Z537,Z4170,Z7783,Z537⟩,⟨(R u32 Z1522 32),Z5189,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,Z6378,Z2242,Z2242⟩,⟨Z3208,Z7087,Z3208,Z3208⟩⟩,⟨⟨(R u77 Z763 77),Z4430,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u96 Z1656 96),Z5497,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),Z6600,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,(R Z7217 u83 83),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3684,(R Z7517 u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1143 u85 85),Z4760,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1943,Z5875,Z1943,Z1943⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6817 u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z352 u67 67),Z3978,(R Z7691 u89 89),(R Z352 u67 67)⟩,⟨Z1369,Z4971,Z1369,Z1369⟩,⟨(R u48 Z2050 48),Z6129,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z6966 u83 83),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z590,Z4238,(R Z7844 u123 123),Z590⟩,⟨(R u96 Z1560 96),Z5227,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),(R Z6418 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3262 u123 123),(R Z7120 u89 89),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z883,Z4494,Z883,Z883⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨(R u112 Z2437 112),Z6676,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3488,Z7251,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3760,Z7540,(R u77 (R u65 Z238 65) 77)⟩,⟨Z1184,Z4798,Z1184,Z1184⟩,⟨Z1969,Z5992,Z1969,Z1969⟩,⟨Z2796,Z6855,Z2796,Z2796⟩⟩,⟨⟨Z395,Z4042,(R Z7718 u89 89),Z395⟩,⟨(R u32 Z1418 32),Z5058,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R Z6182 u83 83),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z3078 u58 58),(R Z6999 u123 123),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R u77 Z653 77),Z4302,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1602 96),Z5360,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u77 Z2336 77),(R Z6512 u89 89),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3323,(R Z7143 u123 123),Z3323,Z3323⟩⟩,⟨⟨Z989,Z4562,Z989,Z989⟩,⟨Z1820,Z5697,Z1820,Z1820⟩,⟨(R u112 Z2477 112),Z6732,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3517,Z7311,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3617,Z7354,(R u1 Z43 1)⟩,⟨(R Z1038 u83 83),Z4650,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1859,Z5784,Z1859,Z1859⟩,⟨Z2646,Z6763,Z2646,Z2646⟩⟩,⟨⟨(R Z294 u66 66),Z3828,(R (R Z7587 u83 83) u89 89),(R Z294 u66 66)⟩,⟨(R u96 Z1232 96),Z4906,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2007,(R Z6050 u83 83),Z2007,Z2007⟩,⟨Z2841,(R Z6899 u123 123),Z2841,Z2841⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4122,Z7758,(R (R Z506 u66 66) u73 73)⟩,⟨Z1466,Z5147,Z1466,Z1466⟩,⟨Z2189,Z6280,Z2189,Z2189⟩,⟨(R Z3153 u121 121),(R Z7051 u123 123),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u77 Z704 77),Z4382,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1644 96),Z5430,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),Z6569,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3388,Z7182,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z158,Z3660,(R Z7397 u123 123),Z158⟩,⟨(R u21 Z1104 21),Z4726,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1899,Z5834,Z1899,Z1899⟩,⟨(R u113 Z2708 113),Z6801,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z328,Z3875,(R (R Z7610 u83 83) u123 123),Z328⟩,⟨Z1315,Z4932,Z1315,Z1315⟩,⟨Z2028,(R Z6094 u123 123),Z2028,Z2028⟩,⟨Z2887,Z6950,Z2887,Z2887⟩⟩,⟨⟨Z548,Z4190,(R Z7792 u123 123),Z548⟩,⟨(R u32 Z1532 32),Z5196,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),Z6386,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3228,(R Z7093 u123 123),Z3228,Z3228⟩⟩,⟨⟨Z769,Z4446,Z769,Z769⟩,⟨Z1723,Z5524,Z1723,Z1723⟩,⟨(R u48 Z2410 48),Z6612,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3451,(R (R Z7225 u83 83) u123 123),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z194,Z3713,Z7522,Z194⟩,⟨Z1147,Z4769,Z1147,Z1147⟩,⟨Z1951,Z5955,Z1951,Z1951⟩,⟨Z2770,(R Z6833 u89 89),Z2770,Z2770⟩⟩,⟨⟨Z360,Z3994,(R Z7696 u89 89),Z360⟩,⟨Z1376,Z4996,Z1376,Z1376⟩,⟨(R u112 Z2065 112),Z6138,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z6982 u89 89),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z599,Z4254,Z599,Z599⟩,⟨(R u32 Z1574 32),Z5241,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),(R Z6434 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7126 u89 89) u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4510,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5597,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2459 48),(R Z6696 u123 123),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3496,Z7256,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z261,Z3764,Z7545,Z261⟩,⟨(R (R Z1197 u83 83) u85 85),Z4812,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1973,Z6006,Z1973,Z1973⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6861 u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z403,Z4058,(R Z7723 u89 89),Z403⟩,⟨(R u32 Z1426 32),Z5064,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2158 u41 41),Z6196,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R Z3103 u123 123),(R Z7007 u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R u77 Z660 77),Z4318,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1606 96),Z5380,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u105 (R u77 Z2340 77) 105),(R (R Z6528 u89 89) u123 123),(R u105 (R u77 Z2340 77) 105),(R u105 (R u77 Z2340 77) 105)⟩,⟨Z3327,Z7148,Z3327,Z3327⟩⟩,⟨⟨Z997,Z4578,Z997,Z997⟩,⟨Z1828,Z5706,Z1828,Z1828⟩,⟨(R u112 Z2481 112),Z6738,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3525,(R (R Z7321 u83 83) u89 89),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R Z7328 u83 83),(R u1 Z4 1)⟩,⟨Z1014,Z4598,Z1014,Z1014⟩,⟨Z1845,Z5751,Z1845,Z1845⟩,⟨(R u112 Z2487 112),Z6744,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z272,Z3811,(R Z7559 u123 123),Z272⟩,⟨(R u32 Z1203 32),Z4839,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1978,Z6029,Z1978,Z1978⟩,⟨Z2821,(R Z6879 u123 123),Z2821,Z2821⟩⟩,⟨⟨Z471,Z4078,(R (R Z7732 u89 89) u123 123),Z471⟩,⟨(R u96 Z1440 96),Z5072,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2166 105),Z6218,(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨(R u57 Z3111 57),Z7027,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4338,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u32 Z1628 32),Z5405,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2352 48),Z6546,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3337,(R Z7161 u123 123),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,Z7361,(R u1 Z91 1)⟩,⟨(R u21 Z1050 21),Z4674,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1866,Z5792,Z1866,Z1866⟩,⟨Z2659,Z6773,Z2659,Z2659⟩⟩,⟨⟨Z300,Z3858,(R Z7593 u83 83),Z300⟩,⟨(R u96 Z1242 96),Z4913,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2015,Z6061,Z2015,Z2015⟩,⟨Z2865,Z6907,Z2865,Z2865⟩⟩,⟨⟨Z517,Z4142,Z7765,Z517⟩,⟨(R Z1489 u13 13),Z5164,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u105 Z2219 105),(R Z6352 u83 83),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R Z3179 u58 58),Z7064,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R Z745 u13 13),Z4402,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1649 96),Z5472,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),Z6581,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3395,Z7205,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z163,Z3670,(R Z7496 u83 83),Z163⟩,⟨Z1134,Z4737,Z1134,Z1134⟩,⟨(R Z1922 u97 97),Z5859,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2724 113),(R Z6808 u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z336,Z3880,(R Z7623 u83 83),Z336⟩,⟨(R u122 Z1349 122),Z4940,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u48 Z2038 48),Z6106,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z6957 u123 123),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4210,(R Z7813 u123 123),(R Z563 u67 67)⟩,⟨(R u96 Z1547 96),Z5214,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),(R (R Z6406 u83 83) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3236,(R Z7101 u83 83),Z3236,Z3236⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4466,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5561,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6626,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3458,(R Z7242 u89 89),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3741,(R Z7529 u123 123),(R u1 Z207 1)⟩,⟨(R u21 Z1161 21),Z4774,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1957,Z5966,Z1957,Z1957⟩,⟨(R Z2781 u114 114),Z6842,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z380,Z4014,(R (R Z7703 u89 89) u123 123),Z380⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z5036,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R u112 Z2074 112),Z6153,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3011 57),(R Z6988 u89 89),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z614,Z4274,Z614,Z614⟩,⟨(R u32 Z1579 32),Z5277,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2320 u13 13) u41 41),(R Z6448 u83 83),(R (R Z2320 u13 13) u41 41),(R (R Z2320 u13 13) u41 41)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7132,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4530,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1799,Z5668,Z1799,Z1799⟩,⟨(R u48 Z2467 48),(R Z6718 u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3505,Z7283,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3589,(R Z7344 u89 89),(R u1 Z36 1)⟩,⟨Z1029,Z4614,Z1029,Z1029⟩,⟨Z1850,Z5760,Z1850,Z1850⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),Z6750,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121)⟩⟩,⟨⟨Z281,Z3820,(R (R Z7578 u83 83) u89 89),Z281⟩,⟨(R u32 Z1212 32),Z4868,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1991,Z6035,Z1991,Z1991⟩,⟨Z2834,Z6887,Z2834,Z2834⟩⟩,⟨⟨Z478,Z4094,Z7740,Z478⟩,⟨(R u96 Z1450 96),Z5101,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2171 105),(R Z6242 u83 83),(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R u57 Z3118 57),Z7033,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z692 u13 13),Z4354,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u32 Z1633 32),Z5415,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2362 48),Z6553,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3372,Z7166,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,(R Z7375 u123 123),(R u1 Z101 1)⟩,⟨Z1095,Z4690,Z1095,Z1095⟩,⟨Z1870,Z5813,Z1870,Z1870⟩,⟨Z2673,Z6778,Z2673,Z2673⟩⟩,⟨⟨Z308,Z3862,(R Z7599 u83 83),Z308⟩,⟨Z1255,Z4922,Z1255,Z1255⟩,⟨Z2021,Z6070,Z2021,Z2021⟩,⟨Z2870,Z6916,Z2870,Z2870⟩⟩,⟨⟨Z531,Z4158,(R Z7774 u123 123),Z531⟩,⟨Z1519,Z5176,Z1519,Z1519⟩,⟨(R u105 Z2230 105),Z6366,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R u122 Z3189 122),(R Z7084 u89 89),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z749,Z4418,Z749,Z749⟩,⟨(R u96 Z1653 96),Z5484,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),(R Z6594 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3427,(R Z7213 u123 123),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z186,Z3677,(R Z7513 u89 89),Z186⟩,⟨Z1140,Z4746,Z1140,Z1140⟩,⟨Z1930,Z5870,Z1930,Z1930⟩,⟨Z2750,(R Z6813 u83 83),Z2750,Z2750⟩⟩,⟨⟨(R Z348 u67 67),Z3885,(R (R Z7632 u83 83) u123 123),(R Z348 u67 67)⟩,⟨(R Z1354 u89 89),Z4957,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2045 48),(R Z6118 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2988 122),(R Z6962 u83 83),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z568,Z4226,Z7836,Z568⟩,⟨(R u96 Z1557 96),Z5220,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),(R Z6412 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3258 u123 123),(R Z7106 u83 83),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4482,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5566,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2434 112),Z6660,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3464,(R Z7247 u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3757,Z7534,(R u65 Z227 65)⟩,⟨Z1167,Z4779,Z1167,Z1167⟩,⟨Z1962,(R Z5986 u89 89),Z1962,Z1962⟩,⟨(R Z2786 u114 114),Z6850,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z389,Z4030,(R Z7708 u89 89),Z389⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z5055,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z6164 u123 123),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R Z3073 u58 58),Z6993,(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨(R u77 Z647 77),Z4290,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1599 96),Z5353,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2332 105),(R Z6502 u89 89),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3320,Z7139,Z3320,Z3320⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4550,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5686,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2474 112),Z6726,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3512,(R Z7307 u83 83),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3614,(R (R Z7351 u89 89) u123 123),(R u1 Z40 1)⟩,⟨Z1035,Z4638,Z1035,Z1035⟩,⟨Z1854,Z5776,Z1854,Z1854⟩,⟨(R (R Z2626 u83 83) u123 123),Z6755,(R (R Z2626 u83 83) u123 123),(R (R Z2626 u83 83) u123 123)⟩⟩,⟨⟨Z288,Z3825,(R (R Z7583 u83 83) u89 89),Z288⟩,⟨(R u32 Z1219 32),Z4902,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2002,Z6045,Z2002,Z2002⟩,⟨Z2838,Z6893,Z2838,Z2838⟩⟩,⟨⟨Z498,Z4110,Z7747,Z498⟩,⟨(R u96 Z1457 96),Z5114,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u122 Z2179 122),Z6258,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3141,Z7043,Z3141,Z3141⟩⟩,⟨⟨Z697,Z4370,Z697,Z697⟩,⟨(R u32 Z1639 32),Z5423,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2376 112),Z6566,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3384,Z7174,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3653,Z7391,Z141⟩,⟨(R u21 Z1101 21),Z4714,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5817,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R Z2677 u114 114),Z6797,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z321,Z3868,(R Z7604 u83 83),Z321⟩,⟨Z1307,Z4927,Z1307,Z1307⟩,⟨Z2025,Z6082,Z2025,Z2025⟩,⟨Z2879,(R Z6946 u83 83),Z2879,Z2879⟩⟩,⟨⟨(R Z538 u9 9),Z4178,(R Z7785 u123 123),(R Z538 u9 9)⟩,⟨(R u32 Z1523 32),Z5191,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),Z6380,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3211,Z7089,Z3211,Z3211⟩⟩,⟨⟨(R u77 Z764 77),Z4434,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1657 96),Z5505,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),Z6606,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,(R Z7218 u83 83),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3707,(R Z7518 u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1144 u85 85),Z4761,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1945,Z5919,Z1945,Z1945⟩,⟨(R Z2758 u53 53),(R Z6829 u89 89),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z353,Z3982,(R Z7692 u89 89),Z353⟩,⟨Z1371,Z4979,Z1371,Z1371⟩,⟨(R u112 Z2058 112),Z6130,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z6967 u83 83),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z591,Z4242,(R Z7848 u123 123),Z591⟩,⟨(R u96 Z1561 96),Z5228,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),(R Z6426 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3264,(R Z7122 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z894,Z4498,Z894,Z894⟩,⟨Z1770,Z5584,Z1770,Z1770⟩,⟨Z2453,(R Z6684 u123 123),Z2453,Z2453⟩,⟨Z3489,Z7252,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z247,Z3761,Z7541,Z247⟩,⟨Z1194,Z4799,Z1194,Z1194⟩,⟨Z1970,Z5994,Z1970,Z1970⟩,⟨Z2797,Z6857,Z2797,Z2797⟩⟩,⟨⟨Z398,Z4046,(R Z7719 u89 89),Z398⟩,⟨(R u32 Z1419 32),Z5059,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R Z6184 u83 83),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨(R u122 Z3092 122),Z7000,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R u77 Z654 77),Z4306,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1603 96),Z5362,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2337 77),(R Z6516 u89 89),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3324,Z7144,Z3324,Z3324⟩⟩,⟨⟨Z991,Z4566,Z991,Z991⟩,⟨Z1821,Z5701,Z1821,Z1821⟩,⟨(R u112 Z2478 112),Z6734,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3519,Z7314,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3618,Z7356,(R u1 Z44 1)⟩,⟨(R Z1039 u83 83),Z4658,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1860,Z5785,Z1860,Z1860⟩,⟨Z2647,Z6765,Z2647,Z2647⟩⟩,⟨⟨(R Z295 u66 66),Z3829,(R Z7588 u83 83),(R Z295 u66 66)⟩,⟨(R u96 Z1235 96),Z4907,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2009,(R Z6052 u83 83),Z2009,Z2009⟩,⟨Z2852,Z6900,Z2852,Z2852⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4126,Z7759,(R (R Z507 u66 66) u73 73)⟩,⟨(R u21 Z1471 21),Z5151,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2207,(R Z6286 u123 123),Z2207,Z2207⟩,⟨(R Z3154 u121 121),Z7054,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u77 Z705 77),Z4386,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1645 96),Z5453,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),Z6570,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3390,(R Z7186 u123 123),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z159,Z3661,(R (R Z7490 u83 83) u89 89),Z159⟩,⟨(R u21 Z1105 21),Z4730,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1901,Z5841,Z1901,Z1901⟩,⟨(R u113 Z2712 113),Z6802,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z329,Z3876,(R Z7618 u83 83),Z329⟩,⟨(R Z1330 u58 58),Z4933,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2029,(R Z6096 u123 123),Z2029,Z2029⟩,⟨Z2890,Z6951,Z2890,Z2890⟩⟩,⟨⟨Z557,Z4194,Z7793,Z557⟩,⟨(R u32 Z1533 32),Z5202,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),(R Z6396 u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3232,(R (R Z7096 u83 83) u89 89),Z3232,Z3232⟩⟩,⟨⟨Z775,Z4450,Z775,Z775⟩,⟨Z1725,Z5531,Z1725,Z1725⟩,⟨(R u48 Z2411 48),Z6614,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3452,(R Z7226 u83 83),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3715,Z7523,(R u1 Z195 1)⟩,⟨Z1148,Z4770,Z1148,Z1148⟩,⟨Z1953,Z5956,Z1953,Z1953⟩,⟨Z2774,(R Z6834 u89 89),Z2774,Z2774⟩⟩,⟨⟨Z375,Z3998,(R Z7697 u89 89),Z375⟩,⟨Z1377,Z5001,Z1377,Z1377⟩,⟨(R u112 Z2067 112),Z6140,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3000 57),(R Z6983 u89 89),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z600,Z4258,Z600,Z600⟩,⟨(R u32 Z1575 32),Z5251,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2292,(R Z6436 u83 83),Z2292,Z2292⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7127 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4514,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5624,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2460 48),(R Z6712 u123 123),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3498,(R Z7263 u123 123),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z262,Z3793,Z7552,Z262⟩,⟨(R Z1198 u85 85),Z4817,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1974,Z6008,Z1974,Z1974⟩,⟨(R (R Z2813 u51 51) u53 53),Z6869,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z404,Z4062,(R (R Z7725 u89 89) u123 123),Z404⟩,⟨(R u32 Z1430 32),Z5065,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2159 u41 41) u58 58),Z6198,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨Z3105,Z7011,Z3105,Z3105⟩⟩,⟨⟨(R u77 Z664 77),Z4322,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1607 96),Z5381,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u77 Z2341 77),(R Z6532 u89 89),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3328,(R Z7150 u123 123),Z3328,Z3328⟩⟩,⟨⟨Z999,Z4582,Z999,Z999⟩,⟨Z1834,Z5707,Z1834,Z1834⟩,⟨(R u112 Z2482 112),Z6739,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3528,(R Z7322 u83 83),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3564,(R (R Z7330 u83 83) u123 123),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1015,Z4602,Z1015,Z1015⟩,⟨Z1846,Z5757,Z1846,Z1846⟩,⟨(R u113 Z2511 113),(R Z6746 u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z275,Z3813,Z7560,Z275⟩,⟨(R u32 Z1206 32),Z4843,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1981,Z6030,Z1981,Z1981⟩,⟨Z2822,Z6880,Z2822,Z2822⟩⟩,⟨⟨Z472,Z4082,Z7736,Z472⟩,⟨(R u96 Z1444 96),Z5082,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2167 105),(R Z6226 u123 123),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u57 Z3112 57),(R Z7029 u123 123),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4342,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u32 Z1629 32),Z5406,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2359 48),Z6548,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3339,Z7162,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,Z7364,(R u1 Z92 1)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4678,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1867,Z5794,Z1867,Z1867⟩,⟨Z2661,Z6774,Z2661,Z2661⟩⟩,⟨⟨Z302,Z3859,(R (R Z7595 u83 83) u123 123),Z302⟩,⟨(R u96 Z1244 96),Z4915,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2016,Z6062,Z2016,Z2016⟩,⟨Z2866,Z6908,Z2866,Z2866⟩⟩,⟨⟨Z518,Z4146,(R Z7768 u123 123),Z518⟩,⟨(R u77 Z1502 77),Z5166,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2224,(R Z6357 u89 89),Z2224,Z2224⟩,⟨(R Z3181 u58 58),(R Z7066 u123 123),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R Z746 u13 13),Z4406,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1650 96),Z5473,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2399,Z6584,Z2399,Z2399⟩,⟨Z3397,Z7206,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z165,Z3672,(R Z7497 u83 83),Z165⟩,⟨Z1137,Z4740,Z1137,Z1137⟩,⟨(R Z1923 u97 97),Z5862,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2734,(R Z6809 u83 83),Z2734,Z2734⟩⟩,⟨⟨Z342,Z3881,(R (R Z7625 u83 83) u123 123),Z342⟩,⟨(R u122 Z1351 122),Z4942,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2039 48),Z6108,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 (R u49 Z2911 49) 57),Z6958,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4214,(R Z7817 u123 123),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1548 96),Z5215,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),(R (R Z6408 u83 83) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3251,(R Z7102 u83 83),Z3251,Z3251⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4470,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5562,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z6628,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,(R Z7243 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3750,Z7530,(R u21 (R u1 Z213 1) 21)⟩,⟨(R u21 Z1162 21),Z4775,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1958,Z5974,Z1958,Z1958⟩,⟨(R Z2782 u114 114),Z6843,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z383,Z4018,(R Z7704 u89 89),Z383⟩,⟨(R (R Z1409 u89 89) u123 123),Z5045,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u112 Z2076 112),Z6154,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3012 57),(R (R Z6990 u89 89) u123 123),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z616,Z4278,Z616,Z616⟩,⟨(R u32 Z1580 32),Z5292,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u105 Z2326 105),(R Z6494 u89 89),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3317,Z7133,Z3317,Z3317⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4538,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5669,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2469 48),(R Z6720 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3506,(R Z7288 u123 123),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3591,(R Z7345 u89 89),(R u1 Z37 1)⟩,⟨Z1030,Z4618,Z1030,Z1030⟩,⟨Z1851,Z5764,Z1851,Z1851⟩,⟨(R u113 Z2602 113),(R Z6751 u83 83),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z282,Z3821,(R (R Z7579 u83 83) u89 89),Z282⟩,⟨(R u32 Z1215 32),Z4875,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1993,Z6036,Z1993,Z1993⟩,⟨Z2835,(R Z6888 u83 83),Z2835,Z2835⟩⟩,⟨⟨(R Z480 u9 9),Z4098,Z7742,(R Z480 u9 9)⟩,⟨(R u96 Z1451 96),Z5106,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u122 (R u105 Z2172 105) 122),(R Z6244 u83 83),(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,⟨Z3121,(R Z7036 u123 123),Z3121,Z3121⟩⟩,⟨⟨(R Z693 u13 13),Z4358,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u32 Z1634 32),Z5416,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2363 48),Z6556,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3375,(R Z7168 u123 123),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3645,(R Z7386 u123 123),(R u1 Z102 1)⟩,⟨(R u21 Z1098 21),Z4702,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1871,Z5814,Z1871,Z1871⟩,⟨Z2674,(R Z6793 u83 83),Z2674,Z2674⟩⟩,⟨⟨Z309,Z3863,(R Z7600 u83 83),Z309⟩,⟨(R u57 Z1258 57),Z4923,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2022,Z6072,Z2022,Z2022⟩,⟨Z2872,(R Z6919 u83 83),Z2872,Z2872⟩⟩,⟨⟨(R Z533 u9 9),Z4162,Z7775,(R Z533 u9 9)⟩,⟨(R u32 Z1520 32),Z5181,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2233,Z6368,Z2233,Z2233⟩,⟨(R u122 Z3190 122),Z7085,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨(R u77 Z761 77),Z4422,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1654 96),Z5487,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R Z6596 u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3432,Z7214,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z187,Z3682,(R Z7514 u89 89),Z187⟩,⟨Z1141,Z4751,Z1141,Z1141⟩,⟨Z1931,Z5871,Z1931,Z1931⟩,⟨Z2754,(R Z6814 u83 83),Z2754,Z2754⟩⟩,⟨⟨(R Z349 u67 67),Z3886,(R Z7688 u89 89),(R Z349 u67 67)⟩,⟨Z1360,Z4960,Z1360,Z1360⟩,⟨(R u48 Z2047 48),(R Z6120 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 Z2991 122),(R Z6963 u83 83),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z569,Z4230,(R Z7838 u123 123),Z569⟩,⟨(R u96 Z1558 96),Z5225,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),(R Z6414 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3260 u123 123),(R Z7118 u89 89),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4486,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5581,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2435 112),(R Z6668 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3465,Z7248,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3758,Z7535,(R u77 (R u65 Z231 65) 77)⟩,⟨Z1168,Z4780,Z1168,Z1168⟩,⟨Z1963,(R Z5987 u89 89),Z1963,Z1963⟩,⟨Z2787,Z6852,Z2787,Z2787⟩⟩,⟨⟨Z391,Z4034,(R (R Z7710 u89 89) u123 123),Z391⟩,⟨Z1413,Z5056,Z1413,Z1413⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z6166,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨(R Z3075 u58 58),Z6996,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R u77 Z648 77),Z4294,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1600 96),Z5357,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2333 105),(R Z6504 u89 89),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3321,Z7140,Z3321,Z3321⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4554,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1818,Z5687,Z1818,Z1818⟩,⟨(R u112 Z2475 112),(R Z6729 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3514,(R Z7309 u89 89),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3615,(R Z7352 u89 89),(R u1 Z41 1)⟩,⟨(R Z1036 u83 83),Z4642,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1856,Z5777,Z1856,Z1856⟩,⟨Z2628,Z6758,Z2628,Z2628⟩⟩,⟨⟨Z289,Z3826,(R (R Z7584 u83 83) u89 89),Z289⟩,⟨(R u32 Z1221 32),Z4903,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2004,Z6046,Z2004,Z2004⟩,⟨Z2839,Z6896,Z2839,Z2839⟩⟩,⟨⟨Z501,Z4114,Z7755,Z501⟩,⟨(R u96 Z1458 96),Z5132,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2180,Z6260,Z2180,Z2180⟩,⟨Z3147,Z7044,Z3147,Z3147⟩⟩,⟨⟨(R u77 Z702 77),Z4374,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u32 Z1642 32),Z5427,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z6567,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3385,(R Z7175 u83 83),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z148,Z3654,(R Z7393 u123 123),Z148⟩,⟨(R u21 Z1102 21),Z4718,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5832,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R Z2678 u114 114),Z6798,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z323,Z3873,(R Z7607 u83 83),Z323⟩,⟨Z1309,Z4929,Z1309,Z1309⟩,⟨Z2026,Z6084,Z2026,Z2026⟩,⟨Z2882,(R Z6948 u89 89),Z2882,Z2882⟩⟩,⟨⟨Z544,Z4182,Z7787,Z544⟩,⟨(R u32 Z1530 32),Z5192,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),Z6381,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3222,Z7090,Z3222,Z3222⟩⟩,⟨⟨(R u77 Z765 77),Z4438,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1658 96),Z5506,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),Z6608,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,(R Z7221 u83 83),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3708,(R (R Z7520 u89 89) u123 123),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1145 u85 85),Z4767,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1948,(R Z5946 u123 123),Z1948,Z1948⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6830 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z354,Z3986,(R Z7693 u89 89),Z354⟩,⟨Z1374,Z4985,Z1374,Z1374⟩,⟨(R u112 Z2061 112),Z6134,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R (R Z6969 u83 83) u123 123),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z593,Z4246,(R Z7851 u123 123),Z593⟩,⟨Z1572,Z5231,Z1572,Z1572⟩,⟨(R u112 Z2285 112),(R Z6428 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7123 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z904 u17 17),Z4502,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1772,Z5586,Z1772,Z1772⟩,⟨(R u48 Z2456 48),Z6688,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3491,Z7253,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z249,Z3762,Z7542,Z249⟩,⟨(R (R Z1195 u83 83) u85 85),Z4804,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1971,Z5996,Z1971,Z1971⟩,⟨Z2807,Z6858,Z2807,Z2807⟩⟩,⟨⟨Z400,Z4050,(R (R Z7721 u89 89) u123 123),Z400⟩,⟨(R u32 Z1420 32),Z5061,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2136,(R Z6190 u89 89),Z2136,Z2136⟩,⟨(R u122 Z3093 122),Z7001,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨(R u77 Z658 77),Z4310,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1604 96),Z5373,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u105 Z2338 105),(R Z6518 u89 89),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3325,Z7146,Z3325,Z3325⟩⟩,⟨⟨Z992,Z4570,Z992,Z992⟩,⟨Z1822,Z5702,Z1822,Z1822⟩,⟨(R u112 Z2479 112),(R Z6735 u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3521,Z7316,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3619,Z7357,(R u1 Z45 1)⟩,⟨(R Z1040 u83 83),Z4662,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1863,Z5786,Z1863,Z1863⟩,⟨Z2648,(R Z6766 u83 83),Z2648,Z2648⟩⟩,⟨⟨(R Z296 u66 66),Z3830,(R Z7589 u83 83),(R Z296 u66 66)⟩,⟨(R u96 Z1236 96),Z4910,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,(R Z6058 u89 89),Z2010,Z2010⟩,⟨Z2853,Z6903,Z2853,Z2853⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4130,(R Z7761 u123 123),(R (R Z509 u66 66) u73 73)⟩,⟨(R u21 Z1475 21),Z5154,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2208,(R Z6288 u123 123),Z2208,Z2208⟩,⟨(R Z3156 u121 121),(R Z7055 u83 83),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u77 Z706 77),Z4390,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1646 96),Z5464,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z6572,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3392,Z7187,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z160,Z3663,(R Z7491 u83 83),Z160⟩,⟨Z1114,Z4733,Z1114,Z1114⟩,⟨(R Z1918 u97 97),Z5842,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2713 113),(R Z6804 u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z330,Z3877,(R Z7619 u83 83),Z330⟩,⟨(R Z1333 u58 58),Z4934,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2030,Z6098,Z2030,Z2030⟩,⟨Z2891,Z6953,Z2891,Z2891⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4198,(R Z7796 u123 123),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1534 32),Z5203,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),Z6397,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3233,(R Z7097 u83 83),Z3233,Z3233⟩⟩,⟨⟨Z777,Z4454,Z777,Z777⟩,⟨(R (R Z1733 u33 33) u50 50),Z5534,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2427,Z6616,Z2427,Z2427⟩,⟨Z3454,(R Z7238 u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3733,Z7525,(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1149 21),Z4771,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1954,Z5958,Z1954,Z1954⟩,⟨Z2775,(R Z6835 u89 89),Z2775,Z2775⟩⟩,⟨⟨Z377,Z4002,(R Z7699 u89 89),Z377⟩,⟨Z1378,Z5015,Z1378,Z1378⟩,⟨(R u112 Z2070 112),Z6148,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3005,(R Z6984 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z601,Z4262,Z601,Z601⟩,⟨(R u32 Z1576 32),Z5258,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,(R (R Z6442 u83 83) u123 123),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7128,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4518,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5649,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z6713,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3500,Z7264,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z263,Z3794,Z7553,Z263⟩,⟨(R Z1199 u83 83),Z4818,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z1975,Z6012,Z1975,Z1975⟩,⟨Z2816,Z6870,Z2816,Z2816⟩⟩,⟨⟨Z405,Z4066,(R Z7726 u89 89),Z405⟩,⟨(R u32 Z1431 32),Z5067,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2162 u58 58),Z6200,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z3106 57),Z7015,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4326,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1608 96),Z5389,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2349 48),Z6534,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3331,Z7151,Z3331,Z3331⟩⟩,⟨⟨Z1001,Z4586,Z1001,Z1001⟩,⟨Z1840,Z5724,Z1840,Z1840⟩,⟨(R u112 Z2483 112),Z6740,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3531,(R Z7323 u83 83),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3566,(R Z7331 u83 83),(R u65 Z29 65)⟩,⟨Z1027,Z4606,Z1027,Z1027⟩,⟨Z1847,Z5758,Z1847,Z1847⟩,⟨(R u113 Z2514 113),Z6747,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z276,Z3816,(R Z7562 u123 123),Z276⟩,⟨(R u32 Z1209 32),Z4848,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1989,Z6032,Z1989,Z1989⟩,⟨Z2823,(R Z6883 u123 123),Z2823,Z2823⟩⟩,⟨⟨Z475,Z4086,Z7737,Z475⟩,⟨(R u96 Z1445 96),Z5087,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z6230,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨Z3115,Z7030,Z3115,Z3115⟩⟩,⟨⟨Z671,Z4346,Z671,Z671⟩,⟨(R u32 Z1630 32),Z5413,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2360 48),Z6550,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3351,Z7163,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,(R Z7368 u123 123),(R u1 Z99 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4682,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1868,Z5800,Z1868,Z1868⟩,⟨Z2671,Z6775,Z2671,Z2671⟩⟩,⟨⟨Z305,Z3860,(R Z7596 u83 83),Z305⟩,⟨(R u96 Z1245 96),Z4916,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,Z6064,Z2018,Z2018⟩,⟨Z2867,Z6912,Z2867,Z2867⟩⟩,⟨⟨Z519,Z4150,Z7770,Z519⟩,⟨(R u77 Z1508 77),Z5171,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u105 Z2226 105),Z6361,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3182,Z7067,Z3182,Z3182⟩⟩,⟨⟨(R Z747 u13 13),Z4410,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1651 96),Z5477,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,Z6586,Z2401,Z2401⟩,⟨Z3399,Z7209,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z184,Z3674,(R (R Z7499 u83 83) u123 123),Z184⟩,⟨Z1138,Z4743,Z1138,Z1138⟩,⟨Z1924,Z5865,Z1924,Z1924⟩,⟨Z2748,(R Z6810 u83 83),Z2748,Z2748⟩⟩,⟨⟨Z346,Z3883,(R (R Z7628 u83 83) u123 123),Z346⟩,⟨(R u122 Z1352 122),Z4945,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u48 Z2041 48),Z6113,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u122 Z2984 122),(R (R Z6960 u83 83) u89 89),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z565,Z4218,Z7833,Z565⟩,⟨(R u96 Z1549 96),Z5216,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),(R Z6409 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3252,(R Z7103 u83 83),Z3252,Z3252⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4474,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z5564,Z1749,Z1749⟩,⟨(R u112 Z2432 112),Z6656,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,(R Z7244 u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3755,Z7531,(R u65 Z221 65)⟩,⟨(R u21 Z1163 21),Z4777,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1959,(R Z5978 u83 83),Z1959,Z1959⟩,⟨(R Z2783 u114 114),(R Z6846 u123 123),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z385,Z4022,(R Z7706 u89 89),Z385⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z5046,(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨Z2079,Z6156,Z2079,Z2079⟩,⟨(R u57 Z3015 57),(R Z6991 u89 89),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z617,Z4282,Z617,Z617⟩,⟨(R u32 Z1581 32),Z5301,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u105 Z2327 105),(R Z6498 u89 89),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3318,(R Z7135 u123 123),Z3318,Z3318⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4542,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5671,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u48 Z2471 48),Z6721,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3509,Z7289,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3594,(R Z7348 u89 89),(R u1 Z38 1)⟩,⟨Z1031,Z4630,Z1031,Z1031⟩,⟨Z1852,Z5768,Z1852,Z1852⟩,⟨(R u113 Z2604 113),(R Z6753 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z283,Z3823,(R (R Z7580 u83 83) u89 89),Z283⟩,⟨(R u32 Z1216 32),Z4892,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1996,Z6039,Z1996,Z1996⟩,⟨Z2836,(R Z6890 u89 89),Z2836,Z2836⟩⟩,⟨⟨(R Z483 u9 9),Z4102,Z7744,(R Z483 u9 9)⟩,⟨(R u96 Z1452 96),Z5107,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2177,(R Z6250 u89 89),Z2177,Z2177⟩,⟨Z3134,Z7039,Z3134,Z3134⟩⟩,⟨⟨(R Z694 u13 13),Z4362,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1636 32),Z5417,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),(R Z6564 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3378,Z7169,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,Z7387,(R u1 Z103 1)⟩,⟨(R u21 Z1099 21),Z4706,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1873,Z5815,Z1873,Z1873⟩,⟨(R Z2675 u114 114),(R Z6795 u89 89),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z310,Z3864,(R Z7601 u83 83),Z310⟩,⟨(R u57 Z1261 57),Z4924,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2023,Z6080,Z2023,Z2023⟩,⟨Z2876,Z6927,Z2876,Z2876⟩⟩,⟨⟨(R Z536 u9 9),Z4166,Z7782,(R Z536 u9 9)⟩,⟨(R u32 Z1521 32),Z5182,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2240 u123 123),Z6370,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u122 Z3191 122),Z7086,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R u77 Z762 77),Z4426,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u96 Z1655 96),Z5488,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),Z6598,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,(R (R Z7216 u83 83) u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3683,(R Z7516 u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1142 u85 85),Z4754,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1934,Z5872,Z1934,Z1934⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6816 u83 83) u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z351 u67 67),Z3974,(R Z7689 u89 89),(R Z351 u67 67)⟩,⟨Z1362,Z4961,Z1362,Z1362⟩,⟨(R u48 Z2048 48),(R Z6126 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z6965 u83 83),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z588,Z4234,(R Z7842 u123 123),Z588⟩,⟨(R u96 Z1559 96),Z5226,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),(R Z6416 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3261,(R Z7119 u89 89),Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4490,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5582,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2436 112),Z6672,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3467,Z7249,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3759,(R Z7537 u123 123),(R u65 Z233 65)⟩,⟨Z1173,Z4782,Z1173,Z1173⟩,⟨Z1966,Z5990,Z1966,Z1966⟩,⟨Z2795,(R Z6854 u123 123),Z2795,Z2795⟩⟩,⟨⟨Z392,Z4038,(R Z7711 u89 89),Z392⟩,⟨(R u32 Z1414 32),Z5057,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z6168,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3077,Z6997,Z3077,Z3077⟩⟩,⟨⟨(R u77 Z652 77),Z4298,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1601 96),Z5359,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 (R u77 Z2334 77) 105),(R Z6510 u89 89),(R u105 (R u77 Z2334 77) 105),(R u105 (R u77 Z2334 77) 105)⟩,⟨Z3322,Z7141,Z3322,Z3322⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4558,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1819,Z5692,Z1819,Z1819⟩,⟨(R u112 Z2476 112),Z6730,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3515,Z7310,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3616,Z7353,(R u1 Z42 1)⟩,⟨(R Z1037 u83 83),Z4646,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1857,Z5783,Z1857,Z1857⟩,⟨Z2645,(R Z6762 u123 123),Z2645,Z2645⟩⟩,⟨⟨Z293,Z3827,(R (R (R Z7586 u83 83) u89 89) u123 123),Z293⟩,⟨(R u96 Z1229 96),Z4904,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2006,Z6048,Z2006,Z2006⟩,⟨Z2840,Z6897,Z2840,Z2840⟩⟩,⟨⟨Z504,Z4118,(R Z7757 u123 123),Z504⟩,⟨Z1463,Z5137,Z1463,Z1463⟩,⟨(R u122 Z2182 122),Z6262,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3152 u121 121),Z7049,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u77 Z703 77),Z4378,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1643 96),Z5429,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),Z6568,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3386,(R Z7177 u89 89),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z150,Z3658,Z7394,Z150⟩,⟨(R u21 Z1103 21),Z4722,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5833,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R Z2680 u114 114),Z6800,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z326,Z3874,(R Z7608 u83 83),Z326⟩,⟨Z1312,Z4931,Z1312,Z1312⟩,⟨Z2027,Z6088,Z2027,Z2027⟩,⟨Z2885,Z6949,Z2885,Z2885⟩⟩,⟨⟨Z545,Z4186,(R Z7789 u123 123),Z545⟩,⟨(R u32 Z1531 32),Z5193,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),Z6384,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3223,Z7091,Z3223,Z3223⟩⟩,⟨⟨(R u77 Z766 77),Z4442,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1712,Z5508,Z1712,Z1712⟩,⟨(R u48 Z2409 48),Z6610,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3439,(R Z7223 u83 83),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3710,(R Z7521 u89 89),(R Z192 u67 67)⟩,⟨(R Z1146 u85 85),Z4768,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1950,Z5954,Z1950,Z1950⟩,⟨Z2764,(R Z6831 u89 89),Z2764,Z2764⟩⟩,⟨⟨Z357,Z3990,(R (R Z7695 u89 89) u123 123),Z357⟩,⟨Z1375,Z4992,Z1375,Z1375⟩,⟨(R u112 Z2064 112),Z6136,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z6970 u83 83),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z595,Z4250,Z595,Z595⟩,⟨(R u32 Z1573 32),Z5235,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),(R Z6432 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7124 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4506,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1774,Z5592,Z1774,Z1774⟩,⟨(R u48 Z2457 48),(R Z6694 u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,(R Z7255 u123 123),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z258,Z3763,(R Z7544 u123 123),Z258⟩,⟨(R (R Z1196 u83 83) u85 85),Z4805,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1972,Z5998,Z1972,Z1972⟩,⟨(R (R Z2808 u51 51) u53 53),Z6859,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z401,Z4054,(R Z7722 u89 89),Z401⟩,⟨(R u32 Z1425 32),Z5063,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2151,Z6194,Z2151,Z2151⟩,⟨(R u122 Z3094 122),Z7004,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R u77 Z659 77),Z4314,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1605 96),Z5376,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u105 (R u77 Z2339 77) 105),(R Z6520 u89 89),(R u105 (R u77 Z2339 77) 105),(R u105 (R u77 Z2339 77) 105)⟩,⟨Z3326,Z7147,Z3326,Z3326⟩⟩,⟨⟨Z993,Z4574,Z993,Z993⟩,⟨Z1824,Z5704,Z1824,Z1824⟩,⟨(R u112 Z2480 112),(R Z6737 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3524,(R Z7318 u123 123),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3620,Z7358,(R u1 Z89 1)⟩,⟨Z1041,Z4666,Z1041,Z1041⟩,⟨Z1864,Z5787,Z1864,Z1864⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6768 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z298 u66 66),Z3831,(R Z7591 u83 83),(R Z298 u66 66)⟩,⟨(R u96 Z1238 96),Z4911,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2013,(R Z6059 u89 89),Z2013,Z2013⟩,⟨Z2862,(R Z6904 u83 83),Z2862,Z2862⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4134,Z7762,(R (R Z510 u66 66) u73 73)⟩,⟨(R u21 Z1477 21),Z5158,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2209,Z6289,Z2209,Z2209⟩,⟨(R Z3157 u121 121),(R Z7057 u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z723,Z4394,Z723,Z723⟩,⟨(R u96 Z1647 96),Z5470,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),Z6578,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3393,(R Z7202 u83 83),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z161,Z3665,(R Z7493 u83 83),Z161⟩,⟨Z1121,Z4734,Z1121,Z1121⟩,⟨(R Z1919 u97 97),Z5849,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2718 113),Z6805,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z334,Z3878,(R (R Z7621 u83 83) u123 123),Z334⟩,⟨Z1347,Z4935,Z1347,Z1347⟩,⟨(R u48 Z2032 48),Z6100,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2892,Z6954,Z2892,Z2892⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4202,Z7804,(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1535 32),Z5212,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),Z6398,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3234,(R Z7098 u83 83),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4458,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1734 u33 33),Z5555,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2428 112),(R Z6622 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3455,(R Z7239 u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3735,Z7526,(R u1 Z201 1)⟩,⟨(R u21 Z1159 21),Z4772,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1955,Z5962,Z1955,Z1955⟩,⟨Z2776,(R (R Z6837 u89 89) u123 123),Z2776,Z2776⟩⟩,⟨⟨Z378,Z4006,(R Z7700 u89 89),Z378⟩,⟨Z1380,Z5028,Z1380,Z1380⟩,⟨(R u112 Z2071 112),Z6150,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,(R Z6986 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z606,Z4266,Z606,Z606⟩,⟨(R u32 Z1577 32),Z5259,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2318 u13 13) u41 41),(R (R Z6444 u83 83) u123 123),(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7129,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z920,Z4522,Z920,Z920⟩,⟨Z1796,Z5652,Z1796,Z1796⟩,⟨(R u48 Z2464 48),Z6714,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3501,Z7268,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z267,Z3799,(R Z7555 u123 123),Z267⟩,⟨(R (R Z1200 u83 83) u85 85),Z4822,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z1976,Z6014,Z1976,Z1976⟩,⟨Z2818,(R Z6872 u123 123),Z2818,Z2818⟩⟩,⟨⟨Z459,Z4070,(R (R Z7728 u89 89) u123 123),Z459⟩,⟨(R u32 Z1432 32),Z5069,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2164 105),Z6202,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3108,Z7022,Z3108,Z3108⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4330,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨Z1624,Z5397,Z1624,Z1624⟩,⟨(R u48 Z2350 48),Z6536,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3333,Z7158,Z3333,Z3333⟩⟩,⟨⟨Z1005,Z4590,Z1005,Z1005⟩,⟨Z1843,Z5748,Z1843,Z1843⟩,⟨(R u112 Z2484 112),Z6742,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3533,(R Z7326 u83 83),Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36116 ok36116)
