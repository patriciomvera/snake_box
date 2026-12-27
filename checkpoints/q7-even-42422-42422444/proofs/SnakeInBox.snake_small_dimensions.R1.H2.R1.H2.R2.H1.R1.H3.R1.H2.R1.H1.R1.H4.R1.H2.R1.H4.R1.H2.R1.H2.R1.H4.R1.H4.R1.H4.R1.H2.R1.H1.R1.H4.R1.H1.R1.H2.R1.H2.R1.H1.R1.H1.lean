import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s32160 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 7379409277394614468624) (lf 8781596019677272358938) (lf 1155209)) (node (lf 103365905588388) (lf 9371927868729675431980) (lf 103365905588388) (lf 103365905588388)) (node (lf 100344827939109294114897932) (lf 88521021210650) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063176) (lf 738667308058443788) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1187857) (lf 9298059816646293913624) (lf 91266713272358) (lf 1187857)) (node (lf 34638307680295) (lf 9372026953419035902006) (lf 34638307680295) (lf 34638307680295)) (node (lf 5839167571) (lf 10805493810) (lf 5839167571) (lf 5839167571)) (node (lf 16980582581) (lf 675618012786769934) (lf 16980582581) (lf 16980582581))) (node (node (lf 7969822190145161576584) (lf 8855419025868775440412) (lf 8560181070686570725444) (lf 7969822190145161576584)) (node (lf 4228341791) (lf 9298239994716249522262) (lf 4228341791) (lf 4228341791)) (node (lf 14564368585) (lf 130852689199214) (lf 14564368585) (lf 14564368585)) (node (lf 140204578824415) (lf 9224065672569438814228) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1319057) (lf 9371729708147047514152) (lf 1126015363751788626) (lf 1319057)) (node (lf 127007486189767) (lf 1071945231396356108) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523603999) (lf 74774709944328) (lf 8523603999) (lf 8523603999)) (node (lf 3375445) (lf 82471291338774) (lf 3375445) (lf 3375445)))) (node (node (node (lf 21991843299337) (lf 9371765723749927010320) (lf 7748380198661611896868) (lf 21991843299337)) (node (lf 97318524477583) (lf 8855274920576303972398) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556295) (lf 1157562553523453978) (lf 61028197556295) (lf 61028197556295)) (node (lf 68177036410924) (lf 882782497342373900) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 1220629) (lf 7600770212876601507868) (lf 909818392113397798) (lf 1220629)) (node (lf 8120639541) (lf 9150566947541339553850) (lf 8120639541) (lf 8120639541)) (node (lf 14564368595) (lf 1126007667169984545) (lf 14564368595) (lf 14564368595)) (node (lf 69827109511255) (lf 7231871352502177021966) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 119859250970779) (lf 9371720695450234617886) (lf 8781695121958818873412) (lf 119859250970779)) (node (lf 17114325151) (lf 725160912994074632) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825608357357895706) (lf 9224002615577585745928) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3514795) (lf 7305793440084505690132) (lf 3514795) (lf 3514795))) (node (node (lf 3624255527) (lf 9298059825442386935848) (lf 3624255527) (lf 3624255527)) (node (lf 57729259970569) (lf 882794047180668942) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827037) (lf 7748542312855034740744) (lf 1827037) (lf 1827037)) (node (lf 3408241) (lf 1044917584170647574) (lf 3408241) (lf 3408241)))) (node (node (node (lf 24740957921293) (lf 7526974227183351070744) (lf 8560172045895129923620) (lf 24740957921293)) (node (lf 7583703085) (lf 9371909855430677545006) (lf 7583703085) (lf 7583703085)) (node (lf 122609439694991) (lf 1125990077601628196) (lf 122609439694991) (lf 122609439694991)) (node (lf 131407411798191) (lf 7748524300655548481548) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 117110136348821) (lf 9371720694350722990108) (lf 1071964470836232242) (lf 117110136348821)) (node (lf 4094124059) (lf 8855401035659521736776) (lf 4094124059) (lf 4094124059)) (node (lf 65426781003847) (lf 1044946175029739594) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 8560172033800502018062) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939732) (lf 7896044219945569435678) (lf 945864781318471750) (lf 8117414157133615939732)) (node (lf 1515697) (lf 1157552656710696968) (lf 1515697) (lf 1515697)) (node (lf 8191345281055680184474) (lf 666607519560531976) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3473693) (lf 945837292856688660) (lf 3473693) (lf 3473693))) (node (node (lf 57727112224777) (lf 9372062974519473537064) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769540) (lf 1157562552718147598) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925349) (lf 1125974681821478920) (lf 1925349) (lf 1925349)) (node (lf 3441021) (lf 747682203894595610) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1171471) (lf 7527046284777389129752) (lf 8781596025174830497828) (lf 1171471)) (node (lf 3959873587) (lf 8043618185729653817398) (lf 3959873587) (lf 3959873587)) (node (lf 5436448785) (lf 107756703334433) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279994892218925104) (lf 1071933684510982156) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 100066162573463) (lf 7822257242551085383708) (lf 1044950569250865202) (lf 100066162573463)) (node (lf 8389107771) (lf 9298239989218691383372) (lf 8389107771) (lf 8389107771)) (node (lf 999917878962176150) (lf 1126015363751493665) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1144052860663447770) (lf 9224317870850037137422) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 105014032031887) (lf 9150566932148176764958) (lf 1044946172144058442) (lf 105014032031887)) (node (lf 13758963909) (lf 738678858970333196) (lf 13758963909) (lf 13758963909)) (node (lf 14832853149) (lf 7453223270889304653832) (lf 14832853149) (lf 14832853149)) (node (lf 3375425) (lf 7453223278585886048278) (lf 3375425) (lf 3375425))) (node (node (lf 8560118009301034123400) (lf 8855274919476792344620) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1053962173398221003) (lf 141297177165844) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1908841) (lf 7231790286609372577804) (lf 1908841) (lf 1908841)) (node (lf 7526956208386795044880) (lf 1125984577425653786) (lf 7526956208386795044880) (lf 7526956208386795044880))))) (node (node (node (node (lf 1220749) (lf 8043492064049366286352) (lf 1044919783864991770) (lf 1220749)) (node (lf 846773498580074636) (lf 9372062976718496792620) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 112713566560397) (lf 1157533966220705818) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579047833768) (lf 7748371178268217606156) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 26939175854089) (lf 8855401009271242670104) (lf 7305793449980110340134) (lf 26939175854089)) (node (lf 65424633159703) (lf 8855337977568157040698) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410953392339) (lf 891820489163980868) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980418741) (lf 675618017350172686) (lf 16980418741) (lf 16980418741))) (node (node (lf 50029859676187) (lf 9372026939125384740892) (lf 9224263857341322543172) (lf 50029859676187)) (node (lf 4228243487) (lf 9372026973210245202010) (lf 4228243487) (lf 4228243487)) (node (lf 16711884953) (lf 1157562559160598638) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 7231871355800711905300) (lf 2105473) (lf 2105473))) (node (node (lf 2953117733) (lf 8855256902879259574312) (lf 1071984262582747240) (lf 2953117733)) (node (lf 117661570236615) (lf 1125988426924900364) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967038159) (lf 7748515291257270468616) (lf 14967038159) (lf 14967038159)) (node (lf 3539285) (lf 882787998256103446) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10268844169) (lf 7896107262643771342864) (lf 9224119724561060380708) (lf 10268844169)) (node (lf 131404458746023) (lf 7600959373956556062766) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197523471) (lf 882795697723179044) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 1044912086343630860) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46732801187861) (lf 8855148809891132719132) (lf 1044926380934758438) (lf 46732801187861)) (node (lf 12416639157) (lf 9298239979323086733370) (lf 12416639157) (lf 12416639157)) (node (lf 14295916741) (lf 1157536168196784198) (lf 14295916741) (lf 14295916741)) (node (lf 8523800631) (lf 9224119712466432475150) (lf 8523800631) (lf 8523800631))) (node (node (lf 51129237069845) (lf 8043564129339985739806) (lf 107760059252804) (lf 51129237069845)) (node (lf 499769) (lf 747686057956655112) (lf 499769) (lf 499769)) (node (lf 138003542139083) (lf 7453124191697502322696) (lf 138003542139083) (lf 138003542139083)) (node (lf 3440913) (lf 882786898073387028) (lf 3440913) (lf 3440913))) (node (node (lf 100067236446375) (lf 9371864816135868874792) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912455614661) (lf 909815644944941070) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826977) (lf 9224281838754483224584) (lf 1826977) (lf 1826977)) (node (lf 3506545) (lf 1071939182069121046) (lf 3506545) (lf 3506545)))) (node (node (node (lf 24191134990349) (lf 6420178589958019465240) (lf 9224254832549881741348) (lf 24191134990349)) (node (lf 11879702701) (lf 9372026949020989390894) (lf 11879702701) (lf 11879702701)) (node (lf 131405532684431) (lf 1157532867514368038) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017742) (lf 7748542315054057996300) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 30238650343447) (lf 7600842270470639566876) (lf 945864778902454322) (lf 30238650343447)) (node (lf 8254873627) (lf 9150666034429723279432) (lf 8254873627) (lf 8254873627)) (node (lf 65427317907479) (lf 1157555959674814538) (lf 65427317907479) (lf 65427317907479)) (node (lf 8389615707) (lf 9224254820455253835790) (lf 8389615707) (lf 8389615707))) (node (node (lf 17044242358287) (lf 9297996769550045495326) (lf 9224416980828165046342) (lf 17044242358287)) (node (lf 2105521) (lf 88519813808136) (lf 2105521) (lf 2105521)) (node (lf 6241869901) (lf 675614718815289352) (lf 6241869901) (lf 6241869901)) (node (lf 3408159) (lf 1044916484659019796) (lf 3408159) (lf 3408159))) (node (node (lf 101716168335525) (lf 7600842279266732589100) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 1157515274120101908) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 5460875833932270125068) (lf 15638241477) (lf 15638241477)) (node (lf 3359103) (lf 747682207786909722) (lf 3359103) (lf 3359103)))) (node (node (node (lf 43433863667727) (lf 7600842268271616311320) (lf 1044925281423130660) (lf 43433863667727)) (node (lf 33538661834789) (lf 8855355989767643299894) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448525) (lf 141300532297778) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011731804336) (lf 9224443970540092112908) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1253401) (lf 9297996768450533867548) (lf 1126015363751493682) (lf 1253401)) (node (lf 8389107757) (lf 9372081008709192351820) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 1071984265468428392) (lf 8120901719) (lf 8120901719)) (node (lf 1144052309766652090) (lf 9224416950041839468558) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 8191075032088930599054) (lf 9372026940224896368670) (lf 1126010965705195594) (lf 8191075032088930599054)) (node (lf 14295867589) (lf 88520081686540) (lf 14295867589) (lf 14295867589)) (node (lf 16980353229) (lf 7231871349203642138632) (lf 16980353229) (lf 16980353229)) (node (lf 3506497) (lf 738672810179985430) (lf 3506497) (lf 3506497))) (node (node (lf 3892690988) (lf 9150485875051465343020) (lf 3892690988) (lf 3892690988)) (node (lf 128657491869899) (lf 738678859641421846) (lf 128657491869899) (lf 128657491869899)) (node (lf 66527500509225) (lf 5682272791614206427148) (lf 66527500509225) (lf 66527500509225)) (node (lf 9297843639466133225488) (lf 882790196608270362) (lf 9297843639466133225488) (lf 9297843639466133225488))))) (node (node (node (node (lf 1613973) (lf 7527046280379342618640) (lf 1125984577426128922) (lf 1613973)) (node (lf 4228243495) (lf 7600878309163263246382) (lf 4228243495) (lf 4228243495)) (node (lf 936861435992506508) (lf 1157540563290570778) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16846250187) (lf 9224110704167666089996) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849055752) (lf 9372080980121890029592) (lf 882796794349125670) (lf 82209907429036952849055752)) (node (lf 104465954168998) (lf 8043699252721969889338) (lf 104465954168998) (lf 104465954168998)) (node (lf 14631469267) (lf 1044942876494856260) (lf 14631469267) (lf 14631469267)) (node (lf 138555109966004) (lf 9224065669270903930894) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 49480036745243) (lf 6862945487022662680606) (lf 8781560013969997512772) (lf 49480036745243)) (node (lf 12819325103) (lf 9372081032898448162936) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905947) (lf 630578717978099720) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056881) (lf 891794094777843732) (lf 1056881) (lf 1056881))) (node (node (lf 125905692598437) (lf 8043618178033072422952) (lf 137447141720172) (lf 125905692598437)) (node (lf 1646665) (lf 1157507577135939598) (lf 1646665) (lf 1646665)) (node (lf 17114587295) (lf 882780301674709000) (lf 17114587295) (lf 17114587295)) (node (lf 3539291) (lf 891795197510860822) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13490135177) (lf 9298077826646756917264) (lf 945846087204618276) (lf 13490135177)) (node (lf 1071953480082833550) (lf 9371864819434403758126) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405666967755) (lf 1157536165915082788) (lf 131405666967755) (lf 131405666967755)) (node (lf 69276682272814) (lf 1125976880844259340) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 46182978256917) (lf 6862945485923151052828) (lf 1125991174495895590) (lf 46182978256917)) (node (lf 12416622761) (lf 7600977402648716738632) (lf 12416622761) (lf 12416622761)) (node (lf 14295802005) (lf 141300532609094) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070710259417176) (lf 945833992576712718) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 85837127537679366701088780) (lf 8043600158137004769310) (lf 1126007667170394180) (lf 85837127537679366701088780)) (node (lf 1564857) (lf 1157532865501102088) (lf 1564857) (lf 1564857)) (node (lf 122610245066907) (lf 639585921796259848) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408153) (lf 7748524305053594992660) (lf 3408153) (lf 3408153))) (node (node (lf 126456052433063) (lf 8855401018067335692328) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107132035271) (lf 1157552657113350158) (lf 128107132035271) (lf 128107132035271)) (node (lf 1810593) (lf 945830696458010632) (lf 1810593) (lf 1810593)) (node (lf 3424633) (lf 9224443976037650251798) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13758505101) (lf 7895918115857467949080) (lf 8781541981979301953572) (lf 13758505101)) (node (lf 11879686313) (lf 9371765743541136310324) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125297806) (lf 1044926383820439590) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762097385646) (lf 8560235083095773691916) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 29688827412503) (lf 8043591149838238384156) (lf 108859570569266) (lf 29688827412503)) (node (lf 137451705696443) (lf 9372062992111659581512) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748119) (lf 1044950573076250706) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523833403) (lf 7748542316153569624078) (lf 8523833403) (lf 8523833403))) (node (node (lf 52228882915343) (lf 8043699237328807100446) (lf 1071965570885075014) (lf 52228882915343)) (node (lf 46734412161093) (lf 725157614727577612) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 7748326140072920563720) (lf 8389369941) (lf 8389369941)) (node (lf 3424553) (lf 1125981278891327508) (lf 3424553) (lf 3424553))) (node (node (lf 128105521160359) (lf 6863008545114027376684) (lf 128105521160359) (lf 128105521160359)) (node (lf 49483258363979) (lf 882794047583322132) (lf 49483258363979) (lf 49483258363979)) (node (lf 15369543845) (lf 7305550241306580729868) (lf 15369543845) (lf 15369543845)) (node (lf 3473791) (lf 882790193923768346) (lf 3473791) (lf 3473791)))) (node (node (node (lf 42884040736783) (lf 8855256894083166552088) (lf 1071946879187402788) (lf 42884040736783)) (node (lf 12416622757) (lf 8855364996966898057270) (lf 12416622757) (lf 12416622757)) (node (lf 14027432137) (lf 115459526115378) (lf 14027432137) (lf 14027432137)) (node (lf 1007735) (lf 666610813532012558) (lf 1007735) (lf 1007735))) (node (node (lf 31337759301641) (lf 7600977378459460927516) (lf 1126027458379579442) (lf 31337759301641)) (node (lf 12685107357) (lf 9150666037728258162766) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 1126027460996972648) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025498287898684) (lf 1071934784559497230) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1318945) (lf 7527046293573482151976) (lf 1044950569519480914) (lf 1318945)) (node (lf 1630279) (lf 909815644810723340) (lf 1630279) (lf 1630279)) (node (lf 6376087631) (lf 747672312853348360) (lf 6376087631) (lf 6376087631)) (node (lf 3424585) (lf 8781397859094644441110) (lf 3424585) (lf 3424585))) (node (node (lf 1417261) (lf 8855355984270085161004) (lf 1417261) (lf 1417261)) (node (lf 51132458688581) (lf 882794047717539862) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835915977) (lf 7748308127873434304524) (lf 136904835915977) (lf 136904835915977)) (node (lf 6862891436130552741904) (lf 7748524308352129875994) (lf 6862891436130552741904) (lf 6862891436130552741904))))) (node (node (node (node (lf 22541666230281) (lf 9371720687753653223440) (lf 747687701452734500) (lf 22541666230281)) (node (lf 7449468943) (lf 9371765740242601426990) (lf 7449468943) (lf 7449468943)) (node (lf 1695823) (lf 141297579819034) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 747674511205515276) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114908697059465) (lf 6641539521041959993372) (lf 891803993603883046) (lf 114908697059465)) (node (lf 104465886920854) (lf 8855364999165921312826) (lf 104465886920854) (lf 104465886920854)) (node (lf 48933972254741) (lf 1071964470836232225) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135043460841767092) (lf 738668411462385678) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 102265185861787) (lf 7527046288075924013086) (lf 945863681135755332) (lf 102265185861787)) (node (lf 12819292319) (lf 137449759055994) (lf 12819292319) (lf 12819292319)) (node (lf 67626072694811) (lf 8559919828922833928200) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105585) (lf 81371108622356) (lf 2105585) (lf 2105585))) (node (node (lf 1368103) (lf 7600959370658021179432) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 747686058359308302) (lf 40136939708425) (lf 40136939708425)) (node (lf 729169) (lf 891787500258377736) (lf 729169) (lf 729169)) (node (lf 3473761) (lf 9224281846451064619030) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110512261177481) (lf 5829873772398985314328) (lf 90167872733220) (lf 110512261177481)) (node (lf 3288719405) (lf 9298086850338686091310) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967695) (lf 141298250907684) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735727) (lf 8781532961585907662860) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295441557) (lf 7527046286976412385308) (lf 909834881834975282) (lf 14295441557)) (node (lf 9150418326558640242840) (lf 9371864833728054919240) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 48934106587159) (lf 1126008769299300422) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872528070709319761976) (lf 78073244827662) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 103914386186389) (lf 7379535385880762466334) (lf 9224281872839343685702) (lf 103914386186389)) (node (lf 1548473) (lf 945844441561317384) (lf 1548473) (lf 1548473)) (node (lf 120410684874907) (lf 7305577260705321746440) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522841) (lf 8781559987581718446100) (lf 3522841) (lf 3522841))) (node (node (lf 57727112241189) (lf 9150666016837537234984) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 1157555955648282638) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105553) (lf 1044909888260341768) (lf 2105553) (lf 2105553)) (node (lf 3539321) (lf 738675008532152346) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13758603405) (lf 6715371531134182948888) (lf 8781559996377811468324) (lf 13758603405)) (node (lf 16174686377) (lf 9372026952319524274228) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 1157555957258895398) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946257) (lf 9224317869750525509644) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985504407) (lf 9371765730346996776988) (lf 111057922768946) (lf 100615985504407)) (node (lf 137451705688218) (lf 8855392030659290234956) (lf 137451705688218) (lf 137451705688218)) (node (lf 118211661586583) (lf 141301337915474) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067163867) (lf 8560235084195285319694) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 86441664369572614550798358) (lf 8043744273325080887326) (lf 8781596046065551425610) (lf 86441664369572614550798358)) (node (lf 5637734469) (lf 725162012774154252) (lf 5637734469) (lf 5637734469)) (node (lf 8389369885) (lf 693629117324804104) (lf 8389369885) (lf 8389369885)) (node (lf 3408175) (lf 693636813906198550) (lf 3408175) (lf 3408175))) (node (node (lf 6789194545579406164104) (lf 7379535393577343860780) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410416455883) (lf 945844442366623764) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911047) (lf 8781289767206029213708) (lf 16040911047) (lf 16040911047)) (node (lf 5829855753602429288464) (lf 1044919782925025306) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 113260302041231) (lf 8043618169236979400728) (lf 891803990382493734) (lf 113260302041231)) (node (lf 1499191) (lf 8855401025763917086774) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 141302814277682) (lf 14027399313) (lf 14027399313)) (node (lf 1007667) (lf 8559955861018387841038) (lf 1007667) (lf 1007667))) (node (node (lf 84122774184073) (lf 8043735265026314502172) (lf 130849803452466) (lf 84122774184073)) (node (lf 16980091053) (lf 9371909876321398472788) (lf 16980091053) (lf 16980091053)) (node (lf 14564384981) (lf 10805493868) (lf 14564384981) (lf 14564384981)) (node (lf 69826975227999) (lf 8559964871516177481748) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 270353) (lf 7600842277067709333544) (lf 115456640647250) (lf 270353)) (node (lf 5235081287) (lf 1044923633632083980) (lf 5235081287) (lf 5235081287)) (node (lf 8523604055) (lf 945830694041829384) (lf 8523604055) (lf 8523604055)) (node (lf 3457357) (lf 909809593067388950) (lf 3457357) (lf 3457357))) (node (node (lf 7315234829) (lf 9298086849239174463532) (lf 7315234829) (lf 7315234829)) (node (lf 44535388872717) (lf 88520753332246) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 8559982881516640485388) (lf 136905372803273) (lf 136905372803273)) (node (lf 8043483056850111528976) (lf 9224263834251578359834) (lf 8043483056850111528976) (lf 8043483056850111528976)))))) (node (node (node (node (node (lf 1220745) (lf 7526983229984559317008) (lf 945840592062660634) (lf 1220745)) (node (lf 96768634421388) (lf 9298239971626505338924) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724082885) (lf 141297579343898) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579048063144) (lf 7231862344203410636812) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9346855575561) (lf 8855355973274968883224) (lf 1071947978161668134) (lf 9346855575561)) (node (lf 30239992635415) (lf 9372062982216054931510) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107603027) (lf 17247944754) (lf 6107603027) (lf 6107603027)) (node (lf 16711983317) (lf 7231799294908138962958) (lf 16711983317) (lf 16711983317))) (node (node (lf 7969822190145161560200) (lf 9150566931048665137180) (lf 891820485607211076) (lf 7969822190145161560200)) (node (lf 8523341883) (lf 9372026971011221946454) (lf 8523341883) (lf 8523341883)) (node (lf 16711885013) (lf 130850541715566) (lf 16711885013) (lf 16711885013)) (node (lf 1153061709118554334) (lf 738671706104954900) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1351717) (lf 7379508369780556333096) (lf 1071984262045859944) (lf 1351717)) (node (lf 127008023060679) (lf 1071933685786066956) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967070935) (lf 1125974681821003784) (lf 14967070935) (lf 14967070935)) (node (lf 3391829) (lf 1125982378402398230) (lf 3391829) (lf 3391829)))) (node (node (node (lf 39584029343753) (lf 8043618164838932889616) (lf 747687705345048612) (lf 39584029343753)) (node (lf 131403519221927) (lf 9150422825756193669166) (lf 131403519221927) (lf 131403519221927)) (node (lf 43435743043599) (lf 747687708901818404) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 891789696731332620) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 7822131141761518780444) (lf 945847189132427302) (lf 29139004497941)) (node (lf 3825541145) (lf 9298140900131284402234) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785989) (lf 1126007669787672644) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 7453232281387094294542) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1286173) (lf 6715398556030482104350) (lf 1044942873609175108) (lf 1286173)) (node (lf 516157) (lf 1157506477221642248) (lf 516157) (lf 516157)) (node (lf 121510733439179) (lf 5682236760618164142088) (lf 121510733439179) (lf 121510733439179)) (node (lf 3547567) (lf 7453367392674450538516) (lf 3547567) (lf 3547567))) (node (node (lf 100617059377319) (lf 9371846801737359360040) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877828) (lf 1157532865903755278) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1827033) (lf 8560199052099731406856) (lf 1827033) (lf 1827033)) (node (lf 3441009) (lf 8781695096670051434518) (lf 3441009) (lf 3441009)))) (node (node (node (lf 42333143965709) (lf 8043483061248158040088) (lf 882795694166409252) (lf 42333143965709)) (node (lf 3288670225) (lf 8855419035764380090414) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717199) (lf 1157562554194542628) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 891789699281633292) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295670933) (lf 6862972507520915324956) (lf 107760058925106) (lf 14295670933)) (node (lf 4228341811) (lf 9150548940839411433544) (lf 4228341811) (lf 4228341811)) (node (lf 47834326425623) (lf 1157552661139882058) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523849851) (lf 882783599538503694) (lf 8523849851) (lf 8523849851))) (node (node (lf 8117414157133615939724) (lf 8043618172535514284062) (lf 1044943972449714246) (lf 8117414157133615939724)) (node (lf 1515681) (lf 141296371859464) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029675162) (lf 675614714251886600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 8781596016378737475604) (lf 3490077) (lf 3490077))) (node (node (lf 89464347826477860678582280) (lf 9372080988917983051816) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7969930299079227113608) (lf 725162013311025172) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925351) (lf 1071931486024613896) (lf 1925351) (lf 1925351)) (node (lf 3473789) (lf 7231871359099246788634) (lf 3473789) (lf 3473789)))) (node (node (node (lf 25840603766799) (lf 8043555118842196099096) (lf 945846089620799524) (lf 25840603766799)) (node (lf 31889461510195) (lf 8855337975369133785142) (lf 31889461510195) (lf 31889461510195)) (node (lf 7583965257) (lf 107762944606258) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074449) (lf 76973733675020) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117658348617879) (lf 8043618171436002656284) (lf 115455969345586) (lf 117658348617879)) (node (lf 4094074909) (lf 9372026965513663807564) (lf 4094074909) (lf 4094074909)) (node (lf 999917878962077846) (lf 1126015364221583442) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1144052860663447738) (lf 1044913186124136462) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 122606218076303) (lf 9298140884738121613342) (lf 9224416983027188301898) (lf 122606218076303)) (node (lf 14295834821) (lf 1157515273583230988) (lf 14295834821) (lf 14295834821)) (node (lf 14832804045) (lf 738665112927502344) (lf 14832804045) (lf 14832804045)) (node (lf 3408193) (lf 8560027923010472411158) (lf 3408193) (lf 3408193))) (node (node (lf 8560118009301034107016) (lf 9150422824656682041388) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119860593524939) (lf 88520619114516) (lf 119860593524939) (lf 119860593524939)) (node (lf 66528037642313) (lf 7305577262904345001996) (lf 66528037642313) (lf 66528037642313)) (node (lf 7600743184681767469072) (lf 7305793443383040573466) (lf 7600743184681767469072) (lf 7600743184681767469072))))) (node (node (node (node (lf 1351821) (lf 8855193839290336739344) (lf 9224416956638909235226) (lf 1351821)) (node (lf 1433647) (lf 9372080991117006307372) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 909815645750247450) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052578913616040) (lf 738667311950757900) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44531361898505) (lf 9371909843336049639448) (lf 8560172046994641551398) (lf 44531361898505)) (node (lf 101717107859607) (lf 9150485882748046737466) (lf 101717107859607) (lf 101717107859607)) (node (lf 119861130461395) (lf 1157533969039278148) (lf 119861130461395) (lf 119861130461395)) (node (lf 16980287669) (lf 693632411296284686) (lf 16980287669) (lf 16980287669))) (node (node (lf 50031738724379) (lf 9372062967922403770396) (lf 7748542345840383574084) (lf 50031738724379)) (node (lf 8523341871) (lf 9298276037806919712880) (lf 8523341871) (lf 8523341871)) (node (lf 1794139) (lf 137449758998646) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 7305658332095684329492) (lf 1056895) (lf 1056895))) (node (node (lf 3489988645) (lf 9150404808059149271080) (lf 1126027458379694184) (lf 3489988645)) (node (lf 126457663258823) (lf 1157562552583929868) (lf 126457663258823) (lf 126457663258823)) (node (lf 17114587351) (lf 8560172030501967134728) (lf 17114587351) (lf 17114587351)) (node (lf 3424599) (lf 9224254824853300346902) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11342585993) (lf 8043681215233716191248) (lf 882795691481907236) (lf 11342585993)) (node (lf 131403384938639) (lf 8855337970971087274030) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 1157532867380150308) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438094895) (lf 76973062111244) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 28589181566997) (lf 9150296715071022415900) (lf 9224416963235979001894) (lf 28589181566997)) (node (lf 12416639145) (lf 9372026955618059157562) (lf 12416639145) (lf 12416639145)) (node (lf 117112149942421) (lf 945864784204152902) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 882783596854001678) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025421) (lf 6862999530218191224862) (lf 1126007667170312260) (lf 33537051025421)) (node (lf 466993) (lf 1157516372826439688) (lf 466993) (lf 466993)) (node (lf 138003542139035) (lf 7748272096877392019464) (lf 138003542139035) (lf 138003542139035)) (node (lf 3457297) (lf 882786898744475668) (lf 3457297) (lf 3457297))) (node (node (lf 1035927981531660455) (lf 7896134297435675148328) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502125765) (lf 945844441963970574) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810649) (lf 8560235080896750436360) (lf 1810649) (lf 1810649)) (node (lf 3391859) (lf 82471291813910) (lf 3391859) (lf 3391859)))) (node (node (node (lf 41784394776589) (lf 6862900447727854010392) (lf 7453376408669798318116) (lf 41784394776589)) (node (lf 11879702697) (lf 9298276001523035996206) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491791) (lf 1157533967026012198) (lf 131406606491791) (lf 131406606491791)) (node (lf 9372026984762366017710) (lf 8781559983183671934988) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47830836387863) (lf 8043564128240474112028) (lf 1044943972181000242) (lf 47830836387863)) (node (lf 138001394393243) (lf 9298239987019668127816) (lf 138001394393243) (lf 138001394393243)) (node (lf 65426780905495) (lf 111061479899210) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615675) (lf 7453376396575170412558) (lf 8389615675) (lf 8389615675))) (node (node (lf 34636696870935) (lf 9371783745845017919518) (lf 1071965570348187718) (lf 34636696870935)) (node (lf 2105505) (lf 141296371941384) (lf 2105505) (lf 2105505)) (node (lf 8389369947) (lf 693629112761401352) (lf 8389369947) (lf 8389369947)) (node (lf 3440927) (lf 1044916485330108436) (lf 3440927) (lf 3440927))) (node (node (lf 92919941079177) (lf 8855220876281263800364) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 747686058761961492) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 6051171644292049518604) (lf 15638241445) (lf 15638241445)) (node (lf 3383707) (lf 8781397861293667696666) (lf 3383707) (lf 3383707)))) (node (node (node (lf 25290780835855) (lf 7895990173451506008088) (lf 9224416962136467374116) (lf 25290780835855)) (node (lf 29140480991253) (lf 9298077847537477845046) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448521) (lf 111061479538738) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731607728) (lf 1125976880844816396) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 13745439023113) (lf 9371783744745506291740) (lf 127550597431346) (lf 13745439023113)) (node (lf 8389107741) (lf 8855401038958056620110) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 1157555961688080488) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 1071934784022609934) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104918) (lf 9372080983420424912926) (lf 1071967769908330570) (lf 8191210140627843104918)) (node (lf 15369609413) (lf 882794047046451212) (lf 15369609413) (lf 15369609413)) (node (lf 14832738461) (lf 7453232278088559411208) (lf 14832738461) (lf 14832738461)) (node (lf 3522881) (lf 9224110709665224228886) (lf 3522881) (lf 3522881))) (node (node (lf 376876) (lf 9298059827641410191404) (lf 376876) (lf 376876)) (node (lf 1679437) (lf 1157516373765963798) (lf 1679437) (lf 1679437)) (node (lf 61579698176040) (lf 6051207673089068548108) (lf 61579698176040) (lf 61579698176040)) (node (lf 9371630615761105649680) (lf 8781532969282489057306) (lf 9371630615761105649680) (lf 9371630615761105649680))))) (node (node (node (node (lf 1613989) (lf 7600833256674315042832) (lf 1071941381629263898) (lf 1613989)) (node (lf 3154436111) (lf 7896026214343152943150) (lf 3154436111) (lf 3154436111)) (node (lf 990906280989769868) (lf 1044923634571608090) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 137454927306954) (lf 747674507313201164) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 79724190736521) (lf 6198817663272125448220) (lf 9224254833649393369126) (lf 79724190736521)) (node (lf 104465954168982) (lf 8855355991966666555450) (lf 104465954168982) (lf 104465954168982)) (node (lf 14631485651) (lf 1157552660737228868) (lf 14631485651) (lf 14631485651)) (node (lf 138555109834932) (lf 738668407570071566) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 49481915793435) (lf 7895963155152276619294) (lf 909834884787814468) (lf 49481915793435)) (node (lf 12819325087) (lf 88520082333708) (lf 12819325087) (lf 12819325087)) (node (lf 52232909840411) (lf 7305541231908302716936) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105599) (lf 909808493555761172) (lf 2105599) (lf 2105599))) (node (node (lf 12148088997) (lf 8855274917277769089064) (lf 1126030756914577518) (lf 12148088997)) (node (lf 44535120453701) (lf 725164211931660302) (lf 44535120453701) (lf 44535120453701)) (node (lf 778329) (lf 9224254817156718952456) (lf 778329) (lf 778329)) (node (lf 3375457) (lf 9224263832052555104278) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13490266249) (lf 9371864802941729341456) (lf 1044925280483164196) (lf 13490266249)) (node (lf 1071961176731410574) (lf 7896134300734210031662) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858300559) (lf 945846092506480676) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192090799) (lf 7305793435686459179020) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339658901) (lf 7379454319987958022172) (lf 1071947978699030566) (lf 99516339658901)) (node (lf 16711622837) (lf 8855355999663247949896) (lf 16711622837) (lf 16711622837)) (node (lf 8117540287063797563540) (lf 1157555959406379078) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872528070710259417144) (lf 1044913185855258638) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85837127663781805736280084) (lf 8855256897381701435422) (lf 909835983628353606) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 1157533965012746248) (lf 1564849) (lf 1564849)) (node (lf 138003676356811) (lf 9224011622776840503304) (lf 138003676356811) (lf 138003676356811)) (node (lf 3424537) (lf 9224263830953043476500) (lf 3424537) (lf 3424537))) (node (node (lf 1384489) (lf 9150548923247225389096) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 88520216379406) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777873) (lf 9224317867551502254088) (lf 1777873) (lf 1777873)) (node (lf 3449251) (lf 1125982378402955286) (lf 3449251) (lf 3449251)))) (node (node (node (lf 95118293082253) (lf 8043492068447412797464) (lf 891802894092255268) (lf 95118293082253)) (node (lf 11879686289) (lf 7379535397975390371892) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125265038) (lf 1157552658723962918) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372022478413690945710) (lf 945832894810177548) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 47281013456919) (lf 6863008536317934354460) (lf 1126008766681628722) (lf 47281013456919)) (node (lf 1126004373065261210) (lf 9372081006510169096264) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 119311441649815) (lf 1157552661676752978) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827243499579) (lf 8560199055398266290190) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52231030431771) (lf 7896134291938117009438) (lf 9224444002425929318470) (lf 52231030431771)) (node (lf 46184589230149) (lf 1157503178955145228) (lf 46184589230149) (lf 46184589230149)) (node (lf 6241820701) (lf 8559982879317617229832) (lf 6241820701) (lf 6241820701)) (node (lf 3457321) (lf 6125012669280108625942) (lf 3457321) (lf 3457321))) (node (node (lf 128104447402121) (lf 7527091331768779194412) (lf 128104447402121) (lf 128104447402121)) (node (lf 5235114059) (lf 891801246838079508) (lf 5235114059) (lf 5235114059)) (node (lf 16040927463) (lf 7748272099076415275020) (lf 16040927463) (lf 16040927463)) (node (lf 3506559) (lf 891797393312727066) (lf 3506559) (lf 3506559)))) (node (node (node (lf 113811198713999) (lf 9150404799263056248856) (lf 9224443983734231646244) (lf 113811198713999)) (node (lf 12685058213) (lf 9371873831031705026614) (lf 12685058213) (lf 12685058213)) (node (lf 16174948557) (lf 115457378631730) (lf 16174948557) (lf 16174948557)) (node (lf 974931) (lf 7231790287708884205582) (lf 974931) (lf 974931))) (node (node (lf 84628054252200188107210772) (lf 8043699236229295472668) (lf 130849266565170) (lf 84628054252200188107210772)) (node (lf 16980091067) (lf 9298239990318203011150) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 1157562558757945448) (lf 8120901705) (lf 8120901705)) (node (lf 16980598973) (lf 1125977980356444174) (lf 16980598973) (lf 16980598973))) (node (node (lf 270367) (lf 7822194198753371848744) (lf 8781695129655400267858) (lf 270367)) (node (lf 47834058006599) (lf 1157536164304470028) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604059) (lf 882780298319118344) (lf 8523604059) (lf 8523604059)) (node (lf 3457353) (lf 747680009434742806) (lf 3457353) (lf 3457353))) (node (node (lf 4094009381) (lf 9150503889449974857772) (lf 4094009381) (lf 4094009381)) (node (lf 59928551710789) (lf 1157552657650221078) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108608430249) (lf 6125012663782550487052) (lf 128108608430249) (lf 128108608430249)) (node (lf 7379400270195359711248) (lf 8560181047596826542106) (lf 7379400270195359711248) (lf 7379400270195359711248))))) (node (node (node (node (lf 40133852274697) (lf 6715398548333900709904) (lf 7231871364596804927524) (lf 40133852274697)) (node (lf 61026049777679) (lf 7527109347266800336942) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523139655) (lf 1157555956453589018) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792233005) (lf 8781397853597086302220) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674638256168252850316) (lf 6862900449926877265948) (lf 9224263840848648126502) (lf 7674638256168252850316)) (node (lf 3825655833) (lf 9371873833230728282170) (lf 3825655833) (lf 3825655833)) (node (lf 12544200349672429731860) (lf 1157555959272161348) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8523817079) (lf 738668412133474318) (lf 8523817079) (lf 8523817079))) (node (node (lf 119857371906203) (lf 7600833264370896437278) (lf 8781596042767016542276) (lf 119857371906203)) (node (lf 17114325175) (lf 725156514947497992) (lf 17114325175) (lf 17114325175)) (node (lf 67626072629275) (lf 630578721870413832) (lf 67626072629275) (lf 67626072629275)) (node (lf 3416479) (lf 1071938082557018132) (lf 3416479) (lf 3416479))) (node (node (lf 30239724216359) (lf 7896107275837910876200) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 1157516373229092878) (lf 44535120453641) (lf 44535120453641)) (node (lf 1056857) (lf 8781541966586139164680) (lf 1056857) (lf 1056857)) (node (lf 3490145) (lf 8560235088593331830806) (lf 3490145) (lf 3490145)))) (node (node (node (lf 110512261243017) (lf 6346382606463792283672) (lf 1125990074983792676) (lf 110512261243017)) (node (lf 3288719377) (lf 9371873826633658515502) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 1157555957124677668) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507191861423) (lf 882782500697964556) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117110136316053) (lf 7600833263271384809500) (lf 945863679390810162) (lf 117110136316053)) (node (lf 1531963) (lf 8855365006862502707272) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 1157562556476244038) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712016089) (lf 1125977980355887118) (lf 16712016089) (lf 16712016089))) (node (node (lf 103914386186381) (lf 7527109338470707314718) (lf 8560235114981610897478) (lf 103914386186381)) (node (lf 1548465) (lf 945830697196208136) (lf 1548465) (lf 1548465)) (node (lf 138003407855771) (lf 8559955857719852957704) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375389) (lf 909808496508747796) (lf 3375389) (lf 3375389))) (node (node (lf 31338833174537) (lf 9298239969427482083368) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 88520216461326) (lf 128107132035269) (lf 128107132035269)) (node (lf 1712289) (lf 9224416946743304585224) (lf 1712289) (lf 1712289)) (node (lf 3375485) (lf 8781388854094412939290) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13758734477) (lf 7379454317788934766616) (lf 909817292601770020) (lf 13758734477)) (node (lf 16174686353) (lf 9372080995515052818484) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 141298385207334) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184944) (lf 1044912086612508684) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 118208171548823) (lf 7379535384781250838556) (lf 1071967769371164722) (lf 118208171548823)) (node (lf 4094124085) (lf 9298113888429124780108) (lf 4094124085) (lf 4094124085)) (node (lf 122609976533143) (lf 1157555960211685458) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067032763) (lf 945833994321805326) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798350) (lf 8855401012569777553438) (lf 945866980341727306) (lf 86441664369572614550798350)) (node (lf 5637767237) (lf 1157507577001721868) (lf 5637767237) (lf 5637767237)) (node (lf 14832853205) (lf 9224065665972369047560) (lf 14832853205) (lf 14832853205)) (node (lf 3506479) (lf 9224065673668950442006) (lf 3506479) (lf 3506479))) (node (node (lf 8560118009301034123428) (lf 7527109346167288709164) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 129206509478091) (lf 1157540562887917588) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911015) (lf 639588120819515404) (lf 16040911015) (lf 16040911015)) (node (lf 6346364587667236257808) (lf 84669643505690) (lf 6346364587667236257808) (lf 6346364587667236257808)))) (node (node (node (lf 113261375783055) (lf 9371783742546483036184) (lf 909818389160411174) (lf 113261375783055)) (node (lf 31339772796967) (lf 9150548930943806783542) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948497) (lf 10805411890) (lf 16174948497) (lf 16174948497)) (node (lf 679987) (lf 666610817424326670) (lf 679987) (lf 679987))) (node (node (lf 101715094462601) (lf 9371900838335818137628) (lf 1126030756914511922) (lf 101715094462601)) (node (lf 16980091037) (lf 9372026969911710318676) (lf 16980091037) (lf 16980091037)) (node (lf 14564384969) (lf 17247944812) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634747998) (lf 675621315885056020) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1319071) (lf 7895990182247599030312) (lf 1126015363751706706) (lf 1319071)) (node (lf 5771952199) (lf 1157552656979132428) (lf 5771952199) (lf 5771952199)) (node (lf 6376054815) (lf 1044909887320375304) (lf 6376054815) (lf 6376054815)) (node (lf 3490125) (lf 1044917583901769750) (lf 3490125) (lf 3490125))) (node (node (lf 59926403915789) (lf 9371873825534146887724) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 141297311465494) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803241) (lf 693631316348059660) (lf 136905372803241) (lf 136905372803241)) (node (lf 9371648630159615164432) (lf 909811795043631130) (lf 9371648630159615164432) (lf 9371648630159615164432)))))) (node (node (node (node (node (lf 1351817) (lf 7600770206279531741200) (lf 9224317877447106904090) (lf 1351817)) (node (lf 103365905588364) (lf 9372026947921477763116) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724082829) (lf 882794047985975322) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855486620552901755048) (lf 7305649320498383061004) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 26939175854093) (lf 9371864807339775852568) (lf 91267384360998) (lf 26939175854093)) (node (lf 65424633258023) (lf 9372080996614564446262) (lf 65424633258023) (lf 65424633258023)) (node (lf 6107619411) (lf 137449758998578) (lf 6107619411) (lf 6107619411)) (node (lf 16711852213) (lf 7453160223793056235534) (lf 16711852213) (lf 16711852213))) (node (node (lf 1269787) (lf 9298140883638609985564) (lf 8781541999571487998020) (lf 1269787)) (node (lf 4228309023) (lf 9372062999808240975958) (lf 4228309023) (lf 4228309023)) (node (lf 14564368537) (lf 141303217045614) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118423230) (lf 738671709997269012) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 29140078370853) (lf 7379517376979811090472) (lf 127551268552808) (lf 29140078370853)) (node (lf 127008023109831) (lf 1157555955514064908) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070927) (lf 7305793433487435923464) (lf 14967070927) (lf 14967070927)) (node (lf 3424597) (lf 7305793441184017317910) (lf 3424597) (lf 3424597)))) (node (node (node (lf 39585103085577) (lf 9371783738148436525072) (lf 8781397866791225835556) (lf 39585103085577)) (node (lf 131403519221903) (lf 9297996778346138517550) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197556239) (lf 1157516374705487908) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574799) (lf 909804095509250060) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46731190542357) (lf 7895918118056491204636) (lf 1044926380263669798) (lf 46731190542357)) (node (lf 8120639529) (lf 9371927876426256826426) (lf 8120639529) (lf 8120639529)) (node (lf 14832804051) (lf 1126007667640188996) (lf 14832804051) (lf 14832804051)) (node (lf 66528440148023) (lf 747675610717143054) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15944730714125) (lf 6862972508620426952734) (lf 9224416979728653418564) (lf 15944730714125)) (node (lf 516153) (lf 725164211529007112) (lf 516153) (lf 516153)) (node (lf 138003542139091) (lf 639585917232857096) (lf 138003542139091) (lf 138003542139091)) (node (lf 3383707) (lf 7748515297854340235284) (lf 3383707) (lf 3383707))) (node (node (lf 127005338443943) (lf 8855355982071061905448) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877768) (lf 891801246435426318) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1827025) (lf 909801898767892488) (lf 1827025) (lf 1827025)) (node (lf 3457393) (lf 1044917584841736214) (lf 3457393) (lf 3457393)))) (node (node (node (lf 42334217707533) (lf 9371648634557661675544) (lf 8781532974780047196196) (lf 42334217707533)) (node (lf 7583703081) (lf 9150666020136072118318) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491847) (lf 141298384650278) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773452463) (lf 891789699952721932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087519273109) (lf 7379481341585722294300) (lf 1126007667169984562) (lf 954862087519273109)) (node (lf 3959840795) (lf 9371909869724328706120) (lf 3959840795) (lf 3959840795)) (node (lf 65426781003799) (lf 111061479817290) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979483) (lf 8781532962685419290638) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8117414157133615890572) (lf 8855274911780210950174) (lf 8781695123058330501190) (lf 8117414157133615890572)) (node (lf 2105529) (lf 1071945231127920648) (lf 2105529) (lf 2105529)) (node (lf 9224371956933029609626) (lf 7748308125674411048968) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 945837293527777300) (lf 3522845) (lf 3522845))) (node (node (lf 89464347826477860678565896) (lf 6862972516317008347180) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560226109437932765320) (lf 725164212334313492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15705358564) (lf 9224443968341068857352) (lf 15705358564) (lf 15705358564)) (node (lf 3506557) (lf 7305658335394219212826) (lf 3506557) (lf 3506557)))) (node (node (node (lf 43432789811215) (lf 8855211858086892765208) (lf 9224317882944665042980) (lf 43432789811215)) (node (lf 1482805) (lf 9150485880549023481910) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 141300398063666) (lf 5436416017) (lf 5436416017)) (node (lf 132506789224625) (lf 1125976880844734476) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117659959230615) (lf 8855274910680699322396) (lf 1071972167417741362) (lf 117659959230615)) (node (lf 8389107765) (lf 9298276018015710412876) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 1157562557281550418) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663316666) (lf 8781695092272004923406) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 105014031999119) (lf 9371927861033094037534) (lf 1071967769371443274) (lf 105014031999119)) (node (lf 15369576645) (lf 747686058225090572) (lf 15369576645) (lf 15369576645)) (node (lf 16980353237) (lf 738665113598590984) (lf 16980353237) (lf 16980353237)) (node (lf 3440961) (lf 738672809508896790) (lf 3440961) (lf 3440961))) (node (node (lf 3959808045) (lf 9371783753541599313964) (lf 3959808045) (lf 3959808045)) (node (lf 128656686547147) (lf 1125988427461771284) (lf 128656686547147) (lf 128656686547147)) (node (lf 66528037642281) (lf 8559955859918876213260) (lf 66528037642281) (lf 66528037642281)) (node (lf 8043465042451602014224) (lf 7748515301152875118618) (lf 8043465042451602014224) (lf 8043465042451602014224))))) (node (node (node (node (lf 1613965) (lf 6420241635954756255760) (lf 1071941381092376602) (lf 1613965)) (node (lf 3288719399) (lf 7379508373079091216430) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989769924) (lf 1157536165243994138) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16846282987) (lf 8781388846397831544844) (lf 16846282987) (lf 16846282987))) (node (node (lf 82209907429036952849072140) (lf 9372026936926361485336) (lf 882796793678037030) (lf 82209907429036952849072140)) (node (lf 105015642742935) (lf 9298059835337991585850) (lf 105015642742935) (lf 105015642742935)) (node (lf 119861130461395) (lf 1157536168062566468) (lf 119861130461395) (lf 119861130461395)) (node (lf 15369674933) (lf 7748326143371455447054) (lf 15369674933) (lf 15369674933))) (node (node (lf 50031738740763) (lf 9372080982320913285148) (lf 8560199085085080240196) (lf 50031738740763)) (node (lf 8523341855) (lf 9372063014101892137072) (lf 8523341855) (lf 8523341855)) (node (lf 51133398278171) (lf 141304022384758) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056893) (lf 747678909923115028) (lf 1056893) (lf 1056893))) (node (node (lf 3490021413) (lf 9371765736944066543656) (lf 130849803452524) (lf 3490021413)) (node (lf 126458200129735) (lf 725160913396727822) (lf 126458200129735) (lf 126458200129735)) (node (lf 14967038111) (lf 882780301003620360) (lf 14967038111) (lf 14967038111)) (node (lf 3359067) (lf 7453376400973216923670) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13490069641) (lf 7600977371862391160848) (lf 891802890870865956) (lf 13490069641)) (node (lf 855780697969049742) (lf 9150485876150976970798) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100949364644900102929432590) (lf 1157533966891794468) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69276749652014) (lf 1071933684510507020) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 46181367611413) (lf 9297870667660967264284) (lf 1071947978162143270) (lf 46181367611413)) (node (lf 12416639129) (lf 9372062984415078187066) (lf 12416639129) (lf 12416639129)) (node (lf 14295916693) (lf 1157540566243360838) (lf 14295916693) (lf 14295916693)) (node (lf 69826975031351) (lf 891790796242960398) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 51129237069837) (lf 7379508364282998194206) (lf 1071964471373447236) (lf 51129237069837)) (node (lf 96718788214909369626001440) (lf 88519813251080) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245066955) (lf 8559928836122088685576) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490065) (lf 9224254823753788719124) (lf 3490065) (lf 3490065))) (node (node (lf 126455515512999) (lf 8855364989270316662824) (lf 126455515512999) (lf 126455515512999)) (node (lf 128106595147973) (lf 1157540562485264398) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810641) (lf 945830695786921992) (lf 1810641) (lf 1810641)) (node (lf 3473779) (lf 1125982378402873366) (lf 3473779) (lf 3473779)))) (node (node (node (lf 41784394874893) (lf 7379409281792660979736) (lf 7748524313849688014884) (lf 41784394874893)) (node (lf 11879702673) (lf 9372062977818008420398) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297862) (lf 1157536166049300518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 909804098462236684) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47832447000599) (lf 6862999529118679597084) (lf 108858899480626) (lf 47832447000599)) (node (lf 138001528610971) (lf 9372026963314640552008) (lf 138001528610971) (lf 138001528610971)) (node (lf 103367511432038939215151126) (lf 141300801126474) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727731871803) (lf 891790798793261070) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52228882915351) (lf 8043681222930297585694) (lf 108859570880582) (lf 52228882915351)) (node (lf 9445588753034933305504) (lf 1125988426656464904) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869853) (lf 7231817306008113594376) (lf 6241869853) (lf 6241869853)) (node (lf 3522847) (lf 81371780186132) (lf 3522847) (lf 3522847))) (node (node (lf 128104447402149) (lf 9371729710346070769708) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 1157516373631746068) (lf 1663051) (lf 1663051)) (node (lf 1876165) (lf 639588116256112652) (lf 1876165) (lf 1876165)) (node (lf 3408255) (lf 747682208457998362) (lf 3408255) (lf 3408255)))) (node (node (node (lf 42882966880271) (lf 7379508360984463310872) (lf 90167873208356) (lf 42882966880271)) (node (lf 31339638464533) (lf 9371864823832450269238) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948559) (lf 141300800766002) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464106941382832) (lf 5534689832924518449166) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 31337759301653) (lf 8043681221830785957916) (lf 1071984262045827122) (lf 31337759301653)) (node (lf 12685107381) (lf 9150548944137946316878) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 127554154315880) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227553852) (lf 78073245302798) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 8191210140627843104910) (lf 6862963506918730334248) (lf 9224444004624952574026) (lf 8191210140627843104910)) (node (lf 15369674949) (lf 1157532865769537548) (lf 15369674949) (lf 15369674949)) (node (lf 16980353181) (lf 7748380183268449107976) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 747680004871340054) (lf 3547567) (lf 3547567))) (node (node (lf 475180) (lf 9371846803936382615596) (lf 475180) (lf 475180)) (node (lf 44535388921925) (lf 88520752775190) (lf 44535388921925) (lf 44535388921925)) (node (lf 65977744687144) (lf 675616913275142156) (lf 65977744687144) (lf 65977744687144)) (node (lf 5829873768000938803216) (lf 882790197279359002) (lf 5829873768000938803216) (lf 5829873768000938803216))))) (node (node (node (node (lf 882795696851353736) (lf 7895981161854204739600) (lf 9224443978236673507354) (lf 882795696851353736)) (node (lf 7449468967) (lf 8855256906177794457646) (lf 7449468967) (lf 7449468967)) (node (lf 990904631520952460) (lf 1157552657918656538) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930637) (lf 7231871351402665394188) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 97316511015053) (lf 6346391615862070296604) (lf 7748524314949199642662) (lf 97316511015053)) (node (lf 101167352037526) (lf 9298077849736501100602) (lf 101167352037526) (lf 101167352037526)) (node (lf 1744981) (lf 107762944933956) (lf 1744981) (lf 1744981)) (node (lf 136354744402100) (lf 7231862345302922264590) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 49481915809819) (lf 8043537107742221467678) (lf 9224281871739832057924) (lf 49481915809819)) (node (lf 17114325179) (lf 88520216551438) (lf 17114325179) (lf 17114325179)) (node (lf 67626072694859) (lf 7453115184498247565320) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105597) (lf 945837291111596052) (lf 2105597) (lf 2105597))) (node (node (lf 12148121765) (lf 9150422822457658785832) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 1157509776159227918) (lf 48933166964805) (lf 48933166964805)) (node (lf 778321) (lf 7453376393276635529224) (lf 778321) (lf 778321)) (node (lf 3408225) (lf 8781559988681230073878) (lf 3408225) (lf 3408225)))) (node (node (node (lf 92919001391241) (lf 9372026932528314974224) (lf 90167201644580) (lf 92919001391241)) (node (lf 8781505959783715618958) (lf 8855364992568851546158) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967751) (lf 1044925284308811812) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735783) (lf 7453367388276404027404) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525703317) (lf 8043537106642709839900) (lf 1125991174495977510) (lf 117108525703317)) (node (lf 12416524441) (lf 9150503904843137646664) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 108862456643654) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259286072) (lf 78072573739022) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 85837127663781805736280076) (lf 9150404802561591132190) (lf 8781560015069509140550) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 909815644542287880) (lf 1564833) (lf 1564833)) (node (lf 138003676356763) (lf 666607514997129224) (lf 138003676356763) (lf 138003676356763)) (node (lf 3473689) (lf 7748542319452104507412) (lf 3473689) (lf 3473689))) (node (node (lf 31338833174565) (lf 9371909852132142661672) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906183) (lf 141296774512654) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105561) (lf 1044909887589253128) (lf 2105561) (lf 2105561)) (node (lf 3473785) (lf 738675004639838234) (lf 3473785) (lf 3473785)))) (node (node (node (lf 112710479126669) (lf 8855148807692109463576) (lf 9224263839749136498724) (lf 112710479126669)) (node (lf 16174686381) (lf 8043618184630142189620) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 141298385125414) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 8781596011980690964492) (lf 1974385) (lf 1974385))) (node (node (lf 47282624069655) (lf 7379517370382741323804) (lf 945866977925742642) (lf 47282624069655)) (node (lf 1126004373065261210) (lf 8855365009061525962828) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122609976631495) (lf 115459526328402) (lf 122609976631495) (lf 122609976631495)) (node (lf 8255135803) (lf 909805197973864462) (lf 8255135803) (lf 8255135803))) (node (node (lf 86440483642843358226989070) (lf 8043708244528061857822) (lf 1126008766682021958) (lf 86440483642843358226989070)) (node (lf 46184589230149) (lf 725160913262510092) (lf 46184589230149) (lf 46184589230149)) (node (lf 8389369933) (lf 693629116653715464) (lf 8389369933) (lf 8389369933)) (node (lf 3506477) (lf 693636809342795798) (lf 3506477) (lf 3506477))) (node (node (lf 128105521160357) (lf 8855256905078282829868) (lf 128105521160357) (lf 128105521160357)) (node (lf 6040420427) (lf 1157533965818052628) (lf 6040420427) (lf 6040420427)) (node (lf 15638257863) (lf 8559928838321111941132) (lf 15638257863) (lf 15638257863)) (node (lf 3539327) (lf 909811792090644506) (lf 3539327) (lf 3539327)))) (node (node (node (lf 113811198828687) (lf 9371765728147973521432) (lf 1125990074984349732) (lf 113811198828687)) (node (lf 12148056213) (lf 9371900852629469298742) (lf 12148056213) (lf 12148056213)) (node (lf 14027432081) (lf 141301337702450) (lf 14027432081) (lf 14027432081)) (node (lf 974899) (lf 7453151216593801478158) (lf 974899) (lf 974899))) (node (node (lf 84628054252200188107210760) (lf 9371864809538799108124) (lf 7919730738) (lf 84628054252200188107210760)) (node (lf 12685058221) (lf 9372026966613175435342) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 130852689133676) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606779068) (lf 675621311321653268) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270365) (lf 8855211866882985787432) (lf 1044950570190569554) (lf 270365)) (node (lf 47284235075655) (lf 945844441829752844) (lf 47284235075655) (lf 47284235075655)) (node (lf 6376087583) (lf 891787497708077064) (lf 6376087583) (lf 6376087583)) (node (lf 3490121) (lf 882787994900512790) (lf 3490121) (lf 3490121))) (node (node (lf 3020201997) (lf 9371864818334892130348) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 141297311383574) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388489) (lf 693631311784656908) (lf 132506789388489) (lf 132506789388489)) (node (lf 7600761199080276983824) (lf 8781541976481743814682) (lf 7600761199080276983824) (lf 7600761199080276983824))))) (node (node (node (node (lf 40134926016521) (lf 7527055287578597376016) (lf 7305658340891777351716) (lf 40134926016521)) (node (lf 61027123585039) (lf 7600896323561772761134) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523106831) (lf 88521021767706) (lf 44535523106831) (lf 44535523106831)) (node (lf 61579966644268) (lf 747674511876603916) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 7674638256168252850312) (lf 7379409283991684235292) (lf 8560199068592405823526) (lf 7674638256168252850312)) (node (lf 8120639543) (lf 8043735281518988918842) (lf 8120639543) (lf 8120639543)) (node (lf 12544200349672429617172) (lf 107762945015876) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8121147479) (lf 9224110705267177717774) (lf 8121147479) (lf 8121147479))) (node (node (lf 981886983952629915) (lf 7895981169550786134046) (lf 945863681806843972) (lf 981886983952629915)) (node (lf 12819226783) (lf 1157502079175065608) (lf 12819226783) (lf 12819226783)) (node (lf 104576584825608357357961290) (lf 8781280757807751200776) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3449251) (lf 81371779710996) (lf 3449251) (lf 3449251))) (node (node (lf 3087335463) (lf 8043681228427855724584) (lf 3087335463) (lf 3087335463)) (node (lf 48933166964745) (lf 88520215904270) (lf 48933166964745) (lf 48933166964745)) (node (lf 729121) (lf 891787500929466376) (lf 729121) (lf 729121)) (node (lf 3514795) (lf 8781596017478249103382) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652559497) (lf 6862891440528599253016) (lf 7305793448880598712356) (lf 900812294652559497)) (node (lf 7583703087) (lf 8855401021365870575662) (lf 7583703087) (lf 7583703087)) (node (lf 131405532717255) (lf 90170758971428) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485263) (lf 9224254819355742208012) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12147990677) (lf 8043555121041219354652) (lf 1044942872669356082) (lf 12147990677)) (node (lf 4094124083) (lf 9150512912042392404040) (lf 4094124083) (lf 4094124083)) (node (lf 65427317907539) (lf 945866983227408458) (lf 65427317907539) (lf 65427317907539)) (node (lf 16711884985) (lf 7453367389375915655182) (lf 16711884985) (lf 16711884985))) (node (node (lf 121506572230797) (lf 7600896314765679738910) (lf 945864780647383110) (lf 121506572230797)) (node (lf 1548449) (lf 1157540562082611208) (lf 1548449) (lf 1548449)) (node (lf 138003407790235) (lf 666607518889443336) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391773) (lf 9224281845351552991252) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241161) (lf 9372026945722454507560) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 141296774594574) (lf 128107668906181) (lf 128107668906181)) (node (lf 9445732885817342951584) (lf 1071931485487726600) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391869) (lf 738675009203240986) (lf 3391869) (lf 3391869)))) (node (node (node (lf 112711552966797) (lf 7895963151853741735960) (lf 9224281854147646013476) (lf 112711552966797)) (node (lf 3691421747) (lf 7527109351664846848054) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 1125991177113255974) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991998988336) (lf 8781695091172493295628) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118209782161559) (lf 7527109337371195686940) (lf 111058593857586) (lf 118209782161559)) (node (lf 4094124077) (lf 9298122895628379537484) (lf 4094124077) (lf 4094124077)) (node (lf 999917878962176198) (lf 115459526410322) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204578660539) (lf 8781596013080202592270) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86441664369572614550765582) (lf 9371909846634584522782) (lf 9224317903835385970762) (lf 86441664369572614550765582)) (node (lf 117111747322053) (lf 725164211797442572) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853197) (lf 738665109035188232) (lf 14832853197) (lf 14832853197)) (node (lf 3522863) (lf 738672805616582678) (lf 3522863) (lf 3522863))) (node (node (lf 8560081976655523119240) (lf 7896044227642150830124) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 129207314784459) (lf 1044923634168954900) (lf 129207314784459) (lf 129207314784459)) (node (lf 15503777959) (lf 5682263784414951669772) (lf 15503777959) (lf 15503777959)) (node (lf 6420151563962208682000) (lf 1071941381091901466) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 927837191354318991) (lf 7822320290746845429784) (lf 945847186716246054) (lf 927837191354318991)) (node (lf 31339772698647) (lf 9371909859828724056118) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855378520966094717072) (lf 17247862834) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1666398940255895602) (lf 666610818095415310) (lf 1666398940255895602) (lf 1666398940255895602))) (node (node (lf 7969714099905612644488) (lf 8043744272225569259548) (lf 137447141720114) (lf 7969714099905612644488)) (node (lf 4228341815) (lf 9372081013107238862932) (lf 4228341815) (lf 4228341815)) (node (lf 16711885015) (lf 137449758998636) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186634616894) (lf 7231817312605183361044) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319069) (lf 8855220874082240544808) (lf 1071972167954841682) (lf 1319069)) (node (lf 5772001351) (lf 88520082161676) (lf 5772001351) (lf 5772001351)) (node (lf 8523604047) (lf 74774038855688) (lf 8523604047) (lf 8523604047)) (node (lf 3359055) (lf 82470620250134) (lf 3359055) (lf 3359055))) (node (node (lf 90673421238059478307602444) (lf 9371900847131911159852) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344237589254090412032012) (lf 1157562553255018518) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789159081) (lf 9224065668171392303116) (lf 132506789159081) (lf 132506789159081)) (node (lf 6346391609265000529936) (lf 8560235090792355086362) (lf 6346391609265000529936) (lf 6346391609265000529936)))))) (node (node (node (node (node (lf 1613961) (lf 7895918111459421437968) (lf 1044919783193903130) (lf 1613961)) (node (lf 103365704188044) (lf 9298276000423524368428) (lf 103365704188044) (lf 103365704188044)) (node (lf 121509793849541) (lf 891801247240732698) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150634525732254580904) (lf 7453223273088327909388) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44531361898509) (lf 8043744270026546003992) (lf 1125991174495420454) (lf 44531361898509)) (node (lf 65424633258007) (lf 7527172404258653405242) (lf 65424633258007) (lf 65424633258007)) (node (lf 49483795300435) (lf 141304022384690) (lf 49483795300435) (lf 49483795300435)) (node (lf 16980418773) (lf 675618016679084046) (lf 16980418773) (lf 16980418773))) (node (node (lf 32437673631771) (lf 9371927859933582409756) (lf 891820486278299716) (lf 32437673631771)) (node (lf 8523341879) (lf 9372081014206750490710) (lf 8523341879) (lf 8523341879)) (node (lf 16711885001) (lf 1126030759531855982) (lf 16711885001) (lf 16711885001)) (node (lf 1153061708313116862) (lf 9224110708565712601108) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 28590255439909) (lf 7896026211044618059816) (lf 1126027458379612264) (lf 28590255439909)) (node (lf 1035945575865450695) (lf 88520082243596) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 14967070879) (lf 7453367386077380771848) (lf 14967070879) (lf 14967070879)) (node (lf 3473749) (lf 882787997585014806) (lf 3473749) (lf 3473749)))) (node (node (node (lf 39585103151113) (lf 7822320286348798918672) (lf 747687706016137252) (lf 39585103151113)) (node (lf 105015105872015) (lf 9371783754641110941742) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104501263) (lf 90170758414372) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826572574767) (lf 945832893065084940) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 8043492070646436053020) (lf 8781695105466144456742) (lf 46732801155093)) (node (lf 8120639513) (lf 9150666026733141884986) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785941) (lf 1157562556342026308) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523800663) (lf 747675611388231694) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537051025429) (lf 7895990176750040891422) (lf 1071964470836559940) (lf 33537051025429)) (node (lf 516145) (lf 738678858701897736) (lf 516145) (lf 516145)) (node (lf 121510733439131) (lf 7231763262812585050120) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408145) (lf 8560172037099036901396) (lf 3408145) (lf 3408145))) (node (node (lf 127005875314855) (lf 9298077839840896450600) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 1157533965415399438) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105567) (lf 909801899438981128) (lf 2105567) (lf 2105567)) (node (lf 3482023) (lf 9224416954439885979670) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42334217805837) (lf 6198817661073102192664) (lf 882795694837497892) (lf 42334217805837)) (node (lf 7583703057) (lf 9298239972726016966702) (lf 7583703057) (lf 7583703057)) (node (lf 122609439662223) (lf 882796797234806822) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773255855) (lf 9224263826554996965388) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1237015) (lf 7527055294175667142684) (lf 909835981346619442) (lf 1237015)) (node (lf 8254873651) (lf 9150566955237920948296) (lf 8254873651) (lf 8254873651)) (node (lf 52232641372183) (lf 141300801044554) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827377979451) (lf 882783600209592334) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1302559) (lf 9150422816960100646942) (lf 1044943973120802886) (lf 1302559)) (node (lf 1450145) (lf 1071931486762811400) (lf 1450145) (lf 1450145)) (node (lf 6241869909) (lf 675614718144200712) (lf 6241869909) (lf 6241869909)) (node (lf 3359007) (lf 9224317874148572020756) (lf 3359007) (lf 3359007))) (node (node (lf 97318121824421) (lf 7527055302971760164908) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262138234951729288) (lf 738678859507204116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908965) (lf 1125974681821560840) (lf 1908965) (lf 1908965)) (node (lf 3539325) (lf 7748380193164053757978) (lf 3539325) (lf 3539325)))) (node (node (node (lf 43433863553039) (lf 9371720692151699734552) (lf 1044925280752042020) (lf 43433863553039)) (node (lf 31339638579237) (lf 9371846809433940754486) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965201) (lf 108862456250418) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731804368) (lf 1071933685047869452) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 117659959279767) (lf 9150422815860589019164) (lf 115456640434226) (lf 117659959279767)) (node (lf 4094009373) (lf 9372062994310682837068) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 141302814310504) (lf 5973401673) (lf 5973401673)) (node (lf 1135045110511911098) (lf 1044913186795225102) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 122606218043535) (lf 9298239963929923944478) (lf 111058594136138) (lf 122606218043535)) (node (lf 125908377247941) (lf 1157516373094875148) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832803997) (lf 747672308289945608) (lf 14832803997) (lf 14832803997)) (node (lf 3473729) (lf 8781388851895389683734) (lf 3473729) (lf 3473729))) (node (node (lf 3892690988) (lf 7527172396562072010796) (lf 3892690988) (lf 3892690988)) (node (lf 128657491853515) (lf 1157509776696098838) (lf 128657491853515) (lf 128657491853515)) (node (lf 62129453998121) (lf 666609718583787532) (lf 62129453998121) (lf 62129453998121)) (node (lf 8855121781696298680336) (lf 8560172040397571784730) (lf 8855121781696298680336) (lf 8855121781696298680336))))) (node (node (node (node (lf 1351829) (lf 6862963493724590800912) (lf 84670315069466) (lf 1351829)) (node (lf 3288719375) (lf 6863008546213539004462) (lf 3288719375) (lf 3288719375)) (node (lf 8117504253868195217548) (lf 945844442769276954) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 738667312621846540) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849072136) (lf 9372062965723380514840) (lf 8781532975879558823974) (lf 82209907429036952849072136)) (node (lf 855785096552431766) (lf 9371846811632964010042) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14363033811) (lf 945863684692525124) (lf 14363033811) (lf 14363033811)) (node (lf 138555109966036) (lf 8559982882616152113166) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 31887850700827) (lf 6715371534432717832222) (lf 909834884116725828) (lf 31887850700827)) (node (lf 12819325111) (lf 9372081028500401651824) (lf 12819325111) (lf 12819325111)) (node (lf 51133398212635) (lf 5682227753418909384712) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056889) (lf 882786895388885012) (lf 1056889) (lf 1056889))) (node (node (lf 99517413531813) (lf 7379535391378320605224) (lf 1126030756914511980) (lf 99517413531813)) (node (lf 126458200178887) (lf 725162012908371982) (lf 126458200178887) (lf 126458200178887)) (node (lf 14966972575) (lf 8781532959386884407304) (lf 14966972575) (lf 14966972575)) (node (lf 3391835) (lf 891795196839772182) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11342651529) (lf 7896125277042280857616) (lf 909817289648783396) (lf 11342651529)) (node (lf 1071961176731410598) (lf 9298077843139431333934) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912858300615) (lf 909817295487451172) (lf 114912858300615) (lf 114912858300615)) (node (lf 61580100878382) (lf 76973733199884) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 46182978224149) (lf 9371657643955939688476) (lf 91267384836134) (lf 46182978224149)) (node (lf 16711622839) (lf 9372080998813587701818) (lf 16711622839) (lf 16711622839)) (node (lf 14564368581) (lf 1157552660871446598) (lf 14564368581) (lf 14564368581)) (node (lf 2039929) (lf 909805195020877838) (lf 2039929) (lf 2039929))) (node (node (lf 51129237020685) (lf 8043591150937750011934) (lf 9224444001326417690692) (lf 51129237020685)) (node (lf 1564861) (lf 882794046778015752) (lf 1564861) (lf 1564861)) (node (lf 138003676356819) (lf 639585921125171208) (lf 138003676356819) (lf 138003676356819)) (node (lf 3522833) (lf 7453376399873705295892) (lf 3522833) (lf 3522833))) (node (node (lf 126456052383911) (lf 9150512894450206359592) (lf 126456052383911) (lf 126456052383911)) (node (lf 110514274869385) (lf 1044923633766301710) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105565) (lf 8781596009781667708936) (lf 2105565) (lf 2105565)) (node (lf 3408249) (lf 1071939182606008342) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10537279629) (lf 7600770210677578252312) (lf 891802893421166628) (lf 10537279629)) (node (lf 16174686383) (lf 9372080992216517935150) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 1157540564095877158) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762365821102) (lf 9224281840953506480140) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 47832447049751) (lf 7379508363183486566428) (lf 1071965570347876402) (lf 47832447049751)) (node (lf 104466222637210) (lf 9298276015816687157320) (lf 104466222637210) (lf 104466222637210)) (node (lf 119311441748167) (lf 1157562556744679498) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523833435) (lf 891790799464349710) (lf 8523833435) (lf 8523833435))) (node (node (lf 34636696870927) (lf 7600977379558972555294) (lf 1126008766681940038) (lf 34636696870927)) (node (lf 1613893) (lf 1157562552315494408) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 7305604282303086018568) (lf 6241820749) (lf 6241820749)) (node (lf 3408169) (lf 1071938083094380564) (lf 3408169) (lf 3408169))) (node (node (lf 128104984289447) (lf 6862999537914772619308) (lf 128104984289447) (lf 128104984289447)) (node (lf 50033081294923) (lf 88520618557460) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876133) (lf 7231763265011608305676) (lf 1876133) (lf 1876133)) (node (lf 3441023) (lf 9224119719063502241818) (lf 3441023) (lf 3441023)))) (node (node (node (lf 42884040622095) (lf 7896026202248525037592) (lf 1125990074984267812) (lf 42884040622095)) (node (lf 11363464596172608667668) (lf 7896134305132256542774) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027448465) (lf 115454224252961) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011328954544) (lf 5682263785514463297550) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 48929945346069) (lf 9150485866255372320796) (lf 127551268519986) (lf 48929945346069)) (node (lf 12685107373) (lf 9371909873022863589454) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 141302814392424) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227422780) (lf 1125977980356362254) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8191210140627843072142) (lf 7379472340983537303592) (lf 1126010965705277514) (lf 8191210140627843072142)) (node (lf 1026937276964864197) (lf 891801246301208588) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6376087639) (lf 8781397851398063046664) (lf 6376087639) (lf 6376087639)) (node (lf 3375433) (lf 7453232285785140805654) (lf 3375433) (lf 3375433))) (node (node (lf 475182) (lf 7600977387255553949740) (lf 475182) (lf 475182)) (node (lf 59928820162635) (lf 141297310908438) (lf 59928820162635) (lf 59928820162635)) (node (lf 132506789404873) (lf 7305586270103599759372) (lf 132506789404873) (lf 132506789404873)) (node (lf 6420169578360718196752) (lf 9224254827052323602458) (lf 6420169578360718196752) (lf 6420169578360718196752))))) (node (node (node (node (lf 1122313) (lf 8855211853688846254096) (lf 1125984577426210842) (lf 1122313)) (node (lf 4228243471) (lf 9150404811357684154414) (lf 4228243471) (lf 4228243471)) (node (lf 990906280989720716) (lf 88521021685786) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727060930605) (lf 7305658327697637818380) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697059469) (lf 6420178592157042720796) (lf 891803992932794406) (lf 114908697059469)) (node (lf 855785096552431766) (lf 8043708259921224646714) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 46734814781461) (lf 141300398391364) (lf 46734814781461) (lf 46734814781461)) (node (lf 138553767657652) (lf 8560027918612425900046) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 120409073901723) (lf 6862963501421172195358) (lf 8560235113882099269700) (lf 120409073901723)) (node (lf 12819292335) (lf 88520619204628) (lf 12819292335) (lf 12819292335)) (node (lf 50033349713947) (lf 7748263089678137262088) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105593) (lf 1044916484390141972) (lf 2105593) (lf 2105593))) (node (node (lf 1026919682631073957) (lf 9371783751342576058408) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259987013) (lf 738678859104550926) (lf 57729259987013) (lf 57729259987013)) (node (lf 761945) (lf 7748524298456525225992) (lf 761945) (lf 761945)) (node (lf 3440993) (lf 909809596020375574) (lf 3440993) (lf 3440993)))) (node (node (node (lf 110511187435657) (lf 9372080975723843518480) (lf 1071946878650040356) (lf 110511187435657)) (node (lf 1071961176664227982) (lf 9150512897748741242926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858267791) (lf 1157552658589745188) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735759) (lf 7748515293456293724172) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12147957909) (lf 6862963500321660567580) (lf 891820483057057842) (lf 12147957909)) (node (lf 16711622809) (lf 9298077857433082495048) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587207) (lf 141300532691014) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 1071934784022134798) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736230924) (lf 9371765731446508404766) (lf 909835984299442246) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 945830694041690120) (lf 2105535) (lf 2105535)) (node (lf 138003407855819) (lf 7231790284410349322248) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490073) (lf 8560199058696801173524) (lf 3490073) (lf 3490073))) (node (node (lf 22542605918217) (lf 9150566937645734903848) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125705) (lf 1071945231530573838) (lf 119310502125705) (lf 119310502125705)) (node (lf 1777825) (lf 8781695088973470040072) (lf 1777825) (lf 1777825)) (node (lf 3506553) (lf 7231862351899992031258) (lf 3506553) (lf 3506553)))) (node (node (node (lf 112711552868493) (lf 9371657641756916432920) (lf 8560199067492894195748) (lf 112711552868493)) (node (lf 11879653521) (lf 9371864822732938641460) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 1071947981584711718) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 945832895481266188) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47282624118807) (lf 8043600157037493141532) (lf 1044946171204288562) (lf 47282624118807)) (node (lf 137451571470490) (lf 9298086866831360507980) (lf 137451571470490) (lf 137451571470490)) (node (lf 122609976631447) (lf 115457378844754) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204713140459) (lf 9224281842053018107918) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 86441664234464075638292494) (lf 8043735266125826129950) (lf 945866979670638666) (lf 86441664234464075638292494)) (node (lf 5100863557) (lf 1157506477490077708) (lf 5100863557) (lf 5100863557)) (node (lf 6241755165) (lf 8781343808202534502408) (lf 6241755165) (lf 6241755165)) (node (lf 3359023) (lf 693636813235109910) (lf 3359023) (lf 3359023))) (node (node (lf 128104447385737) (lf 9371765739143089799212) (lf 128104447385737) (lf 128104447385737)) (node (lf 6040436811) (lf 909815645347594260) (lf 6040436811) (lf 6040436811)) (node (lf 15638257831) (lf 639588120148426764) (lf 15638257831) (lf 15638257831)) (node (lf 5756068777307456864272) (lf 945840589646479386) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 95668115996815) (lf 7379535382582227583000) (lf 882796790993535014) (lf 95668115996815)) (node (lf 846777897163456660) (lf 8043744286519220420662) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16174948553) (lf 127554154201138) (lf 16174948553) (lf 16174948553)) (node (lf 1007699) (lf 7748299121773691174926) (lf 1007699) (lf 1007699))) (node (node (lf 84628054252200188107194376) (lf 8043708243428550230044) (lf 137447141638194) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 9372081009808703979598) (lf 16980091061) (lf 16980091061)) (node (lf 8120901657) (lf 141303216980076) (lf 8120901657) (lf 8120901657)) (node (lf 69827243729007) (lf 7305586274501646270484) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270361) (lf 7379481348182792060968) (lf 1071972167417954386) (lf 270361)) (node (lf 47284235075655) (lf 1157540562351046668) (lf 47284235075655) (lf 47284235075655)) (node (lf 6376054863) (lf 909801896485994504) (lf 6376054863) (lf 6376054863)) (node (lf 3391821) (lf 891795194289471510) (lf 3391821) (lf 3391821))) (node (node (lf 7315234853) (lf 8855364991469339918380) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710733) (lf 1157555956185153558) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108474212521) (lf 7305604284502109274124) (lf 128108474212521) (lf 128108474212521)) (node (lf 7895909104260166680592) (lf 891797396534116378) (lf 7895909104260166680592) (lf 7895909104260166680592))))) (node (node (node (node (lf 40134926082057) (lf 7379508356586416799760) (lf 7453232293481722200100) (lf 40134926082057)) (node (lf 91277957943850287122137102) (lf 8043618181331607306286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104534087) (lf 1125988427864424474) (lf 52232104534087) (lf 52232104534087)) (node (lf 558507933760585772) (lf 9224119711366920847372) (lf 558507933760585772) (lf 558507933760585772))) (node (node (lf 7674638256168252833928) (lf 7526983236581629083676) (lf 909818391442309158) (lf 7674638256168252833928)) (node (lf 3825639449) (lf 8855419042361449857082) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530437) (lf 141300398473284) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 747675606824828942) (lf 8121147447) (lf 8121147447))) (node (node (lf 119859250954395) (lf 8043555122140730982430) (lf 1044942872938086468) (lf 119859250954395)) (node (lf 17114325167) (lf 725157614459142152) (lf 17114325167) (lf 17114325167)) (node (lf 104576584825608357357961242) (lf 630578722541502472) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3482023) (lf 1125981278890770452) (lf 3482023) (lf 3482023))) (node (node (lf 3624206375) (lf 8855337967672552390696) (lf 3624206375) (lf 3624206375)) (node (lf 57729259986953) (lf 141296774037518) (lf 57729259986953) (lf 57729259986953)) (node (lf 106390194915959185433296928) (lf 9224263824355973709832) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3539297) (lf 945838393039405078) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1155085) (lf 7379400274593406222360) (lf 7453367401470543560740) (lf 1155085)) (node (lf 3288702993) (lf 9150548926545760272430) (lf 3288702993) (lf 3288702993)) (node (lf 113813078204559) (lf 141298250989604) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485231) (lf 7453376395475658784780) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295474325) (lf 8855211860285916020764) (lf 107759387836466) (lf 14295474325)) (node (lf 33539064487963) (lf 9371873840927309676616) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232641470487) (lf 1157540566511796298) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058409375531192) (lf 7748515294555805351950) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 8117288054694580748428) (lf 7822257243650597011486) (lf 8781596043866528170054) (lf 8117288054694580748428)) (node (lf 2105533) (lf 1044923633363648520) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029675210) (lf 8781316786604770230280) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 8560235087493820203028) (lf 3440925) (lf 3440925))) (node (node (lf 26940786647049) (lf 9298275998224501112872) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 1125988427059118094) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892581) (lf 74774710419464) (lf 1892581) (lf 1892581)) (node (lf 3416479) (lf 9224110711864247484442) (lf 3416479) (lf 3416479)))) (node (node (node (lf 918828892453732493) (lf 6862963498122637312024) (lf 945846088949710884) (lf 918828892453732493)) (node (lf 3959857203) (lf 7896044233139708969014) (lf 3959857203) (lf 3959857203)) (node (lf 7583965261) (lf 1157562554328760358) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991730552880) (lf 1044912087283597324) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 118209782210711) (lf 7600896313666168111132) (lf 1126010965704917042) (lf 118209782210711)) (node (lf 4094124061) (lf 9150666036628746534988) (lf 4094124061) (lf 4094124061)) (node (lf 8191327264458147414166) (lf 141301337997394) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138004481663163) (lf 945833994992893966) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 87421577519247) (lf 8855419026968287068190) (lf 1044946171472969802) (lf 87421577519247)) (node (lf 125907840344261) (lf 1157509776025010188) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353243) (lf 7231862342004387381256) (lf 16980353243) (lf 16980353243)) (node (lf 3424565) (lf 7231862349700968775702) (lf 3424565) (lf 3424565))) (node (node (lf 8560118005452542083208) (lf 8043618180232095678508) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 129207314800843) (lf 1157552657516003348) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071984270166769830) (lf 666609714020384780) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 7379382255796850196496) (lf 84670314594330) (lf 7379382255796850196496) (lf 7379382255796850196496)))) (node (node (node (lf 113261375897743) (lf 8043681219631762702360) (lf 1044926379994791974) (lf 113261375897743)) (node (lf 65424767508503) (lf 9150666024534118629430) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 141303216980018) (lf 1728595) (lf 1728595)) (node (lf 16980582613) (lf 6051207674188580175886) (lf 16980582613) (lf 16980582613))) (node (node (lf 7969822190145161576596) (lf 9371909845535072895004) (lf 7748524331441874059332) (lf 7969822190145161576596)) (node (lf 4228341807) (lf 9150666042126304673878) (lf 4228341807) (lf 4228341807)) (node (lf 14564384921) (lf 141304022384748) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186097745982) (lf 7748326146669990330388) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319065) (lf 9150368779262130241576) (lf 9224444009022999085138) (lf 1319065)) (node (lf 118211393167559) (lf 141296640294924) (lf 118211393167559) (lf 118211393167559)) (node (lf 6375989279) (lf 1071931485487251464) (lf 6375989279) (lf 6375989279)) (node (lf 3539279) (lf 1071939182068645910) (lf 3539279) (lf 3539279))) (node (node (lf 846773498580074636) (lf 9371909854331165917228) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114947084) (lf 747686059164614682) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835670185) (lf 6125057699778824273932) (lf 136904835670185) (lf 136904835670185)) (node (lf 6862900443329807499280) (lf 945840591391571994) (lf 6862900443329807499280) (lf 6862900443329807499280)))))))
set_option maxRecDepth 524288 in
private def p32160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c543474a73816e339c2fb85f30cb6005c38985b90b6a16bc1a5834506ba4854206800917c2040c259887501d617145fa83db244d02de389871915021c5454285b90b5e185c4eb80b70e4f016c20b46998e2a1c4c54282eb0ab21c645408467048e05e438b8a830e120d2c35c87af0f621c6c38e873d0e521e5c09a808d0b3e04140a88061243e24da05bc7130e322a0438a8a850c2e275c05b865b002e1c5c54187090b6a16bc1a58345067e0d3c1ae8a7509de154434c85e10d721ebc38d8783093a02840818875014a494a34cc7150e262a141ae871706be1c64540865b002e185c4eb8349068a1c9c0f1465b8e261c5c541871915021c5454285b90b6a0d241a2865b0bc217944c68a7316860f2c0f186170c2a17444eb8a6d031e0d7434c52558e261c645408715150a18541a4833f16fe011410289d694e71c4c38c8a810e2e2a0c32d85e500662632393c18f0d31196e389871715061c645408715150a16e42d7865b0c2e18544eb8a6d016e497492c8417007e015c02e882111b205e4123855905d64954393871b0e7a04d409b925709ee21d48f2925a816f1c4c38b8a830b6a0d2c1a282a7054229cc43a8a51016e040a92ec7170e2a49745a0925f8b8e1a3a92ec7130e2e2a0c53a84ef0e2a2a1438486b90f6a1c7c3a987b10e3a1ca438c8a810cb61854536861713ae16e42d78349067e497492a841704120d7c0c181c50d32063c4c65255807e015c410817924a9196e389871715062d0c5398ce7077232c41c8865b09d20dea539c2a5054e263401d88748cb72d0c67383b9077e1c4c38c8a8124ba196c3d1871d0f621c5c54187090d71196e389871915021c242dc85af0b4e198432d845f08b2119c3118a6d14e6208420b809308a549761228247131a00e4410525b8b6a0d2c1a280b902054966389871915021c54542835d14da18545a183bf19cd495e08287130e2e2a0c38c8a810e2a2a1438485b90b5e0d2c19f80a10282236435c9251024a1ec430b86150e3a275c5368729082e015c410824724ab119c048525391b201740a2525185d6156435c86f1249f1ebc926c7bf0f79492e2dc834b0692015c04f524984ca1a42923c187186d49163d987c08e731c8c39c52438b821c5c38a924184ea1a4291fc4b10d1d48f63668c20a4770d74347465196fe07d461c464f8ca2170c327523999ee085462a52379976108468452358bb20e3a919c15f023548c62dc85b5001a00041e5522f87ea07d40418810a45b1c5438986e10a762852915ccff245319e463e522789b20e3a912cd090cf231fa911c251031e0762910d2090ec948562389214a41b169c389920ca43f0cdc2d3816ca43b05f4178830f0699486e2478540a433019c0328848a42f0924102521586ba0f0a909c18f04ed19be38c84770cdd2db65b58b6d06992f2638c866e978f2f245e3834c90d3213c0318868a4231d8c196479b83b21e6c0f15205a40a0cb2907c18f03c5483622784530c1e192a905c7230f3d482638e87b0a40f167c39e87bf0f291e6e2eb81b08ef71efc3c147558e421e6c2cf440185d207f62aa861b03fa10043aa879d0ef548163b087c98f961f22194c4ef0aa612743c187850e361c743d7873f0d720ca409b4c438bba17125b0cb6316c20d3217ac25105ea063c0ff4c419882310c1a6520382fe04042da834ca4031ecc3af51ff8bae17128fec42306f12f365e58bcd0699211e0bd817f108d47ee2ed90daa3f30c3c16751f38c1a47ca8fbc4a9092147d62e685c4820305fc08051f38bb2171225fc5d10b8912e625f84b90b3d47c62568490a3df18342e251ed8f7e1cf28f5c7110cbe47a619687a50f4e1d9a255c4ab0921479e2cf878d0f961e4a57bc5cf0b89293e3e5877c94931c6438a871315ee189c5794a318e321c543898a4f1492185451851e58b7216bc00389958002105a4c9c349067e004c0068208931f1c6438b8995131e178c4c951e3842607ba8ecc1470229473e38c871723b1285650a860d239d47860a48114a3bf136407351dd8e321c5c8edc60107220de25a5c397073e327c0038b4a94ff1c6438b85e70bd229fa8ecc5e70bd22bfa8ebc1250225475633a8cde94e318ac3138a70a3a708540f551d18436068250aca15239f1c5438991ab0dc547366828421196d472e1cb8378a39316fc38c87170b7216d42ea83c30c15471e1418bfaa38b12a434751c38b7e470638b8715068a0cfc3488277237f1c5c38a84ad0d1d46f6049807aa3771ab45264c0987e60f5250ac7150e2618448d586e5235e16bc2d385410a16066419b8349045e170c6048cf7042a0f5c0cc87190e260d1419b8419084232c41c78cfb09b22fd414b8289142a189450c51b788420f5a604d1af0a16066419b8349045e30241ea83f307ee326c0068b84981316bc2d385410b86170438b87150b7208548db91bb18121a3c254840d19160fcc63482c5143546ee38c8717084206840ce86310c5e0df40d986570d5a180c67751b78b5e169c2a087170a161c548db91b989121a3a8dbc38f236b10641eb51b386ba10328d8c345066e0a428d7cccd235b19d463651ab866e0cfc16751a98512067a8d3c1fb07ee4696092804ca3470fcc1ad51a18e2e1c54348519f89b2124a8cec42106f9466e10a81eea3330854675519786920d140d181daa32b16e42da837f0781) (ReplayFast.packedGroup 6 0x2aaa92fc5b506960d140048001020549762a186c10ddd496e0ba81090aea481e9038134a4b30a9c35a80f70f6e495e3ce8736a333466462952559896085465952518bce4942929c7190e26176c115864aa48b32bc661842119d52cc617581368d332cc434c8c8b073e324a920cc790cf6334a05ac7190e2602d42f19256816b1c6438980b51599483e1a48345241d26a62f289a88e3f1c7c39547918e461e42909c7cb0e8d23d69228784816723d400180b2a3932fd463e8345066e0a4c67d8b33850e014a598c69907422cc252bccb119b2130467d42758b6a16e41e187190e2e1c542e38609248227d2059c27501650ca638c87150e26295c9098b0e84eb171c38b87150d22030c34740b38142087438b87150e261c242dc85b50796495405991c924a6496c13a80bb24b218545888ad3121a2ccc57e85e302ea00fc1a88328a4b71c5c38a80b90d25496638c87150e262c3c3058a56a4a716e42da83cb0e321c5c389925319ce2c3456692578bd226f28e4c349068a1c5c38a91c8a4ab1c5c38a8349068a49548e4d1c903c549562dc85b507961c5c38a871315ce494c30a8b1115a62244571c9c30bc62b8a929c5b90b6a0f2c38b871319ce325c5a183a1016a2b424d1cc9f07e6333205ac5e5134502ce38b8715016a02cc3495251803a2d02925c88f0d4a222a923c7170e2a1c4c58886a5160d488e2cf86b924121e5a909c6191415472613a91c78b9e1a42599c7150e261c6458785b906960d2419f809f041220dc50580450c322dfa52bc7190e26295a598c399195d2b9e38c87170c121c4c586888d137a2b342f48ae3803e2d02539cc83238e316a52bc6150c3628124fac7190e2e16e42da8349068a07641e185d70c0123d62588726843b0874389871915c61c5457488f50c2e182c4fa48f591ea29cc24a8a5706b6325a55cc5c70d21295e63e821d18721c4c5418a5704d612c45f04a83868a0cfc258827695031c6438b85d703a6180a533c7230e5d28c61a4821d0e261c54574871915c60cfc10489f513af185c32849a980322d0247ac21d0c160874389871715ce1c54574871915c60d241a289f50c2e339c2f185e5157226a401981e2843b002c10e488598f219d467747b58526014a10ec349067e0814389871715ce1c64571821d0bc62ae42f289a90e9e20cc38a8ae90b5e0d2c19f89f50c2e2dfc02088f5001e05123a7c5b906960d2401c809e843b275c536871314ce295c2e581830e2e2b9c38c8275150226a430486030ba60a94389871515d20cfc2d7834b028a23d4175855902ea16d41a287b51066087400b80190206221210ec7190e262b8c23382450e2a2ba43848349066e07143a787510e361c743de87290eca1e8c378808f065a197c030821d046a28c23dac7190e262b8c122871715ce1c242dc834b0692027c00b8037038a22143a984f70e3e1ed435c4a818e26299c0c98a5694db172c38c87170bae07343014a678e2e1c5413289d70b961a42528c6710ddd275e19f83490e261c64571871515d2339c30b820513e9263627486b891b31cf43df87308f4b1c7c3d2482189ee0a9c92847a186920cfc0ca877380020822305c349067e0802304c60b0b7e182234ccb3316620e5c5a0465b8d720e9c3da87a70ee51556009800703c503061a48345016f076c02bc00503c1014e32d87130e322a0438b8a83016e299c2f184f308c61c5454287090b6a0d2c1a2898d0b8e1a4402989d70482185c17486610f421e8c38d871d0f7a1ec437886b90ab2155415388d914da21d406091e50205014e4c685c70e2e1c5438c80b70c021a442eb860b0cb61c4c1a48345067e488c0c780170412014c43a80bb04ed014e01f87130e322a0438b8a83016e299c2f184f308c61c2415386b90f621c7402b81770e5223640298821048e024202bc03f0e261c645408717150602dc53385e309e61c54542870924a21a6430a882100ae29b24c6c7130e322a0438b8a83016e299c2f184f30e2a2a142dc85af19ce185c30a89d714da472420b803f00ae017441088d90d320a94150898d14a2063c92351c98e261c645408715150a1c5c54180b714ce178c673861514da185c4eb865b09e60d1419f84b10b9a472401f805700ba208446c86990d220a94909898ca3931c4c38c8a810e2e2a0c05b8a670bc61c545428ce70c2e275c53ac349067e081232dc7130e322a0438b8a83016e299c2f18715150a196c4c989d714e6185c673465b8e2629d453985af0b721c4c38a8a850e322a0405b8a670cb629b420b87171506178c673861700b6275a32dc61506a2325a05bc7170e2a16e42da865b002e02dc393925f07951c9e38b87150b9a1a3a05bc3630e2602dc536865b002e16e41a583490e4e027c92a88208e4f002432d80170b6a16e41e187130e322a0438a8a85016e29b430a85af06960d145f08103096621d40758bf509b2039205bc65b002e1c6438b85b90b6a02dc393835d079647242e386028e4f1c4c38c8a810e2e2a0c05b898d0bca0a9432d80170e2a2a1438485b90b6a16bc1a5834514ea13bc2a886b90f5e1c6c3c192530c2e275c9258821003221d408180a1093a0d3c39352538e261c5c5418719150202dc4c685e519ce29ce2e39252816f196c00b85b90b6a02dc2f08361079502de05b85b90b5e339c2fb925306ba29cc20b52538e2e)) (q (ReplayFast.packedGroup 6 0x1c64587833f066e1b043669260810f021406387150e261c6458782eb0ab205d493885b90b6a16bc1a5834502aa0bd444680ff014204cc3a180b30e421f1404342f58e261c6438b8b0d09ee055438a8b0f05d615640ba82a115f60294099873f18061c7433d8785093505563898719066e169c04280c7069605ac4b4833f029a041c55582f515f60fe444680a502a90fe638c871305ea2bec19b85a7010a031c1a5816b12d2041c555814d0b6a0d1419f80ff014205560aa86c105a90bd63898719010a031c1a585b5068a0a8444680ff0e261c6415080b911190a863898719066e169c04280c7069605ac4b485b501962c0c0fec48909c1055e92786b482ab1c543898719161e0bac2ac817524e21c5c58687090b720d2c1a484ef0dde1ef43e087c50e361c7439087310f2a1e143a1859f093a2cc41fc8a3107b22bd422d8457106a2b3404f874f006e005c4de888d054a03da07cc4890965021e20b82eb0ab21c242d785a70b9a471492e4085810e49c438c871306920d1419f83370412281404280f903ee2d8207cc0850e261c64938833f0692021c10480f8810b1c4c38c80850e361ef438a8b0f05d6156438486f0810f0014043410188260ca410e40f983f22812045c2a104dd021e38c8713010a1c6c0448afb0b720d241a59271013e20d43de873d0e2a2c3c17585590e1216d41a286f101160284081888d0146296407c808707960d7410e804306522c740c78019137903e6389871906960d142da80a1020622340518a590b720d24938809f106a2b3457380f9031e0104502408b8e261c642dc8349069649c404f88350e2a2c3c2ac81750b5e2cc40218a31082e0d7456684b10e261c642dc8349069649c404f88350b6a0d140818b2300362232044c7130e3216e41a4834b24e2027c41a87830e7a1c54587855902ea1c5c58685af09de022c598849d00860d3c044408b8e321c4c2da834b068a0284052808a81f31c4c38c85b906920d2c938809f106a1c5458782eb0ab205d42da8345026e2c74050801b0117040c446408794da1c4c38c85b906920d2c938809f106a021438d87770e7a1c5458782eb0ab205d42d785a7010e0d3c1ae821d0086118409a8b6707fa041450a83cd17161514932408794da1c4c38c85b906920d2c938809f106a021438d873d0e2a2c3c17585590b6a16bc1e180870086022620b8a30810f05d42da85af06960d145ad81370142040c25984d923620392042c7150e261c6458782eb02ea49c438b8b0d0e1216e42da834b06921cc43d7808514b2021c44684f7054e03d40798017014a027c57d88350032006c4de8acd0112060c0c78a050082022c93683ca811708fc1a7835d043a11840fe40898e120d241a2926d03c5021e2da834b06920d1419f8337010e49ec07f40878f5e49c438987170e322c3438485b906960d240448b0309d2021c41a809f250203e401a8037137a18241528b7b17be1adc092927e810f1c4c38b8719161a022458184e90f2a1d2438a8b0f0ab205d4938870902020c94152829d137a014c0aa80d901f225a42bd859f02ba022c0438b1c82031ebc3898719010a296438b8b0d01122c0c27481010f2a1d8c3a48715161e0bac2ac817524e21c2419f8337065a0bd407c86b50d4a014c06c89690af60c042cf8aab059e041493f815701162c7217ac7130e321c243d78717161a13a42da834b068a040c93e86b882ab0d2c1a285b5005e040a080c7190e260d1419f832b048608fc4de8a05031e09dc38987170e322c3438480f902021ae2044c7130e32021452c87af0ec61c5458782eb02ea49c438b8b0d0e1216e41a5834901b603744b48053053a0c14196808901f202ec04f8afb106a13bc121823f0d7226f450281018bc2483a044c7130e32021452c874902ea49c438b8b0d0b7216d41a58349068a040c0448101106a00d404d92810c1201845ef8b7b024a0552080d2710e321c4c121823f137a0bd450240898e321c4c01b803b106a090c4de40858ec61d2439887150e261c6458782eb02ea49c438b8b0d0e1216e41a58349054249dc44692790b2613a427784f316062bec566810101b603744b48053060a0cb40ae8061013620d40428088820316d41a58345017203fa042c7190e2616d41a28327048602144de815d007625a406d810081131c4c38c8717161a49e42798acd09d22c0c2c9873124ee223415087630e921c5458782eb02ea49c43848b5b01b603744b48053060a0cb40ae8243011226f401d8b1ca50300d401b80b4a4ff1e543a487150e261c64587855902ea49c438b8b0d0e1216e41a583490d4a014c06c89690af6167c0ab8061010e026c41a52798e261c5c38c8b0d05421c243d786b90e6249dc44685b506960d1493c810324fb00c401780b4a4f30d241a2833f066e49e493dc003240549e62f087130e2e1c645868349068a03e493c80b5001e078a93cc5b90b6a00441e55277854205d427b80a301e548f6084923c8ea71e9c3a947b581921ed28e2c7170e2a4712399c7b30e6549d62dc834b069201cc04e527384ee4682938d25f06920d1419f800b0012000413b91a10b8e48c40f18ae68ecb1d94196526f8b921802936c5e10d71488635c9221065949ae0bb80f7012249a639987b30e5146fe2dc85af016646fc933c5cd0819499628d8b08a4c7086462c526185aa) (ReplayFast.packedGroup 6 0x497c0008ad31122078c571427597be324c24b8cd2816702cc13a85bf0b82002428a427580061bc438a87130b7216d413a83c915a6004434c42758de21c5438b923f04e91bc60048086818707dc61b40bd8ab22cc43b186f0810f1c5c38a808701661c6c2e6923e810f29d404387130b7216bc1a58349067e0514061873d043a022c05e809b013e057c38980bd000e00a4392874389b2038a39ec73d0e35022e045821c8e7b1c5c38a8345067e0da4009815784ee1a4a061c15701851c961948cd917c21c4c2da85af0966325c24b88fb008e27f20abca7502ae13a438d821d0652472238dc5b90b5e105a274c5cd2389055e1a583450b6a03fc19f85af028a29d404287170e26169c27081570e361cf430b84e912161c9447f473d8e2e1c4c50489ff0e4b1a9439244e98b6a169c2708a75067e16bc1a58145068a03fc0ab871b010e041438b871309d22c140668bf48e43170c1c6471b8e2a1c4c9238725160d13a627b829b02ee021438987090b6a16bc3bb855905d6208405286f10bca178c3de87c50e361c843d787430d6a04d435289ff15f226d45628041008e12cc3a7835d1065055e04287170e2a1c4c3848867108a223c448888b0e7a0ba42ac829d0c2e13a40ab86f08eef156417586f102661d8e3e2875f8f3a1d0a3a4c5d507951cf638b8713249506560ca91a08e4b03345fd472386d2105a28ac5b90b5e17142e68416810f46ac04342a18542241c475810d115d0a86150894b02122a92288cc1b0cae3052258c349067e173c104442b96f630540928bde810f16bc19f834b02861c5c38a85b90b4e0d2404385110a8613bc21585cf0d2200140ca84b1013e0402288c0870b5e0cfc1a581430e2e1c5438985b90b4e0d2437185c10b8618443478541082608142448101071a00b404f44b18b7216bc20b836b238910ae19f834903fe021438a8713155e275c4f24087810e1c5438986e4810f16bc19f834b02861c4c2dc83490e7a13bc55280870136487c412894b02122d7c02082050961021e38984ef154a16bc19f834b02861cf42da85a7068a0cdc2158c210a22021c60685151822467c07f816b17ce21ec3da894a8a231c5c38a85b90b5e10fc1f183e90b82170c1c5868f08b30d7420b442b80c21c4c38a8aaf05d615645528371010a1c242d3834b066e04244a5816b233e1c8c67286ef0a2e14443dd8ccf0e4a10fc3be8a9b08b210aa391c7170e2a16e42d7851b0a3232fc5bb843f07c604941f48bdb0b82490c348868f1506105a277c4ef05921c8a39ec7150e26243448388eb0d9a13bc391c2c5190d1c760868c208a431c8c3a644ef98420b1c60144b18e2a1c4c5058921140248f44f24101843a0ca40804461a3d2198217ac0850e2e1c4c55685e5132d0a86085810712c9055616481ec82031c4c1a4833f16fe081405ec0bd0ff6011c40c40bd80860114460408998a633bc1428c78810f16e42d784130165021693887130e320214484833f0b5e0d2c0a287170e2a02f405f8692810b49c438987190b720d2c1a48345067e0cdc04280c70112027c9018835111a021c10e8043163a03ac0598b5681170ca45bf40878b7249c404385af0825022604392710b7216bc0448413146102260ba87150e261c64587855905d6005c0448afb02aa022c09a927106920cfc02382051409022e3a187210f8a1cf438d87af0e261c6400b808915f6022c4468715161e15641758717161a13dc153870914a21ad2045c155010e021406387150e261c6458782eb0ab205d49388717161a1c242dc85b50b5e0d2c1a48345067e03fc05d80a114b204cc39f87430e3a1c843af87c501161bc40c18209020105560438085018e1c6438985b50b5e169c1a58345066e04140b5896902122c242a082a1111a46fc07f4089810e021406387150e261c6458782eb0ab21c5c58687090b6a16bc2d3834b068a0cdc2778089020a05ac4b48109161215142a086c108fe1bbc3e0871d0f0a126c05080a502a9022638987170e322c342778715161e021c04280c705d615640ba92710b7216d42d7834b068a12c444680ff014204cc39f871d0f0a12741a7840f0165021e04280c70e2a1c4c38c8b0f05d6156438b8b0d0b6a0d2c1a28087020a022400b82f515f612c4446846101fd12c62778175054e029407b88d902651186001808885eb022404387190e260bd4584853924e216e42da85af000e12cc20b80b281870ff402940898e321c4c04381050112030c57d40898e261c5c38c8b0d06920cdc19f8345010a031c901888d054e13dc2dc834b24e2027c41a8715161e0bac2ac81750e1216d4052808902661c6c39f87310f5e1c7407b86b90f0a006c2f0849d159a0d3c1e540c38e261c641a48337067e0d1404280c7240622342dc834b24e2027c41a808705ea2c2429c853d01862b3400d8b4f0cee2cf2061c7170e2a16e42da85af06c60f2c25980c315710bd604280c70e261c642da85a706960cdc17a85710aea15bc57a8969160605bc1fcc43f09c50bd638a87130e322c3c17a8aab0d9a0fe217ac2f5067e0cdc16843fd868a0cdc14943f9810e04141e687150e261c6458782eb0ab21c24290878d0e4a1eec37742f58a161c5438982f482ab03fc4464087810a031c38c87150e26169c1a5833702d625a40438b090212055461082f58c221b820aac7150e26))) (q (q (ReplayFast.packedGroup 6 0x2b42486c717196633ac6828cdb111e130448686a31366473c561498589661a3a485c7190e2e242a4bdc5e50bce28b24b5ca4512fa17a451549698a72124a40cc81919dd25960af80e6921b1c5c3898085160a17944da481d9a0a16d42d384e31039242e51f897b0bca28f2484c4cb06f9241e31487190e262a643138a9a8edf0cdc1a282910e321c543898a27144a288450786c5143e0f6450d86150edd23fe33a8c7e91f71c6438b8713143a289c5118a21141e1a8c3128d0491d70d2c2dc834901c601e492f88c18052027a447c7190e2e223c53f8a630bca2992457c67319c92246539828505122fba3a7c74f19e5223e38c87171312262c2f18984911b48ec1e048678b7216d42d38345066e11343e084e3052e12c2422ca210d8e291a41bc6c507ad20d663c82c7143920ce4d689af0bc62662412c7170e2602d44e048218dee18c2258c7170e2612c240eccb317ee31fc26582c7050e297a40ccceb17e631e437b8b328ff72bbc3138aea896312c43fd86a30d42284a3fdc7130e2e12c402986a514811f060af807e8f7b0d1419b82910112014a3dac5e313651e8e66f84e9193d1e863a787919a1a19d46434783896a0df23becb0b137617a456547778b7216d41e0800707911dbe62a8cfb050a31f23a7c6710cf2320a366c6d30d9a007a368c6d10d96007a3a6ccf7084232c23a3c3eb07a91cf63618aa28e6f336c3398d048e5f272c31289c88e5b276c395c8b70086203a392c1f903d91c6e1cb83568de32e141fb8cf68c5318ac31480848d67306c1648d088d632074416806910051a1e66786711999197e03280671251196e10e87190e2a2b5431289ef0c2e2b5a304c5c30b72169c26485d9089d16465148abf0c4e2aea28ac14900e1132638c871306920cdc32786490bb608b2263c175014a0a8c07b44bd803608fc020926a89731a1c2e244b1942e46ec51f43c7850a06821e2c3c50b660f1a22fc4710aba16f2195c7110cbd0ca60bf80db02dd0c8611e865c828b05f40a2429d84a6081213ac59106421c1a06ec0dd055a03fa122c4fb0b1211ac2de41c582b2147c3c8874c825f05e40218557026d03fe27f80fe81b31c6438b85d5075a49ba059c2a50389022e2e9860280771ea401ac79d0e5900b612384670119007e01a8017003e178404580b30e2a1c4c38b8b11010a1c64384834b0b5e0cfc00091a1028a24340ba802d15a6182423184f3005e00ac4488837054e091c35c87b10f661ca404880410f42282a016c7150e260cfc05985af069600040a2890d02ea001400b801f0bc21c5c58880850e120d24018802d112220dc15384f7048e119c35c87b10f661ca404880410412282a01ac0350b7216d401d83c3010f0d8c393403b868a02cc045833f010e002c93940358e2a1c5c1a2801f01161c641a486090c02175c348819303b1007e05987150e261c5c5888085069616d42d78345067e007c0a280350206224401d8ad30bc62d0400d804f106d00ee1a580b3067e16bc00f9231028900d619f80b30b5e0d2c00f80010289007e38987150962296c0598717162202141a585b90b6a0d241a280350076040c1e5889115a6178c00f8b4080771c4c38a87171622021401d85e30bca2b4c01989c28077000438a87130e2e2c4401d84f7054e005c48681750e121ae43db879d0e6e03d406387b10f661e5c059803519262f7c2dc85b50b4e021c5bd83c1195e04bc56983930b3e131c2718b068077005c01a87150e2624340ba80b30e2e2c440428709069616e42da8345112203fc12283c1006e00ec0438837138600fc12384670bca0a9404880d90e5a13643ce8b070f6e2632122c7130e2a12c452d8717162202143848ad308c6178c27982751386091415286b90f621ecc3d186610f420ca48f28ae884eb1c4c38a802f1121036638a87130b6a16bc259827515f900d638987150962296c486817501661c5c58880850e120d2c2da8345069e13a422f8ad308c6178c2798bdf19a612e400b8515074e0c94195829d054a0a9c3b787750ee22a144e188910f961e743d9803501fe1d1c3db8729106e031c06e80d90d620244583896b024a12f40ac44b9810a1c5438987171622178c1a585b506920d140818b411122007e00f89c30326078a22fc7130e2a24342dc85b508be0f24006808688bf1c5438987171622117c15282a7138600ec448445f875e005c27480b30e2a1c4c38b8b11010a1c242da85a70d66224427b845f0bca270c01c8837048e119c25c86b509ba2c1c2648ae906ba2bf40528bdb0cb62f52264c1750aae010c048872f0e561db43d3879f0e6a167c26480f48973021423382470e2a1c4c38b8b1109ee05d43d887b70f661e743948737012203dc02180a515d20d7457e445f8e2a1c4c38b8b110d66224427b83af002e13a40ba80b3010a1c242da85a717be334c35c80a50f621edc57e87b30f3a0d743cb873715d203d422f8557018e12e426f8b068d670ebc00b84e902ea022c38a87130e2e2c440428709006e00ec41b89c3048e119c2f28cd3195e196c35987b10d1e1ecc1ae872915d2010c048465b8e2a1c4c2da85a709821374583451588c6178c279865a8963022c38b87152491022e2e785c70a2a173405987150e260d2c2d7833f09621c6c0a28a0b15d2022c023890c8a2b1c543898717162202141a483452462) (ReplayFast.packedGroup 6 0xcfc19b82f505a201542ee85a70b72014c03085db08a613bc48388fe865308646754055846a014c0308349068a0cdc116805505ea0a042ec85d50d5a26641fe42f5846a170c38a8713067e0cdc37186e10a760b3a140c05305ea26642d385b900c2114c1a48337045a08d42e187150e260d1419f82d105021ed44868a3b1472287436387b11a190a0619f833705a2014c17a89990b4e16e40308453069208b438c87170e2613bc50e8a211446289c35b82810c4a1a8c41942f580a6174c629899701120682140c053133206844bb405586920cdc0298061045a08d42e18345067e0154140899909760bd41c08c5b0522320c91682d1111a343217ac349066e014c030822d00aa0a044cc84bb0bc21fea140c349066e014c030822d0e321c4c327860918b6320c4d7869d04263434163876e80ab0d2419b805300c208b41a2829100aa17644cc84bb070612c202ac337068a0a442f0834900a6018411682350b86169c2ef8609135e1a7417a84ef12d214e41f38121023e1ddc19480550f7a12ec4478281007a25ac3518c4b16560e7c4bc42f580a601842f085df0c121a744d78337068a0a441a4822d0e2e0bd43bb84bb111e263c4b586a31316179c54549798e2e1c5456786c5158d25ae1098c5e813b0d2c2dc8349013a000404d490b8bba175c3bb44b78e3212dc48585e90bca2aea485c7190e2e2bc42f38abc9067174c6824819837a067a3fdc2350b7216d43fd47b185221ec23fdc4e907811ed629c83e88f63284438b871314761a8c51b469d846a170c264c7150e2614dc37042818e321c5c38a888f03360a1435189bf1372266c3628c86846b014c0308349066e0a042ec85dd046a1ec425a8999099206cc34e84b1033a316a34ec2810bba46c2264c053050217742ec89990f62018419b8349046a17542e1834509921fec40c869d19de20cc2128ccd07d21ed46868291135e320c446c2c711f5206638b871318a6316c419888d103120ce38c871712f228dc2f28a348d3b1fec2648053050217742ec89990f62018419b8349046a1c5c3898833111a1a74526488d8e321c5c3508625148920ce38b871314761a8451b4819810a29342f289808ff7014c14085dd0bb226643d884b500c20cdc1a482350baa0e0425d8c5319de12c413c81a08f630a042ee83490baa0d1405b87b08f6b14f450a47b180a60a042ee85d91332018419b8349046a17543da83830f611ed602980610bba0cdc1a485d9046a17541a2890b07fb0ff467747b189764902264c2810bb21cda1fec29109610a0602980610b6a169c1a483370502175c2ed84dd04660ff44bd84c904321ec42148cb70962069c3bb84ba8f63014c14085db07fa132410c85d712f60d2419b80610466169c2dc84530e3228d432b8a5687fb0d2414085db066e014c03082330b6a169c26e85b908a60ff43d881a70e6e18a421484b1196d1ec62d385c30b72014c03082810bb6114c2da84dd06920cdc11983fd121a1c541f285d70d6e16fc38b888d022d0ff62ed85d70e321c5c3898aeb15de2bb41fe8d0519d61a8c2f28a6f034e26aa35bccaf085233aa264c7b51a0912ee38b87fa896f1c6438b88328503014c03087170e261c242dc85b50b4e0d241a2833709ba0a4426485df08a608d42f08999096232dc62d8c8319be34142148a33142228ec51b84b7097609ec140899d0d6e1b043d886fd0f661f3a264c337068a0a442da85a709ba014c03085c30e2a1c4c1a4822d0c1213244d786e3131a25ac40c821309621dbc1638c82931b014c0308349066e08b42e98345052216d42d384dd131a265c0608777022d26be2e187150e260cfc19b82d1059e26b629e86e092d732ec4b58d0c9033206462d498d8e321c4c258864f196e25fe20c837c92f732bc67784c119a525de625842918b124364c6890d19651fee3fd897b12fe178c4bb499d8cee34324cdc9b70bc626724ccc21324c5206662584c1189d045e38b81171031265e1098c5280ab0d2c2dc834900aa026a4c6c425085232a24b5c4c119c91ed665984c119b5045e38b8117239e1ed2486c423199123fe47f8d049033045c56185e513351ab619b8345052217542ec838309b22244356888f1031164638c87130b211c8e2dc85af0e4523ae30a821c9183146c1eb4825a4be0d2c2dc834911811fee38c871712d51ab662f8cf3111e321c1418bfc87fb1c6438987fb1465045e38c882480a7014c2ee85db0bae1c4c2e187150f421b8437187190e2e16e42da85a7067e0cdc167853d022e14ec22684dd131a1ddc475807f07fa069448689972482223c05a86ad0d462bfc3128aec932f33348e68cb719be2fec433c4c306f9014e38985c30e2a1e8437086e3132e266402985d506920cdc1178345067e0a44167811700fe03041c0838512ca22444479199096233ba029c5c30e261c5437186e1133226b41a48337045e1c642dc85a7068a0cfc14882cf0a7a11343e0889100a629c44338a11239a33324d6cc59245a1cda4ccc5d90ba61c4c2e187150dc21b8c2da85a7068a0cfc19b8291059e045c29d877701821374920888f01ce22464488beb14e60a1c62247bd816a1ef24cbc5c30f422e6c916898d975a19ec5cf498b816a1c6438b877d0d8e263c55385e915111df638c87170e2a1df2412c9b1239e2b0205ac7170e26021405a88250bce)) (q (ReplayFast.packedGroup 6 0xcfc19b86d105a22aa2556c6c30109289e51385e30d821c5c389833f066e1b4436182d11559289e2f189bf15fe48a430c85b90b5e1c5438b8ae5144e103257fc7150e2e281c1a4833f0d22063e0c782008aab0d241a2855495f71c543898afa95fb06e40ce4afb8dc22be628583d6937f0e4438b87150efa179c2f189be8503014c1c54235867e0cdc1408235059d2bd602987190e2610f43244aef852606ba576c1b9033d2bae10d819c908b1c6438a8844904b057c070882500ed2ba608c804f00ed22be68684e9115d289e1a789338ce219dc3d1487190e2032c4994a1d943a1c643898a270c4a28824e6c9cd19e52b9e2128421174d2b8e10c821517351cbe38c87130e5d1f463d287d095a7072c0d649cd8dee33ba364c6c90d9e007a397c9fb0e5e27324fdc6290e321c4c4fb862713f52b4602981ad0976000456844bb984a30dc61d821509752b465688b4103722caa568c1b70382314a566c349068a00040f14ac7855e1afa562c55b0a892afe55f807507c92b06127866a957f0c740b64abd97422e8c2de4ab98a761242558c07f00f22abe126809e906b082c41a4aab88420f4a553c6ef154b49349084a9b884a086452381ea95330fcc1ad83d5092a2a1628584909507174c2e24a818a76124a128c251040929fe0b5807e94eb17641c54a7396ee2dd41a6447388e62f22538c3f707e63882537c3f707e6385212ac2550cd529462eb8a5094cb3aac1cc8d2494c7482435c4a5fa3ce147a52dc14701ad29661cc8d5294af11b41c54a51839a06b2526d2050dfd29261d08976809707e40254a4787a618643174a418baa0e2a51dc4d9244e0e342358a3a947b0d6c24a849094770e3424983b51435242e4858356946f124424784cf143528ce21a89fe94630c5c1194a2d8346207214cc43507620e2a14ac29906620a52515c20b034128a61d883b51436124c24884d5094a16f20b9c57502e5129e253849092170e444854a258a1612d42494a23836a47aa50dc5250a5e16f250bc4a9091d07460e881ac9423175c0e8828b035d283e236866a8357175c19983410446073c14981aa941718348fa4a09839e06b2502c11b02fa04f42de4a01851206824ffc3a9071527f62ea83ad071527d60db818893af08640f549c988260dba4dec5d51379270e20c814700fd270610981a0937b0eb41c649b98b9217124dbc1f7031926d610981ea93670e7c1bd46b785761ada4d8c1b3035d26be1d08d4e935b108c1e949ab81d603524cec15f00ed266e0d881ad02c215b61558292859b0b2c166834c85f715b417d8144932f1c04324498f857607b24c6c7af1317493437749818bb6088c4bdc1c7035925e60e587bc92ef0fcc1ab496b83ee21a2485c7ab071523ee1f9888d892e0d6a434c1c1031120d613c81b0906708ac0d6481d83621fee10581ea8f97020c02547bf83d606cc3dec20b03591ece30685d915ed1ec63aa87d28f5b07e41fb86208f5710641e947a787ee0f4a0e2c42306f905ce0b981c4897b119425e40bd82ea02f23cfc70f24b11e762a6925a84eb1c4c13a479ba43221a23ccc05324191e5e02991dc898f13c426343218e220c820cac5cf03291db60ba8b308d731c3c35c413582ea04d2099c175026504c60ba8130826f05d409b46fd8e161bf237fc70b0dfd1bee38586fa8d6b1c3c35a46ed8e1a1bb2048c179012102360bc808c8cc31c4433040f782ee03da079c17701e503d60bb80f48ddf1c34377465d8e2219723aec76d0eb91d163b687448eeb1e743ba47798f4e1de23c5c7b30f151e163d987848ee31ecc3b847958f7e1e523c7c7bf0f1d1e363e5878c8cfb1eb433e47958f5619f22cfc79f0b3d1e4e3cc859e8edf1e5c2cf476b8f2a167a3b4c7930b3d0cb63b4832c8ecf1d9c19647618e32014c389864882b305cc0ac415b82e6056a047c179011d05760b9815c846b184411a40ff82fe03fa016c17900591d5e28092148ea318a4524409f8302027a0a0c17d0281026e0c0809a827f05f409f414382fa050a0b7c17b02dd05ae0bd816a8cdb1c64336466b8e3219aa334c7190cd1199e38c8666820705fc08140fd82fe03f2383c7130e0d1afe38b86be82d305ec0b4416d82f605b2382c7130e091c0e38987028deb1c5437a40dd82fe0372378c7b30ea11ade37586e68d5b0cb42cf920b0ed51a763b0832c8c130cb43b6876a8bbf057c03c45918bb211241c744b182be048211bc237096243f433d9180896319dc33c90e6846f19cc33a867121d108c61188333046d103e24a835887fb19d4634438194da014c38c87170c062a044fa434b8f961d5a194cbbd09962e4217ac02b00ed0a0638a87130dc508d638a8713135906962e385c480ab19cc656405386920d1402a80530baa177405b405380aa08d402980610b8616e42d785a70502175c2ed81a508a60bd43da890b121a0ca40e5801300161a64207859115621bc46644329a38608d217ac33f066e0bd416885a70b72014c03082810bb6114c02a81a7034a0d2c2da8349068a487c27788fb120e342440e80e1005e040c007879a85030bd414085e10182015602980610b72169c1a4833f066e01542eb85db0bba114c11982f505a20ca448584bb0d6e20d4679432980aa176c2eb8053065201542ee85a70b72014c03085db08a608d42e183810f6a242c48684b68703) (ReplayFast.packedGroup 6 0x2e545d38bb517822d4c27182c9065207e44ee45e78b820db41f3442b8a720f9a1b6c0bd005e16d42d383d906da124c1fc83678b7216bc05e83d909220d9c20b802f0b4e0cdc0b7805902350db61b6802f0b4e02f41ec85b509c6124a1b6c02f0b4e0cdc0b580bd07b21704264833f15ea10fc5fb8c1b177205241698d090e2a1c4c359894312921b144a542e98b9e080205ec5c109920cfc19b87b505a6173405e85c10f6a040626484ee817b00bc2d383370b821ed40b587610b7216bc1a480bd05d208cc03c83e500a2105a05ec5c10ec21324912402f8b821324029833f066e00bc3da922705aa173408084ef01790ba64838a1c817b17042dc85af068a0cfc1f291e5082e497c005800900b200fc13b85c70b7216d41e187190e2a1c2434c8a89151a02f452941018b9a1704264802f0f6a014c913810107ca16e42da91e507860cdc19f82d509de016c4ec85c70d3104062e685c1005e16e42d7841707c9022620483e4805f00bc26c833f066e170426482d10e321c5438483450112040424483e70e4647943ab805b00b200fc92f800b0012047c13b84ef0b8e1a645448a8d14a6276405ec8db10ee185c17480a30179040604485c10992124429c83d90b8e04020abc6190c2e2a52080c7170e2a0d1419f919502021a64002800302ad0406277833f066e0b4438c87170e2a1c4c5448a8d151e2a2c54386150d3633ea044c33f066e170426482d10e3216e41a485d10b920db400683650aaa264c0038491013e037429c84ef13b22784407925112d900be247836d0926014c29c85b90b6a169c19b85c7005e10fc1c6816d079600c4071402f891e12b42e7868d0b8e124c1ec85390b82132438c8349068a0cfc19b877705aa0804277802f03b60a44072925f01ba27444f089d912da179c044402f867e0d2410087770b5e050438c85b90b4e0cdc017879902da0274080402f867e0d2410085af0282170438c85a7005e2afc039810181ce017c0d180dd12da22dc4f089d90bce10aa017c33f069208040298717068a06b40f18acd0056005c01780dd0202273c45b89dd10be278c4ec81750146139c350879e8af312d41bd405580aa12ea060c3f307f9015605d85e10e321c542dc85b50b5e030402a84e9081a0f041fe86190c362b2a1fec7190e2a2acc30b8ab680ab02ec8d780c10e2e1c5434785e10e321c542dc85b50b4e0ff422687370cae01545798abb0c360f041ae8ad480ab4734210805487fb0ff420c87610c1a08da1fec2370c1a2bea060c5e100a616e42da85a701820f041e4834f09d2171449988af0c1a113439b81eb00a60d2419f820b13f608041028ad3237a2b8a060c0c10e2e02ec38a869107fa1a9c65b40c181761c5c38a869107fa1a9c8d787190b72169c2bc86d115961b0c06086230842113455d46d181761c5c38a869107fa0d2419f86570bca1b444f5818f13411b4635386c30183014c2e280c11a1915e638c87170e2a0d2419f8ac913d22b3c32b82050d86185455a805d11de156417586ef0f761f2437d857906f51a9e38c87170e2a16e42da85af0b4e1a9c34d8ac315922b3c26e861509d2103455a43fd8e260d2419f80b5031e27b205dc0530e321c4c2dc85a70176205c1fe860d0c921064227925315f631b4626922d0cf632fa1fec0bb00ae16e42d3844d11fe46bc36891cd08420ff2368c7190e2e2bc432b84ba81771b443c880bb0c97192c8ea8c748c9719cc581411780a647ba05dc0bb199a11fc25d80570722014c38c87170b7216bc3d1864b09d20fcc412840d043a2b7c2e286270183183468240bb8722192c08b839100a6192c2f0838d018202ec0d8411780a60d1419b80b50d521a9c447811709b206b414b486593322ee2412c7190e2e1c545258a450c2a1eac140464b80a61c5c38a871304160e340f782bb23721b9225dccfb0cea31f205dc345066e13641494057897602ec58385e3160a17a436883910f22142c38a87130dca178419f8337059e1c641a48345066e0a44325889100ae2622325c0530b72169c1a483370716192c228822f1049205e368879090171a6c37e44bb960e0e44029838b0da2178c05d85e106920d140ed85e90e320cfc1008975060e2c1c1c883370c9608bc4be84bb03ee48e2325c0530e321c4c1a4833708921834116864a860f0d241a2833f066e33fc0fb8c4081772c1c2f18085160a15cc27985e90da20e442f080530e321c241a48345067e0e2c05d830703c608044df81ad12ea152c1749275101605e423286a393161daa183c6d10f221c54582850b0e261b9415d83070ca3082c0f7430780a606b40c991a0817702ec2f18053000a2c1418381ad067e0d2410080850ae613cc38c87150e1216bc00080030056051406e88171406272c43288bf02f2119411d854b06160a9c17586ac860f178c2f48005067e0d2410080bb010a2c142b984f30da21c6438a87090b7216bc000841301ba280c4ba886513e2152c0d1817708ba1d544ea87d3060e1a8c37e40bb80a602ec01781ae81bb19440fb81f916c502ee1c88b0700a60e3438b87150d22037438b871501761a3a583c5e3010a1a6c5834b058bc6021434d8b05160f2d2c65b4b058bc6021434d8ccd072246d41404b038cf6320a513cccf07e6329a368ca27010a1b0c3684aff82ea0b9c02392068da31c5438c8a270d82)))) (q (q (q (ReplayFast.packedGroup 6 0x1c6438a8117147102f600f8055235e014c38c87170e26106432792450c0606cc05e925503d502f621080bc86bf1c643898ce719620d7c20c864f0e990d7e00f8796822f0f4c30a8a3482032b8c43240bd98b22fdc0cf82891a0902d600f8116805f2a8c0838904803f02f42e0871300a61c6400f864908320f4c2e0871300a61c6400f864908322bec01780b50b9a0d7a05ac33f0692173c10081010b821c643898053003e192420c87170e2a17342e380b507e6016c6498c2b106e07dc9188a03140e178c4f540b58b8e173438985c100a61c6400f86490832040438a8349068a325c6738c39000248c405a8b4303c620dc0e083a1134102d61a48345000248c40f180b486bf289c67f407380e62b7a194cadb0c2e2b62174c1091231040608085cd010904062e087190e26014c00f87ab0c9102161a48345067e0cdc04283f716da0fcc042cc9707ea2dfa00fc01f010a064430540858b9e00bc2dc85af24ce00bc0808cc71992007c1a483450b8e330c0f18657000202145b9802f198e0fec2e68c8c8203171c08042a583a608ba080c02f003e014c38c85b90b5e0d241a285cd0b9e10340f181db0c16040467b8c97000203745bf881d07ea465c10e89c70c4e27c2080c5cf0b9a0a9461d810119350a96174865705490ba62e785cd186e040464942a5803e0d241a285cf0b7200bc2d785cd081a182c0f1833f066e02141f983f700022db2080c7170e2a02743498265003e06cc0c5409d892a468a042c01f06920d140f1871913e2000406e40738e2e1c54572861713e5007e25d82e9003e23fc32b80bd07e6171c2e68c92803f23fc042801f05d212ec32b8101013a1c5c38a8073054a2b5c572837f15ba1a842e38cee854b00bc2dc85af06be1032039c085005e1c5c38a85b90b5e01cc9338ae480e7021401787150b7216bc0399267156d01ce47f84bb05d2195c042801f0c4e1964080809d06e200bc27980730eea1edc2e6802f0e2a16e42d7840d134e0a9435c40738e2a16e42d785a707460e941a7840d15ae28bc4d3845100e6007441842e98b7200bc38a8719010a040457987171616007c25d85af0b9a171c2068ae113461a8458082e9232a0fcc3be8c92810b12ec47f85c7010a195c4424085810a1c4c38a85c10dc2142c05e802f0b9a040425d83d107e6268c33a8c64810b02142e385b9005e16bc2e6840d097623fc38c8717139a1b0c6538a2715be26942f4835685d300bc8d6428187ee27c2080c5cd020107a65b181c11639040647f802f0e321c542dc85af081a07a410e81010c4a2b820f4c5c7017a106404e84bb06920d1419f833707e60fdc5b692310501040647f84bb0b7200bc2d7840d020202142e787190e2e2b7c0f4869b187d07a62dc802f0b5e103438c8349067e08040fb89f0828748243b741018c4a23aa05ec02f235d027625d85cf005e23fc2e087150e26027437182bb017a18a406181f703d1030e6188421185902f62e7833f0692080401785b90b4e113425d88ff0e321c542d780bd13f22bcc32b861915ae10342e4809a817b173c19f8349040200bc2dc85a7089a12ec47f85af017a186c32d840d06be172425b809a817b173c19f8349040200bc2dc85a7089a12ec47f87190b5e27dc30a80bc813b00bc34385cf067e0d2410084bb11fe1c6438a809d084248dc61681f70186007c3128a02818700bc25d88ff0b8e050c92240bda4ce196a04ec5cf067e0d24100802f0b72169c22684bb0e321c5404e830713f227dc30a83d2813b1b241eb409b8186339a02eccfb03ee30fa02dc0850c2a007a017c64b005e1704264922a805f02f401785b50b4e017404d805b0202027431381ee813b1704264805b02020cdc19f82d50e260d2400f861705d2279202dc05b017a1704264833f066e0ca416a809d07b20d9c19481018b8204021b3c7190e2a0d2419f8aa91526186c17489e0813b0d9c2e084c9066e0cfc19482d5010a026c31180bd0e320d2421f8233013a08644228a210e3a290a1b3c493005e16d42d384e280b7026c31180bd005e170438c85b90b6a169c1a48345066e0d9c02d836d07f205bc0b58075087e14e4215849106d61c8c000800b0786171c0f1869915a2267a1fcc0bd005e170426485b50b4e017438c871512ce0cfc19b82d518421b1c4a2436d86ce026c31183290b8e1442194c0bd005e16d42d3805d8a720ca41fc849280b70d9c04d8623017a00bc38985b90b6a169c19b8085003e185430b821d07b201740b7843f09220dac391805b00020f0c2e3869913d90176042801f0c2a087430b871306920cfc4908201040a01742e5811b0a210d9e01785c109921c4c2d3833f066e04140b582d506ce13bc4a543678b82132419b833f020a0b5401785a702d6026c38c836709de25121b3c337067e041416a85a702d61c54313865706ce0b24361894886cf33cc2e5830703d50ca62e083670855050e32b8aac813b2ed45e08bbd0dee021432b85c71761026e04d80bd0b820db421584c9013a110c912409d8b5e0d2419f8009001602740a0820100bd026e2f3850b0b820db4215802f09920cfc19b832905aa13bc1a4833f040a16e4030809b0b5e050c35991e118321a9c5af46b386920cfc1028bf516b61a9e0fc872c865317041b6842b017a00bc26485b50b4e0d2419f833705aa08149128443087a) (ReplayFast.packedGroup 6 0x108c86746a58abe1bd234cc46f013d064e0c981ac8d271bd434b46879d6e3ab42108eae855f175c0e682af035d196e3248653049e2f2232cc38b071e14462c185108c97195c30e46338bb21932314c3f506b518962b581448c370e841ab460b810600922f7c4770cd917a62ed822b0361179e8658399217916f60e685d7035d10562348450882310542d684108b730e641ab45b58bba06c22d7c0eb004d169e2ff81e28b3b14dc249455583a606b2288c4fb0179142621283d689e7101c1d5809a89df1064040807a89d307342eb860689932ffc0928bca89770b4408c44b78bba0e2a22fc4770ccd10ae2c68168880313e41fec58901350fe61bd8027033e12d4074827901c90e8e1bd86a5033d0e06141819e868b185c1a2436b89fa1afa0fec4f903f90d3630685d303490d262cb859b0b3a1b1c1818aa6868b090432e431b8b160c6c38242b78a120adc081433f84b6027a19bc6330cd50ca65e4866b0dea17bc30681a4860f000c000814485d3236407942d98b96065a16bc2f70b8a183437a42cd8a6e0f9a122c5610ace124211ec55d0ac6124200fc01f145108d600f8a3a83d3007c5024195803e28da06ec01f1435036600f82cc817b007c22f40bb803e091205ac01f2439026e00f85bc810f007c1a6408585ae0cbc16c401f803e1e84308823480e70fac20c83e480af00bc4b14055821223a2029c3dd0b8900e621f83e8803f1e8400f800b001202f200fc0d9003e064c043401f869216e406c8005013e16d41a2800f020612ec05a803900aa0cfc10291af01760214039809b003e014c38c87170c060f2c0ca838d07fa136402b8bf281b302d402a801f238102ee05a84e900a902d62dc85af00b70ba42094055803e1c5c38a85b50b5e01540068009130901561a4833f040a015425d80b503f2016a039c7190e2e01ca02dc71713e612ec02d91af0e320c1c34d8d050f56100205ac0550976016c8d7871901760c1c05a8b8481770cdc1a48345067e29cc38c87150b6a16bc06e8013001e2db45ab84b3092e0ca202ac4bb007246bc00f87190e2a0fdc04280d9000e264c009823d00aa2dec0f480bb06d6186c30c89ba86d725bc1b18972860f0c1c4f8436780160812183c62507a50ba6006840c832b1c64430881113e226a44b8409b8c960cdc1a280c7052612ec8d7801f0e321c542dc85af05d2224427491c1081a002c0ca809a85d30cdc1a280c70526014c0d7801f0e2e1c543488193238108f606c8554843b23cc4a881071521055e29d811a822f055c549410193b622e4083891881870ba445c40c1912a247c0858916817b0d1419f8277010d016e02d821c813702145348a6b0c2e274a043c01f2341015624a87268073007c02a80390135017616481ee80730174043803880bb01740cc91af0e321c4c2dc85a706920cdc227822d0c9e030a01cc33f0692080402e8199003e01548d780530e321c5c2dc85af068a018405e80c10c06180401c81d9002e0efc2068001010a03744e38811043a27c411e862708ce0cac01d808e8183007c02a809b81361d3a05ec05d03320d2402987190416007c02a8717068a02f430186010066076205ecc79078e33ba04dc05d003e01548d780c101361004306922d0832066400f80530e321c5c1a483452482180c300879703b232c41df83ef1915026e08080c100ba28540cc801f00aa16e42d38349066e113411787c100f600e404d80bc8073007c02987190e2e0d241a286030c0200e40ec410180ba46bc2dc85a7089e1004061c0c3060e06641a48337045a007c38c871502021e5c51c811719610c1e8d78ae7121a2ee2061c5b90b4e113c00f8055235e49141b340c1810e007c02a83a30b7216bc1a4833f0eee002c00280130826081434c80c113cd021e00f80530e321c5c2dc85b50c060c1c300405d803e1c64029871700ba180406180870701030e00f871900a61c5c02e86010c0616e48d785b50185017602e801f00aa0dac62943a399ce46bc1f983f7192600345bd436b803e01542dc85a7089a113c929860d0e9d017600f805500ba314c1d1836b07f10d9e6758ce706920cdc5d8823304320d9a200c60d0ec10fe600f805519ce46bc64983ef87e60f4a1b5c3a306d6007c02a8ce70e321c542dc85af06920cfc009820113f227dc30a89ef001a104a1d1c01f00aa32bc8d787190e264914211864f04562ec21b5c01f00aa339c04d81f900162dea060c5b90b6a0f2400f805519ce46bc2d7840d19261a64060405da35e007c02987190e2e16e42da86030c020174061c0c3060f075c00983c28187315400f871900a61c5c30083910c060d241a281d9077e25dc624405d803e1c6402987170c061c4c53680c30c9e1d8430681a306d60c1c338805c86d7014c40e40c3867e0d245368201003e1c6402987170c0646bc1b5874d0746030c0fb8a2d0e5d0e8e1b591af0e9a007c38c80530e2e29b430181b307450dae00f871900a61c5c536860303660dac67b83a386da30ea1b5d1af003e1c6402987170c020e441b5837919610dae00f8381069e29b41b5436d83ee06221b5c33f0692080438a871307a60f5c1fb83ef0a160dac15d86cd0dca0c1c4fd81ea86d707bc0f682390ea207dc200435f921e261c0658858817b02f48d7801f00aa0d7c02987190e2e16e42d3844d06ce46648ed925486cf)) (q (ReplayFast.packedGroup 6 0x1c1415085810ee617845e48901048e195c526477382fa1c340c087f902e21dcc480824724411dce0bd817d114e16042dd83470cd6188c37f8a630f9d0efe37586c70b6e0d0c3c586e50d7e015c67e817d03021fe40bd87b51202185430b821d117a075c5a6801b003223b42ff88b483af16ec2d881d7077e26520ebc181067a0d1c0bf803d03ae1dca3dac17d03021fe40bf85fb0bf222d43d5c03d00322d323c5c6eb0b520cd438387050c1a1b9a02bc5a9066a1b043828056899b1dbc3c584cc8f3305c43cc47a3830205ec3ff824712891e860bd817d128e0424473405582f605f402a479f82f605f40bf883d0212212a3ccc7550f6e1ad23b3c02d024a03ca39ec6090f721ad2369c1070ab2258a363c17b02fa05fc4298107108517ee2dd83470bf62f2202bc17b02fa015c15046c5811e1c7c3b340578b620cf436086f500ae1b1439e405782f605f436986c700ad1b160bd817d0d8a015602a89488ac315840a0479783ea0622359c7770d651e4628281028c5f086431747858e0a0d34383477da46a144453a4777871a11ac1c7477587ce11a41f447498b4616941c7874907111006234823d09261004248476d8c1e0fa23abc5d5075a17243024751839a18123a7c67b18d51d0e0fd81888e8319ec600473b8cf6319a393c67717111c760bd817f14f2256c06488888b2705ec0bf8a7d12ba032444543258ce62eea174c18102f601e20ecc18102f606fe21f807881530e64054413182f605fc3a140f18b6e16a42dd85b1157a125c5d540a9830205ec0be817f0e3a1cb400480a90fe61f7c40080f1014a209c09880f9023620ac0848727180904c60c0817b100205fc3ef817d0fe6038c41480cb0e4e2fc2078c181015205fc3ef817d0fe61cb4000800900161c741a1833d068e0cd45908b1717a22f1c098859301f203c4413855309e20ba40c0817f0fbe05f43f9817103b21d5c15181bf05c603cc191c7330ec90ba6191832505d204da2c9c18102f620040be87f3023620ac0848bc481e30d0c3968009067a0cd41a3800b178e000459080a90e3a2f442c981b7179a06cc0e08bdd0bae06b410581bf030205ec400817f0fbe03c40988b1702fa1fcc0b880f9104e154c3ab82e3030a04dc3af832d0602079a098c18102f620040bf87df01c620a40658bc281531cb4004800101522c840988019067a0d0c0058347066a2f1c38e81d917a1164e19e8343068e0cd45e381d9830205f41ab83eb0ea20622098c72d00121c74054817d02fe20fc0ec8553015204c40bf817b109a05f441f8109020e21dc43f859302fe05f441f817b109a04c4082810710ee0cf419a82d48b271b6c440876d0ebe1f143a7413182fe05f441f872d001202a438e81d90aa604c20ecc35917a104c6054817f02fa20fc09887410e3e1cfc3c2873b2426076423f872d00122f140bd884d0936164c2cc877502b60c9c046477582f605f408d853917ae142c0bf884d00ca0f5a0ecc17d02f61cb400480a9178a046408d817f107e1c742db85a90b6212cc43e855302621d7c3e2874f03b214fa3a7c6c10db622043a6c2eb0ddd0766054817d0e5a00245ec817b178a046c29e867717c902a6396871d03b2002c00480010e9a05fc0be883f0e9e02a41ac4761867a0cd4168474f86860cf40bf874e8eaf06040be8357031a0fac3a8c1f100bd1d365978c290e9a1d445f88027036606dc0e08c471922175c0d78279135612d41c68c89099632723a8c17f02fa20fc1a1817b067a038c07c887d01521d3e13b886c8e9b05fc0bd884d02fa20fc08d887f021230120ecc71d03b21cde631867519390766393872d0016002400081d900321cdc1a1817d067a1d3459641d98e6e0d0c0bd817d067a0d1c0bf8727113a22cc0ec874f0346038446a80c904ee05f4467826b17d91d3e0be817b113a1cdc1a18181067a01dc4628063173a1d3613b826b119d1cde1a1818102f605f41a3817f164e03ac00c8be901c21cdc44e88b303b2068c03b874d11891cde0bf817b164e03ac5f480e100320d0c0c0834701461cdc4c1892d03b2068c03b8a0d0e9b018c5cb473786860cf413b472f86b2029c0c5472d96d219d45c34727814a0d62391c49504ca031207cc5b70b6203e238ec343030205ec0be834702fe004c003800d00222d5458d871d0fe6227441f80eb00322d6445980e103b2068c03b872711891c76003800d16360cd41a38343067a004c5b08723036606dc38e8b648e47001c0068b1b00222d540098343030205ec19e834702fe1c8c07580a316b2038413b881f125a260c0ec81a300ee2834393c06316a11c8e006801100261c8a38ec00d066a0d1c1a1833d00262d8400885bb0e3a07045bc85d70b9218140d683370b891c8e5aa8335068e0d0c19e8b6102fe09dc5b4826b10d91c765aa8343067a05fc42d80a304ee260a38cc2ad035d0ac615882a9035d081e1dc838a8407080c19d82068e2f091c233832a81eb0a9c27b80f524d2023a0aec0630612057238ac2ab0496068c0f04713854e1ad2384c50109f20e3237dc5a10b5a1142336c43f07c90c6e1c7864d0c9e183418d45ef8bde295c336466f8cde295c5e446e38bba12dc1c784fb07951b462ed88328d9b175c30246c98c1e110c1f246c3851a06c2333c46d0ccd1ace1e5838c8d0f1a1c353c6a7084a10a486346a7a1b6) (ReplayFast.packedGroup 6 0x230c4698137093a23943d0846701ea00640ed88b0805f05ec0be80a31286049c54f802f061a0c241508137143d00be0be80a311c605ec4a185bb068e049c54f866b179204a401782eb0ab2188c0bf8879020e2a8427b82a704120604411805702e2053415085810dfe1f4c3ea87550c12116c11d8a970c76287a0a6c5bb068e19ac0c0882302f6250c0b881370c6e287c54b823b0afe116c356412d931a1ae2094c33d0b620d3437a412782fe028c43c8107154213dc153820902fa238c0c0882302f6250c0b8833d068e091c233812d02520b8c1738127025629544ef926b0032063c4c8412d82fe21e40c0882302f6250c0be830d029e052c1848305054203d450f8a610dd6005c00c8715132104a60a68467048e1ab41968129025a00d492b802d029203ca0a6c24702a605440a6832d006a495c3b341078412028c0bf887902fa0604411817b1286015c137810705460a7c4c88a550bf6127454f82a108ce16040bf887902fa238c0bd894302e21a143408a9d005e154c27886a28413028c0bd894300ae05f42dd83470e221c2c3868b19153e0a8401786d70cd62f2431a81a4820f028c16e826f020e05fc43c817d11c60604411817b1286015c0b8832d2422495c926821d1322006426382091539087605182dd04de041c0c0882300ae17ec10e8467153d0b760bd894302fa0c34059426f82fa028c471817b12860b8c1758a550d0200ba10ec17f10f205f4471817b128605c4196921124ae49341048a9d0aa613c405286ad029a03ca104c67f005e156437741078302208c1218247132217ec54f40a380ae06040bd81710d8e09bc08382df1012028c2cd859709e213d427b8957129a2584104821d05ba18241218247122a0d2c4af42dd82f60a7c342892e843b05ec3e3867f077d08260bd817d060602ce24e82a0814705ec13781070302202416f86c700ae05f405189150032090c151821d05420b744af8467093a25842f280b30122298c39440b38546090c00c817b02fa0cf41a3803f0082049406080f704121cd40c1875301650b760c0817b101205c42dd83470cd618dc09b895500fa24a422d865f05fe2c54362421d8d8e0a8c0c0817b020e2024121801905be05c42dd83470e160c0c16e8609065a04943ea80350122165423386ff12be188c33540a382f609bc08386c700ae087405182a7053e258449785fb12be05ec0be8107093a0a840c0880908ce0b7c2db834302e21a0435f86d312c61b942f08d0b0dde1f0c3e287a50eaa1be438b449d8b6e16a41a1833505fb1e1435f40a384de041c0bd817d01460bfc17e8303125224c415081db8346076c24e863f0b520cd43738704893b0d1c19a822e83b716a419e85b1066a1bd436b86eb03b61c1a09bc5bb068e18e433540a384de041c10e818102f6202402b817102fa0cf42dd85b1068e028c11d82471252257c19b866b0696188c31d8639129a255415086e908ca15f437a86ff0da61ec2051c26f020e05ec051892f0d8e06044048171043a0b7c3b28733065a00d4191875f0c121e243e3857b0d16255c2a9812e814705c41378107043a0b7c3b287330d8e028c09b80f6825f02940978357093915ee13782df020e015c0bd86d3077f1bbc4b1434b8b760d1c2fe8bc88647006c232830181ee0494048421d82f61c44387895f0bf6258209bc17b04de041c0c088090d8e0cf42dd85b1068e006c4a681370e221c344af832912c504de137817b020e1b1c0c088090036253400b80a305be015c2db817102fa16ec2d88609065a1e243af812f043a04dc4ab835506ba328c1e5840d0bee17cc15fc6110b8904de2dd85b10aa604dc01f8417069e1272137c6c7068606040bd817102fa0d1c0bf88a70ff20c041df8905057e1a0433f88d1018a23e416d829f014e13c458b82dd116a17ec48082470eca1ccc90080f704de005c00d81830b4e23b216ec01904860c8c07b42bf8b620cf40be83bf120a1bd40bd88a706021b1c2dd834712060a9c27b86ed179224043b986d706960b7416d82bf117a23442bd88b50bca31da2bdc33d068e063a1a5c17d03021fe4233824709ee0a9c38781710c121a7419687b924260d2c01a86b90e26178c2f288ed0f1605f40c087f902f6229c2db85bb0afe15ec0a888f711fa023c1bf801707911e2e2d483350e0e188c0be88b503021fe4123817b114e0d0c34f88d703b6232c0ae8063043e031c0cc829683b70d0c1a3864503462bdc0ed477382fa06043fc83470b760efc48286c712060a9c27b86ed17922404123870f02f6229c180805702e20a842c082c10c121f5440546ed82fa240c38785b1067a1bd40bd88a7060206043fc81710b760d1c2f0834d0b8e1ae433587b91202091c30482dd05b622f446886eb0dd2170c0c786028dd716a419a8784877f05ec0be88a7060206043fc86c70b761bac17083bf12060a9c27b87730dca1bb42f0878b047e08ec12388bd1196240431c82548f1713dc153870d02e24882376c6eb054e13dc3b986e50e1a05f40c087f90b5205c42dd8347066a2f24480824708ce182437691eb0c461c1a376c7c70dd61b9402b86ed02fa0d1c2dd8bc91202178c47687c702f6015c30a821d0dde16dc2d4817d0b7616c419a855111f20d74383840d078210f43b647738e1a05f40c087f902f6229c02b85a902e216ec1a3833519fa))) (q (q (ReplayFast.packedGroup 6 0xcb2016c5b1067a1bd4051817d005e0064086818102f6042c3f680551152091c388817f1072015c0b885bb068e0cd444c82db053e053415086e9060618441968609006a1f5437f8627112e08cc030802d007e104c102889f008a0302051c02f02fa05ec2d483350ae60a84383817d005e0064085810d02f615c44508573054216c432180a305c20b6c456889901671a2416b40a3803200bc086810b02f605f42b982a10ae22284323889705fe190c31e862302fe20e42b788a5093a22ac15381810fda01544548467048e015c0b891eb0bc622741bf812706ea32e202ac02f0032042c086817b02fa16ec1a3866b00aa15cc2b882a10c6e228202ac02f0032043408580a300aa05ec0be85bb068e19ac5e48129115a0b842a5870d00ae05c435140a382f605fc0be883909ea13dc44e80f51155015600c817b005e0434085817d0b760d1c3358bc9025222b4170870d0c4606043f6817f1072015c0b8859508b61194450889d016618ec07a82a1112e22ac181823b054e293200cc02f00ae06040bd817102fa0cf42dd85b1068e1e7c051889b0ffe042400c87a1054e03142ca846708b611944a2893d127219ac059863b0652188c150892500aa0c2c11d82eb149903160bd80a3005e1e7c0be889b00321e8427b81090a9a05c406282a10ae61d543db869b0e2503162d483350e0e0424017879f00321e8427b817b02fa028c44d854d02e2041c3aa87b7054e16ec1a380c51792178435c40c582f6028c09b893d0c460424017879f00321e8427b817d113615340b881070b3e1ce45338769149e1d543d482a703021ffc2db83430b760d1c4a287a3018a0cac191812d0bca24e400b891103c60f2c1e485d106e217642168067124a18fc2e241378c460424017879f00321e8427b817b02fa028c44d854d02e2041c2cf873914ce1d543d482a703021ffc2db83430b760d1c059863d0c8625143d180c506560c8c2f28939122204b4097c01703c612fc1e5412d8e72299c1804107805e00643d0817b02fa028c02b833d0b620d1c2b785130ae2250449e80b3128a041c0a6863d0c8604b409386f519fa33c402a86170bca03042e2891103220802096c17b06fe10f449c85e31981049e2db85a909ba1b9c25c8490820f16a419a8707018b1784051817b005e1e7c00c87a109ee0a9c0be889b0a9a015c094805505d604b2059c5bb068e18dc3354019821205ec051802f02fa041c00c80c50ae602ca084c17b014605f42dd83470e221c2c4a282a10dd62f2200cc17b014605f4017879f0b6e0d0c27884f5127e24e424e82a102121afc07a87a302f6251408381810ffe0d1c19a85e10bfe244400c82a301221ca401a86f10f52070c19581990c46189c1178924821305ec0c087ff02fa226c2dd85b1007e010c22c893a81eb16ec1a380f4820f05ec0c087ff0b760d1c2338465128a24e407ac5f917910316017817b02fa028c44d854d03021ffc3cf81710b760d1c3aa876b0b3e1f148f6877b14ce1ce40628945179217ec2fc89111272090c1518322818b00bc0bd817d0146226c2a681810ffe1e7c02b824702f606043ff817d11361d344a4867f0d0224fc495829f05c60c8c09740a3805e1e7c0c0817b02e205f419e85b102fe04242ba87f101ea0a84385810711ca119c05186f50dd2184409387a10cfe1a0447088cd018a151c27880a70ed62f5c3bd85170935049e2d8833d01461bd407a86e90c2217042e1818102fa00bc08487f1020e2394233817b05421c2c2ba879f0b760a9c27b81510286178c46d813702fa00bc084810711ca05ec07a82a10d36049a0a1c17119821ae4287814282a31abc0c0817d0fe2239423381710b7616c42f086010d721edc3aa81378a92151c46e91b311c1028e051818102fa00bc08487f1020e2394233817b01ea0a8438585750f3e015c0b880550dca152c67e8d070c2e185432b88b711ba33c409b87a1054e13dc9114137830205f43f881d7169a006c00c88db0bfe22c2051c18102fa00bc08487f1020e2394233817b01ea0a8438580a30aea1e7c02b8171067a16c431186ff0fa6053c37a80550a961d5427b81370f41053e30686e8826f1f3492687d302e205f42a586ef0eaa0b9427888cd0d0a2382083c17b02fa03d415080a3030200bc08487f10aea1e7c02b85bb068e05fc3358bc90c46178409486ff0dca1f3c90481070f4217ec2fc87ab1161041e15384f70d7103d60c0817d005e04243f8805702f616ec1a380f511ca19ac5e481370c6e230c03e8063069a2efa07ac0a3005e16dc2d48343066a03d40a6810705fa1e82083c623030205f408487f11186018c23382470e2215d43cf817109ee041c3aa87690eb61ea4909821f065605742f280c9033d041e0be85b7030205ec19e85bb0b62152c2a3850d11d2238437a81290dae041c2ec864300fa2ebc5d585e309520f0446d414d8b520cd438340f5805e16a419a80f50e0d049e017879f09ee0a9c0c0817d02121fc423387110aea1e6207ac18102fa04243f885750f3e188c31f86450c8e237c032810701ea12743d040f589ee03d2083c17d0a96151c47484b911c103d60c0817d0fe2119c12387110b6e05c42dd87550ed2167c3d48a4f14ce0cac216808f0bc2178c1b880170792236a051c18102fa00bc08487f10f3e05ec193830d029e052c18483050542) (ReplayFast.packedGroup 6 0x19d4813481fa05e207633a905a902f40b4408c67520a5203e33a8e9a90170fd4729480183ee07aa39fc7710e7d1ffe1d080eb0382009a3fcc2190a291fce1d085ae8fe319e433a91908fbf19d47a647d38cea42ba3e7c6751dd91f362e38ee28f93026c06e84a509151f1e0e0863c8f8b19d485047bf8cea3a9a3ddc6751de11e2633a8f3a8e8b1d143c447b9888e10dc04d47b78cea45e23dacfc10cea3f323d8c6711fbd1eae7e986751fed1ea61098afc8f4707c43fd47a18a7a0f9a3cfc5c722851e6633d86f08f2719cc7e6478b8ce642123bec6731f791dee33990dc8ee719ec3b5476f83ee275a3b6c6731d711dae3398fde8a5319cc868431b863614cc29483268ecf0b148cd431b87d20c6c1f346598cda10fc0ec86588ecb0a0c8e8451187d20f941ec84b70a2204a232cc65907d11d6e1cf80eb037a009a3aac1bd03391d4e28b8c088e9b06e40c4473988460f5a39ac675208d1cce16282628afb17342be45778b8e173488644cd8aee13320bbc17502ee02aa37bc5cf0ded1cc62e38fa08e53171c85247158b8e45c2389c5c71e911c2e2e3915e8dff19d47de46f983f2013237bc5c720cd1bc62e390ea8ddb07d40c646eb83ea1b5e0c6825f03d91b4e20c87828d8f07ec0c646c58b8e401a35cc5c71ca11abe0dc87968d5b19ec2b8469d8ce63c7234dc3fb06b51a2e4bc81428d133d9c2218e7e8cff0fec38d465f89960a1c06b465d8852086c28a4647843207ba322c53d07d1190e33a912c8c7f19d46b8463d84d6062a31ccfd70c6f19d4801463583ee15ca30cc67522e918560fb81ec8c1309ac0c645fba06217e633a90628bef40c433c90648be742ec2f1c6752239169e0fb87bf0311167e1cb837900e61c6a2cdc4a10915165e214837c8b2b07dc4da457d8b8e447a2bdcfef058a43122bac28315d90aae0d882ab0359072e0e586d08ae70b140f645718ce643ba2b6c67321e9159633d8d7a8aaf06b40d882ab03c5154e33a854b8cf241d2289c67b0a1b19cc86144f78cf613ce339903889d33ab426ec6751d9d131e33d8eac897f3aac25ec6751d8d12ce759849d8cea3b9a23dc26b136d119e33c8ee888cb116c230c6750cf23bca22dcebb0ce23ae222cceb1086319d476f44138cf23b82205c6791d391016339867b1d710ff633b867b1d750f4627f80fc87930e641bc43c18a2e0f5a1dfc673220d0e8e24b80f486eb06cc368431d8ce6414a0b5c31d02d50d2e75f86731d8d0d261cb81890e3618642f5434589820df219fc4f909650cde2c28ac4865713641c64329837206dc696432783fa026c21783e486470fcc485431b887607f20e7c3330682073c577430b8b66138a0fec40503f90c0e1cc837a860306c42b681ac85ff0cbc19d83390526078c0d742ef8b7e0bba17ec2cf23f20c442da42ef899e1c2424742e387d21dd41fe42df8b0e05a216ec4cf076a042a16dc2ef00bd0b5e21e83e90efa0f92166c21515f90a9e1da84d307190a8e2ad856307cd0a861f983d085370e5c1bd4299886210141f2426f89a2123a123c537025e090e20083e8846b156c04d421d87720e32104c51707a9081e1f5835a83fb102c04d41df8a8600620eec51107d105e61c88356814705e405141db861e0a4a0ebc55715fd070e2ea82348323176418d418f875213ca0aec4f5097900be123802e82a715643a6415183be0d040ee414f8b0607f20a6c249066d050e0fc81ea826f172c274412f8c220b32096c5d9053104a62ee838e824f1754103410b8bba0e32084c47b067d041e1cb80f7874617b207ac3a106b1031617c808d8aca1bd201dc5cf04e6065a017c467011a00ec01740c189960dea059c77b0e61028e123846708c102465a68b490dee2d1202bc5d313710156221876c806b0d1c19a822d0bb608ca017c2470cb900660bd817d023a006460e8675180100b621283d2803305ec0be833d0b62015c0178019021a042c051802d0c4600d4150814f06061bd437f88ad0f9a152c170898a806b00b431180a302fa00bc00c810d030205ec08587ed00aa22a4233871102e20cf42d880350182024438b87a90eaa152c2a388ad11461bd436b84b8812300bc00c810d021600b4051817d02f6015445485e1018205f40bd817f107216dc2d48343066a1c1435f860d11560a9c2f185e5113a224c06280910a96151c45684b91145024606080350c4605f40c0817b0fda119c123871102fe20e40b885b10ede1e4c399871f0f4a03dc048865d01ea22b405984b91132029c45140f5868a185402640c58b6e0d0c2dd8347025d03060be818102f61fb42db83430ba617642ed86450c861afc44b807d114222ac0338bbb174a2ebc5cc85e30bca0e8a016c5a9066a1c1c01685c302fa00bc00c810d030205ec08587ed00aa22a4123871102fe20e402b8171067a16c415086e906061bd467e8d07115a195c2a582e10dde33c43e385d70c123174151829b033d00d60be817b02fe20e427b849d115500b6051817d005e0064086818102f6042c3f680551152119c123871102fe20e402b8171005a22b42a582e10dde1f143aa84f109ee228c4558685093a2264150829f069100b6051817d005e0064086818102f6042c3f680551152119c123871102fe20e40b8833d0b621bd401686810d161a2445588a30b8a0a9c27b85470dae1d5415083030582)) (q (ReplayFast.packedGroup 6 0x146c8f047fd830205ec0be8919112a010c3fe48f180d207ba416c18102fa20b44f7804111e1265e0be817f1076010c4304995829204424c9cbff059231724c8c0e112922d424c6c97906f9262e19e833505a205ec0be8119067a0cd4168895b1316264c0c0817d131a26445ae805f03e207b24c8c9910032142c4b98679171200045a680a9197247840ec8bbe932706040be8c8516d2300402f81f102a9262e19e833505a20064285898b190a300416491d7179e055400781f5184d264633c8ca2931b0b141638c1e931719e433a8d0a931307d40f5444d82f605f4226811a930b05ec0be8539023521ce43980cb14f502de1a18347016d25ce07089728e831d0460743c1884a0f024a6cc0717a604945b748c78ba647ba40ac815129a3142417c4a9082d20560db81bd18690386070895c8fef1fdc40a8047105d1fbe3398baa8d6306040bd817d0fde1ac44c289c70082231a4c2c06300ce253a4b1c50b07aa0f5c20c87ee92af0fdc63d444d8a72077e29e81de826304c45b4817b02fa046415d872518f504c6285818102f605f419e833502320b4429e836718d61d1c02f40a98b6e16ec1b880a881c303840988c710ce63202098c33501c2142c1a1817b02fe04c4633895718d61ce42268b9c92af038429b8c8501c219c464040a9878602a2464c33d066a14dc00c8961059d203630789628dbf0d9c02f436986d2124225dc1b70315098e36f81a483bf077c0bd817d067a0cd425d41df8b52077a070c6750cf63374406867501c22d240038c9c81c3203433c867501c212445a48d0b0a7630740028c3d00022e1c07cc2c511ad0386256834f101a19d40bd817f16922f8c070827901c6001407c8c3d003209ac15d8262901b19e433a8957101a342c4648c9d13070e644bec40f12f715e424748c982620d0c0bd833502fe12a4248850b0a6e332c39c8bbb089b03842268290901b04c465a47ef830205ec464897b0fde011c3fe806910191fbe0c0817b02fa1fbc03487ec92f705ec0be804500ca010c44a48c99026010c4644813830205f440980470fe920862128219104125e626184cb19b925d659a80eb17ad21d65c78b1f13562e32437c87310de1a8443a497397da19d45fc497185060a24640496f81960df24b1c95b12c2258a4b6c1f103d5212606680cf1091259e0bd817d023125760bd817d0236252a464c17b02fa232403188a086cf257419e834706cd15062d4833d0b620cd42a049638b5216c429f876092c305ec0be833d066a055c25d495f97322e743b38b928e9f1d3c65e495d868e0cf4100495b8b5216c42a287608a830b3c2a049578cf6255633a8cdc92a32ce433d8b2c929b07040de8c229297006419e8335059d25265b48b5916ba251616291e09287138c2474941842606723b0c761003111362d4818102f616ec03b80790456113249fc50b0576006249ec2cf00310dae35f836b0a06123a49dc6a506421bd227fc4ff0a0a123a49cc257013d1dfe16482c71f691d763068a0e8c9f0c640728168885b10b410f875d0efd0936126864e92670ccc1494931896a123a190c4a509210c263d282150641056e184815a925f06f48d4492d842a067231dc22112f508a611486c285c717542e242a385460b8a236c46d0c762b02495c55d07b21512494c55d0a89194e329864f0ba62f22397c1b70e5e009a492c317049e021a0a6c1cd0b96065c0a68a50924317642228996923f03ac05742438b86090c1f342e389f20b8a48bc39f06f100be210802e922b156c27c8583013524461fa83d4921f19cc6ed490d8baa0692388c1f51369073e2eb81ce81471c44051486d915621b2123c611048d0a9e2ea82a68533183c14c421d8baa0872483c0710a16241615d81470241024e0498591089201e48de858d02d5240e2ee81910da219be12c866e8c1707043054901808a009247fc43d2469095623b825491fb11dc27d83c291f3175c47bc611034923ce2eb81d3035d23be21f838e91db0a144e048eb88420f023d0c6110f411916308864491d30a244e048e78cf614a2472c00b1c5d238e30382590cd5238613c81b303511b6636c869691bf43dc30890d88e07162c38143cb88f20f2a46ec28523a1236e1fa8e188a83150400c48d98cf2457246bc1f503d90b4e16391e283bf0cd42d8833d05a6077a3e2c7c520f523561358f4a91a7082c57e48d18cea19ec851478b8cf61e2a467c215100123360a480d6919719cc87c47d58c220fa2290c5210fa907760ec843f03ba19b2462c67b0ef5230e33d9036917f0b248cd48bd8a360f5245acd79116719d46d840c58d2a031434848b190624352457c6751a8122b633a8fae915719d433c9192915319d483848a78ce243c2452c449024d21e643c8675114719e480b489da1e219c4877489b8cea402244cd0df112f19c486e4893862a1c1a448c569082d0646224822b032217a2447c6970d1e0acc1b5431b8c220c6a16bc60f05ad222e33a917c911345fc338917c910b40e4441c671207522067c0887f8ce23e0a43ed0870ce2421243ccfdf10ef19c47f0486da1f219c487d4865842a217e14181a090b710943fc48538a524322426c67b108b19d48a0483f83722baa41cc2c523c520de33a8f96906719ec21848318cea456a37fc6ff1f6920ae07588829053086c038482785123c72412d0191047) (q (ReplayFast.packedGroup 6 0x1384443895901920a4c53b401d8b6e03842d4801d09c6006c2d88053066a0cf416a8019142e150a029c5b701c216a400e84e300a616743a08053003a25cc05288c9016e337465a84c312fe006c0c0800d170e05ec03e820b028633e205bc053014a23244b9818102f602dc4bc837d083201e205bc01d00a6232406140a58b6e03842d4801d09c6014c00d800d029e033c0528011016d02964b9814900360034265810106f6233413f859d02ba049433980a482bb05ec0c0880702fe214419e834702ba081448e40cf8036003400880ce829f014c2db80e10b5200742718bbb0b3a1fba078c00d0035033e5c38bbb17c60494080405380a6006c254854080a7014c4a540c38ce632aa05bc01d180e25340808ba480a716dc07085a9003a138c2d8921a803b006c07085b70b520cf419a800d059e006400e80530baa0eb44de84e1029e14dc06189b880a70cf419a82cf0032006c0098343002209dc07085b70d7e02dc2df85d900a6053c34a40b78036001c1a18013068e078c00e833d066a0b3c00c800d01c20a4c2db85a9035e033405484e1029e14dc05b837f23ea030e00d85bb0b6217044e440b7867a0cd4167801901c216dc1a182930036001c009834703c606bc06680a9029e1afc008827707160d9434a401d867a0cd416780190a16006c2d485bb068e1c144ad801d101a176421e864913fa2f22054c0b7018502468fa801a80a70d1c1a1801b000e17740f080a8803b006c00885a9066a1c140ec8181001a03841a18293000e25cc1a382330b6a0074029821312e2206c50c89910106024205bc0b712e5033640a8b3f164e06e459440c392e605ec0bf835e816f02dc06780cd108d02de4b9817b02fe2174064891281530d0c19a80e1052e006c2d483470e0e08bc1748757016e0c9407880c30c4e02a2192c5b706861afc19a85a90e0e25cc1928593142629ec4c386270bca33a2192c5b706861afc19a85a90e0e05ec1928923126e24d431386a11a010c962db83430d7e25cc0bf80cb10e621bc42c85e519d902de4b9817b02fe02dc438871c85d316ec1a3866a815325cc0bd817f01520ba2061c9730186315a078c97302f605fc2c980cf019a215a061c2891a0102de4b9817b02fe1c7406780cd10a902a64b9817b02fe2122052c01b06860cf41a38335001a29ca029c335067a0b544b9834302fa0d1c0bf8b65179a2ca4264899301d620f200ec95f176d006e192844d064a02a4061873707d616ec2d88417001200041ad849500362f1459284970c36303c60985c709221754029401b8e6e0c942d885bb0186105c00480a903b20fac1ab839106b625cc052861b016e2f745c685d502920e2c00e8419003601b205bc39112e603ac00e814901e100761c88973030205ec0bf80d30fb212d400e838d0216211c2ea80b681e3125419281d9018603c45d784910baa0f641c540a581860fac19287370b7616c420b8009000202a40ec835b092a25cc5908b1f092e05240808b39014a24c406940a981861cdc1f580e10b6e16a42dd85b1082e00fc0048001081a02a41ad8b21092a125c4a18b38881b1cdc06183eb01c216dc2d48bd306b6125424b8943195502ae07580aa864b16ec2d8840d01850ba649380c910d50a963f081310086011e02387da826306040be817f0fc220ec02287d681870d9c06141018fda25ca061c0c302622dac631818102f605f419e8335054a0ba460282cf058a1cac08042e98186318c33d8961191d0a9606181f91929044e02381128187262c4b9833d068e0cd406187a105d200fc152832502921c8c0ff86b1059e00642858995024a003c40146b19192262a192c98b018623244c580c30f421d02152c98b018618440c0817b068e0cd40bf812f07ca10641928bab03b21b24655837907220e641cb8b3919a200f41528076864b030c35881d906491ac64b986b1098a130c65a46b18186262c30883e508320df439d42e99316030c098897306860cf41a383350d622d440ec82e9025e2dbc20c886714e51ac63d080e10d6218441f346b18a162522098c18102fa1b7a061c18102fa030c09886b10dbe2d72358c6b102620d0c0c0817d067a0d1c19a836700be2dc45aa87fd14e623ec5be47fd82fa262c0bd81568d6304c41b3818102fa017c1a1817b067a0d1c19a81190576003c5b0861516f904c609883f507f63312098c0c3131606040bd86b10262302c1e98419182e218403e413182f605f40ab87fd0cf604c408d47fd85d210641e98cbc8e471c8c3fe47e182fa05fc3f0884090072f6433d8bce8d63200c1b386b1198a07e40f5804b00c61ff2358c36707a60f5420c850b0d62006410582bb03dd21860fc87fa9007200c5d447e1830205fc43080410fc1200e1ea850b176600640fc898e8fdb0524087893f13291c8e0c0817b02fa1c8c44f804110051c8e0c0817b02fa011c02287ec818724641b3893d001e05ec0be872307ea24442858517018647c40fa8c328e4705f40bf8cc5185e1a6c39186ec927b0d9c0be893d17ae331409283fb03f222e249ec105067a0cd4488850b127924661a1818102fa0cf41a3833512320d9c02f8b7103da267c5b081f716f9267e0f7820b030205f402f898b02f6267c5a8807d08320fbc5be499f92e6216c8f18b8116ca266630685db15ed24660c0817d058a0d9c02f8b68912b) (ReplayFast.packedGroup 6 0x12c4178814483bf11140ef45939a3e19d46884587844e1b0a2a1c42b092515062c185448a7f19ec290c6731b0114463e086d312c91416041806c89b7124c264c48f071e1ddc2c2855b0e12011a262c6ef11ea126a256c58508d2011a237c5cb23fd11460d9844f873e16ba226c4db08760e22223c3f506ad10f61fd81f90c4110d6090811b05e21892206c3fb0b71100621283df87ea0f4a193c32703390f66142881886ff1844621429780ee0a5c03f437786ee0e5c52c4377935e3fca0b7c11b02de047a1b3c49515710d962858a3c86c30fcc4d6435f8372062a1a3c3eb0f4101ce1bc807306ad0cb629c832d09250d0e26c8040867b19e433a9130866f3e5c26c9136866b12b455c432d8b8214e40708490864f019c01240418082124a192c53709210c7e197833b04650c6e90b8249065e08ca189c58508a10ba618f870485cf128c248425b895a123a126c25b04990b6e1e184470e910ab62c3816c8207040c02382ad0b12039a0b7c31302dd0b5e2b18471008d0b5617882da859f0afc82781f91c090afe0fb81f51c850a9626a919f0b0e038a151c12d05ba011c26a84450e910a5e2378938851f0a246c0427f89121a5a13bcd810ce635e2123cd73072e35d2121c5e7047f0e7c1d090b6846b0b1469a422d85060a1477d41ffa12207f633a907682b30b0c2c082c5058e056429086fc83d30b14163901683c306dc1c041df886a011a0ecc1b70339070e327816c832b1d8c099418f8cf6417a0c0d0bf07ea43620bfc17f1c620b146fe417f85920b1c6fa417d9c060fcc703417b8cf239920b8c67b1c4905762c28748829f177409487770b0a011a00ec0e301ce141400e413182be038a08ec11b05e20b4208bc5d5244e467c26c809b054e161408087770a4e011a080c48f066e124a078c3f3022e276a077c6110cb103b6285848c8033006449240e180320a8a06ec0190485036600c8914819f006428840cd80321f22065c0190f71032600c831a8187006412340bd803207f205dc019064d02de00c82d68153006420040a58032063a00fc019003d026e00c81c2812300640ca408780320372032c01901b1018e00c80bc80a7006405d40478032026a022c019010d010600c85bf071e16143bb848f05de08d201ac40307c900860b18ab0803b0ab4081401b862e01f200cc01b001a03244b9801d0986006433d8c6b038a02445ce401d803a014c00e817b02fa00840ab80348043008400c872d07d61d8428583d5003602940f64019803a261402082bb03be0062020c01d130a1cb4020872d019225cc00e80450c8a106443340458cee1c9467e40418e4a335201ac95518e1008600d803500422d440548007163d0086066803512e600845b78047008a2dd42618041038a2dc2022cb6f1626007400d89730b5206040bd817d0b7605fc4c28011089e2dc45aa8423016e142c08e83d3057607bc0f680630fc61fd402280ef05ce11743ce4047819a00845b78b13006a0074082801b12e616a40c0817b02e205f42dd817f008e26140088367089e2dc45aa8423129e246c05b8805114208fc1738549026a01c4427875f042e03b41964047819a00845b7803512e603842db85a902f616ec5ba84df098601042278b710846254a020c01d0f421c9a010c0cd006a007407085b70b520cf41a38041130a030c26f850b004207fc009801a808b25cc0658376804300844b98723008e01944b78044808303842db85a90b760d9c227872300820194271804792e61c8c02380cb030205f43fb40cd86e20326010850b12b9011e0c0817f0fc2011c09840c3803a1e843b040a9803625cc0c0817f00220d9c5c680eb054900d600e817b02fa00d408d4091830205ec03c841910ce25ca022c7e1008a265a020c17d105a204c0228043117500d600e89610a1600840c0817b00f210644c689728043008401a8c67004200d425a801d0cf619e46558a81197100d625a8973006a032c02080c90151010600d89bd0252010447f81d90bba006c003833d068e0cd411985570ba20afc168801907be2bda020c1290832042c00d836701e202dc1b08722806b12d42d485bb006a010406184510bb2032405480cd0c820242066c0e106860cd414985b4819326f400d40a98686006c003834703c2038419a8013019a0a3c05440c3803a25840bd817d003a12d408c811b068e0cd4094822d06ce16a42d8853f0db61b7425a9235018625cc0bd817f0f362eac2628bba818716ec1a3866b030205fc3f387db0fd61f743f486270c2e33d201ac18102f601e420c81d9003a258401a40b787ae2dc2029c2bb12cd00860108041889a0072010c053003a06040bd817d0042055c03c8419006b00d433d83d7197900d61eb8c6a8043008400d8011179e19d45f1402180a6028400d897301c2001c0108875173a0a1c5dd40218036001c1b38035057600340104035814200740c0817b016e14ec020803507ae07bc0338808808325cc4ba8040816f25cc4a880eb01a61d3c01ac8f107ad00864b9801b000e0d9c00e8347066a006429d895101d626ac13c80b7197a2dd44b18083006a08b44d88020816f19ec6358b6912ae0f52052c1f5002630ba020c01d0b6e16a40c0817b02fa16ec0bf81e910861f94431804116e1014e02989610039014e2d485b10a7e25cc07085b70b520d0c0bd833502fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d4715472185ae0e2a0e1c1c301c5038624880e10925193e32782c7058a4042327d0f705923f6a220c3b3008d0c4e1898492886713fc07e43a9849208bc197820085e70ea4217864e811b0bcc04640538b9a12a450b805306dd0eee1dd836e871f10cc2204035871e00d2327c3e50b860e2a251c4d702ce00721d5c53907c6467c32742e78a460b9a1c7c49f07560bbc1b74035871e00d4424865b08761ff21c7c84f0b86123c24f84a30e420ea4023843b071d214642b866c8d27368c0758f368b5f369c0758f3a8567027c35f833905661a4a04fc5af10a21a3a015c25708ea0144015809e90b300e442bc5c311dd215642a82c50592434a42acfd3058e3fe2428c2f70de9122e254848a909f213c267842f0b6e196c248484f89aa133c2f288490b8627fc26a84cf0bca196c1f14849806a196c1f042eb85d6394c0fa905e85d707e41754847876208f632d8047047a0f8a421c14700f9193e21f864e908302cc36e838a88d315ac0b7444d8b9a223c2af91f683bb0ea41b7846913fd02263088035007210fc33681dd0b0614f4044844d000e0cca409c3ad06d10cce059809f155e0ccc53f45e5880e17923fec2e7008d11ae1b7846b07c91576336855d00710a9e4fe82a70195113621f844d08060e242698046810f011c04384d70925053e2ee848f029e124a36dc5d50eee1ff41c6466f8a720372313c6db0c4e204c0e0908a8bfb17f4337483d87f60d5a3a8c7b721c51c160fc85728cb714b43a8457b8af60b241638fd088e7196c17487050c9a0ccc239483b8ce63bb2416c2891199204e0db86268f931f2433d85e2901b07ac404c1f903ee380a3fec3b5008d1fde13586ec8feb084c3aa41c7838e072402247ef875a1d8a3e6c3f30c411a4637986908087010c0bf479f8a2e121a3ccc4c103891cc63388e568e5319d4731425d84ba067a38ace630cea38aa389c6751c511c2e8fb850b0e711bde1eb8a2506f9137e362870b09321f3426f879f08460f5c28584990f9a137c3cf86c50e16108c1be84b5090a124c38a44df90261fd426f880d0fde1bdc2be86f100121c4c33d826b0e2a02ac40444df8afa1b1438585bf121513364c486f689331bdc2df87fd0e52126440a87ee8933126440987f50d8a1c2c2be85bf0b72242c3cf44998ffa1ca4004871310261fd4362870b0dee15f41f683f109be1e7c1cc86f104d618f40558177036619ec33a86d106b21ac41e4837b0932340c26644df80121c4c40987f50dee15f43fb87310f3202ae1f5818d123e02ac0f883510246137c040805e903716fc40ac797036606b410589888ffb1ff43fa881380021fbc406c6f703ea06340f6825f0de11ff637b81b70f2e1fbc00487fd0e2520261a18730900703a401e47fd8c7a1bc23ccc26b0de11b163cc87f50d8a00043f746c58ffa1b1437882c511ae1bda3ccc8030f9a1bdc3cc8729100b06dc4a047998dee200c3e685c1100a1e7c06784190f321c4c00487ef01061e5c03788078366082c33547998f320cb41a180410d8a1cc425a87e0900b15f42e08072900715f42e085bf0cb21e7c039c39900e51ff619687988fef0d0c3ccc7990e291fd62e38db48fdf171c72d4245848a04fa3f6c28313811be61fb81250df10e1e1c88419070d1fae33a902c8883110402347e98cea3ed23f3c61123e91f961d584cf07191f8e0de892c8fc3052407580d28e330a0c06b442b8cea41b20b4c42b02d2163c1c742b5856a1c6228cc51921d2146c86a45198a2e146486f47dd83620aac49985568fb719d47fd46678cea403a22fc45f0cce0e2a334c24f0cd11f660dc863c8faf19d488947c98a1a42ea300c8e30c011c9e3e487271d411f261098219211d1d4629180468e131a4434b8503158d0d761cf81bd01ed091e16b835d048d053e2ad8709029d13c61fa861a85b707040c542478b4a0b6a053c4f1014d08fe11f82468043169401045e78bae1d422c0c5810bcd07462eb81d08f731764519479d8c1a24823cdc58512551d8e2248a748c2f0bcc30b44ad8aba12b216bc50105ad15562eb85548453176c11444df81d6008a06cc4df01b11d8627e80468ebf11d4557475783f627d23a7c7cf1d691b0e361874983ea07dc6eb47418852108c8b2473b9c261cde33a8e1c8e5b0b140f7472b87f6012a393c2151d891b7627d8479008d112e03c844b0db91c8e33a91068e3b110c322455987e62aaa175c1f71c11065617581530ab20652125c24b045d1c1e249848f0942021a37ec2130432429a377c08709251b7e7758dd907f63b1236ec439008d198669886751a49162e2c588928aa34324826913b0aea4252262c6752191118e2a884c48483090423186608db7189c6c581b91ad11b4e2dd8531008d1b3e308853707c11b0e6e581f91d311ac61cc86a588420de2350c283103119ae2ee81ac8c9f14e41f1843b085e1244249816f09f2159c0234285850a067a14fc47102d7141c1e140f38d9e18c2059c07902d601ea053c0a7053e126c05980f28c8308b477a46279abe41040de901a8c4b06dc0dc8db68c2f1b6c35245e7861a1bf226fc5a50b66137a21bc43707520e222f2c403008d174629685a50b42105c1f14035885e00d22ddc493092216de26a84a3008d16c62e086948b5f16fc34a45a988d611e403c44458a2e1ce21b4c5cd09520da41b74145a466) (ReplayFast.packedGroup 6 0x438c3ab8d78864f14dc0978327092103261a68f4e80a3032402884d30aca12cc6ea8dcd0fb2372448784171ba512ce35784b28acb3b043578dce89571c4c72f44178a6e12aa028c0c909a612fc028841708b1134e26987110426076400388391a21158e33d85338ce638ba269c0c90e2220e471044178a6e47da193c4030ac620ba0f3c1b707920e6419341bf9c523c5c24b869b21d50326064803d037e039c22c41bf807a039c064821301df20043a840e78b3a0c9425a849506fa0d6c20c83eb0d9d032602880c9129606e44a640c980a2250410981b90ce643bc72f82c503ea079a028c61100a206942e986731d721d9c77840518c22069401e85d30ce6014432e842923a2086c1be827900e212d40a380e7119e3eaa028ce6710d6463201ec939007a032405b81990c22041407781bf001a00040288627125a363c478912680a310fc028866c837f03bc49c803d037e000405b84170f7608543398afd1dcd105e4a081b9036e1592077c9390113175447b405187d6168c02880b309a605e41c4403d811224e401e80ef016e18442e28417129a06e426f88cf1dc9105e109880115fa1b12044c8f7007b24e430885d5007a1d2433683eb011202dc20b86af059a38e430d8d1c882f105c49687971cb9022630880390a66157421f866d011202941c44417836e18943d58d18807b24e405b81990c2204143a4866d087e157401c8533007a011c1db83890112105a4a5c6731dcd1d2649c80b712961ea43a487bb8f763ada3a4c74923a5253636181889297175425985d50426252c0fa8e5d1cbe2374714494b93ae079c16290ec929319ec49fd0cd03ee24fa4a1c6751c8924fe4da8eac9273239c0df49158cea451a37ed0cb0f523ab22cdcead119235d2262c6751b39092e33a8f90837f1bf4061859b0989036e33a8e56807b10fc1d98475071206fc059807b01b60594125803c91fb1eac713459b8baa166c3c2c2c50cea18548bc459ba1c2438c18ac1b906d9033629b83150c220fa43ba83850876033218ac4cf0b35056e308877502b6105c37386e10b420c543c248c9836e2baa44dc59521c51bf630881a50dfa030c44d91d303ee44f244dc0ef1136474c0fb8eda9137085441f872d21c11eae0fa91d28dfb18440d286fd098a02dc07780c30f523b72262c0c3098a450237ec6fd018644ea37ec199016e03bc8b98ee511fe3e8c8c486fd140118e63b981070c711e4e7f185d91fd51bfe7e385db20011a963c9889a820f1e4c3f487db0dfe1a94083889b0f5624e433a89151fd91eae7e88fdb03ee21a40038d4a8d4b1fa437f87ab0d4a19d47fb85d9119223f2352cfd31fb6176446788fc820f226c49f8107072e1ed42ed86a511f9041e49f889b06e206e412e81071fbd24fe44d893f0f571ed42ee87aa927f24fc2ec87aa927f0b3447e489b91363f6249cc939142e24f625a89b2927325ac7f4493583821d0a498c93123ed1e4e49a87e90bae1e4c3ed87e90ba6175449a893920263fdc801848588420f5c242837c92731fa42e98935127a24fc49c87da927b1fa42ea8935127924fe33990009273085449c81a0927b19cc7f849358fb624d43f449398d56467249ac5d311fa249449a493787ea2aaa49ac5d50f5524ce285848a9263142c8db492b83ee1b5a493c79b110d18160ee88868bfb1ee42db809088db088450441d383a615541dc81270b8e11b430241918ec606442fe86d0924b108437b47e986921fa44938fbc8fd30d2449287e8925311ec78049278b4e403a492c6750b4e3f6a491c047076221d2490c6791d2124760fa89f49177125c1ad84851175246e7fc86791fa52466240837a922706e412ec25d03151e4e3c98fc686931ed41a4891311e9204e2548369142e0dbc2c189288f370eb42e484a9102627f43cd836e8a8312a450b91f7089a15021a4c6ff0692244c8078a0b119e404a48ac0071ab1244e1a486ff0cea001c7ed81f713ea352a0eec5c9095207740484887910e285a471cfed0ce23fba1a4c34911c623d680b86791fbd041e7ec8fd30372041a471c34910ef19d443b48bb879e0df243ac87507190d263ed88bb11c63fdc7de8fcd1fda23d480481b90692403a47ad00f07e60d34555901291c722ec47a87db11c619d47ec8fd31fb60e5c4bb48e391ea1f6c1a686751fa63f6c2ac8fdc91771dcc45d88e31f7a3f3480190091fbe23fc2ba8f5891ff136426448e391c623d633a8fd091c71f6c33a8fd715323f6a45dc34d117619cc471901291770d3445d88f511fb404c33a8fdc91eb23d47db8fc3119e3fa247ac12708321f6c47a83ef201d23d6093841907de3f247ff8215013628047ab48bb869a22ec7e58fbb201a355c478c1b706d922ee45d867511c73ef47e688c9919e403a45dcfc11f6a352c450c1b71259227e260830291270e641ac48918bae073430188fd026d221e26a84cf0b9a12a422681dd008d21d639e838a899313248cf47db8fb63f52439c4d90b2121c6292832090df011c0ef83b314e921ae109814290c73efc3388fbc90bb12d450b415b87ce1dd4448406980d2056a19fc489067d1d862c187608a87150c842482784d63c3236fc21504261b7a08ec11d0241190633c8d32845b08b441386408e7b133c065470f8e1e09a439e48578cf23eca424c21522d5150e33c90b485bf0b7c2a147fd83ee)) (q (ReplayFast.packedGroup 6 0x43d2402c0110f0a35cc54c8d7c8f0b35dc0db90c7022e3de42b1d1a921b9056e00e848e81a7034c362815b0ac616be0db825c8ac719d46dc87d91a81056e0ad80a90e26201406986c501520a3e2b18d7f1aea35ec2ec81b911fe067c1478d428ac720fc6bd415b807a034c3c284c681a71b14054803d01a6056c389856282b7034c05487130d8a0d3401e815b007a35da069c6c5015200f406985630b5e0d340ee81170cea20b454c8f890eca44b2416c82f0eca46322d7c34d0cea20b22cdd14b153244122b1c34d0ac6369c46484088ac7237420440d38d8a02a401e80d30b5e166c2b181dd8baa07722b1c0a90d8a20ec1a6856310d72a6487a483b8d8a0d344748595105f351c4648fa88b5f00f405481170b3716bc2e488c70b3520b66ce88c922a1166e362859b219d16be01e80a90d8a1b3c069d0c70baa045c4168f970292136c25a85af01a520b67bc91a9036e35da401c34d22211ea625a825a8f0b19b40dc82850fb23cea362c8390d891df61a690da8d8b02a401e86c50e261d5e2ca90d88eab0e442bc471388461bda362c6c50e2600f405484c70e921ea438e4749a33e23fc28585d90a12084c57e90ec8e3b3dec47490ee8e271b1437e410d884a0432362c0a9007a1b12367d0b715324332362c6c5127e049c20c810c836b10940da46c5a18e045c10e84b51ef220b486e45e38cf600f43bd44818c1a2432054c48108b202a401e84811162108c086c21307ae178c08681ee8d5b183402b448189021012263c7a921ad120601e80a9088a23121e0c5c906dd0d2e240835881530d2c0548458869702a41a5432784260c9a1a5c2130e5a226a054c03d078202a426386ad107619cc1a585cd23e6233c77846ad8ea620ea1e0c3c10b2a084c57e872d21d50f0635685950782084c396834d21e51ab601e859521b21d9c344c34d22c919b633a91608cbf19d489b46378bb2282a29fc67b1aed10c633a914c881319d48b543c79aee0e9633a8da686bf19d471d43059d5e06fe33a8ed482b7232486d40c9a1aa1fdc79a40a98cf63aba044c4bb06be0e9201ec0c3011200f42fc803d011240c201ec089060a0f1c01e80c90a7a1e84204864501520fac21f800102b644644788d8882b721142dc88b28193056c01e853d0c8a1e840548305087e1c741e38089037e10c400884070d5a10d40a380c91be2197c72b40c98fee0322218ce370f56446a0dfd0ff227e101c10a86ad10be19d47cf415b807a14f432287a101520fac182843f0e3a0f1c044815b08621c6c2dc81be886339043d5913e82b70d3c01e853d02b61e8201ec0c3078e00f40448636878f0c1404483c70c8a1e8429e871d0152439410a853f21761024218453f8a7a19143d080a9087e432438e90e507d616e46bc800111f910c64c48e26878f030c01e80891fad0c160618089078e10c4044803d060a18dc1e3c89b1d610c764008e52860b191429e84190d8906fe7288dab0fee000c79f4089837e19b43d0853d07d610241828089078e1c741df831d205641144328f5e878f0c140df866d0f42102429f8e952056084c1e390468a7f06fc3368089060a1e841f5831d800219ec2dc8d5c81130c143368645063a19ec18281bf1d2640b41098001011235743aa9032860b06fc33687a108120c1428987a107d616e4000853e860b06fc33683050c8a10fc000867b219a23c46ba43bf80b248ca182c1bf0cda1e842048305077e02dc000867b0ac73aac6b988c921810c163088949016e0004004890d060a19ec0db89411ce20e8c75943058cf634946bd883f1afd06d610a89b50bc6250441f91d103e60c140da862f014601ba261cfd3016e3f720dfc5630e261b3c03081bf0c8a1e8438e853d0e92101c35684190eae130c70688651bd5130e20c837d09861a247b2877383f2474a3abc8671eb91d262b18713037e1e8429e867b07d640ac38d815b20651c4e3678563037e191418ec43f06391b3e2b181bf0c8a14f433d84191d261b1610981ef120a178a0dfc563037e1df2356c0110289158e2b1866d03ea1e841f5804d024614f44c7811e8cdb06fc3b9465d83ea474c86045e3842601c20dfc47f037d0ede33a8f6880c70edc03141bf8cf600f4028c4f3206100f6061865d00a206fc01e86110cda00342f1466d800201cc459465d818601440df803d0cba003485d465d8c2201cc0008d788c4b0fac2dc4565800636aa269c0031af5105e0018d80833b082c0ce41bf8cf606fa193cafd100243aa0dfc1bf001201420dfc051001a014401e869d0ce6430c24b8893030f00046c0405180a2061c0618624830f158c028c1bf00a20c9c0038785082d03263d58f4280a306fc02880c90d5e1ab2064c1f523a619cc0038011019246942b283eb036e1b240c3826b21f106fe0df84d30cba030c71b465d837e134c01e80e70c4b036c71344d38ac606fe028803d037e134c0fa91d30ae642ec860853700a9134e07381f50d5e474c2b984b321c106fe01e8199037e134c31286270f2d189633981f513ea1592269c1bf0ce619742b286af1b7106fe33981bf0c4a19cc26941bf8ce6000c33686af037e18d43fb8f488cdb07d48e9879703660324092849700920d6405680810722200a32ec1b7073227d448085b88c4b1abc8914565869a07d48e98dc289a707d48e9834d225912ce1a690e4882f) (ReplayFast.packedGroup 6 0xfb41ac80af016213d409a873f01110846108803d0c72087415f82cf0b92231c49283b5000e35fc0db800d1c5a1d0c87942cf8b92231c1a7850f042a1d9c4c48372857f08442e4821d118e00f40ee8639057e433c160c2c50c2a452a15fc215001a0afc0f5421d8422087401e8639000e0b041da86ad21c90b064968767036e35e2108c4cd05ca0b3c01e86390422190c31a81f713ea35ca108c03d0aee24942f080010c861bdc20d863503ee20040f68c6114e20624108820d0582288c30e4643876a42fa2fac643218115de2f085f50002361c0db892d222215dc46345f59c6a07d48e988028b1719d472644cd85ca0b3c01e8639099a2a644c1858b076a35f22c5ca9900020d941da8e2a899b0b94167803d0c7213344c18d770c6a3692266c001099a0d34287c3b521b5133610a8767131238921a8c39912ed0b9610e803d0c720b941da90ba85cb00f431c821d059e0d4436083b505ca438a1dac72d04ba15cc0cd81850e650b961f9863503ee26dc1f7835707aa31cc63787cd05ca107c20d83950a1e1a8a1a8d0d50c6a455a167c017059e0d4400fc5d510e2007c43a4351859e0d4410e85f3043a00f431c834d0baa0c8c8bb876721c50b3e167834d076a16bc26243b59aea228486742cf86a2087400b82cf076a049c1dc800108321334270c5d509c1151e370858b0dcd145e32e8e20899b38dc1e983f722310ed61678723216d0b3e00b8351043a0ed416785d5024e0ee4000841909c20f4c1f9880a859f00f431c8001059e15ca1dac351002e0ed42ea83b9099a13864388874899b049c20c8001043a118e1ef8e26876b0d4410e90c90002388c1b2c3f506ca24421a8c351007a18e43b386350d110d4601e90b9007a005c10e90c706a2031c231860d0b2204b43b182e307220ed42fa83590f3a125404884e088c7436c46790d8825704ac2314351a1aa431c04d8f78843b19ec01e8639043a0d443bd88eb0ce61ab487c4487913e43721a8c77b0ce60824861421d807a18e400b821d00220d44240852886a300f400b8639043a0d442438009099a38b448e8d7e899b145c4508d7312223442243c03d002e18e4001821c86a31df445080031aed087610e83510d5a145c00384cd09da228424344ed801a3442266c5170f56121e86791b513f90d468638007075a35dc3b188a121b508761a8821d090e120485b4487843a18343a9890d2199087610e84871ae622848604487890e1d4c879448791421d4c6be421d843a430400082151312388210ec517000224446ef8e23092e08721a8c6c11e2642e4863877d06a222846bb4351842a125c2f080011c4a1a6c26688df05c5082628b8208843b087425a879e84130c9c104835112310dce85c800d1c490c9e1eb848706e60d620dacd7700023892050c7111c45005e0da803d002e18e4050832709da19ec12e81b903c23b62276c327014206d433a80071a6206dc496834d1de107862548ab8814306d401e80170c720c9c0df80a109da19ec75f8ab9066a39cc3ec892503c23b02276c03d036a0c9c0df86750cf61b1476f43298fee19ec09940a1864e028425e81b4814313b401e8017036a0c9c0df85470dfa02843a28001065209723a2c25d037204cc6ea46fd8cea39f43ec8ee68a8f13b401e81b5064e06fc2a3874500121bf23a2c26b097619d47678001105e34aa37ec8dd1ced151e01e8017036a0c9c0df85470cea1b0c0c481b71bb61b040508195000634ba2a3c1b5064e19d436186091cf913b633d81b4864f06d418ac21303de09844e0419587ee07ec3108195009909a633a8de6826707d41fa8911031a01341ad83570a8e09a409984ed0e8a126a0dac1b5064e3ad418a8eb2864f0c9c0dac34d036a3adc4678eb4836b1bf42ca81b521e51c7628585088dfb00f43ab8eae8cc31dec86a45818fa216022bacf27000e34ea22cd0cb23e643b2202c76d1d61034e33d8ed08153101422c4057918a22c200bc0a901a6005c3308057130615d400881b71d820e7c07b8ec68aeb06dc2ba8a17096a26cc759863d1cf115d67398ec10f8e3aaa263ceaf007a06fa25fc49f010d015e00b80d30152131c49286c500ad07861a684a91d89015e3dd860d00ae12fa00bc0d3015200f433081b70dfa005c0f0883b100a1c743c280111d5615d476047859d020a14744471d869e06dc54c871d23523bb20f0c0a9007a034c33086fd036e077408b81e10e3a46a47638a991dd91c767418a991d0d078601e80a901a6198437e81171d0a078475740178dfa06dc00b81050e3a0cc43c8863d0f091e467368e710aea39e2198d19f09b214bc24781c3003a1e4419882ac8e3b1bf40db81dd1136237438e863d1d551c7654c871c91bb39cc54c8e7a913739d4757826b09751bf62d78eac8cc3034c37e86609077136412d482f9a5207746938a991a5d20b674086751d1120167428ed30aea3aba37ec00701a61bf425f47859d723acc74081b923511c7631e8eb48dfb131c06980a90d8b2a643a744c781a600f4182428f8cea3aba0f3d135022e3e52069c83901a61b14054803d051e004426381e70e2642e2263c7131aed0a3e05480d30d8a00f43c284c7051e1c7437e47f59ef61d268d490ee8e3b1d243fa871c851f00f405486c501a60a3c3c2c0110f0a20140db86cf022e20b454c90c323523dd2416cf7d2352))) (q (q (ReplayFast.packedGroup 6 0x12401e821d059e05c400481871a220e8c1d089771c55061e02480f703ca087401e82cf000605c60dc81710e9a07dc8d48209218505c60dc80c702e22a648d48e2b0fe6061a0b8c1711a6a08b440c42cf836a24bc86e421d8d5e03da0f2c0f70092055c0ebc1b90d5e0b3c7138d790012003478a87f3217503de044803d21ae432c02480c7002e03dc0fa898923a6082c87684590c1a112431986f10caa0fdc30e40f783ae0652024c08900923dec0dc821d0d5e37b40008d43073e03dc7c04049864e005c01e80490372079431c853b157202fc0ce41e5843a0c9c02486af002e00f40f2836287470044710436383720dc41b1800d000208fc1fc8d7286c71ff40c441e5872e0d8c1bc8357079e07921b1ce250002260c6bb4049864e087404480491c52065400689832179012600b803d007e012431c83438a762ae40a2c0bf0289012601e808921ae005c0248f170686004485e434387ea16e4269404983ea049437b89890832082c8d28049079e02044218110864f08740448157064e389c01e90d521c2003485d839712ee438a193c15701121abc870421d843a022400b832707460d8c1a18f7b1efe06e43b18591089213ec2fe87971bda00041e588d300f50d0e00b8089007a13641a1919f1502116428581e50c710d8e1d180891eee0e94711837306c600341218f110e5e42da1d2c0890d5e432a1d1c327043a055c00b90c921ca17643b183911416438c4bb90ba86e7388c0008d7486c7002441d8e228653467c29284d9086e12fa193c2cd043a022419490cb1ef613648cf848f0a160c9a1a5cdb90002397a194c08902ae4382193c49507ae10641c4839106c60d6485e421d82ae005c01e821d063b43547bc90c710e6436a10ec2cd04390a9e1d98388843b00f404490d683cb06e41eb841903122bf410581e523b201fa0abc67b02ad075e0db87f4832b38a40008d7a82af055c0eb819503721abc8d4800d1c5d08260068e2a83af08240eb800d0a650826357819483af14340ca821d03ae005c01e82090c7219cc14d8aed096a09e44b28f80843b075c044803d1ef2435c85c81b9072e0874712800107f235da10ed0b906ae0fec0c0421186960dea0ebc15711ce003429981f523a619cc31b90f8832b02242b841578a1a055c24b8089007a1dec3148571043a0e8c290415782ae1a7448e819482af055c34e4195801214ca0abc673082d02be46590e4811308440578335011102fe05f92328193175426a892281130844057853b23ee08440578ab9092a2a0425a853b002e00f41538327011203240ca83ed04d619d4058812302ae48cc0a387191f11065655c8495150212d408285e106060654135835906fa24948d1835b031a0e541c9841f093202c44638b4703ad065654084b5060622ba064cab9092a2a0425a853b020a1b04000814501920654135867501623e24134c1230506296c0ab41959bc2065479440c98bc2032413583590fee0df449291a306b606341ca8393083e126405888c71706075a064c32904d10226193803d002e084405782a7157212540648089063a0dcc13583a5123e0ee633a8d90874b007c7c243739a6e06dc1b9431d81361c8a044c211157212540828089002e007c18e40c995721254082800101920e9479087f71c650e961d2808984d618a404443a58c52378a193c03d002e084405782a7074a0ee4193892505c90c9e54084b51572125418183268773005c1088a81096a0ee421a8d73216e026c8618f75051226aa21ac017042200f41538ab9092a007c8d190cc8773007c78843a59572125400083a5069a145a1d2c365234638aa153c2a707721e2413584bb07490ee654084b5217235dc00f8303218d0a9e55c849500020a9c3c487f70b150a9e85c8e250d3643620cec15f24660514027819d00ed05169198567028903261dc84e0815f02bc00880c9002e08440578007086a0a9c45981b7070207641058215033e09e4288834d1f390a9e2d780071b2e1fbc1538daf10ca351221ac67b01910a9e00683ad02be0a9c29584352466159c1e040c9815e03240038462819300340038521123a27d40fb8e2a815f032405785af090513361fa890a8967002472444838cf622ca057c0af0192120c6bc81b700121e5c71344838a4227d400487fc815f032405784830b5e22ca241c0af0192118e6bc89f503ee438a057c67b015d0fb633a8f2a86e70a1479540af819202bc6b981b7125a0b961a690c0815f032417280af0cf600f4789837307321cba1b9c03d0a7d0b9606485e30cf60b9218ec5af1a710b9600b82e5063a125c19381b711f61cbc49683910ec643ca193d1a31af90c7669a89f503ee3c62172cf1111f6433209ac53502c6046a064c003019217cc28980c98422032409a82e5015e0c7433a8f4508f60004729431d859e02be33d8673015e3c72172c31d064e0b940828328864f42ec49b84b2863b19ec28682bf87ea0d6c2418910826b032400b8135057e000400b8e41114a395410a831c859f000471342bf807e0b3c15f42e58fee3c92167c7f703ea3cc445291d31e850afe85d90c9024e106423141358192005c09a867b043b000429941718002377a09ac51307ea19ec44681f51e2222948e98f1a819300f406481350002392209ac00102e1032646280c8815f125c45d8326811306341ad81f307e2) (ReplayFast.packedGroup 6 0x1c54080110661055e412805302e60a140e99077110e055c284850b09160e0c1b441d38cea42440038d710022209c16d41cf8f7e3a7a0b9c17302eb2a64840417395321f4a0b4c49501ea359a036c67510f9014e02980d100d9045e1e9838706ad034608b812280db014c2e5806d00a60344009817481a32a6484080530baa034447f8123801616f42ea81cd035a0c5c14983390552485c16c40d180a6172c0f9806d83ba231c0368ea1211a1c9c84789d7084a291a036c0530b96231c54c8ea5215a10040058e1880a71784029834900da034481a81dd153240aa068c06d01a20cfc04d8f7c81a317542d3806d03ba42fc0368eb500da074c1e681dd013617542f0890b07ea02b4352885b21e635f410e83630a4a129c25a87e11e3102b655c853b1502125426a8d7d1c56002478c816f01d6048c056406d83ba026c03680d11eca2a647af40d180da077404d85d508fe169c36085d51f0e3a1c485834d07e23ea43238219084a142416282c302e601c2036c1dd00da19d4040d06d1532411a036c3cd03ba026c2ea85e10b4e073c35281690f9e216c036834d224d01b616285d50bc2216c0a480d123c2242c17e83cf07d60fd426f806d118e020416a8e60839f2a0425a81d303ba073c8948d8d050e26ac19a8f28839f026c0e78ab9092a17541ac8391096e171c0d283350eba1b340d9863d0fbd0d262f0805301360e8c7b685e100a607741d283cd0bc2014c0ee85d507460ed41a483a107da2a64750876f211d0fb6856885b1d490ed655c849520ee468c84043a38bc2014c0ee83a3074b408c54c901a87471784029834d0cea42bc753876f21650e862f0848100a50d8e2ea84da86970014448433f8bba169a193c5cd1025027e2df809e864312a4226430d880611aa184c49f0b6d091e280824682bb160c0ae41918bba06420e9c5d703a50bce2ad833e80d315fc03440d989120362167c5cb0bcd040e20182f28093060c02440fd820603f2064c19b09b6133c06442a38bba221a142d07f0cea42a20f2c28503ca421a142c67910f9099e4078e92842f09f481d420f9dda19c47774209a15619c48544175a12619c4848410f83da07dc0fa871480df1b4c29385ba80a7014c26c814f0411014e03783cd00a6041c104810f02ea41ac74b81131ec505d60ba86791f4d05d623382c5112a18d48c3410f821e0a1420582c5112a09f2087c5dd02d2043c2ee86790b4e3eb2087c08508c2034616281490e5a043c1058217041e19d40ba866b0b6a09e4466873301a212d4275826702161c3c2ff894680a701bc0298552850b19e47b5427d8cea41d2029c06f00a60822116c195110d014e029822d04db19e433a918a84d319e433a8fb2845b188c1e686131219014e02985dd0cf2169c8c34053879a0b7411689bd13fa05c4029422d833621b410ec5dd03a60a8a104c06f03e719e40f2c6752169045e26c85d5099101be03784d9029e0f3408b907e80df01bc8198e931eba406481d81131f6a40e40f28821206d079616e85d503a605c4151819b8a4e0c82037c3cd00de041c0cd845b084a216c4608f828337066c22d815703ca044c0f5c5a721ed07960ab85a71ef9066e74f8f6d210e044e164889480df044c311887d00de066c87790f110423aca037c06f001a0792037c19d00de079622d82191312075e71886711c5d01be004806e833b360c3388d8080df116c0378187a186028e33890c480df17742d3806f0c8e1b54284406f843210947c18f1f13ae0f4c0f980ab0c6218bc037807104da0c34051411382ae061c089419b839e23cc5188554830f21f40e9889c82270f34089818721da06564de89fd00a7135437d841500a5061e0ab81130fca22740b8c7b90b920eb44de89fd09aa16dc0ef836f0a4e11a2089c86d022621f43fe81eb100e062209ac3cd0822080c715922f1d6904ce33890868227044c09a813321dd055e2ec85dd210504d643688a702670a8c43e41138b4204f4293816e8163044c0f64089811201242fc4089811201242794089a06201260588089030e00f433680488163012401e83b50c72066c01e804902660ed431c818702ae022400b80b1026a14ec55c8145033a00fc0db8170826b01240448157030e1862058c3710cea45d45408ab909f212547a5826b0162048c09a84e2826704cc0ca819b830e055c04483350aca002448e8e50832b012401e83b50c7105c633a834a826704cc0c3804902ae022401e81710c72186429d919f122905c633a88d5033504ce0448049030e06540ab803d03ae18e40eb81e5041205c4099857484132ae424a8a81096a09ac33a80b104d23e920f2c1b7050a0e047d241d7858a07b40cd826b030a0e0477c419b8e5a1ccc0cd825c832b061c02481570112005c0cc8f9b0aa23cfc43291730c1a176423d84990b89061e489804881ef12cc79a404981ee01240ab86c103ae06e40c3839f125e25ac5768afd0bda17ac3ca867d04fa1ebc18485990d69061e0ca818703ca00340038d1083cb38840008d7283af06540c38089217a00347144195830e03dc0248157011200f4360819503720e5c8d491cb0ac625dc20d867d15fa0c242f54195832a06dc3a441878d5e07d40c38089217a001c4fa8d7a830f1abc0c38089007a435c54c90ea830f055c024808903ae43820b8cde5000234ea07bc1e501ee)) (q (ReplayFast.packedGroup 6 0x2e676a83310ce23b5a00bc02d002e02dc05c90dd0172005c05b802d205e033c83d8049054d033e0168017016e02e4817802d019d049e1a690d6819f02dc2ec85a721b102e600b80b9005a02dc40e40b9802e02e400b802d016e176433a90a10b4e459a05cc679009202dc233401784fa005c01684811d5d005e00b80c3019e09f405c866f069102e600b827d0186033c44088ff0b8602e200bc0cf04fa00b486e8f79205e077c2ee8017054d033e13e802d019e118c86d40cf84fa070c06188850386030c13e80cf024e14e41d5866f065a124c2e2849109aa0f6c3904127881219c40938fde881311847f040cf818600b4067846b10f9033e06180cf043210da067d0871fc217743fc85a70832237c06741c3805a09f40e1902e854f19c486f41c3805a02ee3b790d881730374296852309b2070c24784ff0172196c05d8015085e0a9a13ec27d0812118e061886c881309f4016840884fb09f4231848181861192231c27d005a06fa13ec463090219e4061827c890300b440e446991fe3e5a231c4630cf211a2235c32d075614e40a78c43092213541ed82d7096d11a633a876f2321119e016840288c700b406186750ede459a093c21b107e1454464841921de049c6c0446184361454464883f0832360c09390f088b319e4839444d8af6191a21bc05d10f110d61628646885740bc33c905c882f19e48b74415858e191a205c8990cf2100e33a916e880319e476b43f99f3219e47bc43f1867a42e21dbc5370c2217742ce83250972151a00bc02d002e1f121d0c331074240bc80f876520b10e8602487c486c719d483d4331898e3a8a189cf6100923dba15ac8cd106a145207fc2b501fd0b560ee82a282af19d47c440ad8cea371a020c33d030d00b60568157005a13648cf8a810a1614bc0e184ff0dde003c1d08330805b00b4020882c84030a24037c215034101060568041002601ba020c041005a080433a88651de1080605687b302af00b422d802d08c101be0168eab15323ad2016c313015a0104037801302ae0f3c100802d1f560fcc7c44157862602b402083cf0eca0d8c861406f80de02b4009815705aa13648cf8a81091e096c438850b0a5e0cc4250804707430ecc8da838882af0c4c02082890cea055a189c06f0f6602b216ac6751eea2a647be4201a3a20c4c13c814723bd01be03782d5233e142c284886c83bf13640ef40fd81fa038a037c06f0402220216ac5d900de0d242ec806f0082014c47f82d511da3e2216aca9911da3eaa086c679225d01be020810d05aa0e8414490f921fa086c03743a180824744436436393820a2487c840111c90b5606382d500810436020810d06c6014c47490c286c70cf4029c5d900a6221a086c041021a23a4435410d80822a6433a82d3232102b602080ad009204347498041015a0124086880e86271094414410d80820c4c056804906c604347b490710e3a467a086c049079a0e8426c8a81020e20e40869036874319d47ae436380820c4c056804906c601040568313051201248e88675206d0d8e81c876520e10c4e05680410092099c02080ad0092176447f831306c61fb402485d9141640aa1b1c3b71eb90c4e02080ad00922a64215903480a717540294223953241b2056c22308b602b411180410626175444e8885008206e4575886c862723fc440886d04360bbc03790fc85df0a248e840538f361f9402940ad8446010405685d911fe19c44748f828447118402082231226154a111c2230baa09b216ac2690eca22aa111c8ff040301043f6826883bf1ddc189922682af4744879814195324302079c5ab0b46133c36d40ada072165487a406f884a03cc28440538f7201ba020c1570bba0b540298041015a05047598eb5110e3aac00283f30c3634920a0c0ad0bba1f3c4438005093a19d47638a491a6102b62ee8887015a05043d98a99153643020a0c5dd0282221c85f41418bba242c1fa8135801638aa056c5dd0f66221c0568a990cea2a6c89640ad8cea463489484010016398a033c7a707ee050c033804a8083055c16a805306c601040568e93067e3ad2056c0410f9e19d419f8e9a8083177444383a1008205042ee88ff079a3df487990bf12160fd4715885b0fd2000405640418742177444388ff23de0104177887109aa21bc0ef80470fba0bfc25b8223079611c41008141026a3df20a0c5dd1532169c8154135a17e40d46be8365026a02b402f800902810e8e87a8a9921850e862ee888707420e8a1f6cfab067e3da21d1c5dd0cea0e8c33a918d225241b428484010a16398c8f88f4d04d60b6c0008dbe879f44b454c918c8743177444388ff23de0104177887109aa21bc0ef87dd096e082c1c8867507410ed67d58a991f110e862ee83a107472a642d3904687430f3489483590e5a125455c87e8861347bc3dc8041061202421c3c67522510d8e0ab85dd05aa014c443836306d343ac54c90bc86c712742ee888706c647bc26f8a990b4e41021b1c363208244843b7911e86c72a6433a9184869323fc44042fd91fe09a216ac1570bba014c16a82fd110e061a17ec2d502ae014c2ee888706790b5654c8287055343dc33890f4850f2a643f8421d821604a41c8841906b20f5c076c49501d905ce33a909082af055c0b9821d002641da10ec15702e619d4009909082af055c0e741d389b2) (q (ReplayFast.packedGroup 6 0x39ac2788dc6822319e489840ff806a19d402186790bba41d48c584db033605e43ee8dc704160b6c12f81ee80c705e426d4035808600d443c40438bba007c44380430c4600d41db80631ef23dd47aa8ab9092a468c7be40638086007c31183b700c6001433a8f971f123e947d58a491a91018e33a83ec8087007c2ee8887006a007c0218623076e177400b811115022ae424a81710c76002c00780050bde03fc031819506d2435a0cac19501ea35da0cad1a301ea35f2031c411217a42e485f8d731c42018c787417182e2005c55c84950bba21c443a839106b105c62ee902b0b4e42fa099c19b02f104461db85dd002e1f6c7e881711fb5010e021801f803e005a021c0350cea188c1db85dd002e04445408ab9092a010c31d800b001e00142f780ff0266458489191a3230904ce099819501ea369a0cac0f5234636fa099c411222644a471d8f2b1b22018e32b83f71055010e01a86750222018c0998ab9092a2a042ee80f5008621c40bcc4d5099e005c22088748087010c6b241338c460edc88990470c46177422f91290cae25ac0fb8d910002104410182811c75044631183b70bba041c3ed8fed2012403c1f9800b0c3637ec3458d58806b0444099803502dd04ce2ee8605022200d40998f791eea177400b8f7d02e30fcc438817910e904ce33a83b51f2d044608285dd002e10fc47784cf09aa21042d6823c81570b5c02ec569111d00d608285dd006a249c16a8035802e00d405581110266437487e851b000a01741eb820b0832294409484b700f6133c1e54133867a19e40028dc70e5a082c528866b231606cc3f9800f1ea1044633880350156177433a80a321be002c03540ab806a041404286230bba0444055903921ba430c87e851b0592235c71780010012360478e80eb043a01741eb870301fe18ac43d40ab8bba0cf40ca854b02e219e4099916f1b8e3d4413580ab121505c6004817082670b1409941958002152c0b8c2c50cf204ce46b8e6a822300d433a80d1910619c419f90f680d719c42668e3080c741a419f9184806b005c2ee84db09aa0414438873d006a21d2021c33f1b7d00d636e80b2802f005c01a8464802f034400b402d871214b40314017802e04440218035005a01ac099887880d701ac7ad8f5505a63d4a099c539233d005e0888035032a005c84290fd0426017200bc671005a02dc0ca8035022205c40998213046200b400b80b721f613648e88279001e001434f86ab01ca0adc51f4195806a044416291e303e505c601a804302df09a444041238cf23e2a088c0350bba010c1a480350bba0bf4021c0c700d600d408888f5006a010c088802d016e048c87c9085117e43f2091c02d016e048c33c87652325048e21a90b282230dc40168043018e01ac08886751f820bbc2614111808600d401680b70cea23a484180cf210d01ae0168969005a19bc1d58539099e13540b7856b008e10bc238838a808700d40ca806b11ea005c0638005006a065409185dd0016003c021838d0d6604a42808419091a142c0b84043802e031c0918005032a01ac01680b7006a077c00581490bba12d415a80d7008604420efd12d218610d47f6406b80d6053a0b8c14923c226540bf8505024a08d2035c035032a01ac43b84b5002e031c002802d016e00d42ee819502e2048c15a88cd0223106413c84b70dc606c41c885ad063e1bd4207888e80d7173c00b40438b8217740a482b5119a106413c84b70dc606c41c8847104160d5c1f0806b0a1647840218110832b11ac01641718cea11348604035805a184400b80cd15ed00b601a802d1daa00d4016828e806b00d4068c013002d00d60168035112e19e401a40a58d36392a01ac02d006a100c86f4035802e00d42e585d5005a0dc404d91ef014a03440f3821b1ef219d4396833715021f6a068c017006a172c2ea91ef005a02940b888e9014b00d400b80d1005a1f1201ac035014a09f201ac0a5005a065401a85d908d100d601680a506e2065419b8a810fb600d486e88490e59065600b87b3014a00d40168171a1ba1d948b540a583be029401a802d0cea436c86b821b21b2195c8e886a90c5900d60b8802d006a06520b8c1710bb200d400b802d11fe444c8b08f9721ba00146d380f5092a2ae424887db0a1625120b8c03502e209f60168195a2de19e486e4171806a005c01680051b4e444c8b090dd22d610d407a80b986ce1f6a01ac1df006a02963d98016806b077c00b85cf0d8200b433a907b21b6310c46f82190286002c7124017802e00d4052884f0b3a1192052c01702e200b401a827d017100d600b8195006a00b4052905a82e307740b840a5805a029401ac017006a06564278a16806b00d4024801700a6005c0ca8035002e01240e9c5cd110e12a450b8321099e0aca0b8c0530329029633a902e806b005c0e98171109e00d4052859d0a8505c60e98017005a0dc485085dd0fca09f400383ad032a26f40088da7065612d419b8f3b02e21f8408341d3802e074c42780350b3a01b4052c10b025210ec052427d8546005a0efc02d0459074e0e9802d03be08b6338867521bd077e0f0801683a719c400b802d03a6077c029916c83bf005c01683630bba0c2433a90da83a7005c3118195002e15043118017005a074c0ef83a10625077e00b86230bba08b20e1c42f076212da067c2c90c8d) (ReplayFast.packedGroup 6 0xe241c883b3006a017c83d90d71aee1f8c18e405f86b21f5a01ac01f09b2124c292848f0942021c00b80cb07120ecc19480350016026c2c8850b029e017c03183d5122229c47154063a0ee43046b987e32179017e00f84d91502005c01a800b0926149424784a1010e032c1c483b304b60ca447f801d028e0e4424a850b029e026c1b8805f00c63024036900f1aaa0f64803406d858a0452031c38700c61e4c6a687e31fcd018e162872506bd017e0b9835300a729bc46d4035803e13642498525091e1284043801701960e241d9814f01a2026c2c8803500a6012482c90570fc63582029d09d1ad6407c4b5909e806b005c00f84d90b222a04249814f04b6149424784a10196021c1c4847908e20ecc00e816500be0ca428580d10136014c01a804900c60f54488817d1c15018e313892d208900d601a83d5122229bc7154053803e13642498525091e1284043801701960e241d9825b003a05942388479029e2a042c8805300bf01ec1d4822f00be0cec2b04053803e005c26c848f0652124c285805300921cd4488805d8cea383a029c01f002e136424783291502124c285814f006a244439b404385921c9201cc1f702a900d61e681070822080c8468e151e1220241fb8125048a22e200fc017007217540298043003e437401a87ef21860c8c87a4035803e010c02e90fd007200d484285d521f222fc0648fde80bb010c00f803900a643740ee83a2803f010c02e8039003e21fa02ec03900a6007c11680390086007c00b805d0fde1d8c1c880a30ce225dc87b405d8072007c4368201006a00e400f806c808719d402e80390086014c0318417002e00e402980430fde1d8c1c8867500ba018c33c913112ee4642031c0170fde04b42ea91ef0092172c836809120b602748234043807219d4021801f10ad010e33a805d0072175403180c9008621b2031c0530506018c42481a080c7077443283ce80bb00e401a867500a607cc85081dd215e2a648484053802e03cc2ea843f11de290426a8846807300d401c85d900a601747b68f8110fe47bc02485cf1eb90176029803900ba02dc86e85d9110e0e8a02ec0350072014c031805d10fa005c2c884d50ec611240cd86dd00f6082c500405d852a0172031c053007202dc0498111006a00e405b805300c608b401a803900a6018c0498671218a2a6487b406380c601242ec8309016e1ecc815902f01672a6481a40638bb21ecc438806301fd024e00b859109aa1d8c22487b9075e003419940538166005c01c859109aa1d8c224803503e6014c0cd86dd00f6082c0814053806a00e405981f300a60a5400b8269010a02dc14186750cf20cf443c826d22de464440c82c507e6371c52e8093082102ce01c80170b2213543b18449006a0a5443886dd00ba02ca081c85f04d101762ec91ef15721a0c3068ab90a7617648f780170b2213543b184490f66066c19a84b90d1a018c36e83d10dce054403d82b9044a019201cc03903a6017401c80350206420c0248013206d040e02e8039006a001c00980ff009208547ae8a01207103fe83f8d67210225ac80c405d807201740f081d280bb03fc455803900ba03fc0248013115103fe01c805d01fe004c3b3810681ff005c21f8103109e001c42c800d0a5a0cca055c6752165017601c8035000e19d48548d71215e25ac0099026807300d405580391eda3dec7bf805d0fc6350a02ecf810ce23e0c02480051eb900e60558039006a420c87690f9051220646bf886d0092001481b4039815600e410090ef0fc60b346c08005207100e601c803501564214036907f20ee2ae402e8168807303fc0558039042a2804088d0c310d6437207fc0ab006a41dc01c817520f502ae05588ad015603fc33a8f891f4a19e47d98ab900ba125407a8d4881ff02ac01a86751eb21d9c7b940ab806a02ac33a90b3231219e48c9804920e20e040de80051b85034600b843f0a6e1f52055c0350156034443281f281a32ae402e84950cea219484890a901ea35c2055c0ab0cea07cc021c767114500e601c8042815702ac33a80d10ece40243508d5881a335c484890a90c360fac09780d0815719d44329091015600e4068d0a1019b2a6485740ab90e2018a02ec19b00c619bc00b80011502133c26a83850706011c208809900f619a423e40398b86005c21f80390aba0f94066852d016611d432d84cf09420e24283809e8087005c21f865911de170426a88410a46129402e83e2806b177401a804303ba0442021c2a3006b005c0c880ab006a010c86080d121b62a6487940438156034401a80428157177400b80ff087e1964477846b096e170426a88410a4602ac1f140ff802e240c01a80ff21b643b4860803521e60fcc19f861b206e00146bf40ff806a005c48180438cea0f3c8b540358bba010c01a80ff022303243cd40ff8bba221c01a40d185ba177400b843f11de070c26a823c80d70a4c0b08120806b00d402180ff110100d62ee8035019203fc021803508d6061c068800b000a01ac86e90ef1c5e13c46c0406b88d60a9c0c385dd00d50346021803501fe061c2ee80d121de40e408887dd1b02082c4c48e2f00121ffc78e411188d643742ee8001022238ba068c0ff00860342088c3f50266045a07fc0350bba03fc064c0c9002d03fe021803508d603fc00580050cea044433c916f2316))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae00b81330a7201ac2488493044e128408e816309c5051e00d81d3059a175c1f884a9091e12a42df8321028e0aca166c1d307e2173415cc6130b89074e00d81d30bae01042df84a905ce0ad604f82b30d7a0daa0e9c01b03a60ad402042b7826605a215ac5cd0b8a0a9e2e684a923ee285c1ee888f06de24ec17b84fb06721afc2d841d3803601042e385c509520444006800705ce0e3c04e83e303a6122c2c685e4813b0f741dd865a80eb006c00b81450139006e03a82a70036021c871401b80360cfc03a401b80360a9e1538075010e15b2153c075067e13da152c6f30e11006e00d80748547178426f412183ee188203ac12100ea0a8c81886d103660db487142a3824a01d436881b302420db43a8427d8bb6282c11b425f966e2cec3b44075824201d412f90e52192435487184210f4e389c00683ef2175097e090813100ea211413e88310cea1d443e4855922f9091621087a682fb003400382448273176c50541218cf6048436881b309e60db42b641218cf614a433d80750ef60196339848521f100560d485d702be28442c38065008a046409c813b0029024e08f8093024103ee2ed822b02f901d607d813104be432487182a321c201d40038001217619fc71342a391f208da12fc0fb108a03ec09882a30006002413e823705d6097c2eb867522ea21a46d8425f8006002430885c504be0a946d6886922e10a9615282a7072e21a441e8d16854f36ac2068e50854b36244b5911684bf178435c84df0e4a097c37642a38cea1d4423d8f4485230d1c1ab427d8022003433a8f450fee395a07dc0fb02620a442eb867b04fa239a14ad0ed1c5a35fc0fa886884fb1f2414a800104f90a5633990f51c5e19fc87742918cf604c4339828f8b4e43d2140c635224d05f60af899a81f700ac00380fb02fa19ec2eb827d8ce643d4877896b1b0105f63f3823681f703ec0be4275832241ca137c6731cd5006e00d903084d30b1c39242458456176c08bc24502be045a123c585004109160d883010632045a035c1b10556076c03540958aae01dc04a8116847b19ec46c4075a1c601d48704235899624244e180d6845f3cf43fb8e4e845b1b442ed822b0aae1f7412b899c843b40444948fe0843707d40aa421783ee18d40aa90fc8403130444f89b3223d06a62eb846c8057176c01541618b9a0802015c443045600ac364411b8cf2442203ac96b1af1016600082170b860fa41f38059023e046c0b0807505a20cec19c829303c606a210bc00105fe1f7411382d1023e048402c807507c50806257836e83cf0e5c1cc8da283bf09cc34b402b80f600ac0d640b5824202d408d41dd86ee0d5a0e9c07f00f21d7c1f141918c4606420e1d0530343005c3f54195802e20420c8c1450322005c40b419180a2021c0a2817c831f146c488417da05a19ec8264179872e25f20b9c53901c1051e27e809e828b051c81b8147115104ce099814482e312841374147828e2494098415182a204fa0b4c5390922124c27c84e30b1217420b3c39902cb15e42494147828e207a0aec579150105460af84b124660bc402782d1062201da0a3c1470261053e2a98884826714e40999232828f051c33886792071051e0618216828b14e409fc145092104f639a902a82670efc09e896907c613441c7413189ee17ea096c6250f41045e14b81ac81ff11d425685de81f703fc07d40d981b2138c2c6811a81ff03fc492812c81ff03fc08b902e825b014408bc117124a049208bc81d01ff03fc081c103022e04b4833818f019200440068fb91e0a382c1628131000e358a098c9b323ae12d4499412d91f204a633c906e822f040c08b81258cf617e2080c6790201045e006820301860044064800d05ce04fc042867910c63c1c70882c5024a07e445b41118b9a16cc1de86bb0c01040e0088102821700347004103801a40d410181032076030c02841039c0207e408186772061040e3608e011e06032417380850efe3ed409f8125116d03fe07f9025206e00f422c40ff81fe40640819029204e19cc061902082070b1c081800d1bfd040e392902281ff0f340518215007a03fc081872d1f7d040e01e80c9020319ec83240ff879a19e405140fb91864182079c42906f1038e214834481a310a431740cb8a1647da064c53923ed028e04d902e813b415433890528137406401e888481270bec13a86e480d712c4035409184322622043c67b003501b63988e58806f14242128219120e191a00dc0170bf200dc00d80170cf201b42d788d080db35b40248db2806f005c33a9063067e005c3db4035802e36c2019c26103dd006e33d801a8063012411b401b800a005c00d8236805b005c3d982368053005c3e4401f802e08da00dc0170bf6005c024801b003b234483e401b802e0cfc3a84017803e136400b801b003a10fc4288389048e123a00ec01f09b2285c00e801b805a005c00f84d9006200a400d402d803e136400b843f10b200b4428401b806a467c2478101158a0e240b382a523be03ec01b801b052100a60af813112ca03ec0148291062e01da018c01f09b2042c0948017006600c4335807501c5007601a801f09b2005c8cf825b091e0574562815f0039018e82d9057205e0f646b0405fa24620646c84035802e007c26c848f065212542498525029e034404d80c708fe0dc425080870196) (ReplayFast.packedGroup 6 0x20c80a860f012640444b5900a83b723e40ee83eb025d074e0e986791fde004410e41d38a6e23e48f891f71fce3bf43e38d4c83a3008c01b81d1130618d421a81d30bb6183c2e285cd0afa1f1c4d987a91e51074e31a86790186463a0e8c635058a10d40e88635031609ac6de85db0c1e171469e84df04b60e5c2bc41d19b1a003446b8d1a814f176c30785c4810321742cb4023806e0204011867b1fca35440cc80830dfe169c7ff408388520f22011c03701020f340e8867b058a18d43e48399112616e41e4837b0a9e109c20e84e5031609ac24d87810f0e1e343bc83ff010619e4011851d23c2029a0c5c18b04161cb20e8c67b03490206008808103a219ec77f826b05b63ff433c88f920090566318815900e1074621a867b0cf21cb410581d103171ccc470818a83a309ac7a381391e85069631a8dac810302040d281b58bb6183c8fa4081886a02020d2c67b1b5d06463d48596831b19ec445417d922e167c6c44151a23e245c6c6413b8846230201bc13b02a200dc08c4169858e18520a3c679028d054633c813b006e051e33a9154828319dc6c1413b806e007a06cc8f9206500de06c8037205a043e00b805081b3036401b810f216e04ec8638529219a2a64864413b806e036408bc8e701864322087c0d9006e433406c80371d5a07dc4eb8139219d036601b801701b20cfc87140fb93ae439206cc037067e15b205ad0e30ede4392043d0c10ede42fa01bc0871022021c26e80b5010e036407d867b022e171c09d85c7021e016400680370b35043e2eb810e827744cc02c81f713ae44d208bc0fb016a021c2e385d700b218e42d384352295043e2d3913c81f7036405a80870cf6043c07d8141000204e408b913b2202016454c84de822f04e408b8ab9092a04ec07a84c4828318e431a8430827736144b59102822f365c4b5913c81f7043c06c80b5010e000408b80fb1b361dbc6cc41178c7210d4160410f816a021c32f40fb806e452c4b5914481b3021c3758942816b021c04ac0c31099024e2eb81a4810319ec6a8404fa1f6086c716402b8dd6393a010c67522a1006e00b824a802b008400d8017002a00ac367802b0036005c00a8021205a02d41e6800d1c4612a40088ab9219a3c448d381068043006c0108001002a02d4015804f0da201640d9808106da206c38a4081800e02cc815404f8036008400080150056001c02790f30002001c0278e2b000e0004027842107be42fa027ca7115560502010c015016a00ac00d80210456176c2f486d10c1a016402780770546155c3ee82590c9a106404a80df15f2124a03bc5db0b4d013e2ed8d5d141640ac1a89034804300ac00a802100ee013a03cc24306f101de00d802b028200ac492801a804300ac00a801b001a01e401083f700ed01e64988e2c80ef032c1ea404fa1e635f435890be804347dc28591b721e5005605a802b002a19d400d801720a60f340108107058a18548a640218036005c33a8ab909521c8c54c914c802b006c01583cd004208ac00a80010aaa03ec083804f058a043a027c675000e020200ac01b016a0084015804f00560f3400d8015020e02d402c86d10bb608ac15585e9058a185426f85e10fba078c04a825700f6037c21c8706809f176c33a8a0b0101008605a802b028a008401583cd003602d403c8107000e19d4000804f0c6a398c8c2813b2251013e16286510aa900860a28675079a006c01081070c6a24948c640218036005c5408ab90a7600841a1815f096248cc02782bb0ca201da00ac0b50036005c5408ab902fa03ec00a802080f3000400b8a81157214ec0018343012613e427180d905961684183402189f2138c06c858d0b1201e40278020816b045c00d8017016a0466869867121a102d608b802b016a04640008007028e19c487790c3027638ba0a3d0f11c62431409dc3f50e35046608b888500560f3400d811910da176c07d813a823304643388d810d6224c486141199262046205ac5d7022e221401583cd003602d409dc10703d619c4164861521e904666c186b12189045e2a981170cea19e48c8811901f607a430a41198aa619d433c801b232207dc01583cd016a15cc083411780560464136802b0036005c33a867922aa22ac498833d072e1ac4223811682330f342eb85c70571045e73580011b8d03ee368822b045a03ec17a40dd8322414205ac02b079a175c2e385c50c2608ac0e885550bd206a408b80fb15d202d430b830f03b6011400d80090002057c0a8813b00d6056c176827e80d7057c08c40598bb647ba015c02b00b201ac06e90d9028e42e400d8017218e063486b839702d220f40da418d803605a46bb80010aaa21847124169802e260c863415d873205720a3c01b002e431c25485cd000e00348fb8a17078e389425a81fb1366063486b82650bae1b640d240dd8056016400d867522ce07dc06e8635020d037633a83350c123cea03ad10f08f63c8a035c02b103e0166061801a80570164015840a80b3051c02c840b0bae006c2e180dd0a4601ac24a84a1071e081c1f2406b8b7e0ad202cc40b00d601d40a3805903d619c41474059869e01640b1c67503d219e430a919080b3006c00b81330a7201640b4406b80d6102a08ec679227101ae00d8075023a171c2e2806b02c643d410b8fde82c719c42d388de823b19d433c85a72321)) (q (ReplayFast.packedGroup 6 0x3cb2027c67904d61b1c00080c31c7900e621187a6805f00bc01c90e303ee169c2ed80fa807319cc87a80770ede43e2017c67b12561d42012c007004700bc01c8eb500ee00dc01780391a4a008c02780251d5605742324025809e009401780391d6e24c401b404f805e00e47588039005e1db2012c02f0072008c7578025009e183c0b9404f805e00e47578023006e3ac4032802f00723ac4757802502720ff2012c023006e00bc01c8d25009e03240128eaa809f00dc017803900463ac4027806594ca3aac14883fc809f00bc01c8eb100460ff401b83710c2214f432287a10eea106422984070b46163c2c488671d02004407e4039809e00dc01780390846032c03c8037005e013c01c80650196188c1a881870d8201d203cc3c9217d0196389809100ca43cc24290e280cb0f341a88083090a42ea01cc02f0046019403c80391aee4364205834d12d6435a03cc02f0cc20194027802f006e008c11b86230d820d343d083eb00ea1c6c2dc8d7a80eb35cc85f896b037d0196027802f006e008c03a806500f2102c29c8493096a0df41bd84290732430203ccd771afe14e421487830925019605a80c300c901d611b804f005e008c01b80b500ea436c09690c080eb00dc05d837100ea23e403c40b59afa1dbc6bf406582ba42e2027c037009e1c2c13e8037009e00bc03240919af212146bf406580ca02d2027c023009e12a40648ab90815013e0278236810305046bc404f805e013a03ac4190c8a1a9a027c13904ee198447c800d009e1ff4434404fa1da1dbc875402f809e00bc011803700ea20cc2328ab9066a125404088931ce611ec76140819a4e468c6974075805e01d425480231572119203ac02f1065013e0278023005e00dc03a8d2901023af40ae8400810312a455c840080eb030c0648539092612d4320867906063b22027c02f01a600bc33d8d2b082623e476d896b1db100be01b802f0e2600bc01180370102024403a8679009d01d6040809115022ae419a84b5092a165c067834d00ea079c1ac40cfa2ca11ec79c40918a7200e48f88493096a030c2cb810d004a34fc23d8dbc8103032400884a9001a2ae433c822e809f44544c18da880730cb4053402f806e008c02780390cf6108c08283d3005e0f5a01cc0370046013c360867b020a00e421183d307ae15240e291fd0ade139c22e851f0f1a097c1e486d703ee446201cc6c10272004401c8f4315363d0201cc42307a60f5c2a4826b08f605dc8bb8dad19ae00e2027c0370046013c33d82370102442c8ab8da1081a11ec07b408191f214f432287a10c2210641f5817d22e207dc09086b703d9013e33d804f010222240da915702d24572040c219082a20048bd404f8272013c8ac8daf22ee23e44b59172809f08640774039a33a47f42b7839d0736297a017c5490cf207148fe8db319c633842b7839d08ba297a012c53902cd008e0118025006e18e46a5802f1fa21dac4c18fd6805f352c74585cd005e00e40538fdc8073191c04880d0805f23e40068df5005e3f62012c023006e0094692804f1d5e020475880391d5616e41f98eb4807300e40e0408191d63adc01c8a6504223aaa01cc1391d7600e475a404f8046009401b84051a4a013c75585b907d604bc22d404f801a3ad4361896b02aa3acc47c8eba804b008c01b8025009e0202041d0c106a2436a040c0810106038c6bb813b1b05020e0678083024e42fc1cc91fd03a1049e360896b037e0d4409390da81071dbc04140cf9aee032e6b9842307de35f2040c3710102032c193839110ba0dea065c1390d4e436c038c0cb07ad013e01280370046013c03880cf01c70aa40fb896b02aa43c42eb85a6819f23e41b8824306f612d42ce407180e2360c0aa81f71af901c66b9861111f2167c6bd404f8b9a003404080cf014e43cc0a8804e804b00dc0118025034a01c428c87390cc101c609c807121b611148724071843220040714025846e00dc011802503a623e4038896b0f92438444f90ee80e343d410090e2804b08dc0e988f9001a04e401280710529009601290e483a735e40678d7303a635ec47c814083a70dc411f8210819f033c4eb81551afe04e46c140e3a1b211148714083810642fa068c00d02fd033e0fa84ec804b024401240718852086407980cf13ae03440718917100218c40388581048107064928eb6837f431417290bc834b06940df8423079242ec3cc90c2837f11146bc41a5a1aa35dc24390b8831743bc33990e082a323e4006813921da24d4716402f873e182a012c00d1c4d008e01180250c7219ec4908e8d1a4623e429b8e8f23e21f1c7374025804600dc0d2802f058a18d4697818b037e235c01284df00b22494775402f8c6a0542012c39f0382245c012802f0bd5069601181a5018618d40c541a5804620ca0c5c6791ddd054633d8eda804700dc0118639034a18d40a881d308460f5c28591f1079234f4135818a83a7054431a81d1930636920a8c63502a2074421183d70276142c8fb912a83a318d433c916882a318d421a81d108460f5c28591f705020d340a841d1a2ca04e488741a5806e008c31c81d10c6a074c2118445079206920e9c67b22ad074631a81d103a604ec222917a83a708f40e8c635086a07442229119027245da0e8c4350cf6442c09c9158804700dc01181d106e2074c0ed86791ab6) (ReplayFast.packedGroup 6 0x1e6018804903ae01241b2840a80db00a40cc809b009e00a4817802909e602cc8184051869e0ada027c051009e00a403c8036809f00a40288037009e01b400680a0809f01b40148051006e012403e8237042600a401b80490332262402780c9001a183c042817f0ffa080c11889c480fb01b40148051006e01f4024821303b2001c040407d80da00a4028803700921c2c44c406d80a200a401b804908c9016e03e806c80a3014402d803080a3016c014805080b7016c014902b00f301240c3405b805247dc25485cd00b600f404e405ba3ee285c2c185cd09520034003802900fe01d4024805b0a8a1504193855f0d1e17c430989b880b71734254819b013e01e41de85b300b5027e25a80ca80ff00440148a17096a003403f8107013e0124193839106f6388c10d90d2813f00a405b8e0080ff003400891f7142e160c0cd81e100fe138c2d984fb00b7016c0b040998c1e015422186c9019e0a642968523017a11cc250848f0ec2027a04bc19b0131011e000819b02be056c26b84d1008e025c2254099827e057c2988171008e026422540d1851228ac11a409d809e170c30782a70222027203cc583008e138c03c83ba80ff001c09f815f048e149c0ad848909a2011c225843900f216a4084807f06de0ba42df85c10c91033e2e3806e819700a403a80cb036e24b486789b321d9032e68886af1af502de781902f0df240d205ac1650732067204ac67b0cf23d1a048c5cf04e207540cb4029801600a2045c3f70c9501f633b826e80df183c541405f844a093403e40358ba6022c3038663078500a60028028806719e4017c675005d00b60218dee805300b40148033002635ca019c029005a004c1dc40298b9e00b40198013006a00a485b40358f92061c06190b9124a430486188c706ba42f2019c013005a00a40168033006a02d406180b6806b003c33a8623067a441c795806f22461d6c01a4033805a19e402f80cb012200cc64c9127222207e4392814304c20b0c15e820d10320252065c0331c7102de33d8033223502d633c8033225d017e33c8675016a0d348948e3b00be098439240b5a22a44ac71e8ca519420fdc3d681f90e4a050c05a804d05c2054c161820d1549025604a80b584f606ec0cf409587ee1e9c026841b23d6187c3868aa502a501ce0a183f70f4e082c277804a806b448c7c4805f220e06f44d9839f04f212d401a802680df231c896403581d20392016c5cf00de00b401a8d75002e09da01ac67b0cea00d46ce402d80e601bc0168095002e02d430880b705c602bc3f1818a816b005c01280170cc21ecc15f90e30ee6439204ac1171c46431c0078f1107ea22341b290c8805b025400b86750cf601cc03780b50c220b8c01687e322e902d604a80170cea19ec0378e57002e19d433d802d22b61f8c26685d522e90256039806f012a19d47228675109a02b61b2913680e701bc039801f023101ce00f814680df02d42c980b500e602b403780cb1aee0fd4555871b1afe231c6bd40cb8cea00cc1e38dc307ea231c38d8db8815b030c037c19d0cf202b2019c215006601ba05dc6790cea39aa05ac98300e502961fa891101da0d52039c0a500e622d405a8e490b720fcc72940b58b720fd41fd915680e708dc05288b50c2201ca052c67b0ce636041cc8210814711dc301402d8cf619d4426802d22f9024688191050ee638ca044c1551d15014e1a78052810f172c1a540838b9e077a03cc5b301fd01de01e810680eb051406e4071828a414200ac015000500de13380370006019627b9021011217da01bc017006e205a027c5cd095247dc2e2830d05ce027c3b08a16806f000c01b8315104500de01b80030146108c81a87a7021500de0018017102e053c412803d103e00dc33a904706c241b201bd02b06c240d2017c01722a9000e001802f006e40bc02780b300c900de01b8003005e019402788850a6e124c25a829b01b1013e0328003005e3a4c01b804f205e108c038902a809f000c017804f20550196001802f2062000c01784f2809f040c01b402f805e000c407402f8006154c01b8003028a183404980370006013c061802f028a016403a81791532415a017c02f00061cd2027c003024900be0278065005e00dc001870b0855019601b80030205013e0018101005f00dc0018139028900962998e26804719ec06d40038046000c23240238006008c01285db0b4e3ad2012c023006e00bc06183710d0e008c001802f004a3aac0618eaf07de3ad2011c02f0006009425e80230cea1d3c54c8ed48047008c0128003005e12f41928001092a19d46ed869b0e9d00be00184051066000e001802f006e00940118065009e1c4c86c404f809e0d840fb85a713ae47ea032c06500ee43cc00085db102a38aa03bc9d700021ff2032c077009e039c0fb89d710d9013e0fb8189010e20040d985db0f79000e01780370cea000c027806480eb05e426f40658e26459a027c003005e19e433a80c32321000e00186790cea00bc0118037009e0d848b7807706c218d431c800115022ae425a84950b2e0292027c02f0186169c33a866f042e21e2001c675004a44a401b8023004a00bc00180650bb600040274065800211ec032842307ae00e428591f11bc1019688881911e45000e01780250006008a027c36d036606b4105880c800719e402780030186))) (q (q (ReplayFast.packedGroup 6 0x9c016802f0b9e00c402c802b02320014091800f0e2619e404a80b71b2611443684031801200b40148007006205d483b4031804e00b4004802f005207cc00b8a810a76183455c84a109c61694380858d0b121ba415d8a81096a18340e2800300be1944329402f8b9e00a400b803100b200ba018c007002e1b3c00381170cf2005c54c914e805b009c0048017005a070c01680170062012419a801520f2036c7854031805a005c00a803301b900b60168015000e00c401a8007010a012419a908d08f63c22042c92b008719e48954035803e41da018c365153205e4018834d006a007c8404035930619e46e080011cc900c687590a50cea03da016c015000e00b41d28031153205e433c9067069a41ba018c037000e3d7c0689046805b007c80c402b800e005c0158491091e14c404386bb09c500ae0d581cd0b9e00140038017094200d415786850b7a065c149800b065e0812004c017005a00c43e2801f021e001c016802700621f1400f8679010a010c19a800900564172042d03f00924452021c01f0cf2010c0248f3d0dd609ac72784bb000236a2021d05d069a14ec04e905680630054016c0fd0b9e046a013c007006200a42e78085005a003c02187c503961b4402c81b3039a0fe41f881e702f21a4c0138da2808700c40428029008603ac0038fc315323f22075c5cf000e072c3688059001606cc0e6800f11c60d946ee8d0f1bf21fcc6f44043805a021401885cf01d61b4402c800b039a001c0218119953205e408c90ea808715ec02186791c7a1c948954043a18a42fc0218e2081d703ac01841158052044e1a681e481d700a40038089212200a400381fc811300a41b2800b0e7500b601880290206022404280610062173c0148623000e005c0e5822b00b2002c528802d1fc6353c6fb84f11fe500b60758f8f005a3e4a075c113059203aa089d1092292367c2788e4681d7146c0f788c103da08e408a88bd0afe052c22a842c811300c42e78029002e1f143ed8089059244cc00587251c7d021601885cf0052005c16f811d01d61f143ed8ecb1f1a022402c814905920014042800f1b2a10cc0908f2e81d7047416f80310b9e049402c80b7000a003c00b812710aa021448d8433002e03ac0894127800e005c7c28a991f1d03ae00380170292212c0758d8515323662089cef702263cca092c11d0062005c014800721122a6484b412181d6212a08ec0310b9e00a405b87130f8a046e02c840a81f7005c06e4031802a046c31c8031023a012407d816e823b046c00b802f03ca05e41a682848063209400b8031002e01bc8298553069a05e4834411b800e04f4003863903fe001c00f86751f1203ee00f8573050603ea08cc679230d04460248110822f005c08d40bb8cea19e402480bb22aa0d446e34111800e0cf2087d04b00920472086c03d0065042e02480408177000405d40958cf2025400380171e5a05e4799410985160a3402240bf82da0ab42c68492809f175c05f85cb009e0abc12a8136820f359c30d907e8207005c017404f8392175c02740258c1a11ba011c023004902be0c680ae8203219400f40e78b9e039a07fc315003d01de01480768103020400a40fd80521f1207bc67901ed03ee3998185070103de024918a81df001c83b40ed802e001c39140e980520072073c2730d2103960c1801481c3213442940c9890609da03ac5d7039a0b3c14f860280e70b3c0b5860280c70fdc050404f855e180a003c013002a013c00f8679000d013e00386c103c9001e003801180260052003c0070022013c3e280c9001a42c47e78e1f03f215cc843404f800e004400b909b001a47dc70f850b07ae108c0e7807321610046003800d002100be84c867520f1004606184a91572004400b8013091e18e401780150f8a1d5484b8e171e16469c80e402f8b9a004c06184a906de47dc00a83eb0a160f543e240078b9a12a400b8029005e00f40248075118e013c003848f0eaa0dbc1f580e100c501be33a801e809f005c014804920a6012401481a0805f005c02790d3005e013e02780071b8e19d46c1404f809e16bc00f404f89521734248850b0052013c24784b513660dec835839100de0f043a3905c81c7005c06c40e1950a0f5206ec01f20f1036e23d909681b319d484c40d3892e0d62065c0b7015102fe0e482b1032d02f632a82ce816f000c23240b39d4e000c3388ea8814307e4325409b9d9a050c6e840038006005c27440038142030c04d8017060a02cc05b868700060f240028d24816f030c18280a10cea249477840b3814202cc33a8eb712623aaa059c0a11d8e24c477840a181362664001409f8b9e029a04ec39702c9026e0e7808b8052012401b4089802e016489c4081930208a4022828b0bb608a40e381ae80fb01f4129899c808f14ec55c8343017e011a03fceab23fa42e203ec7c10d32267203cc271032d00f6014803c80db19e400f405183f6022a00fc0510092007c01840518052043c018404f805209d2018c03100da012408c403180da00c4028804f00da00040248983033901460368049046e01b4028807900fa07d402489b501123aea03cc06d009e01e4028807d0a720384248860f092a0d3c4c486df06b501f66e687fd13690146036804f00fa07d403c804900a201fc0bc90f123a6033c87d407f84361ec203ec04903ad) (ReplayFast.packedGroup 6 0xc255405380160052026c003009a04d4026800300161ca2026c015005e00ce019801e8007013400a8003004a006c8758fdb00a614e400281671af9014e1a781810e3501360268003004a4202026c003003d01067e480772021000e012801b0cf201041cb8667004a002401f804d01860d0c001874106f1013601287f0808301348039187150212d4020404d805a460a020c009007e188c2cb802d1dc6461c1a19006804b0fec0fc804d087a0fec012835702a61f0c3d2871f07f616e41c983970e5607e40a1823b011e275c38b861c804b1b2c392401b80360fec1ad801b07f6014c23f835707f607e41ca843d234a04ac026401b804a006c037802e804b00940618041002a0d3c86c818100562aac87940418cea006a012c0530fe243da00dc04100aa009402c81f520da43d400d8179230901662b990f480830094020840d0e0a360202ac05323220fec02a85b91b8d01560208025804a00a400f857303f207d48364025819a00d200dc0250035014e16487250d8219e4154404b8b4a0c2a021c06f208d00ce0148145005a012412e81b904d900b60168029028a03fc02488ab016e19d433c802d005205140248009042a24943968879026645ba016c02d028a006c01980050c7d00ce00d802d028a00cc1cc837b096a010c3e28925014a002c70d404380660e6400d837b096a16740f2402d8066260c00d804301560024063802d039e000433a81e50686387407c87b48087006c31f4033803600cc013c007004e423a019c0330222051201cc34303c900ce003801b0052423c0148027924a00d200dc0150012006c05b8a1114a2011410581cd002a25b401d401b801200542de828d039a172c52885d700c208cc1278249059e180c16c801387221a144bd400980120054005804b0072006c0098027000e010c0198009002a19e433a80550186014c89240558e0a3fb2029c53901860014249893d1b25012e01c801b0026009c00380430066002400a910d04d21c1488a87db150212d400289b31b0d010e88780c30085009e00d8039000e00cc004819908fe009c02982450095014e4929126804f0f34013404b84d2012a009c009002a006c01c867900a6004c528820b0286443c061912a80a700cc00486790072066423f8053048a012e0fc83f700ce1c940a187050f4e012c02683d50586107c11d854d043e147c3c7875880a700cc00480150cf2006c02a892500a501562e588c7002644aa029c007224d006e01c8009002a006c029805906ca19d48b34053803600cc0bc803906ca457c13487050d3602e48b1401b8072002400a805300aa030c33c80590066006c6e083990182464202cc1f907f620f430e83910179015601c8053006605e402a8db504d2030c6dd4055806610341cc817906b216e424a83eb092204bc28585390c9e02c480340538012010600280148073001c1af8033130600cc0bc86790012005401c85cb000a348446380c31a3a249468a4039801200540028d18806700cc00b8943001600e2019c03301da030c02040458442089c0224041802e19d40564039832a0394004c00900720434003801b001200e4029803d0052058c33c8037028a412436480cf0081014e014853900a6041414185af0922124c24a84b510be0e041be80d506f6035c0dc841908ae13d403483e30e960fac3b8835b074d014e01b8055028901061f5871b20d500e601880098012038c00d8009020219e401480170072012401380708073005c01391528013002401c801b0052009c0a280490cf2010400081011b89010633c8029028a01243758e4f124a39a201cc7c50012001c0138925211e35bc00083651c35002600d8009004e00e40038925211e0e6406090b2807300a42d78144801303f43e2801b050600240a281b7033d006e00d8039106d00b633a802c8073030c0b740358f8a00c606181e4805b086421481590c8d006e00d802d0062001433a83cd1a92009c3588fae8063001c0ab402d803600541e6802d124a009c7b8402d80360f34492802d009219e40138fb0805b009c0a2402b804e00ac0168081039a29443d1803a805b0454015c02b01fa0224016402f8fa64202015c02d0056003c2e78027000e020411480590016001419c827306d61a540628495094a00ec01880bf02b60bcc0028017006a00e407a802f219500e66ca8d131a9e063c6cf4035800a00bc05a4031845617a4251829701be1514249402f850e102a016c5cf0052001c01690b90f8a016419e402d8016003c003802b0b9e00b40148031005e3f0a018c0290ae600bc84681f91c2a00be02c8040805b42fc7878e210df23f42015c5cf000e00ac02c8041001e002c013802b010209cc19c85cf06d6471c17d869500b2023408f850b00d6102c00b8c09016e1ce44888e428057002c0148027000e005c07e802b012e02cc0168a99212e429421191ca805b005c8448e1500724232015c0fd000e002c2088029004e005c1e2802b21123854845908d1ad229bc0fc839f0f96050c4f381cf041601f2015c029004e00ac0e7804703c900ae005802901fa014c00b802b135a0362015d0791ace0d448404027800e009c004802d005e00c42e7800500b200ac08c800f002e00d47878f75217a35cc11f844f06ea01fa01ac007004e0024016802f0062173c02c802b023219e489280070012)) (q (ReplayFast.packedGroup 5 0x40098027005a37fc00480270026000c0f280c3008e18d431c402d8e4a00040048013058a00e400980171be63f0c0128fc48057004c00b90971c32423400d8fc8801b004c0069076804f004c01a802180060f34015400d8026384c01280fa8003002c0138001002600843e2800d01de004c840800307e6044c083400d801a00b4013801300421f140008675215e35c41a89090805b004c0818021801a00b40108042805b042c010c013002e00b401080fa805b009c000803f005a01bc02480171306102c6c080bb1b7d00b6037822320b5009e00180c30131004e00a8003013e00aa001c03b0026060c00a80350066000c016803b0026060c00a89252105004e0198145004e00ec0098003005a030c2de90810f8a001c83b802507e6012c7094027804e00ec0f2402780b2004e0018033005a007c01880330026009a018c0330026000c016803b2102009470980310f8a0fcc025c5b90002359a018c03b002600c201dc003006600b400f401981861f12009c003006600540e685cb0bae012c029804f01220b6401d819300320b3c0098602809f000c00a831b14a1012e0018015039a172c0278a51008a00ec0f88055000500ce025803300b3000c2de80148097001c0198003012600542eb8017009601645608193029901660e680050b96175c039404b802e00cc0018015000a07342e585d700be012c19d81a90cca002c03a81ad0416485c04d82d90d0a1a042488059018614e442a81ee80b3142c01980030126175c00b861304c614ec03080590a123fd2030c0171c7e050c8994059802e016403085092209018607882a1058a1a9a02cc0170a12452a025c0030066005402f804b00b1017e0e685cb0bae028c09b40598066000c00a8051839a172c0cb81f100a1015600a80518ff62942025c01704e61a14084804b091d00ce00b80330205013684c867501f500ce00f8021805219d401981468007001c00180170042013401f90cd2196002c816896b06e501360108003002e433485b8e23219e432c0fc83fb0c9500860018017028e000c33a8017018601340108015228e441c8a6913700160fcc0508e44809b19d40018017213200a4019c04920a5008600180170041000e0038033009a000c00a800b00a2015485f90bd1c4243140fc80c3217229c43254055800600cc00a800b009a0cf433a80c32252448c71d80632225014600180510cf242fa028c67100660054005800300a209a471d40518006430a019c033028a001c014800303fd00ce02680030066001c845908d12d635a40008e1500a200d2026c0070bea000e0268003028a24ac0bc801f20fe0054001c00b02f2) (q (ReplayFast.packedGroup 4 0xf9402b400f802e00641398045001e000c2ee8192801f002c002800f000203240118399081a1d4433d80d31e3100660288019003616fc0d381968037000400d863b021208dc2e782a48037006c18c80170525006e00c800b000a173c0cb81a3052d006600c82f90b9e1c2200cc017008a002c14e825100f6000420c8017008a19ac00180050792032200bc00b06820ce410281c90b9e01e2009c0010f910036004800d00521e2a006c00101d100260008130800f1e2c000801c80070384000c003000e00240fb89b5000202da003c0010006022c10780ff0007004c00381130005001e0068013000e07fa006c013001a005c1cb816500322a643e2853703c90066009802e802f004c8528a990f8a030c104400d802e004c02640098026000401b802903ca000401b8029002600640008021006d00060048001001a24ac00f4001801a007c33c800d003e00a4000805d000e003400f80090052006c01287348037001c00680090052005c81e9055007a2a648254009800e00340148027003e002400b904f0002382c001904300363ee40238128804f009c006801f009200040bd4027800e003400f8009009200040098003002e2474036912b1b82453c00d809700810036009800d2102004c0f28001001a00241a18007005500360038001001a) (ReplayFast.packedGroup 3 0x411b80050092000a002c007002a060c001c00100060044032801100521e2c000801101d1000e004800d0026003c0058001000a000c00b83990191005e00180cb0b9e000407991fd015e029c02b400b801e002400680130002173c005801706fe1ecc0548057015e109415f87a70ea1002e005800100b6173c1bf801b0cf638ac00c8e24803700047298e4900330fcc2ee890a802f000411b400f802600240068005002e002c00785bd0032000411b80e70de61afc2818082803300042f48045036216d40648023015e170c00183990b720de449b83eb0832)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32160 : (runProg 6 (evenMask 217) (s32160,get4 s32160 0) p32160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h66 h67 h85 h89 h118 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u32 := Z1625
  have u96 := Z1626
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
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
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
  have good : Claims4 f s32160 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4774,Z7470,(R u66 (R u65 Z62 65) 66)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5502,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1950,(R Z6306 u89 89),Z1950,Z1950⟩,⟨Z2675,(R Z6948 u89 89),Z2675,Z2675⟩⟩,⟨⟨Z353,Z5019,(R (R Z7583 u89 89) u118 118),Z353⟩,⟨Z1371,Z5704,Z1371,Z1371⟩,⟨(R u57 Z2086 57),(R (R Z6526 u89 89) u123 123),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u122 Z2985 122),(R Z7057 u89 89),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z616,Z5183,Z7735,Z616⟩,⟨(R u32 Z1575 32),Z5858,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2279 112),(R Z6694 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3251,Z7201,Z3251,Z3251⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5339,(R Z7832 u123 123),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1797,Z6086,Z1797,Z1797⟩,⟨(R u48 Z2411 48),(R (R Z6837 u89 89) u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3707,(R (R Z7351 u89 89) u123 123),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4848,Z7494,(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1180,Z5538,Z1180,Z1180⟩,⟨Z1989,Z6348,Z1989,Z1989⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z6982 u89 89),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z459,Z5065,(R Z7610 u123 123),Z459⟩,⟨(R u32 Z1426 32),Z5744,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u122 Z2165 122),Z6565,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z3005,Z7097,Z3005,Z3005⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5221,Z7755,(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1608 96),Z5962,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2319,Z6730,Z2319,Z2319⟩,⟨Z3337,Z7248,Z3337,Z3337⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5380,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1834,Z6130,Z1834,Z1834⟩,⟨(R u112 Z2472 112),Z6856,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3827,(R Z7383 u118 118),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z261,Z4912,Z7525,Z261⟩,⟨(R u32 Z1216 32),Z5576,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2018,Z6398,Z2018,Z2018⟩,⟨Z2829,Z7002,Z2829,Z2829⟩⟩,⟨⟨Z504,Z5101,(R Z7693 u89 89),Z504⟩,⟨(R u21 Z1474 21),Z5775,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2203,Z6606,Z2203,Z2203⟩,⟨Z3105,Z7131,Z3105,Z3105⟩⟩,⟨⟨Z720,Z5262,(R Z7780 u123 123),Z720⟩,⟨(R u96 Z1652 96),Z6008,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2343,(R Z6762 u123 123),Z2343,Z2343⟩,⟨Z3455,(R Z7273 u118 118),Z3455,Z3455⟩⟩,⟨⟨Z1005,Z5416,Z1005,Z1005⟩,⟨Z1865,Z6168,Z1865,Z1865⟩,⟨(R u113 Z2507 113),(R Z6877 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3876,(R Z7412 u89 89),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z300,Z4957,Z7548,Z300⟩,⟨(R u57 Z1267 57),Z5658,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u48 Z2045 48),(R Z6493 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2866,(R Z7027 u118 118),Z2866,Z2866⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5141,(R Z7712 u89 89),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1523 32),Z5812,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2238 u123 123),Z6649,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3152 u121 121),Z7157,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z764,Z5304,(R Z7806 u123 123),Z764⟩,⟨(R u66 Z1751 66),Z6046,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2378 112),Z6798,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3614,Z7312,Z3614,Z3614⟩⟩,⟨⟨Z1040,Z5460,Z1040,Z1040⟩,⟨(R Z1918 u97 97),(R Z6216 u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2628,Z6907,Z2628,Z2628⟩,⟨Z4742,(R Z7443 u89 89),Z4742,Z4742⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4779,(R Z7477 u123 123),(R u66 (R u65 Z66 65) 66)⟩,⟨(R Z1147 u118 118),Z5507,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1957,Z6316,Z1957,Z1957⟩,⟨Z2679,Z6952,Z2679,Z2679⟩⟩,⟨⟨Z359,Z5043,Z7588,Z359⟩,⟨Z1380,Z5713,Z1380,Z1380⟩,⟨Z2110,Z6534,Z2110,Z2110⟩,⟨(R u122 Z2990 122),(R Z7066 u123 123),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z622,Z5189,Z7740,Z622⟩,⟨(R u32 Z1580 32),Z5865,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2287 112),Z6700,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3264,Z7217,Z3264,Z3264⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5359,(R Z7838 u123 123),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6098,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2432 112),Z6841,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3715,(R Z7360 u123 123),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z4862,Z7500,(R u66 Z178 66)⟩,⟨Z1192,Z5543,Z1192,Z1192⟩,⟨Z1996,Z6362,Z1996,Z1996⟩,⟨Z2797,(R Z6986 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z478,Z5069,(R Z7621 u123 123),Z478⟩,⟨(R u96 Z1440 96),Z5748,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 Z2170 122),Z6572,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u57 Z3012 57),Z7106,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z678,Z5230,(R (R Z7761 u118 118) u123 123),Z678⟩,⟨(R u32 Z1632 32),Z5978,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2329,Z6740,Z2329,Z2329⟩,⟨Z3394,(R Z7252 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5389,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1845,Z6138,Z1845,Z1845⟩,⟨(R u112 Z2476 112),Z6862,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3831,(R Z7388 u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4923,Z7530,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1229 96),Z5583,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2022,Z6412,Z2022,Z2022⟩,⟨Z2834,Z7009,Z2834,Z2834⟩⟩,⟨⟨Z518,Z5107,(R Z7698 u89 89),Z518⟩,⟨(R u21 Z1486 21),Z5783,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2208,Z6616,Z2208,Z2208⟩,⟨(R u57 Z3111 57),Z7136,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z735,Z5266,Z7786,Z735⟩,⟨(R u96 Z1656 96),(R Z6022 u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2350 48),(R Z6777 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3462,(R Z7278 u118 118),Z3462,Z3462⟩⟩,⟨⟨Z1017,Z5423,Z1017,Z1017⟩,⟨Z1869,Z6180,Z1869,Z1869⟩,⟨(R u113 Z2551 113),Z6884,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3880,(R Z7418 u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z320,Z4971,(R Z7555 u123 123),Z320⟩,⟨Z1312,Z5676,Z1312,Z1312⟩,⟨(R u112 Z2058 112),(R Z6500 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2888 u118 118),Z7033,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z565,Z5146,(R Z7717 u89 89),Z565⟩,⟨(R u32 Z1534 32),Z5816,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2248 48),Z6658,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3157 u121 121),Z7162,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z772,Z5309,(R Z7811 u118 118),Z772⟩,⟨(R u66 Z1756 66),(R Z6058 u89 89),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2388 112),Z6808,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3618,(R Z7318 u123 123),Z3618,Z3618⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5470,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6238,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2648,Z6917,Z2648,Z2648⟩,⟨Z4749,(R Z7448 u118 118),Z4749,Z4749⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4804,(R Z7482 u118 118),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u21 Z1159 21),Z5524,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R Z1973 u118 118),Z6324,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u113 Z2724 113),Z6958,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z379,Z5056,(R Z7595 u123 123),Z379⟩,⟨(R (R Z1408 u89 89) u123 123),Z5720,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6546,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u122 (R Z2994 u121 121) 122),Z7081,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5197,Z7744,(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1600 96),Z5872,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2308,(R Z6720 u89 89),Z2308,Z2308⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7239 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z922,Z5368,(R (R Z7848 u118 118) u123 123),Z922⟩,⟨Z1818,Z6108,Z1818,Z1818⟩,⟨(R u112 Z2437 112),(R Z6846 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3741,(R Z7368 u123 123),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4874,(R Z7515 u89 89),(R u66 Z182 66)⟩,⟨(R Z1197 u85 85),Z5558,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2006,Z6372,Z2006,Z2006⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z6991 u89 89),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5077,(R Z7626 u118 118),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1450 96),Z5753,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u122 Z2182 122),(R Z6584 u118 118),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3073 u58 58),(R Z7121 u89 89),(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨Z693,Z5253,(R Z7768 u123 123),Z693⟩,⟨(R u96 Z1644 96),Z5992,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2334,(R Z6746 u123 123),Z2334,Z2334⟩,⟨Z3433,Z7258,Z3433,Z3433⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5404,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1850,Z6148,Z1850,Z1850⟩,⟨(R u112 Z2480 112),(R Z6867 u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3860,Z7394,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4931,Z7535,(R u66 Z286 66)⟩,⟨(R u96 Z1238 96),Z5597,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2027,Z6426,Z2027,Z2027⟩,⟨Z2838,Z7016,Z2838,Z2838⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5122,(R (R Z7703 u89 89) u123 123),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5787,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2219,Z6630,Z2219,Z2219⟩,⟨(R u57 Z3118 57),Z7145,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z739,Z5280,(R Z7792 u123 123),Z739⟩,⟨Z1723,Z6030,Z1723,Z1723⟩,⟨(R u48 Z2360 48),Z6786,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3510,(R Z7292 u123 123),Z3510,Z3510⟩⟩,⟨⟨Z1024,Z5443,Z1024,Z1024⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6194,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2558 113),Z6892,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3884,(R Z7434 u89 89),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4998,(R Z7562 u123 123),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u122 Z1348 122),Z5683,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2067 112),(R Z6506 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7042 u89 89),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z573,Z5157,(R Z7722 u89 89),Z573⟩,⟨(R u96 Z1548 96),Z5832,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),Z6670,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3184 u58 58),(R Z7168 u123 123),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z777,Z5318,(R Z7818 u118 118),Z777⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨(R u48 Z2403 48),(R Z6816 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3654,Z7328,Z3654,Z3654⟩⟩,⟨⟨Z1095,Z5477,Z1095,Z1095⟩,⟨Z1929,Z6254,Z1929,Z1929⟩,⟨Z2662,Z6925,Z2662,Z2662⟩,⟨Z4757,Z7454,Z4757,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4812,(R Z7490 u89 89),Z158⟩,⟨(R u21 Z1164 21),Z5531,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1977,(R Z6332 u118 118),Z1977,Z1977⟩,⟨Z2750,(R Z6966 u118 118),Z2750,Z2750⟩⟩,⟨⟨Z386,Z5060,(R Z7603 u123 123),Z386⟩,⟨(R (R Z1412 u89 89) u123 123),Z5728,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2151,Z6553,Z2151,Z2151⟩,⟨(R u122 Z2998 122),(R Z7090 u118 118),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5213,(R Z7749 u118 118),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1604 96),Z5951,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2314,Z6725,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7243 u89 89) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z936,Z5374,Z936,Z936⟩,⟨Z1822,Z6118,Z1822,Z1822⟩,⟨(R u48 Z2465 48),(R Z6851 u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3761,Z7376,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z186,Z4904,(R (R Z7520 u89 89) u123 123),Z186⟩,⟨(R u32 Z1203 32),Z5564,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2013,(R Z6384 u118 118),Z2013,Z2013⟩,⟨Z2822,Z6997,Z2822,Z2822⟩⟩,⟨⟨(R u66 Z500 66),Z5093,(R Z7689 u89 89),(R u66 Z500 66)⟩,⟨Z1463,Z5760,Z1463,Z1463⟩,⟨Z2193,Z6598,Z2193,Z2193⟩,⟨(R Z3078 u58 58),(R (R Z7126 u89 89) u123 123),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z703,Z5258,Z7775,Z703⟩,⟨(R u96 Z1648 96),Z6002,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2339,Z6755,Z2339,Z2339⟩,⟨Z3439,Z7268,Z3439,Z3439⟩⟩,⟨⟨Z993,Z5412,Z993,Z993⟩,⟨Z1854,Z6156,Z1854,Z1854⟩,⟨(R u112 Z2484 112),(R Z6872 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3864,(R Z7406 u118 118),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4940,Z7542,(R u66 Z291 66)⟩,⟨(R u96 Z1245 96),Z5649,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),Z6436,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2843,Z7021,Z2843,Z2843⟩⟩,⟨⟨Z544,Z5137,(R (R Z7707 u89 89) u118 118),Z544⟩,⟨(R (R Z1518 u85 85) u89 89),Z5798,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2230,(R Z6636 u118 118),Z2230,Z2230⟩,⟨Z3139,Z7152,Z3139,Z3139⟩⟩,⟨⟨Z747,Z5298,Z7799,Z747⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6038,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2364 48),(R Z6791 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3538,(R Z7305 u123 123),Z3538,Z3538⟩⟩,⟨⟨Z1036,Z5454,Z1036,Z1036⟩,⟨Z1899,Z6206,Z1899,Z1899⟩,⟨(R u113 Z2613 113),Z6897,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z4734,(R Z7438 u89 89),Z4734,Z4734⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5007,(R Z7579 u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨Z1360,Z5694,Z1360,Z1360⟩,⟨(R u112 Z2074 112),(R Z6512 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 (R u49 Z2911 49) 57),Z7047,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z593,Z5173,(R (R Z7728 u89 89) u123 123),Z593⟩,⟨(R u96 Z1560 96),Z5842,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2269 112),(R (R Z6682 u118 118) u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3228,Z7182,Z3228,Z3228⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5332,(R (R Z7825 u118 118) u123 123),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6078,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2407 48),(R Z6832 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3675,(R Z7345 u89 89),Z3675,Z3675⟩⟩,⟨⟨(R u21 Z1105 21),Z5486,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1937,(R Z6286 u123 123),Z1937,Z1937⟩,⟨Z2671,Z6940,Z2671,Z2671⟩,⟨Z4763,Z7460,Z4763,Z4763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4775,(R Z7472 u123 123),(R u66 (R u65 Z63 65) 66)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5504,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1951,(R Z6308 u89 89),Z1951,Z1951⟩,⟨Z2676,Z6949,Z2676,Z2676⟩⟩,⟨⟨Z354,Z5025,(R Z7584 u89 89),Z354⟩,⟨Z1374,Z5706,Z1374,Z1374⟩,⟨(R u57 Z2089 57),(R (R Z6528 u89 89) u123 123),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u122 Z2986 122),Z7058,(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨Z617,Z5184,(R Z7736 u118 118),Z617⟩,⟨(R u32 Z1576 32),Z5859,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2280 112),(R Z6695 u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3258 u123 123),(R Z7204 u89 89),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z883,Z5342,(R Z7833 u118 118),Z883⟩,⟨Z1799,Z6087,Z1799,Z1799⟩,⟨(R u112 Z2428 112),(R Z6838 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3708,(R Z7352 u89 89),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4854,(R Z7496 u118 118),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1181,Z5539,Z1181,Z1181⟩,⟨Z1990,Z6350,Z1990,Z1990⟩,⟨Z2787,(R Z6983 u89 89),Z2787,Z2787⟩⟩,⟨⟨Z471,Z5066,(R Z7616 u123 123),Z471⟩,⟨(R u32 Z1430 32),Z5745,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2167,Z6566,Z2167,Z2167⟩,⟨Z3006,Z7099,Z3006,Z3006⟩⟩,⟨⟨Z671,Z5223,(R Z7757 u123 123),Z671⟩,⟨(R u32 Z1627 32),Z5964,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2326,Z6733,Z2326,Z2326⟩,⟨Z3339,Z7249,Z3339,Z3339⟩⟩,⟨⟨Z967,Z5381,Z967,Z967⟩,⟨Z1839,Z6132,Z1839,Z1839⟩,⟨(R u112 Z2473 112),Z6857,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3828,Z7384,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z262,Z4916,(R Z7526 u118 118),Z262⟩,⟨(R u32 Z1218 32),Z5577,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2019,Z6400,Z2019,Z2019⟩,⟨Z2830,(R Z7004 u118 118),Z2830,Z2830⟩⟩,⟨⟨(R u66 Z505 66),Z5104,(R (R Z7695 u89 89) u123 123),(R u66 Z505 66)⟩,⟨(R u21 Z1477 21),Z5776,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2204,Z6608,Z2204,Z2204⟩,⟨(R u57 Z3106 57),(R Z7132 u118 118),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z721,Z5263,(R Z7782 u118 118),Z721⟩,⟨(R u96 Z1653 96),(R Z6012 u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2344,(R Z6768 u89 89),Z2344,Z2344⟩,⟨Z3456,Z7274,Z3456,Z3456⟩⟩,⟨⟨Z1014,Z5417,Z1014,Z1014⟩,⟨Z1866,Z6170,Z1866,Z1866⟩,⟨(R u113 Z2511 113),(R Z6879 u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3877,Z7413,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z308,Z4961,(R Z7550 u123 123),Z308⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5668,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u48 Z2047 48),(R Z6494 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2872,(R (R Z7029 u118 118) u123 123),Z2872,Z2872⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5143,(R (R Z7713 u89 89) u118 118),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1531 32),Z5813,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2240 u123 123),Z6651,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3153 u121 121),(R Z7158 u118 118),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z765,Z5305,Z7807,Z765⟩,⟨(R u66 Z1753 66),Z6048,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u112 Z2385 112),(R Z6801 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3615,Z7314,Z3615,Z3615⟩⟩,⟨⟨Z1041,Z5461,Z1041,Z1041⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6226 u123 123),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2645,Z6908,Z2645,Z2645⟩,⟨Z4743,Z7444,Z4743,Z4743⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4795,Z7478,(R u66 (R u65 Z67 65) 66)⟩,⟨Z1148,Z5508,Z1148,Z1148⟩,⟨Z1959,Z6318,Z1959,Z1959⟩,⟨Z2680,(R Z6954 u118 118),Z2680,Z2680⟩⟩,⟨⟨Z360,Z5046,Z7591,Z360⟩,⟨Z1394,Z5714,Z1394,Z1394⟩,⟨(R (R Z2130 u97 97) u121 121),Z6536,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u122 Z2991 122),(R Z7071 u89 89),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z628,Z5191,Z7741,Z628⟩,⟨(R u32 Z1581 32),Z5869,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2295,(R Z6710 u123 123),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7218,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5360,(R Z7842 u123 123),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6100,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2433 112),Z6842,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3719,Z7361,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4863,(R Z7512 u89 89),(R u66 Z179 66)⟩,⟨Z1193,Z5547,Z1193,Z1193⟩,⟨Z1999,Z6364,Z1999,Z1999⟩,⟨Z2807,(R (R Z6987 u89 89) u118 118),Z2807,Z2807⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5070,Z7622,(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1444 96),Z5749,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2171,Z6574,Z2171,Z2171⟩,⟨(R u57 Z3015 57),(R Z7118 u89 89),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z679,Z5236,(R Z7762 u118 118),Z679⟩,⟨(R u32 Z1636 32),Z5980,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2331,Z6741,Z2331,Z2331⟩,⟨Z3395,(R Z7255 u123 123),Z3395,Z3395⟩⟩,⟨⟨(R Z984 u81 81),Z5391,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1846,Z6142,Z1846,Z1846⟩,⟨(R u112 Z2477 112),Z6863,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3835,(R (R Z7390 u118 118) u123 123),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4926,Z7531,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1232 96),Z5584,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2023,Z6416,Z2023,Z2023⟩,⟨Z2835,Z7012,Z2835,Z2835⟩⟩,⟨⟨Z519,Z5110,(R Z7699 u89 89),Z519⟩,⟨Z1502,Z5784,Z1502,Z1502⟩,⟨Z2209,(R Z6622 u123 123),Z2209,Z2209⟩,⟨(R u57 Z3112 57),Z7137,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z736,Z5267,(R Z7787 u118 118),Z736⟩,⟨(R u96 Z1657 96),(R Z6024 u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2351 48),(R Z6782 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3463,(R Z7281 u123 123),Z3463,Z3463⟩⟩,⟨⟨Z1018,Z5427,Z1018,Z1018⟩,⟨Z1870,Z6182,Z1870,Z1870⟩,⟨(R u113 Z2552 113),Z6887,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3881,Z7419,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4973,Z7556,(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1315,Z5678,Z1315,Z1315⟩,⟨(R u112 Z2061 112),(R Z6502 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2890 u118 118),(R Z7036 u123 123),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z567,Z5147,(R (R Z7718 u89 89) u118 118),Z567⟩,⟨(R u32 Z1535 32),Z5824,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2249 48),Z6660,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R Z7163 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z773,Z5312,(R Z7813 u123 123),Z773⟩,⟨(R u66 Z1757 66),Z6062,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R u112 Z2389 112),Z6810,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3619,Z7319,Z3619,Z3619⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5471,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1924,Z6244,Z1924,Z1924⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6918,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4750,Z7449,Z4750,Z4750⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4805,(R Z7484 u123 123),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u21 Z1160 21),Z5526,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1974 u118 118),Z6326,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6960 u89 89),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z380,Z5057,Z7596,Z380⟩,⟨(R (R Z1409 u89 89) u123 123),Z5721,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6548,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7084 u89 89),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5202,(R Z7746 u123 123),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1601 96),Z5879,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2310,Z6722,Z2310,Z2310⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7240 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u66 Z923 66),Z5369,(R Z7851 u123 123),(R u66 Z923 66)⟩,⟨Z1819,Z6110,Z1819,Z1819⟩,⟨(R u48 Z2457 48),Z6847,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3758,Z7369,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4875,(R Z7516 u89 89),(R u66 Z183 66)⟩,⟨(R Z1198 u85 85),Z5560,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2007,Z6374,Z2007,Z2007⟩,⟨Z2817,Z6992,Z2817,Z2817⟩⟩,⟨⟨Z497,Z5078,(R Z7628 u123 123),Z497⟩,⟨(R u96 Z1452 96),Z5757,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2184,Z6588,Z2184,Z2184⟩,⟨(R Z3074 u58 58),(R Z7122 u89 89),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z694,Z5254,(R Z7771 u118 118),Z694⟩,⟨(R u96 Z1645 96),Z5996,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2335,Z6747,Z2335,Z2335⟩,⟨Z3434,Z7264,Z3434,Z3434⟩⟩,⟨⟨Z989,Z5405,Z989,Z989⟩,⟨Z1851,(R Z6150 u118 118),Z1851,Z1851⟩,⟨(R u112 Z2481 112),Z6868,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3861,(R Z7397 u123 123),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z287,Z4932,(R Z7537 u123 123),Z287⟩,⟨(R u96 Z1241 96),Z5598,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2028,Z6428,Z2028,Z2028⟩,⟨Z2839,(R Z7017 u118 118),Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5127,(R Z7704 u89 89),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R Z1515 u89 89),Z5788,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2224,Z6632,Z2224,Z2224⟩,⟨Z3121,Z7146,Z3121,Z3121⟩⟩,⟨⟨Z740,Z5286,Z7793,Z740⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6032,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2361 48),Z6787,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3512,Z7294,Z3512,Z3512⟩⟩,⟨⟨Z1025,Z5445,Z1025,Z1025⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6198,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2602 113),Z6894,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3885,(R Z7435 u89 89),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z336,Z4999,Z7563,Z336⟩,⟨(R u122 Z1351 122),Z5686,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2070 112),(R Z6507 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7043,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z588,Z5160,(R (R Z7723 u89 89) u118 118),Z588⟩,⟨(R u96 Z1549 96),Z5833,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),Z6672,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u122 Z3191 122),(R Z7172 u123 123),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5320,Z7819,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,Z6072,Z1770,Z1770⟩,⟨(R u48 Z2404 48),(R Z6829 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3656,(R Z7330 u123 123),Z3656,Z3656⟩⟩,⟨⟨(R u21 Z1100 21),Z5478,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1930,Z6272,Z1930,Z1930⟩,⟨Z2664,Z6933,Z2664,Z2664⟩,⟨Z4758,Z7455,Z4758,Z4758⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4814,Z7491,Z159⟩,⟨Z1167,Z5533,Z1167,Z1167⟩,⟨Z1978,Z6336,Z1978,Z1978⟩,⟨Z2754,Z6967,Z2754,Z2754⟩⟩,⟨⟨Z403,Z5062,Z7604,Z403⟩,⟨(R u32 Z1419 32),Z5731,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2159 u58 58),Z6556,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3000 57),(R Z7093 u123 123),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5214,Z7750,(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),Z5954,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2315,(R Z6726 u118 118),Z2315,Z2315⟩,⟨Z3331,(R Z7244 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z941,Z5376,Z941,Z941⟩,⟨Z1825,Z6120,Z1825,Z1825⟩,⟨(R u48 Z2466 48),Z6852,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3762,Z7377,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z187,Z4906,(R Z7521 u89 89),Z187⟩,⟨(R u32 Z1209 32),Z5565,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,Z6388,Z2014,Z2014⟩,⟨Z2823,(R Z6999 u123 123),Z2823,Z2823⟩⟩,⟨⟨Z501,Z5094,(R Z7690 u89 89),Z501⟩,⟨Z1466,Z5764,Z1466,Z1466⟩,⟨Z2200,Z6600,Z2200,Z2200⟩,⟨(R u122 Z3092 122),(R Z7127 u89 89),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z705,Z5259,Z7776,Z705⟩,⟨(R u96 Z1649 96),Z6003,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2340,Z6758,Z2340,Z2340⟩,⟨Z3451,(R Z7270 u123 123),Z3451,Z3451⟩⟩,⟨⟨Z997,Z5413,Z997,Z997⟩,⟨Z1856,(R Z6162 u123 123),Z1856,Z1856⟩,⟨(R u112 Z2485 112),Z6873,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3873,Z7407,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z4942,(R Z7544 u123 123),(R u66 Z292 66)⟩,⟨(R u96 Z1247 96),Z5652,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),(R Z6444 u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2862,(R Z7022 u118 118),Z2862,Z2862⟩⟩,⟨⟨Z545,Z5138,(R Z7708 u89 89),Z545⟩,⟨(R u32 Z1520 32),Z5800,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2233,Z6640,Z2233,Z2233⟩,⟨Z3141,(R Z7153 u118 118),Z3141,Z3141⟩⟩,⟨⟨Z748,Z5299,(R Z7801 u123 123),Z748⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6040,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2375 112),Z6792,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3542,Z7306,Z3542,Z3542⟩⟩,⟨⟨Z1037,Z5455,Z1037,Z1037⟩,⟨Z1900,Z6208,Z1900,Z1900⟩,⟨(R u113 Z2614 113),(R Z6899 u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z4736,(R (R Z7439 u89 89) u118 118),Z4736,Z4736⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5011,(R Z7580 u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨Z1362,Z5695,Z1362,Z1362⟩,⟨(R u112 Z2076 112),(R (R Z6514 u89 89) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z7048 u118 118),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z599,Z5177,(R Z7729 u89 89),Z599⟩,⟨(R u96 Z1561 96),Z5849,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2273 112),(R (R Z6684 u118 118) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3232,(R Z7186 u123 123),Z3232,Z3232⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5334,(R Z7826 u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6080,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2408 48),(R Z6833 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3677,(R Z7347 u89 89),Z3677,Z3677⟩⟩,⟨⟨Z1114,Z5487,Z1114,Z1114⟩,⟨Z1943,(R Z6288 u123 123),Z1943,Z1943⟩,⟨Z2672,(R Z6944 u123 123),Z2672,Z2672⟩,⟨Z4767,(R Z7466 u123 123),Z4767,Z4767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4776,Z7473,(R u66 (R u65 Z64 65) 66)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5505,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1954,Z6310,Z1954,Z1954⟩,⟨Z2677,Z6950,Z2677,Z2677⟩⟩,⟨⟨Z356,Z5028,(R (R Z7586 u89 89) u123 123),Z356⟩,⟨Z1375,Z5707,Z1375,Z1375⟩,⟨(R u57 Z2095 57),(R Z6530 u89 89),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u122 Z2988 122),Z7060,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z618,Z5185,Z7737,Z618⟩,⟨(R u32 Z1578 32),Z5861,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2281 112),(R Z6696 u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3260 u123 123),(R Z7210 u118 118),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z894,Z5353,(R (R Z7835 u118 118) u123 123),Z894⟩,⟨Z1808,Z6088,Z1808,Z1808⟩,⟨(R u112 Z2429 112),Z6839,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3710,Z7353,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4858,Z7497,(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1184,Z5540,Z1184,Z1184⟩,⟨Z1993,Z6352,Z1993,Z1993⟩,⟨Z2795,(R Z6984 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z472,Z5067,(R Z7618 u118 118),Z472⟩,⟨(R u32 Z1431 32),Z5746,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 Z2168 122),Z6567,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3009,(R Z7102 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z676,Z5224,Z7758,Z676⟩,⟨(R u32 Z1628 32),Z5970,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2327,(R Z6737 u89 89),Z2327,Z2327⟩,⟨Z3341,Z7250,Z3341,Z3341⟩⟩,⟨⟨Z969,Z5386,Z969,Z969⟩,⟨Z1843,Z6134,Z1843,Z1843⟩,⟨(R u112 Z2474 112),(R Z6858 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3829,(R Z7386 u123 123),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z263,Z4920,Z7527,Z263⟩,⟨(R u32 Z1219 32),Z5581,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2020,(R Z6408 u89 89),Z2020,Z2020⟩,⟨Z2831,(R Z7007 u123 123),Z2831,Z2831⟩⟩,⟨⟨(R Z508 u73 73),Z5105,(R Z7696 u89 89),(R Z508 u73 73)⟩,⟨(R u21 Z1483 21),Z5778,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2205,(R Z6610 u118 118),Z2205,Z2205⟩,⟨Z3108,Z7133,Z3108,Z3108⟩⟩,⟨⟨Z723,Z5264,Z7783,Z723⟩,⟨(R u96 Z1654 96),Z6014,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2345,Z6772,Z2345,Z2345⟩,⟨Z3458,(R Z7276 u123 123),Z3458,Z3458⟩⟩,⟨⟨Z1015,Z5420,Z1015,Z1015⟩,⟨Z1867,Z6174,Z1867,Z1867⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6880,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3878,Z7414,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z309,Z4962,Z7551,Z309⟩,⟨Z1307,Z5669,Z1307,Z1307⟩,⟨(R u48 Z2048 48),(R Z6496 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2885,(R Z7030 u118 118),Z2885,Z2885⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5144,(R Z7714 u89 89),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1532 32),Z5814,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),Z6652,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3154 u121 121),Z7159,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z767,Z5306,(R Z7808 u118 118),Z767⟩,⟨(R u66 Z1754 66),Z6050,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u112 Z2386 112),(R Z6804 u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3616,(R Z7315 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u21 Z1044 21),Z5463,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6230,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2646,Z6911,Z2646,Z2646⟩,⟨Z4746,Z7446,Z4746,Z4746⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4799,(R Z7479 u118 118),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u21 Z1149 21),Z5511,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z1971 u118 118),Z6320,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 Z2718 113),Z6955,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z377,Z5053,(R Z7592 u118 118),Z377⟩,⟨Z1403,Z5715,Z1403,Z1403⟩,⟨(R (R Z2131 u73 73) u97 97),Z6540,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u122 Z2992 122),Z7075,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z634,Z5192,Z7742,Z634⟩,⟨(R u32 Z1582 32),Z5870,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2302,(R Z6712 u123 123),Z2302,Z2302⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7225 u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5362,(R (R Z7844 u118 118) u123 123),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6102,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2434 112),(R Z6843 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3733,Z7362,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4868,(R Z7513 u89 89),(R u66 Z180 66)⟩,⟨(R Z1195 u85 85),Z5548,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2002,Z6368,Z2002,Z2002⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z6988 u89 89),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5071,(R Z7623 u118 118),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1445 96),Z5751,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u122 Z2172 122),Z6576,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3018,(R Z7119 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z680,Z5237,(R Z7764 u123 123),Z680⟩,⟨(R u32 Z1642 32),(R Z5986 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2332,Z6742,Z2332,Z2332⟩,⟨Z3397,Z7256,Z3397,Z3397⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5393,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1847,Z6144,Z1847,Z1847⟩,⟨(R u112 Z2478 112),(R Z6864 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3839,(R Z7391 u118 118),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4927,Z7532,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1235 96),Z5585,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2024,Z6420,Z2024,Z2024⟩,⟨Z2836,(R Z7014 u123 123),Z2836,Z2836⟩⟩,⟨⟨Z522,Z5116,(R (R Z7700 u89 89) u118 118),Z522⟩,⟨Z1508,Z5785,Z1508,Z1508⟩,⟨Z2212,(R Z6624 u123 123),Z2212,Z2212⟩,⟨Z3115,(R Z7140 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z737,Z5272,(R (R Z7789 u118 118) u123 123),Z737⟩,⟨(R u96 Z1658 96),Z6026,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2352 48),Z6783,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3467,(R (R Z7285 u118 118) u123 123),Z3467,Z3467⟩⟩,⟨⟨Z1019,Z5430,Z1019,Z1019⟩,⟨Z1871,Z6184,Z1871,Z1871⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6890 u89 89),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3882,(R Z7421 u123 123),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4981,(R (R Z7559 u118 118) u123 123),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1321,Z5679,Z1321,Z1321⟩,⟨(R u112 Z2064 112),(R Z6504 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2891,Z7037,Z2891,Z2891⟩⟩,⟨⟨Z568,Z5152,(R Z7719 u89 89),Z568⟩,⟨(R u96 Z1546 96),Z5825,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),(R Z6666 u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3180 u58 58),(R (R Z7165 u118 118) u123 123),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z774,Z5316,Z7814,Z774⟩,⟨(R u66 Z1758 66),Z6064,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R u112 Z2390 112),Z6811,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3620,(R Z7321 u89 89),Z3620,Z3620⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5472,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1925,(R Z6250 u89 89),Z1925,Z1925⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6921 u89 89),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4751,(R Z7451 u123 123),Z4751,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4807,Z7485,(R u66 Z87 66)⟩,⟨(R u21 Z1161 21),Z5528,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z1975 u118 118),Z6328,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2748,Z6961,Z2748,Z2748⟩⟩,⟨⟨Z382,Z5058,Z7598,Z382⟩,⟨(R (R Z1410 u89 89) u123 123),Z5723,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨Z2136,(R Z6550 u118 118),Z2136,Z2136⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7085,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5203,Z7747,(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1602 96),Z5883,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2312,Z6723,Z2312,Z2312⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7241 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u66 Z926 66),Z5370,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1820,Z6112,Z1820,Z1820⟩,⟨(R u48 Z2458 48),Z6848,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3759,Z7373,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z184,Z4900,(R (R Z7517 u89 89) u118 118),Z184⟩,⟨Z1199,Z5562,Z1199,Z1199⟩,⟨Z2009,Z6378,Z2009,Z2009⟩,⟨Z2818,Z6993,Z2818,Z2818⟩⟩,⟨⟨Z498,Z5083,(R Z7632 u123 123),Z498⟩,⟨(R u96 Z1456 96),Z5758,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2189,(R Z6594 u123 123),Z2189,Z2189⟩,⟨(R Z3075 u58 58),(R (R Z7123 u89 89) u118 118),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z695,Z5255,Z7772,Z695⟩,⟨(R u96 Z1646 96),Z5998,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2337,(R Z6753 u89 89),Z2337,Z2337⟩,⟨Z3436,Z7265,Z3436,Z3436⟩⟩,⟨⟨Z991,Z5407,Z991,Z991⟩,⟨Z1852,(R Z6152 u118 118),Z1852,Z1852⟩,⟨(R u112 Z2482 112),(R Z6869 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3862,(R Z7400 u89 89),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z288,Z4933,Z7538,Z288⟩,⟨(R u96 Z1242 96),Z5603,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),(R Z6432 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2840,Z7018,Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5128,(R Z7705 u89 89),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R Z1516 u85 85),Z5792,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2226,(R Z6634 u118 118),Z2226,Z2226⟩,⟨(R u57 Z3124 57),(R Z7150 u123 123),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z745,Z5287,(R Z7796 u123 123),Z745⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z6034,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u48 Z2362 48),(R Z6788 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3533,(R Z7296 u89 89),Z3533,Z3533⟩⟩,⟨⟨Z1030,Z5450,Z1030,Z1030⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6200,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2604 113),Z6895,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3886,(R Z7436 u89 89),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z346,Z5001,(R Z7566 u123 123),Z346⟩,⟨(R u122 Z1353 122),Z5692,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2071 112),(R Z6508 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 (R u49 Z2908 49) 57),Z7045,(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z590,Z5164,(R (R (R Z7725 u89 89) u118 118) u123 123),Z590⟩,⟨(R u96 Z1556 96),Z5834,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),(R Z6674 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3208 u118 118),(R Z7177 u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5323,(R Z7821 u123 123),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6074,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2405 48),(R Z6830 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3658,(R Z7343 u89 89),Z3658,Z3658⟩⟩,⟨⟨(R u21 Z1101 21),Z5480,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1931,(R Z6276 u118 118),Z1931,Z1931⟩,⟨Z2666,(R Z6935 u89 89),Z2666,Z2666⟩,⟨Z4760,Z7457,Z4760,Z4760⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4817,Z7492,Z160⟩,⟨Z1168,Z5534,Z1168,Z1168⟩,⟨Z1984,(R Z6342 u123 123),Z1984,Z1984⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z6969 u123 123),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z404,Z5063,Z7606,Z404⟩,⟨(R u32 Z1420 32),Z5733,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2162 u58 58),(R Z6562 u123 123),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z3002 57),Z7094,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z668 u69 69),Z5216,(R Z7752 u123 123),(R Z668 u69 69)⟩,⟨(R u96 Z1606 96),Z5956,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2316,Z6727,Z2316,Z2316⟩,⟨Z3333,(R (R Z7246 u89 89) u123 123),Z3333,Z3333⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5377,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1827,(R Z6126 u89 89),Z1827,Z1827⟩,⟨(R u48 Z2467 48),(R Z6854 u123 123),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3763,Z7379,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4910,Z7522,(R Z192 u67 67)⟩,⟨(R u32 Z1210 32),Z5573,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2015,(R Z6394 u123 123),Z2015,Z2015⟩,⟨Z2827,Z7000,Z2827,Z2827⟩⟩,⟨⟨(R u66 Z502 66),Z5097,(R Z7691 u89 89),(R u66 Z502 66)⟩,⟨(R u21 Z1471 21),Z5765,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2201,Z6602,Z2201,Z2201⟩,⟨(R u122 Z3094 122),Z7129,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z706,Z5260,(R Z7777 u118 118),Z706⟩,⟨(R u96 Z1650 96),Z6004,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2341,(R Z6759 u118 118),Z2341,Z2341⟩,⟨Z3452,Z7271,Z3452,Z3452⟩⟩,⟨⟨Z999,Z5414,Z999,Z999⟩,⟨Z1858,(R Z6164 u123 123),Z1858,Z1858⟩,⟨(R u112 Z2487 112),(R Z6874 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3874,(R Z7409 u123 123),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z293,Z4946,Z7545,Z293⟩,⟨(R u57 Z1258 57),Z5654,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u48 Z2041 48),Z6446,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2864,Z7023,Z2864,Z2864⟩⟩,⟨⟨Z548,Z5139,(R (R Z7710 u89 89) u123 123),Z548⟩,⟨(R u32 Z1521 32),Z5805,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2236 u123 123),(R Z6646 u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3147,Z7154,Z3147,Z3147⟩⟩,⟨⟨Z749,Z5302,Z7802,Z749⟩,⟨Z1749,Z6042,Z1749,Z1749⟩,⟨(R u112 Z2376 112),(R Z6795 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3543,(R Z7309 u89 89),Z3543,Z3543⟩⟩,⟨⟨Z1038,Z5458,Z1038,Z1038⟩,⟨Z1905,Z6210,Z1905,Z1905⟩,⟨(R u113 Z2617 113),Z6902,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z4737,(R Z7440 u89 89),Z4737,Z4737⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5014,(R Z7581 u89 89),(R Z351 u67 67)⟩,⟨Z1368,Z5697,Z1368,Z1368⟩,⟨Z2079,(R (R Z6516 u89 89) u118 118),Z2079,Z2079⟩,⟨(R (R u57 Z2916 57) u58 58),(R Z7051 u123 123),(R (R u57 Z2916 57) u58 58),(R (R u57 Z2916 57) u58 58)⟩⟩,⟨⟨Z613,Z5178,(R (R Z7732 u89 89) u123 123),Z613⟩,⟨(R u32 Z1573 32),Z5852,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2274 112),(R Z6686 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3234,Z7192,Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5336,(R Z7828 u123 123),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6082 u118 118),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2409 48),(R (R Z6834 u89 89) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3680,(R (R Z7348 u89 89) u118 118),Z3680,Z3680⟩⟩,⟨⟨Z1121,Z5493,Z1121,Z1121⟩,⟨Z1946,Z6292,Z1946,Z1946⟩,⟨Z2673,Z6945,Z2673,Z2673⟩,⟨Z4769,Z7468,Z4769,Z4769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4778,(R Z7474 u118 118),(R u66 (R u65 Z65 65) 66)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5506,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1955,Z6314,Z1955,Z1955⟩,⟨Z2678,Z6951,Z2678,Z2678⟩⟩,⟨⟨Z357,Z5042,(R Z7587 u89 89),Z357⟩,⟨Z1376,Z5708,Z1376,Z1376⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6532 u89 89),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u122 Z2989 122),(R Z7063 u118 118),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z621,Z5186,(R Z7739 u123 123),Z621⟩,⟨(R u32 Z1579 32),Z5862,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2285 112),Z6698,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3262 u123 123),Z7214,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5357,(R Z7836 u118 118),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R Z1812 u97 97),(R Z6094 u123 123),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2431 112),Z6840,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3712,(R Z7357 u118 118),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4861,(R Z7499 u123 123),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1191,Z5541,Z1191,Z1191⟩,⟨Z1995,(R Z6358 u89 89),Z1995,Z1995⟩,⟨Z2796,(R Z6985 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z475,Z5068,Z7619,Z475⟩,⟨(R u32 Z1432 32),Z5747,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2169,Z6568,Z2169,Z2169⟩,⟨(R u57 Z3011 57),(R Z7105 u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z677,Z5229,(R Z7759 u118 118),Z677⟩,⟨(R u32 Z1629 32),Z5974,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2328,Z6738,Z2328,Z2328⟩,⟨Z3393,Z7251,Z3393,Z3393⟩⟩,⟨⟨Z971,Z5388,Z971,Z971⟩,⟨Z1844,Z6136,Z1844,Z1844⟩,⟨(R u112 Z2475 112),(R Z6861 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3830,Z7387,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z267,Z4921,(R Z7529 u123 123),Z267⟩,⟨(R u32 Z1221 32),Z5582,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2021,Z6410,Z2021,Z2021⟩,⟨Z2833,Z7008,Z2833,Z2833⟩⟩,⟨⟨Z512,Z5106,(R Z7697 u89 89),Z512⟩,⟨(R u21 Z1484 21),Z5780,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2207,(R Z6612 u118 118),Z2207,Z2207⟩,⟨Z3109,(R Z7135 u123 123),Z3109,Z3109⟩⟩,⟨⟨Z724,Z5265,(R Z7785 u123 123),Z724⟩,⟨(R u96 Z1655 96),Z6015,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2349 48),(R Z6774 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3460,Z7277,Z3460,Z3460⟩⟩,⟨⟨Z1016,Z5422,Z1016,Z1016⟩,⟨Z1868,Z6178,Z1868,Z1868⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z6883 u123 123),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3879,Z7416,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z310,Z4965,(R Z7552 u118 118),Z310⟩,⟨Z1309,Z5671,Z1309,Z1309⟩,⟨(R u48 Z2050 48),(R Z6498 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2887 u118 118),(R Z7032 u123 123),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5145,(R (R Z7716 u89 89) u123 123),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),Z5815,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2247 48),(R Z6656 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3156 u121 121),(R Z7161 u123 123),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z768,Z5308,(R (R Z7810 u118 118) u123 123),Z768⟩,⟨Z1755,Z6052,Z1755,Z1755⟩,⟨(R u112 Z2387 112),(R Z6807 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3617,Z7316,Z3617,Z3617⟩⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),Z5464,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6236,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2647,(R Z6915 u123 123),Z2647,Z2647⟩,⟨Z4747,Z7447,Z4747,Z4747⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4802,(R (R Z7481 u118 118) u123 123),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u21 Z1151 21),Z5521,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1972,Z6322,Z1972,Z1972⟩,⟨(R u113 Z2719 113),(R Z6957 u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z378,Z5055,Z7593,Z378⟩,⟨(R Z1407 u89 89),Z5716,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6542,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7076,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5196,(R Z7743 u118 118),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1599 96),Z5871,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2304,Z6716,Z2304,Z2304⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7238 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z920,Z5363,(R Z7845 u118 118),Z920⟩,⟨(R (R Z1817 u67 67) u97 97),Z6106,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2436 112),Z6844,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3735,(R Z7365 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4870,(R Z7514 u89 89),(R u66 Z181 66)⟩,⟨(R Z1196 u85 85),Z5557,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2004,Z6370,Z2004,Z2004⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z6990 u89 89) u123 123),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5072,(R (R Z7625 u118 118) u123 123),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1446 96),Z5752,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u122 Z2176 122),Z6580,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3052,(R Z7120 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z689,Z5242,Z7765,Z689⟩,⟨(R u96 Z1643 96),Z5990,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2333,(R Z6743 u118 118),Z2333,Z2333⟩,⟨Z3399,Z7257,Z3399,Z3399⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5394,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1848,Z6146,Z1848,Z1848⟩,⟨(R u112 Z2479 112),Z6865,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3859,(R Z7393 u123 123),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4929,(R Z7534 u118 118),(R u66 Z284 66)⟩,⟨(R u96 Z1236 96),Z5586,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2025,Z6424,Z2025,Z2025⟩,⟨Z2837,Z7015,Z2837,Z2837⟩⟩,⟨⟨Z531,Z5117,(R Z7701 u89 89),Z531⟩,⟨(R (R Z1513 u85 85) u89 89),Z5786,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2217,Z6628,Z2217,Z2217⟩,⟨(R u57 Z3117 57),(R Z7143 u123 123),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z738,Z5277,(R Z7790 u118 118),Z738⟩,⟨Z1712,Z6028,Z1712,Z1712⟩,⟨(R u48 Z2359 48),Z6784,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3509,(R Z7288 u123 123),Z3509,Z3509⟩⟩,⟨⟨Z1022,Z5432,Z1022,Z1022⟩,⟨Z1873,(R Z6190 u89 89),Z1873,Z1873⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6891,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3883,Z7422,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4996,(R Z7560 u118 118),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R Z1333 u58 58),Z5681,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2065 112),(R Z6505 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2892 u118 118),Z7038,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z569,Z5154,(R (R Z7721 u89 89) u123 123),Z569⟩,⟨(R u96 Z1547 96),Z5827,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),(R Z6668 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3181 u58 58),(R Z7166 u118 118),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z775,Z5317,(R Z7817 u123 123),Z775⟩,⟨(R Z1759 u97 97),Z6066,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2402 48),Z6814,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3652,Z7324,Z3652,Z3652⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5473,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1927,(R Z6252 u89 89),Z1927,Z1927⟩,⟨Z2660,Z6923,Z2660,Z2660⟩,⟨Z4754,Z7452,Z4754,Z4754⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4809,(R Z7488 u123 123),Z141⟩,⟨(R u21 Z1162 21),Z5529,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z1976 u118 118),(R Z6330 u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2749,Z6962,Z2749,Z2749⟩⟩,⟨⟨Z383,Z5059,(R Z7600 u118 118),Z383⟩,⟨(R Z1411 u123 123),Z5727,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2145,(R Z6552 u118 118),Z2145,Z2145⟩,⟨(R u122 (R Z2997 u121 121) 122),Z7089,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z660,Z5211,Z7748,Z660⟩,⟨(R u96 Z1603 96),Z5887,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2313,Z6724,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7242 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z931 u81 81),Z5372,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1821,Z6114,Z1821,Z1821⟩,⟨(R u48 Z2461 48),Z6849,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3760,(R Z7375 u123 123),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z185,Z4903,(R Z7518 u89 89),Z185⟩,⟨(R Z1200 u85 85),Z5563,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2010,Z6380,Z2010,Z2010⟩,⟨Z2821,Z6994,Z2821,Z2821⟩⟩,⟨⟨(R u66 Z499 66),Z5091,(R Z7688 u89 89),(R u66 Z499 66)⟩,⟨(R u96 Z1458 96),Z5759,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2191,(R Z6596 u123 123),Z2191,Z2191⟩,⟨Z3077,(R Z7124 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z697,Z5257,(R Z7774 u123 123),Z697⟩,⟨(R u96 Z1647 96),Z6001,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2338,Z6754,Z2338,Z2338⟩,⟨Z3437,Z7266,Z3437,Z3437⟩⟩,⟨⟨Z992,Z5409,Z992,Z992⟩,⟨Z1853,Z6154,Z1853,Z1853⟩,⟨(R u112 Z2483 112),Z6870,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3863,Z7401,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z289,Z4936,Z7540,Z289⟩,⟨(R u96 Z1244 96),Z5624,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),Z6434,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2841,(R Z7020 u123 123),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5133,(R Z7706 u89 89),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5794,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2228,(R Z6635 u118 118),Z2228,Z2228⟩,⟨Z3133,Z7151,Z3133,Z3133⟩⟩,⟨⟨Z746,Z5293,(R Z7798 u118 118),Z746⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6036,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2363 48),Z6789,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3536,(R Z7302 u118 118),Z3536,Z3536⟩⟩,⟨⟨Z1031,Z5453,Z1031,Z1031⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6202,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2605 113),(R Z6896 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z4733,(R Z7437 u89 89),Z4733,Z4733⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5002,(R Z7578 u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1354 u89 89),Z5693,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2073 112),(R Z6510 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7046,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z591,Z5167,(R (R Z7726 u89 89) u118 118),Z591⟩,⟨(R u96 Z1558 96),Z5837,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2261 48),(R Z6676 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3222,Z7179,Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5330,(R Z7823 u118 118),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6076,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2406 48),(R Z6831 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3672,(R Z7344 u89 89),Z3672,Z3672⟩⟩,⟨⟨(R u21 Z1102 21),Z5484,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1934,Z6280,Z1934,Z1934⟩,⟨Z2670,Z6937,Z2670,Z2670⟩,⟨Z4762,(R Z7459 u123 123),Z4762,Z4762⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4828,Z7493,Z161⟩,⟨Z1173,Z5537,Z1173,Z1173⟩,⟨Z1988,Z6346,Z1988,Z1988⟩,⟨(R (R Z2758 u53 53) u182 182),Z6970,(R (R Z2758 u53 53) u182 182),(R (R Z2758 u53 53) u182 182)⟩⟩,⟨⟨Z405,Z5064,(R Z7607 u118 118),Z405⟩,⟨(R u32 Z1425 32),Z5743,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2164,(R Z6564 u123 123),Z2164,Z2164⟩,⟨(R u57 Z3003 57),(R Z7096 u89 89),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5217,(R Z7754 u118 118),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z5958,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2318,(R Z6729 u123 123),Z2318,Z2318⟩,⟨Z3335,(R Z7247 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5378,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1828,(R Z6128 u89 89),Z1828,Z1828⟩,⟨(R u48 Z2471 48),Z6855,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3764,(R Z7381 u123 123),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z247,Z4911,Z7523,Z247⟩,⟨(R u32 Z1215 32),Z5574,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2016,(R Z6396 u123 123),Z2016,Z2016⟩,⟨Z2828,Z7001,Z2828,Z2828⟩⟩,⟨⟨(R u66 Z503 66),Z5098,(R (R Z7692 u89 89) u118 118),(R u66 Z503 66)⟩,⟨Z1472,Z5767,Z1472,Z1472⟩,⟨Z2202,Z6604,Z2202,Z2202⟩,⟨(R Z3103 u123 123),Z7130,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z719,Z5261,Z7778,Z719⟩,⟨(R u96 Z1651 96),Z6006,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2342,Z6760,Z2342,Z2342⟩,⟨Z3454,Z7272,Z3454,Z3454⟩⟩,⟨⟨Z1001,Z5415,Z1001,Z1001⟩,⟨Z1860,Z6166,Z1860,Z1860⟩,⟨(R u113 Z2506 113),(R (R Z6876 u118 118) u123 123),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3875,Z7410,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4955,(R Z7547 u118 118),(R Z297 u69 69)⟩,⟨(R u57 Z1261 57),Z5657,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u48 Z2044 48),Z6448,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2865,(R Z7025 u123 123),Z2865,Z2865⟩⟩,⟨⟨Z557,Z5140,(R Z7711 u89 89),Z557⟩,⟨(R u32 Z1522 32),Z5811,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2237,(R Z6648 u123 123),Z2237,Z2237⟩,⟨Z3151,(R Z7156 u123 123),Z3151,Z3151⟩⟩,⟨⟨Z761,Z5303,(R Z7803 u118 118),Z761⟩,⟨Z1750,Z6044,Z1750,Z1750⟩,⟨(R u112 Z2377 112),Z6796,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3566,Z7310,Z3566,Z3566⟩⟩,⟨⟨Z1039,Z5459,Z1039,Z1039⟩,⟨Z1911,Z6212,Z1911,Z1911⟩,⟨(R Z2626 u123 123),(R Z6906 u89 89),(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z4741,(R (R Z7442 u89 89) u123 123),Z4741,Z4741⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5016,(R Z7582 u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨Z1370,Z5702,Z1370,Z1370⟩,⟨Z2083,(R Z6520 u89 89),Z2083,Z2083⟩,⟨(R u122 Z2984 122),Z7054,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z614,Z5182,Z7734,Z614⟩,⟨(R u32 Z1574 32),Z5857,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2275 112),(R Z6688 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3235,Z7195,Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5337,Z7829,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,(R Z6084 u118 118),Z1796,Z1796⟩,⟨(R u48 Z2410 48),(R Z6835 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3688,(R Z7349 u89 89),Z3688,Z3688⟩⟩,⟨⟨(R Z1142 u85 85),Z5498,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1948,Z6298,Z1948,Z1948⟩,⟨Z2674,Z6946,Z2674,Z2674⟩,⟨Z4773,(R Z7469 u118 118),Z4773,Z4773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32160 ok32160)
