import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s36864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 1098987168515080262) (lf 57349)) (node (lf 31338833158153) (lf 927853684363739212) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026937276964839618) (lf 1107994367903711265) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584210991) (lf 7748380190965030502422) (lf 7584210991) (lf 7584210991))) (node (node (lf 42334217707533) (lf 3506559) (lf 42334217707533) (lf 42334217707533)) (node (lf 91882494582086001678942224) (lf 6420169582758764707864) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 43435743043599) (lf 115457848393736) (lf 43435743043599) (lf 43435743043599)) (node (lf 2039929) (lf 801725403449671706) (lf 2039929) (lf 2039929))) (node (node (lf 14228357272) (lf 1116982328255512604) (lf 14228357272) (lf 14228357272)) (node (lf 100617327796375) (lf 7600896311467144855576) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650839) (lf 9002758782482003574796) (lf 16577650839) (lf 16577650839)) (node (lf 3227907) (lf 7231925408891845099558) (lf 3227907) (lf 3227907))) (node (node (lf 10478020867438799962124) (lf 878301994572759086) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8389107741) (lf 7822239234749645635624) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 7305658328797149446158) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 135253487173706) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 1099008059236008044) (lf 4764803079)) (node (lf 101716168319113) (lf 1135020366734786638) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 6124958618387998687240) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577896691) (lf 7748434234160559046678) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907479523466) (lf 963859940119330832) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102816619602099) (lf 7895918115857467949080) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448841) (lf 9224254817156718952456) (lf 5436448841) (lf 5436448841)) (node (lf 1702428837122097210) (lf 9002758795676143108132) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10256777044238889312262) (lf 927831144039825438) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825655833) (lf 9371909843336049639448) (lf 3825655833) (lf 3825655833)) (node (lf 51133398212635) (lf 9076599801972504543244) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 9002902911963730853926) (lf 3227913) (lf 3227913))) (node (node (lf 10551816850933027094542) (lf 837768497676632116) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4228309039) (lf 9298140890235679752232) (lf 4228309039) (lf 4228309039)) (node (lf 16443547845) (lf 135249460641806) (lf 16443547845) (lf 16443547845)) (node (lf 3326257) (lf 137455463252086) (lf 3326257) (lf 3326257)))) (node (node (node (lf 40134926082057) (lf 3506545) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884133) (lf 1135024764781297750) (lf 130304812884133) (lf 130304812884133)) (node (lf 12175256455500821782538) (lf 7231799291609604079624) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1675407239156768852) (lf 1107967979624972310) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 113809185431691) (lf 878304192119652376) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702859460787) (lf 8043537104443686584344) (lf 134702859460787) (lf 134702859460787)) (node (lf 1089990970954113218) (lf 7231763265011608305676) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727732084845) (lf 801730901007810596) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416393353) (lf 900812295390167080) (lf 12416393353) (lf 12416393353)) (node (lf 16711622825) (lf 9298113862040845713436) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855771) (lf 6124994650483552600078) (lf 138003407855771) (lf 138003407855771)) (node (lf 3227927) (lf 1125991174495911974) (lf 3227927) (lf 3227927))) (node (node (lf 1368227) (lf 918834390481076278) (lf 1368227) (lf 1368227)) (node (lf 9371806279240076607646) (lf 78073983516686) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16711753897) (lf 8707754993589701623822) (lf 16711753897) (lf 16711753897)) (node (lf 3506491) (lf 945853785665323058) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 855780697969049742) (lf 5756068777307456864272) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 59928551661581) (lf 9076536749378697986056) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 747682207921127450) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072140) (lf 783715955829489692) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 9150368770466037219352) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587159) (lf 6567779557548658819084) (lf 48934106587159) (lf 48934106587159)) (node (lf 14093889002893577470014) (lf 9224317882944665042980) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 102815008792731) (lf 819749701120606252) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001260109979) (lf 7896017198347805163550) (lf 138001260109979) (lf 138001260109979)) (node (lf 1794207) (lf 9002704740385986658318) (lf 1794207) (lf 1794207)) (node (lf 3375389) (lf 129755526299716) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 963872585778118714) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 13557047370) (lf 1728707) (lf 1728707)) (node (lf 1639371844329504812) (lf 9076897040647423164430) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3424585) (lf 9224317900536851087428) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335435) (lf 3293523) (lf 945866979804856394) (lf 1335435)) (node (lf 10920724719606218129416) (lf 981896882039767116) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5839069255) (lf 6051162634893771505672) (lf 5839069255) (lf 5839069255)) (node (lf 8523735119) (lf 97866601611286) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000834017446539126980612) (lf 734172510832263184) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686383) (lf 8043483061248158040088) (lf 16174686383) (lf 16174686383)) (node (lf 12322785372643846045710) (lf 135249057988616) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16712130805) (lf 9076680874462378754074) (lf 16712130805) (lf 16712130805))) (node (node (lf 116560313417880) (lf 1144003926019784732) (lf 116560313417880) (lf 116560313417880)) (node (lf 135802505322663) (lf 8043681219631762702360) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 107761535320076) (lf 5973401673) (lf 5973401673)) (node (lf 3293443) (lf 9076599816266155704358) (lf 3293443) (lf 3293443))) (node (node (lf 10478164998020239958028) (lf 918829992434565166) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091067) (lf 9371765736944066543656) (lf 16980091067) (lf 16980091067)) (node (lf 1925283) (lf 747675610851360782) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 134154512400466) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617434119) (lf 3539297) (lf 2617434119) (lf 2617434119)) (node (lf 12416524425) (lf 963886881576763476) (lf 12416524425) (lf 12416524425)) (node (lf 48933166948361) (lf 7305550239107557474312) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846348531) (lf 7453367393773962166294) (lf 16846348531) (lf 16846348531))) (node (node (lf 918828892453732493) (lf 1135014318145765392) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1089971177462849698) (lf 9297870665461944008728) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 7583965201) (lf 9076689871766028861448) (lf 7583965201) (lf 7583965201)) (node (lf 140204713140411) (lf 107763145932836) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 118209782210711) (lf 963859941058854942) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639541) (lf 6198817663272125448220) (lf 8120639541) (lf 8120639541)) (node (lf 67626072629275) (lf 882782500161093644) (lf 67626072629275) (lf 67626072629275)) (node (lf 3244301) (lf 909818391576526886) (lf 3244301) (lf 3244301))) (node (node (lf 10671579279) (lf 927848737702264884) (lf 10671579279) (lf 10671579279)) (node (lf 8523341871) (lf 9298140900131284402234) (lf 8523341871) (lf 8523341871)) (node (lf 909383) (lf 8707664921597154050062) (lf 909383) (lf 909383)) (node (lf 3277107) (lf 8707746006181656166450) (lf 3277107) (lf 3277107)))) (node (node (node (lf 79791760605869319544422404) (lf 3277173) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062952877965025444) (lf 1117012565295038554) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 120410416455883) (lf 9224047651573859532808) (lf 120410416455883) (lf 120410416455883)) (node (lf 134706483601589) (lf 7231862351899992031258) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 113811198828687) (lf 927848735823216664) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622757) (lf 9371702677753190219800) (lf 12416622757) (lf 12416622757)) (node (lf 64327135158341) (lf 82472767504396) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672121417788) (lf 9224254832549881741348) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50031738724379) (lf 927833893154439208) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064487963) (lf 6715371534432717832222) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241869901) (lf 7305586271203111387150) (lf 6241869901) (lf 6241869901)) (node (lf 3375385) (lf 107764085456946) (lf 3375385) (lf 3375385))) (node (node (lf 24741763391493) (lf 954863187500105782) (lf 24741763391493) (lf 24741763391493)) (node (lf 401441) (lf 11006148641) (lf 401441) (lf 401441)) (node (lf 136354744303784) (lf 8707773007988211138574) (lf 136354744303784) (lf 136354744303784)) (node (lf 3440961) (lf 1098976173398802482) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5033287691) (lf 3342715) (lf 5033287691) (lf 5033287691)) (node (lf 855780697969049742) (lf 7600743184681767469072) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100344827939109294114897932) (lf 7231871349203642138632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528440148023) (lf 107762474844186) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 97316511015049) (lf 878301993364799516) (lf 97316511015049) (lf 97316511015049)) (node (lf 65425170161687) (lf 7600869289869380583448) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426780905495) (lf 7748371178268217606156) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578889919) (lf 9076897052742051069988) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 120409073885339) (lf 918828892922937388) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126003273486450842) (lf 6641611585233067819048) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 2089167) (lf 6567779558648170446862) (lf 2089167) (lf 2089167)) (node (lf 3490077) (lf 137452107808836) (lf 3490077) (lf 3490077))) (node (node (lf 3691372583) (lf 1116994973108994106) (lf 3691372583) (lf 3691372583)) (node (lf 46734143692805) (lf 15838748780) (lf 46734143692805) (lf 46734143692805)) (node (lf 139104396091597) (lf 9076491721079005593622) (lf 139104396091597) (lf 139104396091597)) (node (lf 3244363) (lf 9224480030123436720196) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 2483101701) (lf 3359063) (lf 1098989367538335818) (lf 2483101701)) (node (lf 11342766245) (lf 1135019269370642508) (lf 11342766245) (lf 11342766245)) (node (lf 5839052807) (lf 7231754255613330292744) (lf 5839052807) (lf 5839052807)) (node (lf 1974385) (lf 115458787917846) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787531) (lf 774708755769425936) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879653521) (lf 6420178589958019465240) (lf 11879653521) (lf 11879653521)) (node (lf 113813078204559) (lf 9076599799773481287688) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056315) (lf 9224263834251578359834) (lf 2056315) (lf 2056315))) (node (node (lf 47832447000599) (lf 810737553727979550) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 7822347312344609701912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 129751768203276) (lf 8120901717) (lf 8120901717)) (node (lf 3416479) (lf 7748515307749944885286) (lf 3416479) (lf 3416479))) (node (node (lf 12684861581) (lf 954858789453594670) (lf 12684861581) (lf 12684861581)) (node (lf 12684992669) (lf 7896044225443127574568) (lf 12684992669) (lf 12684992669)) (node (lf 1089999767986520226) (lf 97866064740366) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3522857) (lf 134156257230956) (lf 3522857) (lf 3522857)))) (node (node (node (lf 22541129293831) (lf 3309933) (lf 22541129293831) (lf 22541129293831)) (node (lf 59926403915789) (lf 1117009266760155220) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 639585921259388936) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846315699) (lf 8707754997987748134934) (lf 16846315699) (lf 16846315699))) (node (node (lf 43433863553039) (lf 734173610880778264) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339638579237) (lf 6641584554839210524696) (lf 31339638579237) (lf 31339638579237)) (node (lf 185823237144659) (lf 9003074032256896827400) (lf 185823237144659) (lf 185823237144659)) (node (lf 138004481663163) (lf 129753378816036) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 117659959279767) (lf 1080953531370700830) (lf 117659959279767) (lf 117659959279767)) (node (lf 12416639157) (lf 9150296715071022415900) (lf 12416639157) (lf 12416639157)) (node (lf 14698569931) (lf 9224263826554996965388) (lf 14698569931) (lf 14698569931)) (node (lf 3211535) (lf 8707809049979369701414) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 981891933230809140) (lf 12819095703) (lf 12819095703)) (node (lf 12819325087) (lf 9127075848) (lf 12819325087) (lf 12819325087)) (node (lf 581671) (lf 7453367389375915655182) (lf 581671) (lf 581671)) (node (lf 3391797) (lf 7453376416366379712562) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110512261177481) (lf 3408249) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 1135039058432458864) (lf 1433647) (lf 1433647)) (node (lf 8634058123378647646346) (lf 693629116787933192) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104664461493) (lf 738675008666370074) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 927837191354318991) (lf 981874339165716504) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443154597) (lf 6641611576436974796824) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230532) (lf 84671790792716) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139105067180221) (lf 9002902910864219226148) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 50031738707979) (lf 981877088682983464) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665754) (lf 7600815249972386922526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 9076473702282449567758) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 129754318340146) (lf 3490073) (lf 3490073))) (node (node (lf 99517413531813) (lf 1080963977066709046) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564849) (lf 909818392851595302) (lf 1564849) (lf 1564849)) (node (lf 16846250187) (lf 8707809036785230168078) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 7748524331441874059332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 3288719401) (lf 5829873768000938803216) (lf 3288719401) (lf 3288719401)) (node (lf 130305886822541) (lf 747672312316477448) (lf 130305886822541) (lf 130305886822541)) (node (lf 140204444672183) (lf 129752707727386) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 96766755192972) (lf 927831143905607708) (lf 96766755192972) (lf 96766755192972)) (node (lf 101717107957927) (lf 7600878297068635340824) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134471) (lf 9076536751577721241612) (lf 14430134471) (lf 14430134471)) (node (lf 1056895) (lf 108862791794726) (lf 1056895) (lf 1056895))) (node (node (lf 120409073868939) (lf 963864889196724268) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124077) (lf 9150368779262130241576) (lf 4094124077) (lf 4094124077)) (node (lf 761945) (lf 7748371179367729233934) (lf 761945) (lf 761945)) (node (lf 3473695) (lf 13288456262) (lf 3473695) (lf 3473695))) (node (node (lf 819750800968704162) (lf 927851487487967304) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1459212463588810756) (lf 16509747233) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 9298240007368016167116) (lf 7453223278585886048278) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3375437) (lf 9076707920249398837318) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 4630814725) (lf 3391835) (lf 9224471026222716846154) (lf 4630814725)) (node (lf 12416524455) (lf 981897979403911246) (lf 12416524455) (lf 12416524455)) (node (lf 113263121064130) (lf 9002641686692668473352) (lf 113263121064130) (lf 113263121064130)) (node (lf 13577380161132323012656) (lf 135249997512726) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 95118293082253) (lf 900809545336029200) (lf 95118293082253) (lf 95118293082253)) (node (lf 32439284441139) (lf 7379409281792660979736) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 7748515291257270468616) (lf 5436465229) (lf 5436465229)) (node (lf 69827243499579) (lf 7231871364596804927524) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 47832446984199) (lf 900809546275553310) (lf 47832446984199) (lf 47832446984199)) (node (lf 9076653868811560468630) (lf 9371873814539030609944) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103972048106303450790821912) (lf 137448349712396) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3547567) (lf 7453376409769309945894) (lf 3547567) (lf 3547567))) (node (node (lf 34636696838159) (lf 1116988376039227438) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341815) (lf 9150512894450206359592) (lf 4228341815) (lf 4228341815)) (node (lf 1876133) (lf 115458251046926) (lf 1876133) (lf 1876133)) (node (lf 3506477) (lf 16509747310) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40133315338245) (lf 3408241) (lf 40133315338245) (lf 40133315338245)) (node (lf 97318390243469) (lf 981902377450422358) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 6051207670890045292552) (lf 1663051) (lf 1663051)) (node (lf 68727597867093) (lf 9076707893861119770646) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 81605370723245044590043142) (lf 783715955561054232) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11363716799950966136868) (lf 7527028270378879615000) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 133605092925651) (lf 9224479997138087886856) (lf 133605092925651) (lf 133605092925651)) (node (lf 9372081034554964132026) (lf 137449960325156) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10330573028833030774792) (lf 1144003926154002462) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416622761) (lf 7379454319987958022172) (lf 12416622761) (lf 12416622761)) (node (lf 14698504347) (lf 9076861010750892507148) (lf 14698504347) (lf 14698504347)) (node (lf 3490065) (lf 1062940778907402278) (lf 3490065) (lf 3490065))) (node (node (lf 270365) (lf 1144013272338382900) (lf 270365) (lf 270365)) (node (lf 17114325175) (lf 747675612126429198) (lf 17114325175) (lf 17114325175)) (node (lf 15369576617) (lf 9076680867865308987406) (lf 15369576617) (lf 15369576617)) (node (lf 3506487) (lf 9076689894855773044786) (lf 3506487) (lf 3506487)))) (node (node (node (lf 109962438246537) (lf 3539321) (lf 109962438246537) (lf 109962438246537)) (node (lf 11142328850567662002190) (lf 1135043458626453624) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 51132458688581) (lf 7305649318299359805448) (lf 51132458688581) (lf 51132458688581)) (node (lf 9298276040563618382004) (lf 7231871359099246788634) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 26939175854089) (lf 1144003925751349272) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772796951) (lf 7600842268271616311320) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443416773) (lf 693631315811188748) (lf 16443416773) (lf 16443416773)) (node (lf 139104597409980) (lf 909817292064899108) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 85232590957989897477251082) (lf 1134999476013858856) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 138001394393243) (lf 9150341752166807830558) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369885) (lf 6567734522651896659982) (lf 8389369885) (lf 8389369885)) (node (lf 3244315) (lf 137450899849266) (lf 3244315) (lf 3244315))) (node (node (lf 810742502202319010) (lf 900822190994817082) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 104466222612656) (lf 13154394180) (lf 104466222612656) (lf 104466222612656)) (node (lf 62129722466349) (lf 9003074035555431710734) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260741) (lf 909834884250943556) (lf 3260741) (lf 3260741)))) (node (node (node (lf 909811796654784651) (lf 3383707) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 7583703085) (lf 9372026932528314974224) (lf 7583703085) (lf 7583703085)) (node (lf 1062962225558880396) (lf 97865662087176) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1144050661371822262) (lf 137449289236506) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 14295474329) (lf 963877533110681628) (lf 14295474329) (lf 14295474329)) (node (lf 135802102669479) (lf 9150404799263056248856) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 7231871351402665394188) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 11140972582) (lf 3162371) (lf 3162371))) (node (node (lf 981886983818403978) (lf 1135001675037114412) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4094074909) (lf 7822230227550390878248) (lf 4094074909) (lf 4094074909)) (node (lf 663585) (lf 9076536752677232869390) (lf 663585) (lf 663585)) (node (lf 3195173) (lf 115462277578826) (lf 3195173) (lf 3195173))) (node (node (lf 1384489) (lf 1135017068199903304) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 1107993268392067105) (lf 125908377215173) (lf 125908377215173)) (node (lf 9298226494919463764140) (lf 6567788570245471715350) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3539277) (lf 9224317901636362715206) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 90117) (lf 3195219) (lf 1107994367904038982) (lf 90117)) (node (lf 10920688686960707141640) (lf 927853686511222860) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1630279) (lf 1126034055449444385) (lf 1630279) (lf 1630279)) (node (lf 69826572574799) (lf 747680008897871894) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 42334217805837) (lf 3539327) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 6862891440528599253016) (lf 11879702701) (lf 11879702701)) (node (lf 61028197556239) (lf 129751499767816) (lf 61028197556239) (lf 61028197556239)) (node (lf 13872528070710259515448) (lf 9076599809669085937690) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 116560313417880) (lf 1116999920441557020) (lf 116560313417880) (lf 116560313417880)) (node (lf 135801968418983) (lf 7896044216647034552344) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 9076545758776975998988) (lf 135804116066455) (lf 135804116066455)) (node (lf 3252619) (lf 7305712385186817523750) (lf 3252619) (lf 3252619))) (node (node (lf 10478164982626875817996) (lf 837765199141748782) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12685107381) (lf 7896026211044618059816) (lf 12685107381) (lf 12685107381)) (node (lf 1876131) (lf 7453232281387094294542) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 137452510462026) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543626759) (lf 3440993) (lf 1108015258624966764) (lf 1543626759)) (node (lf 12416524453) (lf 1135020368882270286) (lf 12416524453) (lf 12416524453)) (node (lf 48933166964805) (lf 78074452492296) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846332147) (lf 801723204426416150) (lf 16846332147) (lf 16846332147))) (node (node (lf 918820095555379338) (lf 981891930814890000) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 133602945179827) (lf 8043492068447412797464) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965261) (lf 8707754990291166740488) (lf 7583965261) (lf 7583965261)) (node (lf 1702429936633724986) (lf 9076545771971115532324) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10256777044239291965446) (lf 927848736225869854) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8120639543) (lf 9298140881439586730008) (lf 8120639543) (lf 8120639543)) (node (lf 67626072694859) (lf 7305793435686459179020) (lf 67626072694859) (lf 67626072694859)) (node (lf 3260681) (lf 9076689888258703278118) (lf 3260681) (lf 3260681))) (node (node (lf 87421577519247) (lf 900818892459933748) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228309023) (lf 9372062974519473537064) (lf 4228309023) (lf 4228309023)) (node (lf 16443547813) (lf 137448483930126) (lf 16443547813) (lf 16443547813)) (node (lf 3162419) (lf 7305793456577180106802) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79790579942186610048679940) (lf 3539313) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739076749) (lf 1135024766928781398) (lf 130303739076749) (lf 130303739076749)) (node (lf 1486230763086635018) (lf 675614718278418440) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1675407239156768820) (lf 9076897045045469675542) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 96217938927759) (lf 900809545872900120) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170917) (lf 8855193843688383250456) (lf 12148170917) (lf 12148170917)) (node (lf 1744981) (lf 8707502790911056789516) (lf 1744981) (lf 1744981)) (node (lf 68727732084829) (lf 9076599815166644076580) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 101165338640520) (lf 900827139132686376) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711622809) (lf 6346436652957855711262) (lf 16711622809) (lf 16711622809)) (node (lf 138003407790235) (lf 82472901722126) (lf 138003407790235) (lf 138003407790235)) (node (lf 3277079) (lf 9076897053841562697766) (lf 3277079) (lf 3277079))) (node (node (lf 1466531) (lf 918841538581725238) (lf 1466531) (lf 1466531)) (node (lf 516129) (lf 1098956383061966862) (lf 516129) (lf 516129)) (node (lf 136355549839560) (lf 891790798927478798) (lf 136355549839560) (lf 136355549839560)) (node (lf 3350935) (lf 9076743938051301589042) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1812045835) (lf 3244411) (lf 1812045835) (lf 1812045835)) (node (lf 104465417232550) (lf 5829855753602429288464) (lf 104465417232550) (lf 104465417232550)) (node (lf 100344827939109294114947140) (lf 9224110701968642834440) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69827109511255) (lf 9076545766473557393434) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849055752) (lf 878297595318222876) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424633258023) (lf 9371729699350954491928) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 7231862344203410636812) (lf 65426781003847) (lf 65426781003847)) (node (lf 14093889002893577404478) (lf 9224434976534976888868) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 120407194837147) (lf 837764099630121004) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221082) (lf 7896026205547059920926) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1761487) (lf 9076491716680959082510) (lf 1761487) (lf 1761487)) (node (lf 3391773) (lf 13154238532) (lf 3391773) (lf 3391773))) (node (node (lf 30239724216359) (lf 981886984287633466) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 14093533217) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314162220) (lf 6125012669280108625942) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3539273) (lf 1098986069003452484) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1597579) (lf 3342675) (lf 9076743951245441122378) (lf 1597579)) (node (lf 97318121824421) (lf 1080976071694614604) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899528711) (lf 6124949611188743929864) (lf 4899528711) (lf 4899528711)) (node (lf 8523735087) (lf 107762206408726) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017453136196747268) (lf 878287698908119056) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879686313) (lf 9297861658262689251352) (lf 11879686313) (lf 11879686313)) (node (lf 12322920481182758551566) (lf 137448081276936) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16712130745) (lf 9224254827052323602458) (lf 16712130745) (lf 16712130745))) (node (node (lf 1237015) (lf 756694358199435294) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 9150485864056349065240) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901719) (lf 108861046964236) (lf 8120901719) (lf 8120901719)) (node (lf 3318163) (lf 9224173768856100552742) (lf 3318163) (lf 3318163))) (node (node (lf 10537361549) (lf 918841538044854318) (lf 10537361549) (lf 10537361549)) (node (lf 12685058221) (lf 7527109343968265453608) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 9002758783581515202574) (lf 1990851) (lf 1990851)) (node (lf 3375401) (lf 135254024044626) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4764917767) (lf 3424615) (lf 4764917767) (lf 4764917767)) (node (lf 6789194545579406164104) (lf 981901277938794580) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135164195684672269221896) (lf 7453124191697502322696) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577880275) (lf 882787997719232534) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 1144003925214478352) (lf 1171471) (lf 1171471)) (node (lf 1089973376486105250) (lf 9371657641756916432920) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1728595) (lf 9224263824355973709832) (lf 1728595) (lf 1728595)) (node (lf 139105067229371) (lf 108862657576996) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 100066162573463) (lf 963877533244899358) (lf 100066162573463) (lf 100066162573463)) (node (lf 3825541145) (lf 6346391615862070296604) (lf 3825541145) (lf 3825541145)) (node (lf 12765696388745191374922) (lf 9076680866765797359628) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3293453) (lf 9002920926362240368678) (lf 3293453) (lf 3293453))) (node (node (lf 12819095707) (lf 954862087988478004) (lf 12819095707) (lf 12819095707)) (node (lf 8523341855) (lf 9371927876426256826426) (lf 8523341855) (lf 8523341855)) (node (lf 909351) (lf 801718806379905038) (lf 909351) (lf 909351)) (node (lf 3309875) (lf 882803390882021426) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79791760605869320014209028) (lf 3309941) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1062946280693858444) (lf 1117012567442522202) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 113813212455051) (lf 6125012661583527231496) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104933028053) (lf 7305649328194964455450) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 783713206245908618) (lf 954852741401444376) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16443187381) (lf 6420241640352802766872) (lf 16443187381) (lf 16443187381)) (node (lf 12544200349672429731908) (lf 7231799293808627335180) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 114852675792886373586534460) (lf 7453376408669798318116) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 32437673615371) (lf 927848736896958504) (lf 32437673615371) (lf 32437673615371)) (node (lf 34638576115739) (lf 6862945487022662680606) (lf 34638576115739) (lf 34638576115739)) (node (lf 8389369947) (lf 7453160223793056235534) (lf 8389369947) (lf 8389369947)) (node (lf 3408153) (lf 108863597101106) (lf 3408153) (lf 3408153))) (node (node (lf 1315075283132653572) (lf 963870386754863158) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 96718788214909369626001440) (lf 11140382753) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 136355549610152) (lf 909805197436993550) (lf 136355549610152) (lf 136355549610152)) (node (lf 3473729) (lf 1107983372787761202) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033385995) (lf 3375485) (lf 5033385995) (lf 5033385995)) (node (lf 104465350049934) (lf 7822104113566684741648) (lf 104465350049934) (lf 104465350049934)) (node (lf 130305886871749) (lf 7305658325498614562824) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523800631) (lf 108861986488346) (lf 8523800631) (lf 8523800631))) (node (node (lf 97316510998665) (lf 900809546141335580) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633159703) (lf 7896017195049270280216) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419557713788998) (lf 8707601870102859120652) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114816703) (lf 9224480012531250675748) (lf 17114816703) (lf 17114816703))) (node (node (lf 102815008776331) (lf 918841537910636588) (lf 102815008776331) (lf 102815008776331)) (node (lf 1126004372998078618) (lf 6715398561528040243240) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1695903) (lf 7231862345302922264590) (lf 1695903) (lf 1695903)) (node (lf 3359007) (lf 111063962566726) (lf 3359007) (lf 3359007))) (node (node (lf 10846928735012546469894) (lf 1135009371618508858) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 46734412128261) (lf 901153) (lf 46734412128261) (lf 46734412128261)) (node (lf 139104396091565) (lf 6125057705276382412822) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260747) (lf 7748542346939895201862) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 4630585349) (lf 3424599) (lf 1107996566927294538) (lf 4630585349)) (node (lf 97318121824393) (lf 1144026466477916236) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027664488512367419398) (lf 7305541231908302716936) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 13577380161132323242064) (lf 129752439291926) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 95118293049483) (lf 783715955024183312) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174686377) (lf 6641539518842936737816) (lf 16174686377) (lf 16174686377)) (node (lf 13893197967) (lf 9224173752363426136072) (lf 13893197967) (lf 13893197967)) (node (lf 69827377979483) (lf 945840591525789722) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 30238650327047) (lf 819744752982736926) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653869361651925142) (lf 7896134288639582126104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 9396142092) (lf 5973385241) (lf 5973385241)) (node (lf 3449251) (lf 882796793812254758) (lf 3449251) (lf 3449251))) (node (node (lf 103364630364300) (lf 963865988708352046) (lf 103364630364300) (lf 103364630364300)) (node (lf 16980091053) (lf 8043618178033072422952) (lf 16980091053) (lf 16980091053)) (node (lf 1941733) (lf 107761669537806) (lf 1941733) (lf 1941733)) (node (lf 3375405) (lf 135255768875116) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40134925950983) (lf 3342701) (lf 40134925950983) (lf 40134925950983)) (node (lf 11068316686594672459788) (lf 1135023665269669972) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13490512009) (lf 9002650693891923230728) (lf 13490512009) (lf 13490512009)) (node (lf 16309182643) (lf 891795196973989910) (lf 16309182643) (lf 16309182643))) (node (node (lf 43433863667727) (lf 878288798956634136) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538661834789) (lf 6715371531134182948888) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823505580115) (lf 9076861008551869251592) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372081034555501134042) (lf 11006754852) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1253401) (lf 1116982328389730334) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 9297870667660967264284) (lf 12416639145) (lf 12416639145)) (node (lf 16846119123) (lf 909804097925365772) (lf 16846119123) (lf 16846119123)) (node (lf 3244303) (lf 945847188595556390) (lf 3244303) (lf 3244303))) (node (node (lf 12819095695) (lf 1080962877555081268) (lf 12819095695) (lf 12819095695)) (node (lf 17114325179) (lf 693631317086257164) (lf 17114325179) (lf 17114325179)) (node (lf 1612353545167224870) (lf 8707745986390446866446) (lf 1612353545167224870) (lf 1612353545167224870)) (node (lf 3424565) (lf 7748524321546269409330) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060943) (lf 1135039060579942512) (lf 61026184060943) (lf 61026184060943)) (node (lf 8634058124478159274122) (lf 6125057697579801018376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104664330421) (lf 9076536759274302636058) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 927837191354310794) (lf 981891931351760920) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9002857885867424759972) (lf 6715398552731947221016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 6567734521552385032204) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105000128748) (lf 9076689887159191650340) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10404224882845128286218) (lf 981891932425502760) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 11585104751533025091610) (lf 7822176178857304195102) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241820701) (lf 6051225688587089690638) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 11946278962) (lf 3522841) (lf 3522841))) (node (node (lf 125905692598437) (lf 1116992774085738550) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548473) (lf 11945787425) (lf 1548473) (lf 1548473)) (node (lf 1941613) (lf 945833994456023054) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 891820485741428804) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10403045515) (lf 3473789) (lf 10403045515) (lf 10403045515)) (node (lf 7583703087) (lf 6198817656675055681552) (lf 7583703087) (lf 7583703087)) (node (lf 129756131049668) (lf 9002758780282980319240) (lf 129756131049668) (lf 129756131049668)) (node (lf 136905775308983) (lf 10335666202) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 96766755192968) (lf 927848736091652124) (lf 96766755192968) (lf 96766755192968)) (node (lf 101717107957911) (lf 7822239225953552613400) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650899) (lf 9224110704167666089996) (lf 16577650899) (lf 16577650899)) (node (lf 1056893) (lf 111061815083046) (lf 1056893) (lf 1056893))) (node (node (lf 837756402579759242) (lf 963877534184423468) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4094124061) (lf 6715425583125804515368) (lf 4094124061) (lf 4094124061)) (node (lf 1056861) (lf 8707601871202370748430) (lf 1056861) (lf 1056861)) (node (lf 3490079) (lf 134153707094086) (lf 3490079) (lf 3490079))) (node (node (lf 95668787273890) (lf 954873085252239432) (lf 95668787273890) (lf 95668787273890)) (node (lf 1459212463857246212) (lf 16509837430) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 9298240007368016167084) (lf 738672809643114518) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391821) (lf 9224281872839343685702) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1006706695) (lf 3440987) (lf 9224480033421971603530) (lf 1006706695)) (node (lf 11342766217) (lf 981897981551394894) (lf 11342766217) (lf 11342766217)) (node (lf 117661167575234) (lf 5534662808028219293704) (lf 117661167575234) (lf 117661167575234)) (node (lf 13577380161132188794928) (lf 137449020801046) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 112710479126669) (lf 918823943845543952) (lf 112710479126669) (lf 112710479126669)) (node (lf 168228903354419) (lf 7526983234382605828120) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465225) (lf 882780301137838088) (lf 5436465225) (lf 5436465225)) (node (lf 1702429936701104218) (lf 7305658340891777351716) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 10256632915856673923078) (lf 900827138461597726) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1515577) (lf 7896161310237346398232) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 7231925394598193938444) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 7748524314949199642662) (lf 3383707) (lf 3383707))) (node (node (lf 10551681742394114621454) (lf 1135002774548742190) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 4228341807) (lf 7896161319033439420456) (lf 4228341807) (lf 4228341807)) (node (lf 16443613413) (lf 129751902421006) (lf 16443613413) (lf 16443613413)) (node (lf 3522861) (lf 16778215534) (lf 3522861) (lf 3522861)))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577765) (lf 981902379597906006) (lf 130304007577765) (lf 130304007577765)) (node (lf 50033081294923) (lf 6124994647185017716744) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727597867061) (lf 9076743922658138800150) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 81605370723245044522893318) (lf 810737553325326360) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416622771) (lf 7600815246673852039192) (lf 12416622771) (lf 12416622771)) (node (lf 981902380739748034) (lf 6051171644292049518604) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9298289549712696230074) (lf 7305712384087305895972) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893321) (lf 783718705078321192) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 7600815248872875294748) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 1098955282677874700) (lf 16846119067) (lf 16846119067)) (node (lf 3522833) (lf 9003074048749571244070) (lf 3522833) (lf 3522833))) (node (node (lf 270361) (lf 837769597188259894) (lf 270361) (lf 270361)) (node (lf 12819226783) (lf 9529729038) (lf 12819226783) (lf 12819226783)) (node (lf 16712081609) (lf 9224254820455253835790) (lf 16712081609) (lf 16712081609)) (node (lf 3522871) (lf 8707773027779420438578) (lf 3522871) (lf 3522871)))) (node (node (node (lf 109962438312073) (lf 3162491) (lf 109962438312073) (lf 109962438312073)) (node (lf 11142328850567594819598) (lf 1144050655733727352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551710789) (lf 7748371176069194350600) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150688575524852891828) (lf 7305658335394219212826) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 44531361898505) (lf 734173611149213724) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772698647) (lf 7822203197156533583896) (lf 31339772698647) (lf 31339772698647)) (node (lf 134154714497220) (lf 9076491715581447454732) (lf 134154714497220) (lf 134154714497220)) (node (lf 2089087) (lf 9002920925262728740900) (lf 2089087) (lf 2089087))) (node (node (lf 10404369013426366930954) (lf 1144006675268616232) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 105015911276699) (lf 9297915704756752678942) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794263) (lf 7305604285601620901902) (lf 1794263) (lf 1794263)) (node (lf 3277083) (lf 108864805060676) (lf 3277083) (lf 3277083))) (node (node (lf 1026915284316102818) (lf 918836589504331834) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1614019) (lf 13288128545) (lf 1614019) (lf 1614019)) (node (lf 68726792233005) (lf 9076861011850404134926) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293509) (lf 9002920942854914785348) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 3288670225) (lf 9372062961325334003728) (lf 3288670225) (lf 3288670225)) (node (lf 129756131000460) (lf 107761266884616) (lf 129756131000460) (lf 129756131000460)) (node (lf 1117028513516011702) (lf 7231925402294775332890) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14295670937) (lf 981891931620196380) (lf 14295670937) (lf 14295670937)) (node (lf 135802102669463) (lf 9297978751853001097240) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 7305658327697637818380) (lf 135804116164759) (lf 135804116164759)) (node (lf 3187075) (lf 134151559610406) (lf 3187075) (lf 3187075))) (node (node (lf 981886983952621706) (lf 1144008874291871788) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8389107765) (lf 7896017203845363302440) (lf 8389107765) (lf 8389107765)) (node (lf 12987084339227268874272) (lf 91268994875406) (lf 12987084339227268874272) (lf 12987084339227268874272)) (node (lf 3227941) (lf 129755928952906) (lf 3227941) (lf 3227941))) (node (node (lf 26940786663461) (lf 1135017070347386952) (lf 26940786663461) (lf 26940786663461)) (node (lf 954875284611965122) (lf 909835981346619425) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9298240007367613317292) (lf 7231871356900223533078) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3359055) (lf 1062958371093446726) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90119) (lf 3227987) (lf 9076897071433748742214) (lf 90119)) (node (lf 10920724715757726105608) (lf 963882483530252364) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 47834058006599) (lf 1126034055919255668) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574767) (lf 9002758787979561713686) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 80999653353768227677749252) (lf 734170311808974864) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702697) (lf 7379400274593406222360) (lf 11879702697) (lf 11879702697)) (node (lf 61028197523471) (lf 9127706632) (lf 61028197523471) (lf 61028197523471)) (node (lf 113643749955258445950812216) (lf 7453367395972985421850) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14228553880) (lf 1134996726765027356) (lf 14228553880) (lf 14228553880)) (node (lf 135801968418967) (lf 7600959361861928157208) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 9224119711366920847372) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260675) (lf 7748434242956652068902) (lf 3260675) (lf 3260675))) (node (node (lf 10478164998020239958042) (lf 900815593925050414) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685107373) (lf 8043600163634562908200) (lf 12685107373) (lf 12685107373)) (node (lf 1990891) (lf 7748380186566983991310) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 129756465823826) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617368583) (lf 3473761) (lf 1126034055449444462) (lf 2617368583)) (node (lf 11342749833) (lf 1144027565989544014) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 6567680476157833232392) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443662547) (lf 9076599807470062682134) (lf 16443662547) (lf 16443662547))) (node (node (lf 918828891648401546) (lf 1080953530431176720) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133603213615283) (lf 8855148807692109463576) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436448785) (lf 891787500392595464) (lf 5436448785) (lf 5436448785)) (node (lf 140204713140467) (lf 9224119724561060380708) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 100615985504407) (lf 954852741804097566) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639465) (lf 9371927857734559154200) (lf 3825639465) (lf 3825639465)) (node (lf 50033349713947) (lf 7453367388276404027404) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 9224263840848648126502) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 918833290969448500) (lf 10671579287) (lf 10671579287)) (node (lf 8523341879) (lf 7896026217641687826484) (lf 8523341879) (lf 8523341879)) (node (lf 15369543845) (lf 7305712371992677990414) (lf 15369543845) (lf 15369543845)) (node (lf 3195187) (lf 7453367409167124955186) (lf 3195187) (lf 3195187)))) (node (node (node (lf 79791760533807327459983364) (lf 3178869) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304812884109) (lf 1144031964036055126) (lf 130304812884109) (lf 130304812884109)) (node (lf 1486237360156401674) (lf 9002686722688942260232) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1675405039931916340) (lf 9224480004834669281302) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 113811198713999) (lf 918823944382414872) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702322573477) (lf 9150341748868272947224) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972369477) (lf 639588120282644492) (lf 48933972369477) (lf 48933972369477)) (node (lf 114852675792889672658419804) (lf 7453367401470543560740) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 918826693899681832) (lf 1269787) (lf 1269787)) (node (lf 9150418326558640242840) (lf 6420223629252828135454) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1126020317460381850) (lf 6567716508253387145230) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293463) (lf 9224471006431507546150) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 927841589735833654) (lf 1351717) (lf 1351717)) (node (lf 499769) (lf 10066599958) (lf 499769) (lf 499769)) (node (lf 136355549839528) (lf 9076689875064563744782) (lf 136355549839528) (lf 136355549839528)) (node (lf 3375425) (lf 9224317890641246437426) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5033271307) (lf 3277179) (lf 5033271307) (lf 5033271307)) (node (lf 96768768655502) (lf 6420151563962208682000) (lf 96768768655502) (lf 96768768655502)) (node (lf 100344237589254090412032012) (lf 91268592222216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69827109511223) (lf 9224119719063502241818) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 79724190736521) (lf 810737553593761820) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258007) (lf 6715425574329711493144) (lf 65424633258007) (lf 65424633258007)) (node (lf 47834326425623) (lf 7305649320498383061004) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093889002893308969022) (lf 1098968476817408036) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 102814874558603) (lf 900814494413422636) (lf 102814874558603) (lf 102814874558603)) (node (lf 1126004373065261234) (lf 8043618172535514284062) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 2089175) (lf 6125057700878335901710) (lf 2089175) (lf 2089175)) (node (lf 3440925) (lf 134153572876356) (lf 3440925) (lf 3440925))) (node (node (lf 3154452519) (lf 981891933633462330) (lf 3154452519) (lf 3154452519)) (node (lf 46734412161093) (lf 14093918290) (lf 46734412161093) (lf 46734412161093)) (node (lf 1639378441399271468) (lf 84672461881366) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3162443) (lf 1107993268392411204) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 13020446858) (lf 3391829) (lf 9224317903835385970762) (lf 13020446858)) (node (lf 101716168335525) (lf 1117004868713644108) (lf 101716168335525) (lf 101716168335525)) (node (lf 5839118407) (lf 76974940848136) (lf 5839118407) (lf 5839118407)) (node (lf 7449731119) (lf 108861718052886) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720907) (lf 734173610343907344) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879686289) (lf 6198817661073102192664) (lf 11879686289) (lf 11879686289)) (node (lf 12322920481182758518798) (lf 7231925392399170682888) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16712114361) (lf 7453376403172240179226) (lf 16712114361) (lf 16712114361))) (node (node (lf 30238650343447) (lf 774708756708950046) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 9298059816646293913624) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 111060070252556) (lf 5973401625) (lf 5973401625)) (node (lf 3326211) (lf 7305793449980110340134) (lf 3326211) (lf 3326211))) (node (node (lf 12684861595) (lf 927837191689322542) (lf 12684861595) (lf 12684861595)) (node (lf 12685058205) (lf 7600896320263237877800) (lf 12685058205) (lf 12685058205)) (node (lf 1990819) (lf 9076545759876487626766) (lf 1990819) (lf 1990819)) (node (lf 3424553) (lf 137453047332946) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 981901280086278228) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039095304) (lf 7748272096877392019464) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16577880243) (lf 9076680872263355498518) (lf 16577880243) (lf 16577880243))) (node (node (lf 25840603766799) (lf 734172511369134104) (lf 25840603766799) (lf 25840603766799)) (node (lf 1089973376620322978) (lf 6346436649659320827928) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 50033618231379) (lf 909801898902110216) (lf 50033618231379) (lf 50033618231379)) (node (lf 139105067163835) (lf 111061680865316) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 117658348617879) (lf 981874339568369694) (lf 117658348617879) (lf 117658348617879)) (node (lf 8120639529) (lf 6641539521041959993372) (lf 8120639529) (lf 8120639529)) (node (lf 12765696388745191374874) (lf 7453376395475658784780) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3326221) (lf 9076707902657212792870) (lf 3326221) (lf 3326221))) (node (node (lf 105014031999119) (lf 963869287243235380) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325111) (lf 9298122893429356281928) (lf 12819325111) (lf 12819325111)) (node (lf 974919) (lf 9076599803072016171022) (lf 974919) (lf 974919)) (node (lf 3326259) (lf 9076680887656518287410) (lf 3326259) (lf 3326259)))) (node (node (node (lf 92919001391241) (lf 3342709) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062952877965025420) (lf 1135026963804553306) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8634058124478226456770) (lf 84671522357256) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104933028021) (lf 7453223280784909303834) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 927828394321764490) (lf 963859940656201752) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685058213) (lf 7600833261072361553944) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230546) (lf 6051225687487578062860) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139105067245805) (lf 8707755005684329529380) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 50029859659787) (lf 954855490918711336) (lf 50029859659787) (lf 50029859659787)) (node (lf 67623924949019) (lf 7379454321087469649950) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869853) (lf 8707538820807587446798) (lf 6241869853) (lf 6241869853)) (node (lf 3424537) (lf 111062620389426) (lf 3424537) (lf 3424537))) (node (node (lf 1315079681179164676) (lf 963877534855512118) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1564861) (lf 891803990382395425) (lf 1564861) (lf 1564861)) (node (lf 16846266603) (lf 9002920913168100835342) (lf 16846266603) (lf 16846266603)) (node (lf 3506497) (lf 1125997771565678642) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 7895891089861657165840) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 7748380183268449107976) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826975031351) (lf 111061009776666) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 792713258540826760) (lf 918823944650850332) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93696104730989123407855654) (lf 6863008534118911098904) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713788950) (lf 738667312084975628) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783935) (lf 97867675353126) (lf 17114783935) (lf 17114783935))) (node (node (lf 120407194820747) (lf 927836092177694764) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548349) (lf 7600842277067709333544) (lf 1548349) (lf 1548349)) (node (lf 2089119) (lf 7305649321597894688782) (lf 2089119) (lf 2089119)) (node (lf 3408159) (lf 115462009143366) (lf 3408159) (lf 3408159))) (node (node (lf 100617059377319) (lf 1144016570873266234) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459212463857270853) (lf 1056878) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 132507057627309) (lf 90170020102166) (lf 132507057627309) (lf 132507057627309)) (node (lf 3293515) (lf 909835983762571334) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 2483134469) (lf 3178841) (lf 1126010965705211978) (lf 2483134469)) (node (lf 11879653543) (lf 954876383787122766) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 8707493781512778776584) (lf 118211393167559) (lf 118211393167559)) (node (lf 13577380161132323242032) (lf 10067230742) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 112710479093899) (lf 810737552788455440) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174686353) (lf 6715326495137909162008) (lf 16174686353) (lf 16174686353)) (node (lf 13893165199) (lf 7305793433487435923464) (lf 13893165199) (lf 13893165199)) (node (lf 69827377979451) (lf 1098962979259269146) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47830836371463) (lf 837759151492251678) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076626847213796245654) (lf 8043708241229526974488) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 134149814779916) (lf 5973286937) (lf 5973286937)) (node (lf 3482023) (lf 9076680881059448520742) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 981880387217866798) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 9150485872852442087464) (lf 16980091037) (lf 16980091037)) (node (lf 2007269) (lf 108861181181966) (lf 2007269) (lf 2007269)) (node (lf 3391789) (lf 137454792163436) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 13745036271621) (lf 13745036271621)) (node (lf 11068532865973856010252) (lf 1135023667417153620) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13490495625) (lf 9076437670186895654920) (lf 13490495625) (lf 13490495625)) (node (lf 9224480056519836713138) (lf 9076689879462610255894) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 81605370651179753903570950) (lf 756694357796782104) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 64324987412517) (lf 6862945483724127797272) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823505596499) (lf 1098953083654619144) (lf 185823505596499) (lf 185823505596499)) (node (lf 9372081034555501134010) (lf 134151425392676) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10330573028833030774806) (lf 1134996726899245086) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416639129) (lf 9371657643955939688476) (lf 12416639129) (lf 12416639129)) (node (lf 14698569883) (lf 9076707888363561631756) (lf 14698569883) (lf 14698569883)) (node (lf 3440913) (lf 9076743931454231822374) (lf 3440913) (lf 3440913))) (node (node (lf 855771350710796430) (lf 1116991674574110772) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292335) (lf 9395511308) (lf 12819292335) (lf 12819292335)) (node (lf 16711983305) (lf 882783599672721422) (lf 16711983305) (lf 16711983305)) (node (lf 3359031) (lf 8707755013380910923826) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92369178460297) (lf 3449251) (lf 92369178460297) (lf 92369178460297)) (node (lf 34637770711055) (lf 1144046257687216240) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 90169080578056) (lf 1679437) (lf 1679437)) (node (lf 9298276040563618513108) (lf 9224110711864247484442) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1187857) (lf 1080953530968047640) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 6862972505321892069400) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 7231817308207136849932) (lf 14295916741) (lf 14295916741)) (node (lf 139105000128700) (lf 9224263839749136498724) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10404368998033204142090) (lf 1080956280485314600) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 103916399648923) (lf 7895963155152276619294) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369933) (lf 6125012664882062114830) (lf 8389369933) (lf 8389369933)) (node (lf 3162395) (lf 134152364916786) (lf 3162395) (lf 3162395))) (node (node (lf 125906229469349) (lf 1135007172595253302) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548465) (lf 11946434610) (lf 1548465) (lf 1548465)) (node (lf 68727060930637) (lf 9076743918260092289038) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195205) (lf 9076689904751377694788) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 3288703017) (lf 9371729694952907980816) (lf 3288703017) (lf 3288703017)) (node (lf 112713499443340) (lf 9076545756577952743432) (lf 112713499443340) (lf 112713499443340)) (node (lf 140204310192311) (lf 134150754304026) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 96766755176584) (lf 954852741669879836) (lf 96766755176584) (lf 96766755176584)) (node (lf 135802102669491) (lf 7896026202248525037592) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134423) (lf 91268860657676) (lf 14430134423) (lf 14430134423)) (node (lf 1056889) (lf 115459861659686) (lf 1056889) (lf 1056889))) (node (node (lf 981871590655615114) (lf 981891932693938220) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8389107771) (lf 7379508369780556333096) (lf 8389107771) (lf 8389107771)) (node (lf 729169) (lf 738668411596603406) (lf 729169) (lf 729169)) (node (lf 3522847) (lf 135253218738246) (lf 3522847) (lf 3522847))) (node (node (lf 100066833784994) (lf 963880282359513160) (lf 100066833784994) (lf 100066833784994)) (node (lf 117111747322053) (lf 16778215457) (lf 117111747322053) (lf 117111747322053)) (node (lf 8855504637150434525356) (lf 9076536757075279380502) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3457357) (lf 945864780781600838) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1543577607) (lf 3318163) (lf 1098993765584846930) (lf 1543577607)) (node (lf 97318121808009) (lf 1080977171206242382) (lf 97318121808009) (lf 97318121808009)) (node (lf 117661570228418) (lf 5682236760618164142088) (lf 117661570228418) (lf 117661570228418)) (node (lf 16175177905) (lf 7305712376390724501526) (lf 16175177905) (lf 16175177905))) (node (node (lf 112711552868493) (lf 927831143100301328) (lf 112711552868493) (lf 112711552868493)) (node (lf 168229171789875) (lf 7600770210677578252312) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965263) (lf 9002893888271801679880) (lf 7583965263) (lf 7583965263)) (node (lf 1702429936701104186) (lf 7453232293481722200100) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 10256777031044749778950) (lf 918823944785068062) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 3825655861) (lf 8043744270026546003992) (lf 3825655861) (lf 3825655861)) (node (lf 67626206978131) (lf 7305712370893166362636) (lf 67626206978131) (lf 67626206978131)) (node (lf 3178761) (lf 8707755006783841157158) (lf 3178761) (lf 3178761))) (node (node (lf 10551816850933027127318) (lf 1144009973803499566) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4228341791) (lf 8043744278822639026216) (lf 4228341791) (lf 4228341791)) (node (lf 15906676933) (lf 9530359822) (lf 15906676933) (lf 15906676933)) (node (lf 3359023) (lf 135256305746036) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577741) (lf 1080981569252753494) (lf 130304007577741) (lf 130304007577741)) (node (lf 50032947060747) (lf 82472499068936) (lf 50032947060747) (lf 50032947060747)) (node (lf 66528305913909) (lf 9224317875248083648534) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87420906365067) (lf 819744752580083736) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025331) (lf 7822176175558769311768) (lf 134702591025331) (lf 134702591025331)) (node (lf 1089988771796639938) (lf 6124958620587021942796) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9372076526007534436538) (lf 7453286336677250744356) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 12416393367) (lf 810740302842593320) (lf 12416393367) (lf 12416393367)) (node (lf 16711622837) (lf 7822338307344378200092) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855819) (lf 1107962482066833420) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162391) (lf 9076861025044543668262) (lf 3162391) (lf 3162391))) (node (node (lf 270353) (lf 900819991971561526) (lf 270353) (lf 270353)) (node (lf 17114325167) (lf 9530515470) (lf 17114325167) (lf 17114325167)) (node (lf 16712081577) (lf 7453376396575170412558) (lf 16712081577) (lf 16712081577)) (node (lf 3359035) (lf 909824988646293554) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900812294652559497) (lf 3187075) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 97318524477583) (lf 1144052854756982908) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 738665113061720072) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298262528114529304756) (lf 7453232287984164061210) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 82208726765350394861289480) (lf 878288799225069596) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 34638307680295) (lf 7895990173451506008088) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 6125057699778824273932) (lf 1761367) (lf 1761367)) (node (lf 69827243729007) (lf 9224281854147646013476) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10404369013426501148682) (lf 783720904101576748) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 138001528610995) (lf 7527055295275178770462) (lf 138001528610995) (lf 138001528610995)) (node (lf 1794255) (lf 8707556835206096961550) (lf 1794255) (lf 1794255)) (node (lf 3293467) (lf 111063828348996) (lf 3293467) (lf 3293467))) (node (node (lf 1026919682362613922) (lf 927843788759089210) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1630403) (lf 13288611910) (lf 1630403) (lf 1630403)) (node (lf 1639378441600868428) (lf 1098956382189502478) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3342661) (lf 9076707919149887209540) (lf 3342661) (lf 3342661)))) (node (node (node (lf 24740957921293) (lf 3441023) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703081) (lf 5829873772398985314328) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 108860778528776) (lf 1695823) (lf 1695823)) (node (lf 1144050661371592886) (lf 7305712378589747757082) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14295670941) (lf 1080953531236483100) (lf 14295670941) (lf 14295670941)) (node (lf 105015642841255) (lf 9371765728147973521432) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577650887) (lf 8707610877302113878028) (lf 16577650887) (lf 16577650887)) (node (lf 3195139) (lf 135251071254566) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 810743601377476654) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 8043591156435308150824) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 6567788565847425204238) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 13556891722) (lf 3260709) (lf 3260709))) (node (node (lf 31338833174565) (lf 1144024267454660680) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878649893058) (lf 909835985037639750) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8523751535) (lf 7305658333195195957270) (lf 8523751535) (lf 8523751535)) (node (lf 3408207) (lf 9003074066341757288518) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 141837671120900) (lf 3277139) (lf 9224471024023693590598) (lf 141837671120900)) (node (lf 10920724719606218145800) (lf 981896879892283468) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5302198343) (lf 5534653800828964536328) (lf 5302198343) (lf 5302198343)) (node (lf 62129856700463) (lf 9076545764274534137878) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 81000833945388945089052676) (lf 878285499884830736) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702673) (lf 7600761203478323494936) (lf 11879702673) (lf 11879702673)) (node (lf 12322920481182758551622) (lf 134149546344456) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13872528070710259286072) (lf 7748515301152875118618) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14228553884) (lf 1135014318951071772) (lf 14228553884) (lf 14228553884)) (node (lf 105015642742935) (lf 7896107267041817853976) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 97865930522636) (lf 5973401685) (lf 5973401685)) (node (lf 3285391) (lf 801732000519438374) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 900827139535339566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 9150404808059149271080) (lf 12685107357) (lf 12685107357)) (node (lf 1925315) (lf 8707610878401625505806) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 14093762642) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 1126035154961088622) (lf 4764852231)) (node (lf 11879653513) (lf 963886879429279828) (lf 11879653513) (lf 11879653513)) (node (lf 44535120437257) (lf 7231763262812585050120) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443662515) (lf 7305793441184017317910) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828892453707914) (lf 1134996725959720976) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 837769598330101922) (lf 9150296712871999160344) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 7583965257) (lf 9002902895471056437256) (lf 7583965257) (lf 7583965257)) (node (lf 140204713140459) (lf 97867541135396) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 118209782161559) (lf 954870333990141982) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 9372062965723380514840) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694811) (lf 7748515293456293724172) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178765) (lf 7748542329347709157414) (lf 3178765) (lf 3178765))) (node (node (lf 105014032031887) (lf 927840490224205876) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228243487) (lf 8855364999165921312826) (lf 4228243487) (lf 4228243487)) (node (lf 974959) (lf 7453286324582622838798) (lf 974959) (lf 974959)) (node (lf 3227955) (lf 7748515314347014651954) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79791760605864921497911300) (lf 3228021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 846773498580074636) (lf 1080983770423492698) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1486237360290619402) (lf 9076473698983914684424) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1675407238955171892) (lf 90170288537626) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 96217938911371) (lf 927831143637172248) (lf 96217938911371) (lf 96217938911371)) (node (lf 16443154611) (lf 9297915701458217795608) (lf 16443154611) (lf 16443154611)) (node (lf 51132995625029) (lf 9002650696090946486284) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672658288700) (lf 882795694300626980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 32437673631771) (lf 918841537642201128) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 6641584558137745408030) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 7231799294908138962958) (lf 6241869909) (lf 6241869909)) (node (lf 3326231) (lf 9224480013630762303526) (lf 3326231) (lf 3326231))) (node (node (lf 29140078370853) (lf 927848737836482614) (lf 29140078370853) (lf 29140078370853)) (node (lf 1056829) (lf 10335035418) (lf 1056829) (lf 1056829)) (node (lf 131956697792680) (lf 7748542316153569624078) (lf 131956697792680) (lf 131956697792680)) (node (lf 3408193) (lf 9076861031641613434930) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1812062219) (lf 3309947) (lf 1812062219) (lf 1812062219)) (node (lf 104465417232526) (lf 6641512492847125954576) (lf 104465417232526) (lf 104465417232526)) (node (lf 100344827939109294114947084) (lf 6567788562548890320904) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121147479) (lf 97866870046746) (lf 8121147479) (lf 8121147479))) (node (node (lf 97316511015053) (lf 819744752848519196) (lf 97316511015053) (lf 97316511015053)) (node (lf 34638307581975) (lf 7379508360984463310872) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426781003799) (lf 7453223273088327909388) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114816759) (lf 1107975676206366756) (lf 17114816759) (lf 17114816759))) (node (node (lf 120407060603019) (lf 900827139401121836) (lf 120407060603019) (lf 120407060603019)) (node (lf 1126004373065261210) (lf 7600833269868454576168) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1761439) (lf 90169483231246) (lf 1761439) (lf 1761439)) (node (lf 3473693) (lf 135253084520516) (lf 3473693) (lf 3473693))) (node (node (lf 3691323431) (lf 1080966176089964602) (lf 3691323431) (lf 3691323431)) (node (lf 42336097181701) (lf 15838576673) (lf 42336097181701) (lf 42336097181701)) (node (lf 139104127639757) (lf 693636813369327638) (lf 139104127639757) (lf 139104127639757)) (node (lf 3195211) (lf 1126007667170328644) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 872488965) (lf 3424597) (lf 9224434997425697816650) (lf 872488965)) (node (lf 92919941079177) (lf 1135019267223158860) (lf 92919941079177) (lf 92919941079177)) (node (lf 47834057990151) (lf 6567671468958578475016) (lf 47834057990151) (lf 47834057990151)) (node (lf 69826438094895) (lf 111060741341206) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 95117487743115) (lf 756694357259911184) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686381) (lf 6346391613663047041048) (lf 16174686381) (lf 16174686381)) (node (lf 13893198023) (lf 801715507845021704) (lf 13893198023) (lf 13893198023)) (node (lf 136905708437688) (lf 7748524308352129875994) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 47830836387863) (lf 783715955963707422) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 9371846792941266337816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 115458116829196) (lf 5973385289) (lf 5973385289)) (node (lf 3350935) (lf 7453367402570055188518) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 927848737299611694) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091061) (lf 7822257249148155150376) (lf 16980091061) (lf 16980091061)) (node (lf 1597603) (lf 9224119712466432475150) (lf 1597603) (lf 1597603)) (node (lf 3457321) (lf 15838593132) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 33538124849165) (lf 1080980469741125716) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 8707502788712033533960) (lf 13490512069) (lf 13490512069)) (node (lf 16846315731) (lf 7453376400973216923670) (lf 16846315731) (lf 16846315731))) (node (node (lf 43432789811215) (lf 878287699444989976) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 6420223625954293252120) (lf 1482805) (lf 1482805)) (node (lf 1522266157846528083) (lf 1062924286232985608) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139105067032763) (lf 115459727441956) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 117659959230615) (lf 981891931754414110) (lf 117659959230615) (lf 117659959230615)) (node (lf 8120639513) (lf 6862900449926877265948) (lf 8120639513) (lf 8120639513)) (node (lf 12765696388745191309338) (lf 7748524300655548481548) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3162383) (lf 9224281855247157641254) (lf 3162383) (lf 3162383))) (node (node (lf 10671546511) (lf 981883685752750132) (lf 10671546511) (lf 10671546511)) (node (lf 12819325103) (lf 9298113888429124780108) (lf 12819325103) (lf 12819325103)) (node (lf 974887) (lf 7305793436785970806798) (lf 974887) (lf 974887)) (node (lf 3375413) (lf 9224254840246463135794) (lf 3375413) (lf 3375413)))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763625100) (lf 1144034163059310682) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8634004080183119200394) (lf 7231817306008113594376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905641074869) (lf 7748371185964799000602) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 927837190414786698) (lf 963877532842246168) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16443220149) (lf 7895981166252251250712) (lf 16443220149) (lf 16443220149)) (node (lf 12544308438262509879364) (lf 6125012663782550487052) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139105067245757) (lf 891802893555384356) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 50031738740763) (lf 963862690173468712) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751533025091634) (lf 7527028273677414498334) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241820749) (lf 675618016813301774) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 115460666966066) (lf 3473689) (lf 3473689))) (node (node (lf 1315079681447600132) (lf 981884785264377910) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1564857) (lf 891803994342080550) (lf 1564857) (lf 1564857)) (node (lf 15906726091) (lf 9076707889463073259534) (lf 15906726091) (lf 15906726091)) (node (lf 3522881) (lf 7453376426261984362564) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (node (lf 3288719405) (lf 8043465042451602014224) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871693) (lf 8707610875103090622472) (lf 130305886871693) (lf 130305886871693)) (node (lf 140204444672215) (lf 115459056353306) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 79724123619464) (lf 918841536836894748) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407757334) (lf 7379517368183718068248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419557713690646) (lf 9002749775282748817420) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 140204511772862) (lf 107763280150566) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 120409073901723) (lf 927848737165393964) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124085) (lf 7895990182247599030312) (lf 4094124085) (lf 4094124085)) (node (lf 1144034166482518174) (lf 7453223274187839537166) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3440927) (lf 129755660517446) (lf 3440927) (lf 3440927))) (node (node (lf 819750800968704162) (lf 927851485340483656) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1459208065542299652) (lf 16375513121) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 139104127393965) (lf 6567779563046216957974) (lf 139104127393965) (lf 139104127393965)) (node (lf 3342667) (lf 9002920943954426413126) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 4630618117) (lf 3359067) (lf 9076897073632771997770) (lf 4630618117)) (node (lf 101716168335497) (lf 963883583041880142) (lf 101716168335497) (lf 101716168335497)) (node (lf 963883583378350274) (lf 630578722004631560) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 111225898279995991998988336) (lf 134150485868566) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 112711552835723) (lf 819744752043212816) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 6862900447727854010392) (lf 1466419) (lf 1466419)) (node (lf 113813011087502) (lf 7453367386077380771848) (lf 113813011087502) (lf 113813011087502)) (node (lf 68727731871803) (lf 91270471270436) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 47832447049751) (lf 878304192522305566) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 9150512885654113337368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901657) (lf 135249326424076) (lf 8120901657) (lf 8120901657)) (node (lf 3514795) (lf 9224254833649393369126) (lf 3514795) (lf 3514795))) (node (node (lf 17044242358287) (lf 1080959579020197934) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 7822347321140702724136) (lf 1564735) (lf 1564735)) (node (lf 1876165) (lf 111060204470286) (lf 1876165) (lf 1876165)) (node (lf 3457325) (lf 16375513198) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541129293829) (lf 3375473) (lf 22541129293829) (lf 22541129293829)) (node (lf 90673421238059478307602444) (lf 1144030864524427348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 110514207752328) (lf 9224011622776840503304) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007157) (lf 9002920917566147346454) (lf 2007157) (lf 2007157))) (node (node (lf 81605370723237347941498886) (lf 878294296514854936) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11363464596172608782372) (lf 7379454317788934766616) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 120410953392339) (lf 9224470989938833129480) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372081034555501002938) (lf 135250937036836) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 84628054252200188107210760) (lf 1135014319085289502) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622839) (lf 6420223628153316507676) (lf 16711622839) (lf 16711622839)) (node (lf 16846119115) (lf 1062926485256241164) (lf 16846119115) (lf 16846119115)) (node (lf 3457297) (lf 9224317884044176670758) (lf 3457297) (lf 3457297))) (node (node (lf 270367) (lf 1135006073083625524) (lf 270367) (lf 270367)) (node (lf 12819292319) (lf 738668412871671822) (lf 12819292319) (lf 12819292319)) (node (lf 16711983273) (lf 9002893891570336563214) (lf 16711983273) (lf 16711983273)) (node (lf 3408183) (lf 891810590136778802) (lf 3408183) (lf 3408183)))) (node (node (node (lf 109961364504713) (lf 3506553) (lf 109961364504713) (lf 109961364504713)) (node (lf 61026049777679) (lf 1135043456478969976) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 7231862342004387381256) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298276040563618513076) (lf 91269800181786) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9346855575561) (lf 1135014318682636312) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 7379481339386699038744) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416787) (lf 7748326142271943819276) (lf 16443416787) (lf 16443416787)) (node (lf 139105000063164) (lf 7748542328248197529636) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10404369013426501156891) (lf 1116985077504344104) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 138001394393267) (lf 8043537107742221467678) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241755165) (lf 84671925010446) (lf 6241755165) (lf 6241755165)) (node (lf 3195163) (lf 135251876560946) (lf 3195163) (lf 3195163))) (node (node (lf 125906229502117) (lf 1144014371850010678) (lf 125906229502117) (lf 125906229502117)) (node (lf 1515697) (lf 13153894433) (lf 1515697) (lf 1515697)) (node (lf 68727060930605) (lf 1062927584767868942) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 7748542345840383574084) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 3288702993) (lf 8043618164838932889616) (lf 3288702993) (lf 3288702993)) (node (lf 129756131049612) (lf 9224119709167897591816) (lf 129756131049612) (lf 129756131049612)) (node (lf 1144050661371822294) (lf 135250265948186) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 12147990681) (lf 963859940924637212) (lf 12147990681) (lf 12147990681)) (node (lf 101717107859607) (lf 8043600154838469885976) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 6567788564747913576460) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056881) (lf 129753513033766) (lf 1056881) (lf 1056881))) (node (node (lf 981886983952629915) (lf 1080958479508570156) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074925) (lf 7600869298665473605672) (lf 4094074925) (lf 4094074925)) (node (lf 1056857) (lf 9002749776382260445198) (lf 1056857) (lf 1056857)) (node (lf 3178789) (lf 137452242026566) (lf 3178789) (lf 3178789))) (node (node (lf 100067236438178) (lf 963880284506996808) (lf 100067236438178) (lf 100067236438178)) (node (lf 125907840344261) (lf 16778272890) (lf 125907840344261) (lf 125907840344261)) (node (lf 9298240007368015970476) (lf 91269531746326) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3490125) (lf 9076743949046417866822) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 2617319431) (lf 3375457) (lf 1108000964973805650) (lf 2617319431)) (node (lf 11879653541) (lf 1080977173353726030) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 6051171642093026263048) (lf 1646665) (lf 1646665)) (node (lf 16175169712) (lf 7453286328980669349910) (lf 16175169712) (lf 16175169712))) (node (node (lf 112711552966797) (lf 927848735286345744) (lf 112711552966797) (lf 112711552966797)) (node (lf 168229171806259) (lf 7822131139562495524888) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436465169) (lf 9076680864566774104072) (lf 5436465169) (lf 5436465169)) (node (lf 13946306041455445753914) (lf 747687705479266340) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 10256777044239291973655) (lf 918841536971112478) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 3825655849) (lf 9150548914451132366872) (lf 3825655849) (lf 3825655849)) (node (lf 51133398278171) (lf 801717706868277260) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211529) (lf 891803993067012134) (lf 3211529) (lf 3211529))) (node (node (lf 10551816850933027127310) (lf 819754099167117364) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8523341883) (lf 9150548923247225389096) (lf 8523341883) (lf 8523341883)) (node (lf 15906676901) (lf 134149948997646) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 137455329034356) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460010125) (lf 1117010366271782998) (lf 103915460010125) (lf 103915460010125)) (node (lf 1486237360290627659) (lf 6567716504954852261896) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727329169461) (lf 1098960780236013590) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96216999387275) (lf 837759151089598488) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058227) (lf 7895963151853741735960) (lf 12685058227) (lf 12685058227)) (node (lf 1089990970819895490) (lf 78074720927756) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 2072701) (lf 7748434241857140441124) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462601) (lf 819747502097350696) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416524441) (lf 9298077833243826683932) (lf 12416524441) (lf 12416524441)) (node (lf 120410684874907) (lf 9076897039547911536652) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 9224434977634488516646) (lf 3211543) (lf 3211543))) (node (node (lf 1351843) (lf 900827140072210486) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 801718807654973454) (lf 17114325151) (lf 17114325151)) (node (lf 16174882985) (lf 7748524301755060109326) (lf 16174882985) (lf 16174882985)) (node (lf 3391803) (lf 9076707909254282559538) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3195259) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 1144052856904466556) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710733) (lf 9002749773083725561864) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298276040562678857908) (lf 7748380193164053757978) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 82209907356971112272592904) (lf 774708756574732316) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 34638307680279) (lf 8043564126041450856472) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106587207) (lf 90169349013516) (lf 48934106587207) (lf 48934106587207)) (node (lf 115457138711704186634747966) (lf 945846089083928612) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 87421711769739) (lf 810742501865848876) (lf 87421711769739) (lf 87421711769739)) (node (lf 138001528610971) (lf 6715425577628246376478) (lf 138001528610971) (lf 138001528610971)) (node (lf 2089179) (lf 693632415322816526) (lf 2089179) (lf 2089179)) (node (lf 3326235) (lf 115461874925636) (lf 3326235) (lf 3326235))) (node (node (lf 1026919682631049378) (lf 954865386523361338) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663171) (lf 13556596769) (lf 1663171) (lf 1663171)) (node (lf 1639378441600868396) (lf 1107963581578461198) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3342663) (lf 9224281871739832057924) (lf 3342663) (lf 3342663)))) (node (node (node (lf 42333143965709) (lf 3473791) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703057) (lf 6198808653873847435288) (lf 7583703057) (lf 7583703057)) (node (lf 61028197556295) (lf 111059801817096) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144050111280234678) (lf 7748434236359582302234) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12080873624) (lf 1080971123422527516) (lf 12080873624) (lf 12080873624)) (node (lf 105015642841239) (lf 7379535382582227583000) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430036119) (lf 747674511339733004) (lf 14430036119) (lf 14430036119)) (node (lf 3219847) (lf 137450094542886) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569883) (lf 819750800632234030) (lf 51131384569883) (lf 51131384569883)) (node (lf 8389107757) (lf 7600878305864728363048) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 7231871352502177021966) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 134153975529546) (lf 3309861) (lf 3309861))) (node (node (lf 22542605918217) (lf 1144024269602144328) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276696404162) (lf 108859033698337) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7584211023) (lf 7453232285785140805654) (lf 7584211023) (lf 7584211023)) (node (lf 3457359) (lf 9224434995226674561094) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p36864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e7a2f1c4c11f0d177e0e18f630aef0f6c00644eb8022003c0de80d9006e00d43c2844101b6004c2d587e888cb1f2c2a68011001e06f406c8037006a065c3c2844105ce0b6c0bf817d20fe07a40c4871b0ec61d9c3fd88110e221c543e387f521121bdc2bb8037006a065c3c282eb01aa004c00880030002119405d872f0e661bec381882d0e8204742d885df09d6149475d44658dee15dc01b8035032e1e1417580db01aa004c007801108fa119441c86fb105a178c75d84810a4a2f642418be497b3028c5ec847117d12f9642f8bf317ca13dc5ee48398f0a0bac000873d023a16ac2d884eb0a4a121a232c43b08c91f2e008800f037a036401b8035032e1e14220817f02fa036c06a8013000600043e580bb0e5e1cc437d86ff105a1d5c3f3815d088e0dcc2d588391d7741e40388ebb20e30b0c75647cb88fa004400781bd01b200dc01a81970f0a11040be80d50026000c00087cb06e60e040ae87550eae1d6c37d86ff0e0e20b439f87eb023a13742d585b12116217c05080a308aa1114838441787ba105a845c5e508aa028c42fc00b083a3dc23e5c011001e06f406c8037006a065c3c2844105ce0b6c0bf80db0026000c83f81e90e361ef43fd88770f96217c0ae875b0e0e1fac2d585b1090e11142ab846903121fd441f876690bf003c0de80d9006e00d43c281e90e3621dc3fd87bd05b60b9c83f829702fa036c06a8347069e16ac23e878505ce0bac16a80030002423434d885f10ca1bfc383873f0fd6047426e85b12116121c051908f88aa11123e5c78505ce0b6c001908f02ba1d5437d882d0b561f2c2ef508f8f0a0b9c14b834f0b561e1417382db05d61f2c2ef882d0df6216c34d908d8de21b920f4c7610f8a07a2845c1c300161074156862d1ee941fe3798559079606243e3904790de1d8a3e5c6f70c321e561e5883d107e1f2a220c37d04661e543cb87110e2a1f1c3b381e9a08e42220bfc17d032e00d406c80db037a0354009800f0022000c000844102fe095c05881e905c2046c39e873f0df61bfc41687a50fce0a7c14d834902920abc22388391d7641e605080a320e341c4121846f1d5941c67bd846d1ec13aee00480711d5a3d747bd85a50486077a41cc83910c71bcc37b85de83d305f401a81bd01aa004c001800103d20dcc1c0886317aa146c2928ebb02361cfc37f87e7088611542d7907101453aee008801301aa3aec431800305d641c40518455088641e43f2507180163d247ab8f4f20ab18ac7d4c4d5097d2f56001815d0eb61c1c3f5844690c7218c0518f4908da3d32431c0711e9907a6008801302fa3aec5ea800f000600040f4811b0e7a1cfc37d86ff105a1f9c2d8883908861154051800b1e923a9c7a585a5085e0ff241cc7e90ab206243b187670e221c5441c87f50c3211942f047e98bca177c2ab84650c321fcc43788388bbb20142b9c84f10c505fe0cb844102fa00d401b80d500260044001878505c22f542b9837306f20e040bf85dd02ba1fa475dcebb01523d242388f509d773a9c1218f508fd3004401b80350f0a0b845ea82eb01b606f40098003000216ac2d88ebb01761cbc39986fb0e0620b442287410bbe047430890851e923a9c2d287e89d77004c007800108fa3aec26e811d0e7a1bec41685e508761194243907f0fe13aee7a48f4b07b610bc20b47e99e923d5c7a58f550d1241522eec037006a1e1417080d50022000c00087550eae1bec37f882d0e621cfc05d811d08fa103426e85dd0142028c75d84550bc91776005841d1e9515ce01b8035032e1e1417582e1088205f406c80db037a0354009800f0006000484487c50f8e1f2c38d87110e2a20443b1883d031215c42a685530aae15642d885731f523d3422287e70fd21bfc381873f100a41c408e4573800217742f2811d105a217439e444182fa00d401b80d9037a0354009800f0022000c000822d06fa02a4050823308aa002403887950f2e1c4438a87c70ece06242b9854d2112046c3c2873f01621bfc3d287e708823ab47ae8f4d0b4a0a6c15781dea1130b6c17383caa10f168c2c850858c86191c28584ad0af613ac40f908390f22042840c83720ff21e43fd4ebb9d763ed61ee841c9d773ed41218eba901312cc385c8090c8e1c2c425507d83860a9c156862d0c620b0c775507b90ba20b27d4c071014611b42378fa8a0e7166483950798df620b42f250778b4a41d616181dea0e70b440ef5071896613aa2eec5ab0b62186427585dd096620b442e8800a0df1ec43d987110e261f1c3b283cb208f15cc0c44785800207ac08d87850e8720d43a15045a08e111a380c701000d1e2682287588e13001c38587088e1f1c3c3c4506d832e057405d875720d72184398506989f204c2833c8611005419642787e88fa71f4c42e87a28f031c3c3c0506387be11b42005061a0722002818c0072062073a82fc2e309c6414a82ec29d20b741442595059903a202282bc835100d415621785c2a0a712d414f9051901220743d5504f90c21e92826c7a30eef21743bb504b856a0a72393c85d0e4d1ea641a87a8a0931114823c0070fd241164278700a08700640e55041a0760fba81fc81d0fd940f622d8444a0771f9481cc85d0fa540de03680e5019d40d60e69033800e40c63bb885d0df140be036800ca05b13e4260502b90c21e0a814c1c104c1) (ReplayFast.packedGroup 6 0x8fc0be8197021600d401b80d5005e028c3fe8b8b16ba0d3a3fec1bf059203fc19f81dd0df71694239434f81aa05f40518455005e02ac01b8035021605140cb80bb047e1c1c0a4837303de08e4121822d01b206f40078b8b05a207441ec83970db20d3c08588390bc641fc16c85611691178e0a18ac6869f0dcc00780031ea20d3c3de84450e361f943b086fb031220b42ac85e483df08e411f81bf02fe05f40cb810b006a00dc01785e300e23bcc3fe81ef041a07d20f7c7fd037e2e2c1ec81d103de0eec40845e3805e00dc01a810b032e05f405d823f0472211c2f187fd8ffa2e2c5aec3d903a2217e1db8810908f06fc16d45e3805e02ac01b8035021605140cb817d047e1c1c0bf80131de6211c1e782c90bc608340da85a5168e2d2414c8fa4908f05fc017810b02fa3bcc0df8b8b03a207d241ccba1170a0b6483f470790721c1c1e782c9036a03fc19f8b4a90730d8c41c83cf17160744408c14315191ff6164833501fd1fee1d683628fd30f740064707971607440a18ab48bc706fc164820d03b911960a18a9083d3162c00640bb817605f40cb810b006a0044017800103d215fc31686310c6611947758ee109ce04742efc4b5090f419c39f4465838611920f4c0bb038605fc0be8197006a02ac0018001108e07a42ef80b1090d177e0e18145021600d401b80d50022000c000870705aa046c39f86ff0eae1f9c0ae83470556178c198838b1d2e0bf40da85df07b11c1e0e18145006e035400182ad05520d1c41c815d0eb61c1c3f585e3070600442ef8eb906ba0aec1ec45e3a11e02a22efc28305162d120f4c0bb032e070c01a8003000207a416a811b0e7e1bfc3ab815d068e0b0c15540bb838605fc0be810b002200bc5ae8525017615fc31886331dc23cdc161885f03b902ee5ae8525017602c412881490a36070c0bf817d032e051408580350156004c008802f0bbe002c3f485e31d3207dc17882fd028606d407f82a1152d178e00885e28fd305f40bf851b16ba14940858013002200bc0f487fd005e1fec40845df8216004c008802f0bbe1ff43f485e28bbf03540518455006a000c00081e905aa046c2ef873e96bb02ec128817f02fa042c008802f108e18c45ec80711e5e3b743fd8b5c97b3162c42d4b5d83863cbc0f882c310bf08345c5484782fe05f40858013002200bc423807110be3ab40f48b5d0b4a3c3c3fdc2c30ff52e2e0a180fe96bb070c83a485f80222fa442f47338b3a1642381c6310b2102ee0e1817d021600440178bd90a4a02ec2bf86310c66119477040bb97b21494423800b0292146c0e1817f02fa065c0a2810b006a00dc0558013002200bc001800117e60b5408d87410e061ccc05d843b0ffa20442f185a520ea025c5ae82a103a22e2a5aec1c30556077441c81ed16b92fce5ec8525108e002c28d817f02fa042c0098011005e07a42f187fc97b3211c03881c302fe05140088bf317b215fc3188f2f1dba07dc16181df054e08fc1d7836697e700445f48ead00263d740e1907697d33bcc75682f105fa2f9611f823907b12f6642380710386004483882a890bf070c15682a9070607a474e8edd06ba0aec1ec8283051607ba423c17f02fa042c423485b838600320f4c1c303d1211e0e18013002200bc2bb87fc90730ec40da481187b63ea477a47fd83863bbc7b48ea90c620b0c15487fb81fe0bc40a147e987b60f847af47cb89661cc622286e5a0ca2012173c81d10cd05fe173817f032e00dc01a800f1a0e0b843c282571a250b9e0bf85af02fa042c0078011005e0b9a243c44717aa1f9c1a386ff055a1cfc16a811a88cb0b0c07f81dd067e050a220c38120fd0b9e0e18d1719be18b416182a901fe0bd40a142db87be003212ac84f0e6507a616182a882ff00d40cb85af01b206f406a817f05ce095c12a80b10882121c232800f000600045ea844706e61f9c3f586ff0e0e1cfc432811b05b607a483f871b0d3621dc8464465852e00d40de800308ca111a34ec4e10af51196007800300021f9c3f586ff0e0e1cfc3ad8464890f146c2928529090d178e7d48eae890f16bc2d884868bbf1bfc3f38442890f004c2438f691ece3d6c7af863109d70f7427b84c0890f121c1ed8f8d20aa3e82243c3db0c623ea47c3446582ba046c1b9834f03d221e43de444182fa004c22080a31efa11b47b1444180e23df2173c46507020de41e387cb0a9a146c008800f037a036401b8035032e1e1422082eb02fe05f406d80d50026000c00082e701761cbc39887330df61bfc381882d108a1f9c3a0811d09ba16ac2d89085090e110c292852908aa2044051448782fa1fa475d42e78f96146c0cb817f02fa0354009801108fa0b9c75d84830902149401b80350f0a0bac06a80130022177c005885f090e02a434e8419085e13aa243c4870bc63d6a34eceab04863dba2f1c3dd090e13ae7b384f71ebd121e2388f8520aa3e4a173c7cb08fa11941c08379078e15340a4851b006e00d40cb878505ce0bac0bf80db037a004c00084eb105a20bc37d87030e7a216c423811d09ba16ac2d89085090e14942ef800b083a178c3138f728a571a2433d4487890e1fec3fe87ff0e361c4438a881f103221fc2bd86e509c21a7429544eb88ca0e041e387cb0022003c0de80d9006e00d40cb8785088213ac21d85e49023002c2f186270c62)) (q (ReplayFast.packedGroup 6 0x2ec5ec871715262a6454688b114fa42841b68391072a06445478aa921462a6c85283f507ee2a7c0ef863f19de170432f50a599c616e40ef50a38aaa176c3ccc23708d21e643fbc8270fed42860de80d9006a065c05d802f006e2f6438b8a93151a042c1ec828b05260a145478aa508ca02c454e87938dee0ddc0078011000600042ae85690ac62a8c5558aa10752181484f811b0e7e1bfc3ab81530d3208cc37190990f25427e18e866d213b0f2c846909b8f8a426643c8876a12f1d5c83bc8610e7d1c5e0178011037a036401b80350072051405d8bd9021602ac0da83b707760efc38b8397079a159c2b5883903262d2c67086f110222a048489077155e02c455d509195ae02c4582507787a200bc83b822b20ff07040fb50798cca19b458f4ee19dc2149476e507781fa00bc0ea8fa91f6a10da7d4c3db150e0254200481186de0c7414c83cb10220ada670cae301622c625a5cad301622bc2543c1bf0aed2a0656880b115d120e654080b1150d20463d8886f0f8d075e37a817f89a220343888109904215ea05dc197028a042c01a803701b206f4055800f002202ec348810906360f3c1e981b502fe2a3419c833315262a544088367047105fe1e983cf067e20e41b38b4a821302ec0bf8197021600e401a803701b606f401781d717b22a34848810897d30d3454b410995321a440be8013001e0044670810919c641e40804109821222c4348817d0586040483c8d1b19f20d3454b83ad075e07da084c3cd0d2205f40848be920f241fa670c00f002241dc7d482bf07060b3454b834d19c14256259909382ba20143acc84f0eb1424601780350216075c0cb80390022003c00981bd01b600dc05d8bd915322a348489077079a424c348817d02023aa483cc3cd09b241e436a83811551424e348817d028a07441618a8f06d20df454b810120f23412848c02f006a075c01c8a99006e05f406a80ab0026004407f909121260afc1c18a97069a3a9a849c69102fa0404754817d028a0fd426a80a300e20d9c2a28a9702922a8a848ca99151a05f40e880a9028a0b341618101069e0fd4682c34d1e912d6e2cb83fe8177065c0a2810b007200d401b80d9037a02ac009800f002202ec68283cf036a2d6a5f4ca9306f205f467c907902112d6e0be8be907ae0f4c0be833b067e0d0c4858b4d16b22d1c1bc8107211e07645a18ce307ea13645a78cef0aae18ec0c48b5b0ece1b6438a85d30f2e08da847c24703ba422e2cf824ca0ff0844671507987ea136454d855703121d9c38a87f508d2174c36c8aa90baa41562df8aa49a0b00bc008800f002600dc01a803902fe02ec08581d720aa0f340be819717b222c45468a9920f203fc83f8d04a11317342fc4d0582fa03fc0808d0519c613641694d0583aa0844682508586fa0fd454d855703121d9c38a8797046e174c2ed86d9155134165478cf91a0a0fd42df8a9b154a17647758cfca0ff0b0c679907519b941e601a802f0216075c0cb80370022003c00980bb02fe41545ec8a8d116205f483c81d119c633cc66e810120ea136475d5079805e2f6483bc17d01fd41d61ae82fd0c620ab282ac19720a941c62e08aa6a0df2aa431d8aa6a0ab05f45ec8a8d20aa03fa833c21119f141567d482cd19bd3ea667a83d90416337a775c5cd0be93b261c583d896bb0a2c1c581d1048d20461bc88108c9321543d944b98c5216420ebc14501562d740da40bb8176065c0a2810b006a00dc06c81bd0156003c00881d706360f3c1e981b506c608e41b98839151a0ce41998a9310222a520ebc1d7017605fc0be8197021600e401a803701aa02ac009802f09720f340a18b5d151a192454c4097812e0032324c10101fe192475d82d301520fd426d82110c5e3c5a5aec71702922d7225cc17d028a042c0da8143151a2a6408080ff0c923aec05483f509b618ac31784b90b820c4c7f48aa1154e19a454a4ebb83a22fce1c582d283af02ec0be8197028a042c01a803701b206f4055800f0022075c1e783d3036a0d8c11c883917d32a345d0c33901fd20e61b9831b06760cfc19a8b471692204614c839920de0ada0ebc1d7017605f40cb810b007200d401b80d50156004c008802f102202a40508009001601c45d083cd10722f660858142974305f40a281b50286040454c83f51d9211cc42fc5cd0b261642408c145015620441e681431073040407f82d309b23aa2408c1b50286040407f88b3151a22c41c5828b05a609242c984d90b22173476447fd87160a2c1ec41d7817605fc0be8039006a00dc06a8013005e075c05480a100e220440df87fd0592167c0ef481182fa035405080710016204405446fb8b3e1bea408c17d032e042c05588390292217c4088b5d877615842b5814315be02c458a485f828a06d4408c8110286040454c83f504223bba41cc10b17160b340cb814501560d3c38b881102162e2c16681bf03aa050c0808a9715320da41fa8473105b17342c8471787620eec2b581430e0f2c040588ad4869f0d8c0da8143152d08e65a5833f152d07be3b483cb0e2e1f320ebc239047e06fc05d817f02fa065c01a80370156004c01781ef0016025c0eb82c901fe0cfc19a81dd0b4a07d477741d7821605140be8707029206fc5c581d103ae0f641a78eef10be07d21a7c40101f62b042b08a8c83df07bc21c82390486) (q (ReplayFast.packedGroup 6 0x36c0de80ab0026003c008802f056e08cc18d83cf036a15842b3856b0ada1a740b0815f0e0e2b245608abf156a1bc41cf86990ec60cdc1988ac51562198c1b788218dc2205e84d83ca8ec72b243788abf054a2af4559879301fa2ac2383c3d7079e06f4055833906660d044088b270e0e1d8c814800c8ec70f6c1ee84368e0f06f45408b4b0f261c1a34ec56d0ace15841e981bd174229fc5648ac1157e1bc42a682a503062af43b087630e361c4440b88210af61a74285852d158a1a443498a9b158d1ef60b5800c84670adc01a803704660eec3de8850971f057c00647bd8ad61ef411983bf07760edc1d883cd056e02ec01c803501b206f400980111696424467087070de21e4c54085670356170483c867d032603f40eace891ca607547d44b0f837e07041154aff81fa062c6958cf107b62e423dec23307760adc01a80370f7a214655780b10ad62aea3dec233056e02ec01c803501b2003c2b583bf07760edc1d8839710a10d465428b0f15fe2bbc378837303021d843b1871b0e221ef43e383cb06460b6458583510d221a54586864d0da92c8e27382e515e921460de8b4b2122338438388390de20dcc0c087630e221f1c1e583230b822c5c0588ae0902321445874233856e042c01c8035006e036406d81bd0156004c0078011036a15842b3856b0ada08cc0af816110222c8c5648ac1157e1bc415280fd15792c8e1c683d902160a148488b230b822e3c151867716f3085418b4b23850a1c1c670838d1696170483c8b23031619f46908cf105c2082c6814b2383860ab483e86270c621a6434a86d5164520464088b3b916a22dc0064b098c5a0aaa408cb09037a2cec84887b316f2204259dc1bd0b822cec1428a810e0e1e4c5a58b79171f0c4c18781c103d219da5bcc1c303d20aaa59dc18d07b108ce2b685670ac20adc05d8035006e036c0de8013001e2cec1198a7f15922b0455f86f10a9a0a940c18abd0ec21d8c38d8711102e20842bd869d0a1614b456286910d321a4c3278ab5158e0e0c36a42338ada0adc01c803504662c263788b270b822c3a119c10b167615b42b585670ac20adc05d8039006a03640de800f00222de41199091171e2c22119c011001e036401a810b01760adc59d8b79015606d42b585670ac2004c1194b9183aa1002119c7fd037a08cc06a87fd17060f640bc807702020b346718ce7085e13546728ce909ca12045894b8f850a20445c4c2bf07b12e0e03780a096132c1c5428b09161e2bfc577866d0a9a0e7c34c81830dc22df684c876096f315ac0de838307b20a2c119c28510722b341be81810ece1c543cb8232969f18a433b4acd959602c45664b278de21bd459348298e3220a259dc2b701fd2a6e32586d490a31bc43d9481183da0c3a3d9caef15ce1e4c57f42b7821600dc06c80db037a02ac0098011005e2f6418d83cf07ae0cec19f8335068606d42b085670ad615b43b282b702c203e43d988110f262e145c182a5170120465c88b93054a2e3a3d9cb7d16f20a945bd42b7806e1d9415b479983ea09823b2c6f10dea2e8a15bc0bb006e0364055800f0022099c15b4717a09e1cfa265c71310a50d3e2bd876310de208215bc1bd069e132c1bc81810ec61d9438887130f8e1ecc1e582b705be2e241d48b6a89972cec0588b36869f2da40588b76854b151c26541ef83de060205dc1bd01b6036401b8035032e02ec15280ab021605141e781b5069e2a341a08aa70002000c008833915260ccc54a86f50f26054c3ab86ff0e7e0474285823911620f4c18d871705d218dc31d8aa90daa1aac15483628f270e644084717837a036c06c8037006a065c05d82a50156042c0a283cf036a0d3c5468339152629f41e98377214a2a3a1e3c093116222cc006434f87a60c6c0a2801300220cec19f833506862ca45a48b4716b203e45a9863d0a220ba41bb8b43214e2d3c2a781d685d31bd415c87b10e221f1c42883cb05d21a12152c793054a0f340cb8035005e0044007801301b6036401b803901762f6438b8a7d15322a3407e8a9f21422a3c1a78a9b078e1e6482a43c7869e00bc008800f002600d401c81bd01b600dc0cb80bb17b21c5c53e8a8d054a0f343c990a101fa2a7c54d854f151e042c0018001078e0dc454b8153075e1d5c23286ff01621cfc54e811d099642a62ae8aa2869f065c01a802f028a02ec5ec871714fa0a941e688b111660d3a850c0fd032e2a6445888b3028a07442dc90a70802428467150a7813e064a3c9c02f002206f406c8037006a00e40cb80bb17b21c5c54c810b054a2a4c677846501622a7454690a7151e16fc3c98aa48997141c256857b09962084406c86f101933be1d78cef152d429e15283cd032e00d4017814501762f6438b8a7d214b22c445981932143024c0064cef872e0ed41de8a9515560fde3788810854b065c01a802f0022003c00980db01b200dc0a280bb17b21c5c53e83f7071a2a3445888b3015603f454f87fd151e0f641498aa5054a1e6454d834f869e064a3ccc54f0bb21e621a7c09500190a960178035021600dc5468a7d071a0f64142846505262a9400888b301fa1ff45478a9f028a000c000837106fe2a5c0a98aa90eae1bfc39f811d09ba0d3c16382c3054a1b5425e86af0d522a8c55584ad0c0a3b7a1fbc197006a00bc008800f0026036c06c80370072) (ReplayFast.packedGroup 6 0x1bd42ae8aa3054a03f454f4093805e004406c80350466060c5ec81bd0156024c0cc80af07ee142a232cb1310422b4a1fbc28510a60fdc2e085631042119457a8b1f0dea1e4c58183870e230ebc1ec4465822e2be423283d9077a0ebc57e8aed0cc61e642ae8af688cb0ca437a836d072a0f2c57d87c70c761c443d882b887ef0a144108af107ee170458b86f50f26119458043f7877a0ebc58c83f71601214e574856315d6045c5728821876a21da285c0ad02161e1456880ad033206f42e08ae10ac62b7408b8a9b0a160ca437a855d0ad22b7c57186630f322b54383828b15960ddc1e587c90e26214c343479986521bd43cc4093805e0044007801301b6036401a823303062f6405d81bd01562a4c049828519de21dc54a9071030608cc01a80d9037a00444104877850a09a60f6826890431bd43c98a9708cb0e1c1ec4093821606f43c2809308c9153643b887910d5024e54985c1154e158c550809306521bd42ae856915462aac33183a90a9a1c1c54b879986de1a644104707870e1bfe1d683d88a9b0ea419486f505160a4c5478aa506ee181484e40939526170455386f5152a1e4c54b8aa101262a7c15290a881272a9c54a8aa10cd222c42b4867d070e024c0fbc18b02ca33c45438d2a8127064c7298e89150e0fe404981de830708cc05d8039006a00dc06c81bd001e060c18d81f70dfe2adc5a68b3906760d0c0cc8b750a9a2e5237fc31b06720cfc1a08ae715322a1437f8b0a83ef060c1eb83cf063608cc05d8035006e03640de80ab001e07dc3838a8d116a29fc0568199155e20440f7837915620cc43cc48118dea1bdc56285bb15851c1e18d80ab06760cd41a187070f2e0f5c1e787988f2f0f5c1e790288ecf16640ee471b87ae0f4c1e7826106c60d9c0e0863105511c1e0de8707015a06645b48b370a9a2dc2383cb29168e2d645a48b4506f21bd41d081ee8dff06642a6c3790dea07ba11bc0b1015e2a420fbc183067e2e820c1c10b007200d401b802f03ee060c0a18ab6830707dc11980bb021600d401b80d901b606f406a8013001e00440178143151a02b40cc80af155e2aec085814314fe22d454682370a9a03fc0808b3b00ee214455c855703061d9c38a87f508d2174c3838ce3059a166437f81da8e0f040407f8a7f09b22b6437f8aad06fa428c36c8ac68dff0a0c126454d916a333466a8bb30b4a07740ed855d059a0b0c1418ac107b2334c2a683bd075e0ed40c18ac9156a2acc3b0869905ca1c6c43b86e0846f042c0a188b50e0e08dc03786ff02011c1e1da8ab3022e158c55f42378216050c53f80ff0e0e2ad41b981810ece1c543cb810b028629fc45a80ff0e0e2ad41b981010dfe01c43b18aad015208dc1fa85d308e51d8e1418ec88e0f0e0c0808363058639241ec83f5050602a237fc7e901460d461fa843683ef08cc05d8039006a03640de80ab001e1c1c0fb8a99015a066456b80ff0ec60f341de83af076a0d42105c06f001907de408820b0e0e08cc08580350026003c0178b2300de01dc0fb83af02ee1574383820b020208cc408802f001e004c01a810b17222c8c037807703ee0ebc0bb8b5d079a03640de80110dfe338c21784d509b22c946728ce9015e156c54046ff8e0e082c0808233102200bc0078013006a042c5c88b2300de01dc0fb83af02ee0ed41288b5d079a00dc06c801105862b3468d86ff20cd2b3616881bd0ab62b34592ca7d210a2a3a566c0af15e2045c58941f782161e1456683d1161e02ac1ad83ad153607dc1088b4b1a360b8467c4b2382e605d41d7855d0f0b1e1439f4ad987062b32408cb9104161c1c11980350156004c0078011005e1d8c408469d87b60a1434e481182161e1439f8811159b15740bb481181aa04044088383107201dc0b88a9d043e338c67384d509b233a416985c10ad2158c15083610cfa2a6c6798cf10a4641e45924a9d87060f62428c3f508e920e62ae817490231ff45c14785816202bc2324783877a0ebc1da88108e7f2a740568ad8883b1f1c1e5420b8e0e08cc05d8039006a03640de800f0022082c1cb83cd083a2a640568ad7077a0ebc1da835110211bfe1708785015e2bc220ecb91055e082c38380bb006a00dc06a8013001e00440178101083a20e46668cd5058613542e08cd319ae15a42b186ff0cfa2c8c66d46ff80020b5414d87a50dfe1cfc3c181210236139c0568cdb03d60c24667483982020f440558839075e0ed467088511c9120e65c98100883b1c1c0808b9104160f4411980bb006a03640558013001e0044017841d199a33540e882d110722146108826490730f340de8839159a42140568850883b040406a8ba3075e0ed46708e4903a20b44050800b086e136c278841c99c30f4458783cd07f213641fa80a903a23aec1158249055a41d42df85850daa17c25d1c0d5172739a41e88b0f09b20fd405481d11d7608ac17e81f697231c1c07f4b4b885e125a569c11715e1082e3838233007200d4055820b153202b456b8763850a099a105c707046602ec01a8013001e004407f810b01aa04043b18ccd059a0b0c1ec8cd3050a082c667830f05c22a6e54a80ad15a51d8e3fe876301512a062728b1290a302bc56c476387ea3924166821f07b11c1e085802f02851a76587800c83ef07dc11542b787b60ffa119c0bb021600e401a803701b2)))) (q (q (ReplayFast.packedGroup 6 0x6dc0ce419f836e067a0d0c1b703411d9e0df876695c3070c5844abb86f62aea559c1bd1565119637b846484d30f6c1344adf838241d256ec3db16b50ff61ed83fc889f0f7c22743fb87b60fea200c3db080112f61f084bc89770f8425d441b87ba106a20cc3dd083112fe1f084be89830f84260444d87be1132229c3df08a507ce0e081f288a30f7c22842ad83860ab20fac1c103e907c60e081f083b706fc0ed41dd837e07720ecc1bf03b1077e0df81de8553070c15442a783860a9a155c1c305551e661ed879890530e4485347c9840e0f2c3e4878d90aa1e323e7c3cb0af620a43e747c58f8a0f2a56dc3cb0fa21f3a55bc06d01ca029243cc1a303ed1fb60398ab684d7095c778426584ca0f44135479d90f21e72173c6a305ce1fb2382c705000d2b6606b80b690cb20d44324ad780d62b56294844695a70c040984ad18d46177425a4acd834604c255bc1a301a51d4e09c842d156e1d4a565c28d01e12b260a08104958f070c17f82ad076204aa562c29501e52b0e1ca86d68c331bdc30c4ac18ca61b5255fc33d0c9a1a3a3ccc5970f312af62dd85bd00b111a61f284a108d11cde2bd8737034110ae28783e5085520f62f7883c826b1434087813495771bcc2a8863f0d951e26003878902a52ae631283e109ae12fa3c1c78307e12ade3e887e2956b210439cc8270e712ace13f84a901c12ac63108aaf8b2a164243bc55910ee2aac3654aad837e0032555c8750ed3209c3b44aa58c42164254dc6270b212a662d08590952b0f742c84a8d8c4e070c16382aa8eeb0f74312902c8e331c643ba4a878b3617ca3cac7950c351c4e1a69052899b21c4389880f09990ffe2d283fe950b0e042ac8189837206223c7c83f0f1d2a061e581370f921d3642a874c807300e41e540e3837604e4071874d10aa1cd253fc85905de1eee38c87ba8f6b21e43da4857865e1a1409c88570ea3209c3a848b780ea0032093c127028521de1c081888e6f1dac40f47158e2a1cda41bc8370ed721e43b5486d82da0032152c2a5101d214e1ed883d8b3a1002408c20f0f65201e25887dba0a20a6a3e3c13b025d1c6e1ed871a869f0d3c1f847b3837e168c0ee471b89b21c6a3ccc43507f91e4e1f98791869e073239dc7190e751e161f78783869e072a32fc715107917ee047800c8bef17ec2be85f68cb3197c2bf86588e3b1c643c8471b8b42100234ec01307dd178e038800c8a1701dc006446584fe12a430d43f990de21b21fbc01907e60f1e3ee8781039d0d3e3bf82e9903a1f6a152c85510e108e60e1863106c20ab2119c069088507de039817a83af0d940bd41d5896a06660038807106a1c120c1c85d0e39036e27c8fb481b301cc00640bb8a4612ca049c167032500e626587c8806f0d3c0c44035807200d401b80d901b606f40558013001e004405d82330306024c0ea81d7151a02b40cc80af155e2aec45b88b50aba15a42b18ac115922afc08b8ab3066e0cc45628ab10cc61e6455a816507ae0f4c1e7826105e21fea0ebc0ab03ae0f5c1e7826682cb059400641d78666075411b8a9b0e7e075c05681170ac62b720ebc1d5046e1cfc1998a9b06820ce40de8a9915262a9c37a87930472075c54f85630aba2a841528aa283af08dc39f833315360d042b1856915422aac33e866d03ee22c419c83d303263a2472983f9078e077a0eac1bd01560cfc19a834303aa11940578343066a0cfc19d80f905d215741fb856316f62e7c5cd81d717390fde08b8b8516e62e045c381d78a8e144431e81d685d31e5c1eb83d306362e645bb8b7f172e1bd4288863d0f260ba45c6837707ee2d9a232c79706860cd419f833b07ae0f4c18d8b4716922d6437a879301f208e45a985110c7a0ba41bb8b4307ef1c6c0c5908e83ab07540de80f907ee02b45b581170ac62dba1fbc55d16b22d4c5ab85630dea0a945aa41d583aa02b40578b6c83ab2d140588b508127060c11980bb007200d401b80d901b606f4009800f002200bc0498bd9151a2adc05680af155e2aec0ea881101fa0fda0eacab7102207541fbcabd0aba158c56082a5157d09a62cb840083ab2adc45a810b0ac62afc08b8ab3076a07541ec828303b209a40c58ce309aa33a421784e519c909a672484d51c9e13942178e4a83ab22d455b836d07220e540ec8aad0bc6428c55c83f5031a3922049c183046600e401a80d9037a02ac008802f17b2024c54c80ad015e2b5c58281d5071a0a141ec83b515de045c2b18b0683ab0a143c183d90f060a141c38395161a1bcc13487b2812700bc008800f0026036c01a823303062f6405d810b012607540578199037a02ac1fb8285071a0f641de83af076a1704232856316322c045788b170cca03f458885110a16156c58a4465871a0a141ec83bd075e0ed42e08b2708ca157407e869d15ea2c7c5908b0316362c7428890790a151a7608b8af3054a2bda1fbc0ad021606f43c2856315ba03f456d855d15be0a9437a85c115c107560de80ab07ee208454a8285071a0f641cb83bd075e2aac54b81d50b822a9c33280fd153e1444285855b1545142e37885470d3215ec28586e083ab0e3414283d9077a2aac3788821152a2a8433685c10cfa03f454f82a5154607540b3853915fe1a740c5847483ab0e340ea81928f6315ec846850ba132207a1fbc1bd0f0a158c55085c1154e) (ReplayFast.packedGroup 6 0x65c1728b62a25f0fcc174884aa25b434c30c512b8f5a0a723c8c0190f220fc2894c20f03e9449e1d586e2a24b13244245123a1321b8a890c0e500ad447e43a876903094476170829aa23713e4260511980da441a88bc7770399445629284b2a22701ac223511180320fba887c4c907e144363d4829aa21701bc884c18b014d441e2c18581001944163bb81ce8e27149c3895103855e44060c58106a1ff20542f050fd832e008c033815d212e048a87dc6dd15a141b6033802320d943e60338b90a1ef160c2c085e2960b01ac58250f583821642879c01907e543c610781da8f0b00643c250efa0c212c2876c019208143ae3d6904aa1d3166c2c850e7838212e21e3c3c707dd439600c8792a1c70ad43ed50e1862607d286fc4dd10dd43760338708a1b726743018996a1b306fc2cf8590956b0fe40844ab388ca2ad455950d788aa130c42e4b1580c22c5257dc06115f5435615a8792a0b7416c14d50d38cbe21fa868c20f03e505c60b8800c908b1734422446f8b9e01c4237844ea19f173c22750cd83260e3408250cb870e064a851c631214543261c8824ca18f0d8c1ec82f1218b08640fa50c384ca099c14281f4a18318bc2a084bea17f0ed419a8310a17b034c06690bb850e03d285cc331062542de0d3825f01a51cb639687eea16b0b545c350b388b60fcc22284c30a3612fa858c2d503e942be10881f4a15b1ca438050ab8b32089482690a9a0fa076a853c5c10cb542961d88362a1470b0c15550a1802e33a284fc541172d35161758d44a13b0f84105509b87c20362848c7050eb60552847c01b19d1421e31186530d754216264864697270b8c14d43ed87da1f5c832844308fa2e4c7da507d851e187a83cc22503b941d609d810496df139c5b74b45844a10cc5a24817902e1b8a838d0650889419e16282a8a0ab130c28d84b287db0fb420f841b172713745c9504f89ba12c2826c599044a10cc2e3503b896240b620f902989ba106a7d4c21103e53b260098c529d7710d456e4e538b8e392e144861e99e313e46784e49802600743804cf388b60fca678c533172d33be00e8ce98e022e448328afc8fa71f4c14e4ce5853e33863d4870499b70ed41334cd78d7633562af86b499a70e3c36c4ccf866e1a3a5d9cbb301452f66172829e863310c420d431586320f3c18a4bb3872209225d1c53309e22e5a5cfc51b097e130c5a4cb4907e52e7631784d50a6612fa5cdc3ef15fb2bf42214b9985c630fa5b6c5af16d92e5e31784c081cf039c0504af1831620fc080810706b20d7c5784b95a0720fba5c9c4b1100a2004832903908862bf41f64b9196920fba5c6c21905ee07d25c3c2af05352e161b0883e9703111c5bfc6e509652dee10a81f296ef006c6a34aaf8c462aba581c52516052dd61728b4a96e706642584b71898612ca5b7c2eb0052048a044c3ef01121cb43ee46b9885e106235bc6b90b0a1ada586c1ff16192db62d685a71e3d2dae83b812296d31dcc1e54b67838618c45a947c18ee61f025adc42f08352d6628d84b48f7f1efc20e4b57803631a25aac34702e52d4e1ed85970b212d4681d8442969b00640088c6896970ad414d4b49a072001a5a3c311066a04b25a2c0e500b12d0e09d805a96770b9414d4b3983f207d259bc121164f1d0c3824b2582760152591c01b0e112c8638487ab05352c7e0d180ca96370d6458d4b1d8b4a077a58dc35f07b12c6632287cd0f452c5e3d6829a8d3b116c34e4b1581ae0222588c2c7109d2c3600881ca961712b42224b09888e1374583c47d1f692c162928419083611f426e8b03888e1b944134b01803a1c2257fc3930db12bf620f847d08312bee00d80d7001e1c04394808895f30ad457bc29b15e741340e74af186760f62577c30120fd2bb6318830105592ba63eb88150bc92b9e00a81ca953301bc2bb487787b6188c54c486f899212c2430c13b020121762d2840090af0f7442ac1bf0415213e318836105552126258906107e521160df8623210d20fe037818b02f120f614d8717024120d61ee820a905f117c221482b853e1eb43f748278a4a12d2412c65f0af5208e02780f2903b0e9484f47538a2a1d4a01bc1b9006d07be0dc81ee8ffb06e443b473f8dea215a11bc2370e7d11060dc84408fa30f6c41e442b894210aa09ac1bb026911a62a784688f870ce43fe46878dea1a1a341c6f50d05061e0dc8186830b06e40c2418183720602370c6f10dc11b8e37886e28dbf1bc436f40dd837a037206fc1bd01bd1a1637a868481c306f407046158dee1852309c6f70c25186e37b861a827306ec09c4137837604da363c6f30d8d1b2e37986ca8d8b1bcc36246c98de61b2230bc6f70c2d1e6e3e8879a8ee7209c3b942818f860a02386c7c30e191eb63e187ac8ebf1f0c3af47478f861d1a396c7c30e591c963e187248ebb20743ae4745903a1d12395c81d0e551ffe41f87fe8feb20fc3fa479f907e1e7a2d9c8550b65204e42a8812901f215440747e190aa1f8240cc86f10311fce43787f28f7f21bc3df481f906a21223adc8350eb52056427882e8e53213c394471f90c21c7a28cc85d0a311f3642e88448b6720ac2d9457b904a15ea3d0c8230af51be640f857a8a33205428c43cb8f9a0f2a140c7a10501001e37c80068e1b1c3400346fd8dfa001a571c3db205d066e0db819a833b)) (q (ReplayFast.packedGroup 6 0x49766e185ab0b5236026e1cdc31b114966921924924c6496486ac5ab1bba00642d78ddf09ee497491c84551862497c0ff90d51b55498e6c58d890b523604930cd890b4e363427b85931b0e497422a90f30fb2207c92f8d7d056a191c36091651b1d497e2989200a4bb15f429891f6a49349246b252238b5e488c6ef82b5240636aa6e1c5b11b85488e2d78ddf0a0647f491c841f244630c2921d24324b716ac6ce52598b62494e2d58dc2a49316ac6ba52439aca362492985a91b02492492152579b1216a46c080190afe140c8a0920323fa35f420f82b507e21f642b4881f0cee1a0432252558b4e3632929cd8900e216a46c085830fd14946360834d0d41493e925880b104d4936035924b0886007423e915b1841492e035870ca493137400c85830b02360c6c28fb5083611f420f83f10fae41941058d55248f149488952458cce1912921cd831b0a12c400c8801207233cc2c98d86a483373c6ea80190962200481c8cf30b26376a5c9c2b5172548fe28d91f6809304140998048a39735942d78d788a7b14f48e58452a463130c918523d85d243ca91dc7770f46412a916d22d053548e6219841aa46336049188d84a46f14940359048887b10f4259511d856a447291ac199233d48ce20f84330f2207fc615523189ee12f26d4c57f0a6a130241ec133107935366d3845b1b51352e6a5845b1a9948be00c879303fe308a916c2d50cf548ae26e82d50d0219ea914c2b51b3d489e22a90f2a44b0a7c35182d50db619fa911c1ff0f21488634b8646a43f0ad490ec34d0a4e417290dc28904c1486628d9218a2ff45fc229521988aa114290bc22d014d48560cc84b2864306ec1904035803600d240ec6f110391d2e289874a904b1bdc4124a8183762a023cac1bd0f2902260328088a11701a4845475383761d4a8b3c06b22cd47362d191cca427460422747fd87021ff239fc1bb0e7d2036139880ca3d300ac8f441d986660762867c46b219d47460df91d0962b003c58a418786fe061a30bc4a90c2d46e62ac91b8a423168426c82b6a40318cc26051a5804e46928aac59922a946be2cf9200a273167c8d7459d8b3a44e2907c633055948362d283fca41718cc155520987261b5a87ac3dd21e9481e1e883d7061d4816186907ea40718b418282a88d570e2435586d4883b06ec193841ca403090c0ed51ff84e61862406c6070c311d2e09c84d1101a1d2a8fec503083547ee32f861a9503145c1978a808d971564365479584fe12a43ca51f98a961b12412c4a9104a1192385c2b50e1612c28fbc07108a11a963528b52a3eb008c82244eb8c5613aa30bc27f0c2d41ce0df9072a3e710d402b51f1844a076a8f7c5950d12170a8aec5950d1217125b4d15d08892b563d084ed902613b2190c10d06422da40d042e780d60d342948ad50dba0b9a8f6c4191f6a107c26e9198a3d70d5415551e9837606dc272811ca12306e40db9090a3cf016c07951e580ce1c32581c02d0e1902de0358b02806b01a4241844723b61f9c01a906b016d478e0008197023543a631090e8a3c30e4c1418246a3bf18a42e686bca12746ac2939092a3bb173431186cd0d7545be009916ea3b7006c2419044a3b31fbc22351d78f4e201414e84b323ab0abc8e9c4c3020d47461258968a39f0aac19882aca39b0eb40ef91590f65472e2b18b9687ff0f6c1ff45dd8966177435050cfa302433a3e0c39d06a61f040cf4ae784622b9a8e4c4e721f5471e2739052a38b000c8c151c38d8220228e0c4e505c2414a8ddc41f237546fe0ff878495e72bcc14e51bd8d12195a3b0c185033a1dac3b043c780320f1a8ddc1f90b9146e61c086c6a36f165434485c8a36b189c15451b3842e462402e51b186720cc40fa51af8486077a8d6c2c30ecd46ae29384b4a2b710cc20c424f95960152125c24b07aa093a845c0270902456c380408988ba02220ecc3d707a60cc40ee908b03b146a622b84590f41469e1ed83df0d9a11ca8d2c025003631aa8d1c6332343159c2b084c0a33f149c259519da0fe07d415482ad075e0a1419c82c185820f628cdc5450aba09062788fb48477090411d83d8a33312c4830d06107e12b061c78ac0a32f01d4248844ea32b174425c47d18fa219628c9c30720fd464627284b0a31f083c2cc8fa903ba43c48c6c1f5076a0cc43b1518b8b4a07728c4c33503e9461e8c38fb1a312120c2428fb0a3133ef42408fb6a30f36ac6d2847f1b4d4616108833703e9460e2649152a3031574228517f8ab63ed28bec523170145ee2928b7f222545e638f87d507e145de0ef833903b5088611081dca2eb1d7c3f75173841e45c60ed838b03b91cbe0c1872ea2df10941f7516d867e04aa8b5c52322bd45a62ae85630981459e2718b02a2cb14f45cb5163843607ca8b0c483088d457e223915d8dca12d28add06504654566199915785160e141ec5155842217228a9c3f322a34184259514f89aa453625e914b8ab612fa8a4c63105551e0e00c8782a28f18c415446738ce6333a555c4fb0c5612f20c3c5590106176c0c38aab0d91433e23590cea28b0e4c2f786d6a287064407f51418a063ed289fc5810b8944f62c185c4a27714f431784bea27311c41fe5137814e028c14680f2a26b041c899c10122630cec0a1436b84320be40fa436986d20f341b549df91ea28ac0a489de96c7) (q (ReplayFast.packedGroup 6 0x498a919c4c924b94856401905320ee47de0a58122a3970c340fa51338ad219da88dc21b216143fe76785ab1d3521a63d68868a1ef202c25950d58056139492750c7884a1324838d1f707e1377e2648dd18a4a01ac90a4da980d6149492591d8816f139405b4d5da1fe1f5a59cc28707b11e4e2d48fe2833300ac0cc91908efb1b6466b45b9a0e21f5a054c5b9251a1e4c2c98d5d07c615fc054838d0efa130c25e84f9082a44ca3bec3e31aba02a41e691b1055e160c2c08da9001a01c46b380191ba2376c3be83131671376e2bf8dd581b6157488d4dd18b02160c0068071041615fc27b84c10a66466a6d4c3e3057e02a26b7c06b1aad02a68d885830b020b4c1058d6f05fa0a842c08583001a01c410591b10afe15f41ec821503e611cc36c8763050e335c05480fd233612fa6b7c1f5241e08545af90c69abb164c9408d5c95fb0ba481f8afd2221357687b910700de017c6b380191b2e35bc20d8fb5083e11f41f887d720ca110c2238dd108b614946ae4d6f9ace43dc883806f1b2e137400c924124fa0fc46798dd1083e2c146ae4415a2b6086c0f981f50ce610526b2c2e920b2358e81d83f0967713e420d47938b724a342c9857f0f262cec26184bd097e13dc27c851b21ee472c883805f00de358c23e915b1add358e00c8d650b5e373c6a88d63088e00a492587ee9ae7062c0804d6f8afe130c8988019055e35942d78c351b9e376c0ff8101039a062c3bf8d6305d240fc03590b29acb4a4c6c64b3b8f26359492482af1ade48e459d4d6f89ee35bc6bd4d658f26492486a92611b152cee59d841a9a97137491c4793a20e01c4037805f055e1e4c6b28d4b08364a0459dc41f16761e446bd923303fe116c6174d6f8b5e16ac6ef4d4b855e36a426e8b3b1ba2352c2818dd50b5e361c22d8d829a97006494e8d4a9acb35946b98c1f1ade004c00f922f88b633a23c9d239086648bc940801909ba1e4c0fc805b027649f46a58dd1253b12c4405923d8e1a00a46bd4793803213743c981cd0efe41642588dd19ba2116c6e3522f9ae2354c5828d6e9a9b16ac6eb4b3ba45e35ea3bec77d0f521dfc174801921e648f46a58b3b1a994a6e1478295014949f687992418fb2415c2588d989bab490493e8dd4a533156c22952979b1613246c2529581e60282949c5a71b114a461c58248a51f0b4c1c68100a51b3654945c5a91b394a260be815aa50b0e0c16951c38a46470a40ac6c10d411dee0e785e5102a1dea828d051096116e694285b8960f2c1c889528799c20a72942c4c30afe45349405283884a2e42940cd9924ff13246cf527d89923782870c3d107ae0854870527b88e644da2dbc57f03ea41fc10a85b704ce49e61de8678a4ab11cc0534241891e09028b6c21b03e92d7e1d68b5e974b158c2294b6185ee45b40fa4b5f875e41fa58bc21703e92b965d28b5f021e2b92575cb1716c204345754b17822e044454945b98b72495458b52739b560ad46ee525589e249e220ac41524e6495293cc57f24ef3ed493ac55d0981496614380f2a4ab105430f85caa47b376c6798dce962f164c58b4d6d850e099a58bcb171b3d357e16a81f0962f357c2dc8d6d24aa16042c1800d00e2017c93a857f06d62c5c0fa907f042a16dc10d867b0cf213ec1de814322860f6258bc2d51b220ad492c8647162e00641f8829b247a1eac6e0840b0e1149d62bf925724ab49546ca523d80320a6c57b87ab0bb648f26d2cda50b5a36b2886c1cd221a1df258bcb170fb949ce14485caa4b3212c42682e90f5a43cc14d8d4c848b091411e83d8a4ab16a42d68dde9ab71b6c33c45b99abe356c2dc8d989ac31e043d692668b73496400c85830b0243dc2dc8dcd0416358491fc525160a12cc20f90609ab30064679845b0fba48fc3c945b9a1ee49641f185830b02164c105925524e61f743ec87ad20ae12cc25884dd083616e40fa82d51696369c2928d58a4e7006487983f11a9a107c20d841909ba11f49318dc9016e357292ac57f24aa0aa4178926f0866050c938c4db020949be20d8563083149b615a9266a4bb45441f8523f8f5a49726ecc455247d356e6ad8dbf0b52374a6adcd5f24b243dc00c85830b02164c6ec8dbd1b82116c67987d720ca441c105805f1ab6499629284449bb3164c00c85830b0249946e68dd919e61f6482b84b30a4a082c6b052658afe00642c985ad24ca364415a8409881249ae3bf92698f56499e92e81cca4cb495c1548ddb1b9e0c046798d5123ef1f6482b9190a20b15f422a91f70a3612cc40488010bb64412931c2b5003212c4385925f90021ddc81c81cf0bb643ca204c2e920b2102292ec1f921620a6a59ccb390399496687b8d6f1ae2160c2c0820b1aa6149403584b3100a4194222845b0b2635ca92bc303055135b66b685a91ae9495618082a8a49b16d433d523190161f74204c4b108120fc26afcd5f246236a2911d2231b1548c6918925d098616ac2bf84bd09ee16bc6ef5231a4ba100c255857f1b1248c492a52438052492a6d4cda9248616ac6c55243899216ac6c252238b5637726d4cddd0992374a6afcd5f24864964924925d0b56164c6c18d8b0032361c22d8cf30b4e1f5c3ee8d8d20ca495c27b8d411b5249346aa4d5fa4ba490c92c92491b12372c2c98ddd0032375c67985af24461f746ef8d4f09ee00a49258da91abd) (ReplayFast.packedGroup 6 0x2b6c420825b040a037c11a8613050150060d780cca7ff0b4483c53fd9de24fee2d58f70a633188434486549c634c64718533f8f52219499f829ca7ef4fdc80053f9822e46aa9fbc5ab1e414cfe99f86a0a38f0b948e34b6d96da4fcc79153f58b4e3ee29f9c5ab0b5e400a9f8c5cf0c3d4fbe2928f829c6738d42d38e32a7db3dd49f5c5a71ee14fa67f685ab1e314f9e2938ff2a7cb1b342f8474580521d143844ec18b4e3b02342c4c90d094f8e14880f2a74b18849d25117a22e2002243c48709614f86034870ca7bf169c70c53dd80464f6e0348708a5e74e2c7c5474589ce1d1482c92f2a0a30d346724b7589ce13248288b74a7b3139c172870503aa1d0c3d48123029e2f629ebc2e509ce1c4a403c2e509ce201a9eac11321254f4e2d38f96a7a3169c7c753cf804601a49d553cd9d6e169c75953cb8c46217a9e4c01909924cac97e53c78d9a19729e1c5af27854f162b3848f1f694f0e2d59022a78316bc77953bf8422076a9dec01b263d081e3c68206a77716ac6424caf8b5632ba9dcd2091de92c060098b00a76f065c0ae53b588ba33a25bfc52516fe499239fc5170e7d4ece3d692fc99cb00a467253b1869a3e52985c01d1c921c140ea87590f524c2a8f6c525161135be0348d6e8d0b1a148f653af89924bf29d6c45d07d94eae2918b098e1a07543f78b08a75300a40ea47cf88ae1f3a6b1c4c91ac54e9e3ac815aa107420c277521f8992487a9d2c68926954e8e29184b515a220148328609088d4c862d58e72a0c34c8483053a189ba0abc91652338a4e48ca830c4c920c24b528edc5231f8701a48ed4b818a4a3cba342c52308fa2e0201cc0390d093f067e18fc0a73f3d4c2d38f56a73b3ef42d38fbea69f4d6c9a78f28a73737dc1728efca7334e549cbc5ab0b5e3e629cacef90b4e3bf29c9c29d05360d3470d82e11dfd407e2d785ab203d2e6e3ee87ef17354e469ae8ef2a6870b949a1538f9cee169c7394fc38b4e3f0a9c6c5ab1ea5045608a815ca717169c7c3538989223ed2979d2f316dd4e1e0338023032e4dbe9b78704a70b3e0c3118f7ea707169c7cd53818b4e3df29bfc5ab1f2d4df62d58f98a6f70abc43153798d7e1a829bbc527069a4c260338023032e4c2438252a3855e4a8a9bac68923de4dce2e493718526187a95ac01725694dbe3a18122a6db169c75b536b8d1219e29b4c68905aa356a677c06519dd4d9e27381d4a6cb139c8288bd8a6c701a46bd53618c42218a9afd30518a521ae84681a10e331c6444148638d12196a2f0c017262d09ce170829f069a09ca20ec2d120e6077411685e50d7e170432c427380520b8414f829b06920d2c15781dd03be07e411681eb10c617842f282730d8e21ac1fc879d083a478c12c535d8b563df29adc5af1f014d6631093578d1219da904c5ab1f0d45ce34481df2412195a868d17321a2083c87881f503ba0a0c1da9355a3620f629a9c01f19d12e6e22d806b173546367d4821103ba46340ed535182ba044c14f534f8b4e3cb29a6c3b9061d4d2e33b93498ad23ed29a3c01b23c94d168cb8d8ea68737a41708e62a67f1afc99f5341869a3ae299fc2af0cb94cf601293169da31664768533b8b4e323a540c6f515014ce617b8b16a66f00948f253358b563aca999c2e116414cc62d58f8ea65f03ac1ec4ce585c233925b2c52916c94cb60c883d8a6571e043d6926ca653164c7b7511783f2445a805c5a720154b662c992d8a64f01ac7bf4b5196a244427fec5931ff94c9627e9323892a3ed2990c41f1609331e08c829a815302a466352a9a5520a7a21ec00305d2416421e83f28b7316e41f94b078a4a2c1a98fc52500d61c34583c80b0fde209c26e8b06a63b150c2284415a472165420a531b82fa040a98cc2e11e393ff62ca8ffc9e173c2c2d58fcca62f11840308b48a62b00a45a44b9588b62e52989c0e501454c4629b9302a61f105491c50f9804643e2986cfb70b563c0a985c15d022e0a7a984c75b02b92e569328b050fca107c5ca5307960a00742198c72a60b10cc5825303891e114a980c3b504c14bfe0cb9094a43348641f952fd90161f746b152fb8b563b3a97cd0f32433486425952f78046479297ac34d1eed4bce0a684b49da3165476852f18b2a3bea977c5951ee54bb623092eb84622bea8bfc49122fd40f60358525207949960359264a5d3116c39851d980d6120494e91d8a5cf139489252e58b2a3d52971c59520214b8622a8ab6a5bf16c477b52dd89ca209a207c40f104d4b6e82c926aa5b316547c852d78b2a3ad2398c06b0a4a1cc496ac4c9222934ce2d48d328823132420852d38b2a3dfa968c23120614b3e230823101154b362d48faa9aa701846a952cb89924642964c0630e191046208840b23314b1e66f80171d514b1614880f0a58703c402a52c188c2018c5c852bf832e424a95ed21903a94aee28d8450a573018438652b7856a49aa95ac0630e114ace77b823119e94ac62ca8f96a55f018438452ad80c22e42955d06b01694aa60ae875d0f554a9e099811a9d2716a474952a58a86114a951c6bf0ef5437601390dca5430b8414f529f8b523d8a5b5cb6b0f49424e1a69092a53b009c8f2529381ca0282842c6c121094a362648b48a503086c8e550efa1de43ca93ec2f920fd498e2d48f96a4c316a4759525d8b6216a478952418992))))) (q (q (q (ReplayFast.packedGroup 6 0xa487f911d0f560ba482c92b521e612cc6ec8d0a9b0f0b446adc2250ecd1fde3fb869f8d1218841a68527233e4874402880b055e15cc3d691bd053e1afc16a8d5b0d3d1fde26188688b6b0d34293919f243a201440582af0eb21eb489c829f05c233ec0abc06326a2096a08cc7f71f361fdc0ab85930b2a166408c8ff320323b74807924109ba16d208cc5930b2a16642be81191f3e16d426484dd1e7d16d62bf841b0b6a4d2a08cd0071daa132400c8119282d1fde0ab85990fee361c971921f1db1361e2ca857d1ee249446c385fd1b39361e2648f968fef055c2ca85990fee505426492d28fef0d3429385930b2a16642be814502160a5c3fb9297261e49441b593c502860da46c3927f00ce065c849815d152e1d6408887a7053d4a5e2be8d87244713249774d87806e3cfa3fbc5ab0fee49441a685ab0a4e12ac6c3941d252e137403392be9b0f0d3429385fd0bba488c3608d868fef3a6c90f8f2082af055c3fb8f9aa0db01c455647f782ae4bfc7be834d0a4e41b41ef834d233e202c3d6829f05aa07d41088eb30fee487c7cb47f783821a243fb8aa4a5ff0d342938d8f20db130c26488691f2d363e1a6919f10161eb414f82e11df117f61a6852700ce4bfa0abc157098613242fe8d8f038241b47f9901907ba18843448aa510c64c641b587f7071e0c241ec821503e60a248ae506d8382042c1ef8f7706d63e7c55293190b9e2b0c9ba8433028604026c7d4191e5e188443182af264a363c033802320da00641689368a0db042c38287a92725363e2d58d8e9e5f16ac7a245fd82ae13242618527069a17f47bf88698c42218c98c82af0d7e0a7443486a08bfb132479785fd09ba41b49c49239274a508400c8013231a317aa10c34d0a4e367c033930b190d507e0e088b787be22da836cf2f03820f7c2618ad10c422a9443193190b9e2e9e1c786d695a313247b945fd9e5e0d3429384c9028a0a5c25a871315a2201440582d50bfa15cc3d686a1053a182430586bf055e41b48de83691b3e3dcc2488419174e16fc0fa4f2f869a16ac29384c302160a5c79784dd283a18849a6c68910c619ec33b83312699507626484ab1e4248e49c48c73252e004c033930a9e5f0d3429384c9096a1c4c402880b05c215cc3d686a1053a1afc15791bd1df5055e7978157283a00dc7c1541d89ba00dc08c8019002632ac91c918d18c532ae76a918f1955046626e8f771f6a4bf424892f71b4500de2708527069a467c90e85dd100a200440586f306f61d6481c87ad053e046408b825b006d055e0ab8f2ea837004c64554198b563c929b4c5ab1d49055e2d58eff0b5613740858527069a467c90e880510160abc3ac85730f5a1a8c14f86db05aa045c33e81571de21a2c0be9239171500de84a8157000615641f983f1094200da9a2cf251daa44748034f2f9e5e0f7c1ee8f6a9e5f3cbc9a2918d283216147c184b1100a15cc293834d0e261a8c9b49414a83307045588f83282b487475682b51efd4d16258880b0f5a4d1410881f505aa0a6c1578766a16342c438953458962202c3d693450b9e50543449375083e46649a0829f05aa1fdaa0ac5cf282a4d0475c85270bba3ac43608eb4a82b173c258880b0032466497b841f282a505c20c84911b45505e80392411ffd505690f8d9f1ee650262488418a68b07045588f3f896220142b98f3f26823ae429386a31d561824305906d1ace494603a917e9e7f12c4405801921de4bdc22a8f3f1b46465c7bb4f3fa43e3dcc8cb8d9e9e5f16ac79f8f2f0b120024779941521de11549094f3f8b563bcc25888050b5615cc9a28f3f0b0a3bfc9288527069a1c4c3519369282d494677f8ef70a4e494279fd3451e7e004c63290ab27f94fc61a69350a68b173c79f8017002650246324f3f8962202c42492f708aa35ec8cb93fc9e5f16ac79f8f2f1d3a149c1a6921d243e17741578f2b0d7e46f631091bc9e7f16aca0a9199083e4d1479f94170d1247bc55885c905264fc279fd21f24823cfaa0bc5ab1df54d162e790e9268950562d58e96a68b12c4405801921de4bdc22a9415243e4d1479254159e42465c6c554138d9a4222a08c4e32331503e2d88eeca81b00946a4540b8b5a3e02a04c225235e33d2a03cff10b4e3fb28ccc0192331501631193c6a63b174498e52a58ba24a9290ac5a91e513f1e2d48f7c96d7169c7f8414d8056139417293d91f7e05440a68b6b17b13efe01584e5242a12d2690cfbf1f8e11bc69054039d56434463e532b9e3e169c79152c98b4e400294ec5cf1ea148ce184825f20fd45467b785cf1ed53cee0328d0a96fb06dc0dd811a902b16b42d48fca8ff3340475091391e751fde2c287f18cf2159433d47afa656202a3ced15119e51e6e168907919551cee2d48f9a8d8716b47d046138b523d4a233c5a91e0d108627190fa81bf0d3429384e5096a202c3d6829d100a15cc38982df05b2471c56886a106f6037c15c87af213216a484640df8b52037a140c5cf1561096e00b92c8846b16c4102c5a91df1037e29384e5096a20142b987590e260b7c1a691c715a21a8406f8003002e056c5428b7d2119037e29384e5096a20142b9834d0d421b0c40a880b0f5a0a741bd8ad10de200ac401907723d21c4c16f82d9238248cc97381d524964a74863842100c6119c3f887f90fee1e7438e873b0f36) (ReplayFast.packedGroup 6 0x130c157905a84e7044c009801905b604641a5827307ba18a42d992e91d2e0cb477b42738026006413985990b2616d49748eb08b6b16649828c5e84e70b840098019002e0004314827325d24b54401880b20ee1eb414d82af0b6a3ac483c8c828b6b0f742e690d919be315491c843309ba048c0908197026644846b34273803216d47c8845b207a2dfc2d587e70fca1fac2639077205641ec3d482731d6916d61ee85cd21b23ad21a5c1130026006400b811906963c8467d8e9b18d64ba411291af1e3914662cc85931da24ba4766434b85c2006400b81191ee64ba496a880b0f5a0a6c1578d0b1ede44e4755411385b6046408581130a3200a400e834b160a10cc632434b8216046416d81130696146634485950c520a5c9278dd109ba130c5a7867b10c61ba41f3c331061d0d2e0148ef082270b6c08c83e7022641841ee862907d6492c3f7903d1d6a3e44196c1bf10bd044e292806b0a32132496a82b51ba22014400880b20ba20243ac877720721f343d6834b039a073c879864505360cb413a845d022611040aa4519a63e0fae014930687cf04641f38f7309924ba496a8dd1100200a400e90391d363c7463583f3044a11748d78cfa87cf14940358f7309924b5415a8dd11002417487f801d0eee1f341a58349179a2f3c0e681cf0c8a0cb413a87c885b7046416d83eb0b6a0f9c2ca879b0a310f9e16d83eb023216d41f38f9f25d21a7c28cd18d1d710f9e08c82db0a32004c33083e7160a10cc64345b58032146628c8b05160e10cc925801d19151466292806b069a2c1c3af87ad26a2492a1f5c2db023214642da80130f0e00dc3cd83eb0f3618842ca8525104e12cc26e84c32472218c1688c6287d72014832852507d51e6e2ca85251a611e1e08c82db0b6a149433092d5100a41941f383ea8d3f16642c98ee287d701ac223847d22b6506a1f3d2d510161eb41a692a107cd00de7cf80170a4a01ac1a6803707d649943f5875b0f52415c0ae93f9053d00de01b921d16fe1c4c157845b05c21fe22dac5190a4a01ac83085b50b2a188434f84c310c621a415790ff05a23a922dac5b51f3d1466292806b00321e1c28c85950c421a2434f84c310c621a415790ff0f3631dc00e8b01244e493a3cdd239086613742e49117104d1a7e2ca869f1ba200a400e930518ed1e1e00c90608a3300640358519098e13142da8c0518063d1401482e119ca43fc927870906960d2415884dd0efe1e1c91c8cb703fe2c340f5826f0f9e48da2dac52500d60d34672930b0b674c1463945198a4a01ac2598dd1100a202c01487590f5a4fc47a242db82321494330905105b607842da801319560d341f38ed10fee3dca1f3c525069a01ac26492d50e62177401b921d212a20041f386f30c761c4c9d181b7021a14642d991a88b6b0b6c292806b0b6a3b4480386210f36130c431886905a23b523cdc69f1ba2007465545b58a4a01ac26492d51ba22014405801d0eb21eb49f88caa85b7149416d80130b6a16543cd8d318d3e130c434479b8b2a1e6c76a45b5802e3dcc26492e925aa202c3d685b5053e0a6c1a682af268a3ffc89c8d308b6b042c1708e311e4a16d474d42db8a4a01ac79f82db09924b546e88805101600a43ac87ad27e23c92828c1190a4a01ac00c90512446401c91684c31eee21a62ca8868a45b165434f8f76a44f13743d5922ca447487c7bb5007a00e0d349858ca7043607d416a8713053e1eac08ac75d022a1c22828c01900d6414416d8f3f8b2a1884292806b1e7e130c43182af21fe3c94434c34d10d143fe01493329e7f1a7c79f50518032132490f8f3f9ba200a479242dba00e4144790411982320b6c79f90ff24464e4487f92269f533ea4108922b9c964572913d18d1d59488e2cc8eaca433017c55650ffa1fe4f2496990ff27920f7431481c110be43d47bf8689220a486426193190d4e13f433b5219803207041ee92fd18fe0074386917f80be0032882c43326e943fe00c90ff0b2a3dfc26493b3220943fe00c862921fe4bf426184c91efe218c1578ef300520b8414d87ab0f461c243bb8067039a365c0ff849522b631fa87fc01921fd441688e8ef2a1ff4bdc3d687471de6365c01482e10e1a0a7c0a5812309ba4c8a79fc11905b63daa57bc5cd15ed3b9615792669bb3132415a8645096248ac14d45b78b563fb216dc5d11bb23b942cc85950b260b6c98792510b6e0b5487f8f3f243245fa79fc01700263cfc0388c08a1ff1744928930f003243fc97e84c91e7e01c488250ff8f5a4bdc914829a85b7376477290ff05b5486626492d699bb202c3ee921885b716542cc85830ba2494475084c905b601c48bf801719ba16ac676517fa5fa4bdc6b35105a5b2367c68a92ed190d43fe00c8dd91dca17449288f3f00be441497e84c921fe4bc2882d2f7247943fe2d592b09dcb37642e883df21fe12e2750cea10b563b9287fc0091e7d403e004917e9e7f17449884dd987be17446ec8aaf03824ff257bc6890b2a18a436691bd055e2bdc16a86e70cf12bde00c829b15ee1eac11682e9244e17e26eccdd90b32488c79f4ff38ac619fa79fd2ef1d563cfc15a8019265236540338023262e2d248828d0a9e7f3fcc79f93289fe701d42e8851b0926114a79fc2b5003212cc92f88089dbb202c3ee92f89bb317441ef84b9037e07049fb84c91de2)) (q (ReplayFast.packedGroup 6 0x48c090813300aa337c07281971acd044e12d80a9002e006406f941f07be004c0e08113232a166462a41138152004c001803709ca044c0cb90931915044e05480131845037e1ef81c1231e00340388cde815300dc0a690d501523e040548037029a096c06f81190226019c0a84113829a00ac27281d50a4e16a481340df815200dc0a680df1f3a431c64440df815200dc12d810b052e086c0f9916d06920ed418991b1066e172420f907109862b22054c037015243547e340a984b6070401b83df015216648c78211232a044c06f8ab122ba173c854411389ca431c8588c8a81bf071406f8f9e8153096c01b84e5022616542c983490152431c641924118a902a6643802b09ca10942be8f9125823454038941f0152019c95e90f8869316542be825b006e45b416a834909924b9c0cc845500be4aec7df434989ca4e1ca0f8d9e82270f7c12d81c1006e46541a481130c422ac42e79375083e41c42619319174e218a089c1131d6a431c62a4113a4c6431c90f811286930f7c12d81c1232a00dc272802f043607cc8b682d50e26044c7cf8ab122ba173c72541138b6200ac27284c9259606644058eb9056a2fd45fb811285bf16b477e42d98b5a3a8a12dc235006d044e3a387810f5a07340e78113053a09d416c82df06921f220a5c2af02660412089d1f7053d00de089803702960064009825b069618d42d98c6084b7052c0098019006e31f48c78eaa829700dc0a5825b09ce10741a585fd0c6a007492793808c6b169c64245fd89ce0b9438993870232507c6d1441d84b600dc0a583dd03820d2c20e8c872792177662a85b38b32463220ec01d22fe4f6212dc14b0226096c1a58c89003a4c7c7c0434ba2b6158c91c425b84b6044c01b8119283e36849bb8fa084b7052c089825b25ee4bf42648f9c84b7052c01b811302160a5c12d841d003a32248c7834b1af24f246f0441d9f3a377c7c0434ba2b610cc10d81f322da03141da91b30625096e089803702a3507c6d0414b806e044c0a584e705ca1c4c12d834b003a05447bb862318fa1654273810b052e463c10d81f322da0ed418991b10d1a172420f865b09864664755415182a231f21a5c4e7249e3daa08cc3df0382046212dc14b09ce0b949c38037283e36520a8c037231e4b245ba8eaa8297044c7ba41198ba22aba01bc113006e046400c801316da0f740a584e705ca1c4c2d78eff1d2e211485585a718e1052e0098019002e096a08cc037022604641a5814b0b4e3be20a5c4e700521d149ec87ab17b2052c0a885de86970a5c08583151dfa1654014841d1f020d2c035924b098643fc67287ef055e0d3481e8fa1280a3e4a20ec2e107ba10747d085d1155e403c9e28da1032e244a20ec2e10a4e0d34389930909ba4e246d04273a0662c3201bc11304e6132408c8037002e0064009825b09ce0b94258880b0f5a0a6c15785af1d2e356c632425b9d6e16640df8c891a2e10cc11287e903b6023c02c4037823209cc2648037022648fc12d93c106963cb212dc4c90ba2096c27382e526ca12c442493871006115483b9197029635ea1a5c0291ba23e0212dc34b1dfa0f7426480291d6e096c8368d1686970d2c77e43eb856a132488e90ff0f5a017c76e425b84b64bf21a5c4c9276644720a5c02916de052c9ec4273806e044c13983eb0696004c20e8f9d0b5e16cc795441d802e177475081bf0b5e107468043eb80320d2e7ce83eb264e0d2c9ec43eb89ce0b949c385d124a2367a1a5c02907d63caa16dc029263d09ce08990050b5e3c8201bc11302320d2c00b8019002600dc264875f0a4e0d342fe919f238e202c3d6829f05c236347518d03168a31d201bc34b0032005c08c8113006e09cc2ee84e705ca1c4c16d45dd9dd234fc0df841d80e21fa21a5c11907ba12ac08982970c6a10741a584c920c21a7c0df85990b224d3c08985cf0bba1d7e9c190270b563d1a2eec4c90226149c1a68d8f0bba4d942d586c11e791a7e9a093651d6d1076089834b243e2dd47d0434b82263e7427382e50e263e7a16dcf2f204909ce80b93d7203104665b6811382320b6c3148113038209cc2ca869f0032004c1a583dd10be44147d48c5486971a242ca85250ebe0d2c22d903d0b6a2dfc3f28c59098641ec20e91548d3f09cc2ca811303820b6c31481190a4a1a7c3c3875f07ba217c8828c828f0f1a242ca806b003a2c049278dd10f561374261867b216a218a3afc34b0b6a328a34fc5950a4a116c81e879d246e1fac26187a920ae218c41382af198d16d610d8519a45607ca1a5c5950d9a4c641a584c305aa2bdc0fa821b0d3d09ce08981c105b618a408c82730032004c28c83dd10be4c3c3af8c5f0b6a463228cc51928051a7e8c68c5884e7044c16d811904e61a7c00e931e8d3f070431483dd10be4c3c34f875fa5d2320a34fcb95196109ce08981190d3e09cc28c94030d3f00745688dd084e7044c08c8c7d043607d416a8f7321c64b52089c2db0c5204640898019002609cc2ca86890d3e1d7c3c3845b207a2dfc3f584c30f52415c43193a1104d1e1e2ca8787220a31ba3c3c3dd108a4d7a3afc5950c520b843af852505c20d2c3668595220a32ba34fc69f05c23a6c6c38c6a8d3f1654314852506961b3434f875f88b640f45bf87eb09861ea45c388628d3f165476693ff19450d2e2ca9319237a) (q (ReplayFast.packedGroup 6 0x3bec0df8e970b1a1624258870b1456202c35f87ad20960d1c5a2c6970d763bfa4efc1c113923bd425b8eef0292137454d81bf1d2e130c1fa84b110022dd4008843518c927260e084b71dde05242c684d5229512de54d814909ba107c0e08efb037e3a5c2c689631dea12dc261914a896f07040df8e9703863bb477d8a9b083e052426e89631dea006415a83f10fba1f643d6881f0c8e277c8258149096e1afc0e081c31dda06fc74b8efb056a16342c483470d763bfc34b89c9135d277e0a4858d229527261a381c103863bb42c680090b1203f425b81790d762e9a4b1c4c92331052654d841f038206fc74b8efb03863bb415a81491dde00644b18ef5099246641f887dd0fb21eb482b881f139219124b1c1bf0386258c0e08e9702923bbc00c8a9b083e3bec77682b50b1a12f426084c301f614cc1f885610a6a1f740968e570f5a4e4a4b1c1c1037e3a5c0a48eef00322a6c20f8efb03863bb415a858d135a258c26183f10fba1f643d69057103e191434089c91dea13042af89b90cee198c77e49c9838206fc74b81c31dda0ad42c68dd9053619a477e49638382070c77681bf1d2e0ad42c684bd1356132477a4149968a05240e081c31dda06fc74b8efb056a258c4d6855d1f6a269c2068ef092c72d140a481c10b1a12f477a81c3037e258c1698331067a0cec5ca812f0cf637dc2738efc92c7160c20081c103863bb40df8e970b1a00242c4838b071a0e3c1c1855f0ac21ad40b98eff0a8a395c387846d069a3bdc67a823112c505260e0858d097a3bd40e18eed037e3a5c77d82b5001216244e48149135e277c169838d071e0e0c0bc86bb13c62e9e72b8b87869a3bfa4efc1c103863bb42c68331067a0cec0978b87139d05262568148939307040e18eed037e3a5c77d82b50b1a26ac4ef82d306620cf419d812f170e27224efc1c100120e341c1817913be395a0a4c1c103863bb40df8e971df60ad400489ad172a0b4c1c6838311ee05e44f081491cad2e560e081c31dda1634198833d0676272c0978b878cf64e6a5a2ca9b086a2a6c1fa81c103863bb40df8e971df60ad42c6800918ca00445ba87a3168a0b545c3939b0cfe412c2b686e70abe0d1c0bd93931cad2e1e0e080090b1204c4097856b0ac203ec4d38453135e269421d8ef296eb130c0e081bf1d2e3bec0e18eed056a160c00485890eee1f340e78647045a1afc2fc8ef70bb608c44d28cf501fa029a5a2c1c103863bb40df8b4b1d2d2c3623f8ef895ef268c4d3840513592b660b9856102f12a6e0e0820503823bc40e0841b15363be2568c1c127312a961028ef0953707042d4939909fa3bc2480c1c1040921a623683fc90c73d8c12b8eee90b3265c4ae85d71335211e0e0800c908b149c984483d84ae3d4a406c25515b11ece2ca8a9a83d7005c6894049806e01240f58589104a16ac00b83df0f6507ae0f58049002e00dc406882583c216c49fe480d837e0f7c2d587b38bc6336403b87e883d716c4024801925f600dc0248017003216ac67681eb1ca1052e16887b2809300dc2d5814b108e07842d88048901301dc723432187460c820f5c06f03d51ff603893028ff306f441247958dee1e52044c01701111fde0e08aa48fcf0f7c8ca453d8ba214f23e7c6f30ff91e762ca91bc8f3716c49f947878b2a4c623c0c5d11ef91d1e0e0909c8e8b18ac92b4725893a2032387c5cf219d0fae03b931c83df01dc952404980924cd20f5c539260501261f593fb07be00dc02485890b5600340a5c0771ce5012617081ff221a0ad41ef80370092002403b8e750b5e2ac473b40498b5e00740ff82e1221a0abc15a83df001a1d1480782b3056200dc25583e30092130c97e84db0e8e1e0438787ad16fa2c340f5829f04de16ac9cc839b1ce62fb46ce868915b6018442c8d1303de1a0c0c5890080930b840ff910d055e052c26e8fb50836107c02487dd07de11548c04049803a1c94024414b8296202c25a851b26051d162c685830e1a4bf42d593990986218c7cb469f831605ca2eec33b05a50fae01b83eb00ee395c01b932087d70fac74b83eb2669107628d817a87d717741ef800d07d61074632848f22b5107620e83df001a162417080290d3e130c3a2475f8b5633123a2c3df001a052c40584b50a361624981441d89ba16ac91c8c8482970b8401487470f5a0486090814b05350fae778841d0b12042c14b82e107d61e1c26e84e70e8a3b742618f730ebe3dd23a2c03702160a5c3d6829b055e39ac6858f730e8a3dd23c3c2e1005200dc34f84c305c200a47358d0b0316440408082af107910762c685830b123bc40148d9500c21c343848edd0f56130c20e84e705c200a46ca806121fe052c59b475f8b1a160c9a647458b1a1a2433b867b07720c3c19a8713831603fa34fcedd233243bc3a387ad0942048414d83270ea517761ef85dd001917f629c84528bbb162492893fc883b3aac7788f75223a3b7487f8f7309864dea1a4c01921a90c4e1ee902e84b7188c2e6859b21e905461c28362829b1b3435941138a4e1c4c9ea81d481bf10cc2e440a98a4e34c201bc25b0152006400980370bb902de24080b6806f053408980a90032005c12d803701be004c2d68c88822702a4009801904b61774089814d8152006400b825b006e00ac272918f043645b416a814d25ba3ab20a6c80320ee) (ReplayFast.packedGroup 6 0x2baa37fc3310dfd2f66313919c979f1b342e68bcd99aa477217ac2f505760aa2127c13b049d1a6e26b869b0c4a156c25e471785361c5c08d4aeb832603fa572caeb15c92e0603393b696eb2dd45c085250a4e3f7a5c0cfe10a523f5a5bace8b1d0e148c7424b45968a395472785231c992d1677085290a4e3b5a586cf411cc214a47944af395e63cdc72f85291e4d2bce57985270a463972579cb811cc92a6e31984be949b13ec18281308bbf177c0914a0d867604aa503c173076e0ab2480c0cb0ad6033a3e9c36f0fa5220e31982a88fb718b415647bb8f76220a3e9c3250f891dee14a80f08db74734155469b8c4a12fa333c3b505120f622a5c2d50fb50f9e50791d10bae282a0e5c06508ba11120a4c5a91de102a60e080a90ab615747da8a4c815305240e081bf1d2e16342c180090b120f9c2288ef30a961a6c26180a909b2135c7778ef50a463bfc0e582af0cae1b3477b845b21de283448084dd0cce3bc47da91331df9072e0e080090b120f9c2288ef30152052434d84d71dea148c77f81c31dda06fc74b84d91dde00642a5858d0b061b6c32b86bb01fa0d1c0e58af28db70704004858907ce114477980a902921a6c26b8ef50a463bfc26c8eef0ca61b3458689a4839707040df8e970b0600242c4822d014e17e495940a98a960f9c503869b09860704004858908a23bcc0a481bf1d2e16342c184d909ae3bbc77a801908ba116c2598cf51dee20043bb903907e202a477f86cd23ba195c2fc86b305960ecc12240a9883e07040e18eed02921a6c26b8ef5037e3a5c26c8eef0032152c1f385830b9207e49cc81cb015208b48858e568d37152c0e080090b120f9c2288ef3029216342c181c30802195432d8eef071e1b6c22e845b19ea3bdc366869b107e1c2c1d883648d370704004858907ce1144779858d097e3bd40a485830a9619542008eef0db6116c77b86cd1dfe148c0e1869b1dd91b6e0e081bf1d2e0f9c2c184011dde00642c6854b0292196c15786550d7e12fc77a80090b1211447798a070a46149477f8e570d9a3bdc3bd822d0462442c67a454b87ce05240e081c31dda06fc74b85831536107c2a584011dde1b6c157864d16ea281c5079111168a1f4a5bac6db029219340e083e70b06152c2008eef153600242c4845116ea3bca36dc1c10b1a152c25f8ef507ce160c2008eef001216242288ef30292070c776865d0db6117422d8cf51dee1b3477f852322021a6e72b83690d351b6e0e0858d0a9612fc77a83e7001216242288ef3140e148c2928eff0db6395a2a5c1c1001216241f384511de6052431b81c31dda06fc74b84c30c96193c5e68a07141e26945a2854b05620acc4ed84d909ae3bbc77a90ef0a4614943638e5710e221d43a68769030a23b407c8161118a04d448e4bcd8292192c54d81c1001216241f384511de6160c26c8eef16eb116c77b85bb0be12c3622d8ef68db705240e081bf1d2e193436691011dee33d411891d08d370d344f145738b860a4c58743e783820f9c9ca443f876e0c421f3c1490b1a15cc9ab83e7038216342b984c11dea115400485890db614ac77986e71dfe1a6c2918867207e10fc23e8fb5161a3bc234dc5230d350f9e0e081c31dda163400485890d7e0f9c1a38b450d763bfc1a686951cae293c338c56d02f50f9e35f81c10b1a15cc2608ef5001216241f386bb13c63bfc29186931de627b4295c56908a50f9e35f81c10b1a16245ba8eff0d660ecc1f386bf03822dd477f858d0b121acc1d985730292160c0e1852b0ce20c445d3c331066e195a338c56d026114ae35f81c116ea3bfc2c685890d6615cc22a81490a5605240e081c31dda06fc74b858d0b060b54338829f0caa1eac26182e909b243cc77743e78b1a07042b984c11dea05242c181c3174e2f3432b83e70cf52f363448148974f07046fb81c31dda3bf418a939b174d2dd60e0858d0ae6130477a81c31dda0024348836916ea05d41c3836507660eb433f81311dfa4e6c6fb8ba789ce272a5bac1c30d220da40e08eed0b1a15cc2608ef50292160c1d8836507a60e0c32e84c3034a15b46fb830f0cfe4d9477e4a4d92023bc24efc36913930d941d881748ae72a6c26e8455038206fc74b857309860fd477790f30fb2415c2588ef509e213cc413c2df1de115ce0e080090b12158c2298ef30aca13740a481c31dda16342c184bf1dea15cc32e86b3055e3bfc29184b5149e29344058695225515ce0e080090b12158c2298ef30ace137422a86bf104e3bfc29184b50dca201472b857302f60d1c3504827838200242c4856308a63bcc2b384dd08aa052436684770dca1c2c72b46e5904e1b94932470b801212de0c58174829307040e18eed037e3a5c2c685830012162477d82b50292137425b8eef13923bd44ef84010ab61c2c82587ab0f4641643bb87cd096a26bc7798523104e3bfc72b8a490d7e190c34085650ace1af40ba835903161b6467a85e9002a07340fc913c9493159435949af8ab62e92385c70b038205242ad81c31dda06fc74b8efb056a16342c4834716ea26bc5d38a4d0d7618e477f8a490d2a0cf4527866f0d1d2e9e1c786d5172b159435e4b75868e07040a4855b13923bd42c680090b12158c2b284530d7a3bcc2918efe968b0d1c2c681c10b121afc5a2470b838205244ef855b03863bb44e48ef509ba)))) (q (q (ReplayFast.packedGroup 6 0x1545308213265905c60b28bf102db16bc5e54167837606e40db88b111661d5c53e4165823e023c5e2800517c606ec0de82d5060a0c3417d830b17a62f2c09d81651792059c0b68bbb004a0564535817109b215020acc0eb02b20b3c1ec4171837606f44428887001a082c02f8071178e300c5ef416d827606ec0de80e500da2214443800c82cf2f2c09d8165179206ec0dc81bd176a00540b382af059e0a6c1ec87ab02d62eec0748a6b01fa29820b5c025255d059e09d816517922ed400a8bcb020a03fc26c8bd702ce0f641ca879c82cf04ec07f8bb5037606f40db83d515d6059c148888514c6221c5c7416780b6015420f80e907e22eec3ee80252571054e1c883d90516054a0b2c5a305a241cc0ee80ff04762f940afc28b219105668a1932e823f047c5e585ab17d5047e0478bc5000a2f8c16a830105ee0c341838bf117a62fbc09d8159023e1374271923917b5047e08f84b082b32fbc26184c9020a04045eb838d05a60f642d2820f21e2054e1468054823f202c3d6829b056a16cc5e4408f800a2f8c16a808f00be047c5eb815302be056400c801717922ed42d1859f00de01c45f78be7178e4ba45ef415f80be002c00481b9037a00040af415380be047c5eb800b001206e40de815302b2057e014802317962eeca0f902f00e62f7c5da8bc708ba1494222872d010d05665938b7c82a7047c5eb8019002e2f245da907900de0b0c5e3803717a5047e08f8bdb086a47a483b88032322130c56e411f80be06ec0db84312052047c3a0907720ca200c25884c307f6115420c847d0896110c5ef408f811e07043f480bd97b6024e2d48bea811f00145f182d51796023c5f780bd01262f4a05ec02916fa41dc40187a5053644741578bc9037e41e43f485a517b64b2c5eb408f85aa2f2c0148b7d20ee1e9404782af058e0a6c5e9408f9796024c16a800517c62f2c0148b7d20ee200c3d2810b17a6023c14f810701fe0d1c26184d9028212cc5eb830f0a3600dc1db8177178d024e0e187e90b622f6a047c2d5000a2f8c5e5802916fa41dc40181bb036e023c04984c301f212c48c884dd17b61fa47da856b1161024e0028be305aa2f2c0148b7d20ee1e9414f834702160a5c18a8ac9061e0edc0bd8bc7006e2f5c2d09360811f146c25a84dd09ca2f6c03cc55d1f6900160478bd3000a01e45e482b50d362fba046c51b037206dc02f816702aa2f1a03cc0931ab5001616a808f17a6024c1f081bb037206dc14d87ab0eba01e45fa80bd178a05c438b8bc7000a023205ec1bb037206dc09d88bb01fe2a4c006805f02be2f1c046c34d02a501e616a808f17a6024c1f081bb037a06dc3178159178a04ec45d80ff1526299c00680bd011a04a40af916500f1056614d87ab0eba1e9483b81bb037206dc0b88717023e2f1c00284dd02aa146c2604093855e023c5e983e1037606e40db82d502b2072404980fd115a29f40b88bc5001a04a40b5816d213e2a0c5448bf515821a5c545409385aa023c5e9815903920cc415790c102022fd41c6809302e22f12049c101218206ec0db8aab0126070421f88b08127062c1f081bb036e00340b2815f01262a5c5518ab90d2e1b545544171837606dc0b841c9855e06ec0db813b178a05c638b8029004602a484d8bba82b30abc0478bd307c206e40de81b705aa2f1c0ac80fb01ee05c428d81c902aa018c0338c59176a2eec072888883931d643d3829a82e32f1c5e981b9036e12fc25d862f0ace0da45fa834d165d05660478bd3178e0abc1f081bb037206dc16a8159115a29f462c856705361eac3ae815302aa0d3428d8b9717e905660478bd307c203f41c687fb02b2064c2b081bb037a06dc45887bc82b32f1c0dd81b7097e12ec317856717d22fd2047c2d502e22f1c0ac82bf011e07240c981bb037206dc8d18a7c83930f840e18c590c6606ec0dc81b701f604ec25e8a9b178a137428d811f212e0552047c2c317922f1c31981c307c206ec0dc81bd036e40bc5dd91a30eaa29f453880fb0276013425e8bc51652003426e9387011e0724595475583860f840dd81bd036e03dc3de454180322f5a0acc171178e18cc0e183e105aa482c1a38159097a2a6c083810509ba146c1c38193027640bc5e290fd177505660b891a324160eb45e381b9037a06dc16a84d509ae2f5c5f7815924021374339886d07121b642a0875521962bac538814102760f645e280e9270e2eea3aac1c307c206ec0de81b70eaa03e43deca630eaf02340064755837206f40db80ff14e205049974541802e00645da91391791056626a8bd724160d1c1f081c3178e316431981bb037206dc28d81590eae1d5483b87270a822eec54f80ff0f7a04ec8f18bc4953f0e1c29983668f7b482c1a380ff02764c245e2454187c206e40de902f001a2ed403a8017010e30145ef41718c66070c1f08541241647ac42781711572480454d8bef0ce61b543de886d837206dc43680f9165a2ccc31d8b3090db06ec0db906f1525150631983e1037606dc15f82c705422fbc62f85410daa2fd44368b3501fa03dc25e8a9f155219cc31c8aa6966b06ec0dc81b714fa2cbc59980fb0d2a12f42b28b3490db070c4364c5f8542480454d80fd0ace05da62cc06300ce2ed48178bba824f0cd40934c0588ba453c5eb4c038a4a42425fbc3a7033d2fb603980ff0722) (ReplayFast.packedGroup 6 0x70c0df8f450d1600f47da812f129e3b74712866d12b6157c2608e0105c6387670e84e31c4100f6346868b06820d0c19b833d127a3d144a488b5127e07040e183d7079e159c2b2812b1216256c086803d128216ec4aa86031c82388c1718e02807b00bc2c181c10012107c01e85c7111e3b345624f458b1a15a47f988b5127e070c0df85690ad6158c4ad812b1196253c79fc66d1c4b38946fa82b51c853cde4478f2f807a2502792c2e505c231d2790c03f11853ba622a8583001216240df822d038e02042ed80a50bf233aa44cc03b00822262771c93b038e2572770c93f008226f276ec93f0222253a713c96d080a25c2465cedd1396043449448c5825610642c183fd117a230c46288cb119a231c45883e5080a045c7134edd821e04444894ed591d623dc20288f09da3159c766c26301a53a960628796810b06fc49f8e8f010a273a751c1c11d430f5c1e782629c0337f470384e31c013a4645a81e311713a3e4b0809911cd3a362b3812b0a091c660ce87190dc13a2e37b827d0f893a1e2d88fb89d0b16c47fb4e658012070c1b483af172d39760e082649cab0ebc1314e4f8b623dd2718c9cb080a26f26efc5b10151363e0e081c3025a42fc0984d818b6238d26bcc58d229934c62c68d0189e249da52bc03d0076268c2e0893c869f00641a781ce8c7b295c519863d136d33ce1458b0e99cb0e241b24ce193da183c4c14cc7801206fc1258385198d33662e9823108be474266ac01919e5331e051828d049132de7a882b51f2132c60df8385048d17ae1c981bf0bd60a3c1244caf886647f2655d3011329328e014811a98df4fbc7c64c639cda148c73749df8012070c1c189de885710142154c61852a187a62fc5b10785316647a83e511d9014e0298b0e980b01f403f89689807160c2e34bf58b0616240df824b0be20a3c12342b989320ae25f6c1c104c52fa67bd845d1ec12f9e0d1812c972f05d41c38364971f0c34281867d9f6a106c0fa85c10ad219f25b4c13b0259134e269914c95270f8454945fb87ba06fc22582250bf62cd6219805883d3070c0f482ac96670f4c19c8aea966317449284b2f80d212048b54b2d855a0aa45af8a9c9657471426485b88f97471426487ca9653004c8634b278a462da23edc3050fb52b7603981a921792b2e2e690e6959316940ed4aab890208ca554c47f15ad2a9e29184449547225c0f18892953f120c2214a9b8a2e038a3d9c1c30f652a5e814811c952718bc42f4a9189ca00ac0ea4a8f855e4a1a545c59b28252a262949308901b20343804a8389b2100253fc0270e111cce2e683db0e6529f6856808690db18a433d482f80ca20ba023c86d008d29c6241924694df003c3864a6b80320732533c599277d298600881ff2069245e825801119c123062e690e8917f05d41b148b3885e0ffa358c6b1155d22b6314832c90db1c7c37e4273803e09ca408c101055e130c87247bd80424a0a3d3ca7f0d0d1e9631682a88ebb189c83347578b2e172236dc5990db51d5630c907f07760f62395c57f05511c5e22e85b88db71d9c8ab81de8d37146c55c46978ac64802324c3030c3307d4142907e8b47173466b45798426153612e81f28a8318b492b450b84221d9a25ec29101e912d66c18d8908fe36020e9c1d103a61972225c59923e110c615090b8885b1a54370854d0d8d0fee1ab914887870f0c74693e71fd50f0e1e18ff90a523a3a1e1c5250a463a4218cc3df0a150ae621d85490477042440c852e83b3101421641c98af20f241e1860302e3186486986e282db070c0e0830e82cf22fc460800c82cb0ed459c4159851a091a0a9c8710c920ae2094c915122e003208fc0991595023e04d8192811b07cc1874085838e2d12002c08f178a04ec08f808d098606ec0dc81bd036e0b5408282af05a20b1c5e48bd305361eac3958005116222cc531800d02ce017c5da8015010e021422a822d04622f9c2cd885317ae11745ef85cf00ea1dec2fa400585aa00145f1811f011a130c0478bc5020a0b1c5e982af05361eac17482d117920b3c1988101076e054c1ec812917ae006488681f900b6015420f8159052a0fbc5da845508c211745f38bdf0b36173c2fa41298202168420081bb037a0694866809b110a08ea046c16517e2023c5e2816d03b22f240e4800517c6047c0478bc502760c6408284d917ae05c417b8307011a2bac1ec821300b6107c8cc84dd034a04b2046c08f178a05c417b82d517a600145f1816517e207645e4813b063203fc1838153023e041426c8bd707f61eac14f834703922ed41ca818d178e0d345fa8431025202342718bdb087f15ac7da408d83762b3c46784b10462211c4028be70eb202348ee4431837606dc0968a8f09ba08c48778be708aa166c84443fb979200145f1816517e207245da801505d241641f884b1083e1374271839188362f6a18cc2d517a600145f1816517e207645e481c9176a0054157829b0f560ba482c84b109ba138c5ed841b0632107c1f88bd683b3047c168811f058a07240ec85a3037e059440881df17960c442d883b5076e2f6c1ee800d179607240478bc5037606dc09d8bed15222eec12b8bea858b189c16286da82db0c040b6423b837606f40db8a63110e00341058071178e2f7c2b0852514dd072608f808f178a06ec0dc81bd02e20bdc183813b02b2)) (q (ReplayFast.packedGroup 6 0x314e2e8862321e930e68c98307077604aa604c77f14d52fb6947810497b30f541eb82d29733118411883c695cb407415a8ede95ab135c8604aa3a19a040252bc063001e1c12526d1a3149927d615591cf0ec51d263a4876b03392746149833307b10cb6126832d048d26f618f81e305dd268e027814290d702cc307886a906f0cfc11547bb8e4a02cc1d38836891b1274303872521021232176c6e10f760bb2466c3cd07aa099a461c28701e12286241806923e922662f891e10be9225e1718b20910b45d40ad4843875a455a3aec3e107b6136c08342c5858a1d72365c3810d9505fe28783e502fd21061ca808e90770e740cf481d8bd2187a0c0c07b03011e86325868e8f1f12b456a478d8686050a3a7c3430d1d1c767558f6f0462342a388c62b09e61302302c2571b4514361c1871088830c045ec43378f52415c432829d096618fc35042098eaa04aa0c4c46d242502160318d52807b004c00b8c0880770d0419e833706861634346803d010a15742b585690ac604bc2608189007622f477085bb041100ee2c6867f0076232c4588117119900ee0e181bf0882143401d88bb11b23cfc466450d838606fc45588a11e7e2252220c02f037e0f5c75280f3092a11040ff81e31bea26743368992888307040e181bf1c0237ac6fc8e05056a26b2104c02f0b1a19fc0e081bf07ae22f44eb89cb13a2232c01d88971d4a03cc4bf84950c0a38040ff8df283131a3419b80850ad216342b1867f0aba13041a1812f0ad60d0419e818900b610d493841898382070c0df818904f614345728c3a8313070c0df88bd133e232c61c413791323c844424085810a00f41a0833d066e0d0c18d83d70d1604dc09780a9031216ec02d80f504f622f44cf89bd0a2a03fc09c817d0e9e3a3c3c781c704ea082213dc1c304f62e646234189826e0d0c19b833d06821a3401e808501520c6c1e983d7079e06221bcc27d04ea25da0c4c1c1037e098c220818903c6265c13e849d06f208243c6883b0c36174c36c824910b10de60f1897d037e3b8c123809901fd06260df899f13a225fc13e87251082210c3b4871d0412071c4b08247013a01ec74789c106f2155c0c44797931a28743028a24825f04ac2b3812e826f1a2c042803d0d1a070400481c3037e0d0419e83370686015409b8c670a1a267c3d08f250f2e500461d4137903a04da13dc1c103863c941758c90826f00f419b879715460cdc01e879708820d0c1a083a900aa021434681c3037e0cf418d83d307ae127c09b85bb04f6267c4bf80b11866307c15a8c2484f709ec0df87a103c6261428a813901c61d3c03d878f048e3b8c1044137888204dc4cb81e313a111064e281e3131904de0e181bf0882267c4bf8607026d11060e181bf0f42078c09b8603133a15942b6812f11963ea448743a99d2222f2042c03d06820cdc1a18085075222f44638885007e230c2dd88d5103a1e5c7488440903b070400483d7079e098c067444183821e5c2908607016236221d4c085134600f434681c1066e0d0c01d8899112e227434585bb114a0ea42b2856718a622ac095888d0f2e180c086852103c6380a1d4c03b112e16340e08009038606fc7da812f11420444712866d1156157c2b684c1019a38043cb81e30a41030e27e8fb4810b0f5c01780f3038200241a0833706860f4c1e78085117a3b342b68a56810b0f5c01780f313ea314c01e827d01ea268c346858d038200242c481c3037e0d0419b831b07a60f3c0dd8c5d0ada06a42b080c306c6114c26086bd0daa2fb404283a9143228e44ca8a4f0c0e20721d4caf303fe2d12042c07b13ae25fc4ea80850752110262ec1c100120f5c1e78ecc97db0dbc1bd89ea93eb0f5c01780f3038200241a0833706860f4c1e789f5117a2fb47668a578b1a070400485890386159c0d4856101860d8c22984c111a23a4435e8af293eb1a2c1eb802f01e6268c01e868d06820cdc1a1804114ae16ec7708c5d022204344fa85671231317620c858d0382002475180d3130a159c0d7856103c627d42608e0097db070400483d7079e15b47664a578b1a07040e181bf13a2314c7da812f147a0444712866d14aa157c2608e0103fe0b8c6f749a3805e00f419e833706860f5c45d8a57008222544d180f317da16ec4d94bed934e22ec4cf81c107ae0f3c629812f135a04445f6897d03c6181c7014837906e0682629c1c100120f5c1e78ed08f4322544d381c1001225f406781e301623082290c8b90076224a286cc6718e60ad4629413798ba3f7c647403d86823d144a4868b0d1a00f41a188b503760cf449e8337127e00242c481c3037e0c6c1eb8f470b76255437b849d1c4604bc4a78edd0a1a389409b866d0e921d344ad876b0f42157c2b6845312a2242c71b852107460672711c955129222d449f81c1038606fc2b2856712b604ac4858603021a388c70182e31c493d1e45a893f00b625047a385150aca159c09c895b12163efc3a483a5021a479c3b580ab03413d1619e8341127a1a3419b83431e8938de71b8df1056a387a7efc2b519693efe4478055129222d449f80090256242c066810d1f5302bc60d4f47916a070c0df812f1dba30e661c8c3f056a3112710c955111e25240e08009038606fc4ad860304c624ec06780b124e635d201ec33d068224f41a188b5066e24fc346858d0382) (q (ReplayFast.packedGroup 6 0x2eba020c54f0aaa155c5a0403f807e01044434a7d80162b62326c38f0c99230e2f4847291171bc40bf486b9372269c488880312f9205e77181c7121a25ec4b68803874e21aa3fac1331e6e3efa234c49b0de211a20bfc4a10a9e05fa2bdc6f1102d11a62a7850f0af61fd423447cd84ae350a321c7cd0c852006378839f22461f4a3d8c6f1074a19b45fc87b08bcf179c36b464d867a193416947d587561b823bcc53708ed1d0631983010a7a0aa239ec56502991cbe2d880a90b211cae43488c320c51c8e311859b278d1c8685182c31d9a451a38fc025184519f62ae856101a50a4e344857d23de1724149822a829b188c2e6814c8c6b18ac6ea453d8722483a243d14f0b1a0c621ffcc3d0046308a1c8c38316be18649aa4255857e0fea08dc0750a79032631a8c88818b116c8768444817b16941618ecd055102e61818238812f10bc2198c7a809704ec09540058a6a1c42000c0bd00022f5c2178005178a00045eb81bb037a06dc1a58bb1003a025c20d841909ba11f408e804b0e821cf41ff825503062f24008804303f207d40f9812704a2031405c8a6301922eea04bcbcb000a2f141a58bb1003a00045eb81bb037a06dc04b83ff179200440ff80430e461d0c54b409786962ec40028bc52052012e261801d037606dc243811c800b00045eb809716b500060028bb1002606ec0de8001023602a45e5809317b60f7420d8fb5083e11f41c8804b0e420954832867d17764e245ef924701b22f1a33ec1bd036e006c8bf80b4872311f45d881bb037a06dc0fc81f304a212545dd801b008a1cbc05c411b800a2ec41c88bef0cfa2f240dd8013003e06f40ff80430e3e1de453582af0dfa017c000811b098616bc5f8910726c119f600f8013037606f40a581f900861c7c37e805f0b6230b45ed4391800a2ec400f8001002606ec0de84c902362f241c88bdb084a45e40224391800a2ec400983dd155a017c107c70d275d08263ee8d628237007c00981bb037a07fc021871f0faa0fc420f8425072100060008bc501262f6c04bc50317e2169c5f5400580022f14002811b17b6025c26184c917de19f409d8105059e0b2c104409780022f1400287c709ba046c5ed84b1100240e43958bc9041e16c404b420f841e19f2395c01900022f1409d811b17b60fc420f805b043619f62d88bca82ab0b1c901411b80022f14002813b025615ac8ad409783ea2f2a000c1b9036e19f45e481bf012e000c00b9051176a2f7c0008bdb07ba082c5e38525006e05545e98759058a201496a8bee8003025c0098bb1000219f45e481bb036e139408e907710064b2c6c38bee812f19f45e48097176200745be8bdb07ba046c90c86fc823700740dd81bd036e1c7c83b8043023607e416a872b03ea2f4c1708bca812f19f45e481bf037206dc002905b17be025c4458bdb07ba29f45e38525006e05545e987590e561c0410780291795222e0dd81b70056139437e9077023919f60dd81b70cfa2ec40028b6f17b600ac272811d20ee200c9658bef111641845ef804917a6328e16391b496df19f45d88b6f005241825b7c67d176200645b787430e0a017c44590610fd22f7c0e1804917a52dbe0dd81b7023a19f46a58bb08cfb00640dd81bd036e0074651877916fa2f6c33e8bcb03fe010c0e68723055e1d0c08d8b6f05aa0b845f887a517a52df600e81bb037a06dc2728425023a01140c1873c8cfb006400e81bb037a06dc33e811d0e7a060c022841f24dd19f600e81bb037a1374273841b17e2107c33e804505aa1c8c3a18b7c9947007400c81bb037a06dc38f9077008a047420f842509ba0e42445c019037606dc00290610052025c37e870d20ee202c3ee8ca3023a2dbc17084e517e22f4c5ed862d1ac60aa41638bee812f06e40de805f00d201ac0328bbb178e2ed4072818b0142222c444809701454186002916d179529f60dc81bd041603645da8bbb08ba008c53e505b800a416c8948bcaa0b700140248bd305860aa431685af17e141461ef8019002e2f248368bb4849b45c41265033837e0b0c3168ae1001a0aa42c08ecc95c30b0c570502b8b664066009801918a9403e919861907b1097e12f9192a00f0eb41db81729fff14341dd8172985b0f745564c1d985a306c612803718393fe62d48c8481cf01b40734feb80de05ea7f0c5270a523de27efc5ad1f153ea67b78f6b1eda39ac7b992e91eb5024610d80909e8f01a48b04f458506092423782469e7f018400d80d725561bf2324c19509ba04c22a0c413095a111a17ac62d05ea15041818649055a143483f4f2589ee49da790c5851f6a15a433f4ee184ea0ddc1e546c7870e05a40c944cd899a1b1a37fc3830dfd054e31f815315751cae161872b03b93b76264801912c60ad41f892fd0fb21eb440f829b0cd21912090c7430f520482768c0710a793b361d681df22b20772752d3d11f253a8e2d48f8e9d23174443b48c38ba20fd4228c53708a102460f983db086a1e6402c8847017e02444614b5188ba2d420f8c25d03e13a3e238879899f733fc2d48cfa9c6f0f341ea82608bc70f7c2f14e2596b6158c35c4e2388c245ba062c0c524b13816142822b079e09826fcc4831bd711741194d5386620c441e682d285470a841518cd698e7462c02d80fb07fd317601d82fb0cf5025641483db155a077c04a838d0325) (ReplayFast.packedGroup 6 0x1a9c391808d0d8a0f241c5833d0ba618dc00481c10752335c152817f019e133402e8a2114a2229c4ea899b016211960f186071b1105fe0df809d02b10176348817f10e6197c02e889d08ca287202ec69102fe21cc32f88710e9a186c02e827d03a5017647e8a3d114a28bc0dc849f00b9186e41480f71636058413681d311aa28f4498832b0269074e24e861a82ff47e40bf86cb1456074c47a46c58d9a17342cd85f1067a174c31186370f8616445ae807b013a027c37586b5054a1cf43e788e1111223c436288fc8e7b288452888a713361b160588ab28d4f15742b4814c87930ea401f86230b361b342e685d30c6e1a442c88949129e25644a68955093a01740bf83c923f621ca246c4050919133e0db81bd14e513361518cd707d30eb418842a5875e1d8a0e9c16910510176283805c822f065426e88cb022e22f20e8c90911c2200c478417f8aa21b1202ec6f30aa20fa201fc6230d9a1c8c2cd8655067a02341c585d30c6e1a443c381d10bda0a3c2de85bb07b2074c12382ed07660ec437f8b5f075e053401f855b02fd00fe02e84dd026200fa02ec927126e247c48d850f07ca0a9201fc03f130e250c4ff89bf0cda078c08b8e06807f06dc01f8a3514be222c508403f8a1206dc03d87cf099a262c4778947138603dc04c803f03c6045c02e8c3a899b1bcc250855507d304241fc86c482ff24ac5028a43145227dc0db817e85db188c5e7417f8de605fa0e9c2d10e45074631186cd0b3602341ed83df0b9a17c40e881d3235e11d20e8c6cd0b9a166c2f886230caa0f6c1ef808d0e460cf41f486230b361b3432a85cd0be21c8c19e808d07520744414838b0ba618dc1e8824700f6027426786eb0aba158435a86ff075e0bb43e78a3514a6290c45485070aa61fe2176c8dd11fe238c47988f911d2045c3dd41d187b60f7c391808d0716188c2cd86cd0caa0cf42e682ed0be213340e8814b0d4e0fa20e8c38b0f860744353c00b07a20ecc1df8247013e05ca337c7b5074226f2266c3db07be173436686230d6a0d7c1f4c24508e90bb62e686cd0c460a3c58d83d90dd61ad2046c08d0ada15840a6408d8c46166c36686550b9a17cc1d48723067a0fa41768cd707060eb4150866713a202321f4c1310b761d121d4c55b0e790bb639186230b361b3432a833d05da13341f483a8899b17343668623099a157c35a855d0aeb002c06980cd050e1432266c00b029a47742b483830766034c59c80cc87d30f841ee85050ab619bc0a643a98b9a166c36685f30c461954391833d0c3a133c29d855f07521ad41ae82c087530bb41f083db07ba0f7c54584550b9a166c36685f30c461954391833d0ba618dc34887870b7a16ec30e849703ea133c28d855f0d6a0d1c26683a9175e1da43fa9309032e246c4938937125614241f482a48753157c35a83470a360f741d48d431b4a471c8e08dc48753157c35a850d068e146c1ee83df075215d48e382e12382260413590028aeb0f7c1ee8497230e20f44c744cf829a47743758a9c87530abc28d855f0d6a0d1c4078069088a1fac3d4829d1c110bb654585cd0b361b342f984550c461954391833d0d22133c2ba86b5029a0d1c1c1851b0f0e16f42dd861d10be1ecc2ae86a70e8a143458d83d9001210642b0855b0a6e0e5c0698131075203dc3cd82ec901f38bc71c905f1c3d0bb609881c109561da43fa82ed1c021b946ff47f59cb616b473142ed9702065c3ac8913125224e448591d7063e19b417647699aaa35f46a080371afd0ea600480d30382016c8f384d10752231c11b84b489a3232c3fa8137187908de11b8a6914c602cc53242a58aa2134415286c48aeb166c36686230caa1c8c2af85cd0b361b342f9833d0ae9133e2e6859b0d9a17cc31186550e460cf4267814d0aeb47741d9838312e1133e2cd86230b9a16440e184cf09ba1b34391855f0d6a0e0c29d87fb0ae319fc56844cf8b9a166c36685f30c461954391833d059e25cc4b38723059e2a2c2e6859b0d9a17cc31186550ba6156c2678a270b21133e29b855b0ac214ec2ae85750ae2188c31b86910a1e144c4f986c510e221cc43a880f0e2a1da426783e308ea01ec54289fb01ee023c5678aa1162629b4057827701c127ee47b859093e716ec5d649678e460b3c2e6859b0d9a17cc31186550e460cf44b38973829a1bac4b8c61d07b1259e2e6859b0d9a188c31b86910ab616445138a41179225c2266c96713ee25cc5218a2906fe154428784cc92cf259c28489f3080a3fd42d58f1a93e7288c50a8bc912dd259e4f989fb12ce141c5e4c37f0aa213323a2c5cd0d9a188c3a2853b0abe1ad45e3c2a107061fea3a2c33d0b3605348ee83b90dce0a8437f83110c3a08542e346a78b420ada29ec745060614f20f8c3dd03860c143168f210b2107a6180807303462d8435381e906b60f640f8825d0522032a353c18d06aa05ca2a0c70d0fbe1fbc2a09230861314947e142f986120be41ec42c1857a0b02352c6a70d492f1617490591ac52eee31584c0976b380c2d485fb1bf92ec622d87ca975f0f746fe85a91c052df622e8b2a96df01b45a0c0e512012cfe0c58b82967b1b3423b4a878d9a2a1a591c13b00ad2ab60088b22952f1c9c81c808b07e605f48e948878462117c58a454f90fa204c27740418082153c2a88553167d153e0208b3d0ab2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ec36c841b0bd20102046c08d0add024e0ff8d88811b3ed40e181bf169e0174326858d0cfe198400486910d5e02341cb83cd07a20c2c1da80d302a204a449c89211222243c370860f10fe197c0c2890b04e220040498bfe830b16f4392893082a300ec0a88b0f005e17042de850f030a1f5443e887f0fc2197c0dc898d13de287425391fe8373054c4c989850a12126c0ec4185948a28944ce89fd14aa02cc2464151836e070c0df864d02a229144f68a251372256c4ce836f064a09c405981850fa62b6c1e5876b0fc61ce441d81a1028a051c087890911b2064c3c680f900f600bc51b80dd1156013c42089fd0856284a0c2c1c1177216ac5e04151836e1bc43ea909902a2054c4be893b037209f413a89970bd625720a9c0b30c1e36720a8c9dd134e25244c682710fa5023602e86af038606fc5a7864d0076163433f866103821a440b6810b011a05440db8153030a1bc41d587d5110242643b981a1015609940e8886b072a0f6413681b9100627743e989488373260c3e9893a830b198400481bf13da28944dc890912b60e741b78395064a06142f58667133a034c40b80b31acd061651281b703822954745876b034202ac05982651339054e0a8805d169e00ec2c6867f00121a440a98a2512120e541ec89d1050a143c4ce80d3030302cc6ce41538b1a19fc01d816d021619841d587d510fe220432f8773034202ac41081d1072a0f644e8826d0522143c34486d90ba6185445280af143905460e181bf169e0174326803b0b1a19fc33080090d2204a449c88db124224441cf83950dc20f6484c815112162744142829101a6143c487888d016236720a8c26d0de20e7c3e981bd0392223414a8930811b163433f8b4f007605b4096810b00ba1abc0e181bf0c9a1984004869102fa06e404681510de2054c0c28129073e1b8484c8181020d061633081c10d220eac3ea8147110227743b988030342260c0558264830303ec2e085bb1222242c498827d0fa5054e3488661021602347da80090bb604a41b9839f0dc221ec8238b69030a155c2a9891d06a224920a8c66100ba1abc2c6867f169e00ec0b6810b0d22023449c8a250d5e27b40a3839d06e6163433f8b4f007605b4085819d0eda1dc432f904702a2284c2ab876082a32d3c01d858d02a20f6413693570db216ec2e981d314a9054635789ed06e61b440c08778811b0234522893913da28944fe839d028e1014284819d09de204c3b7408d82a602344ec81511231054e49489e102a3051c2ed408d80121424046812912420e7c202854f0dc1023628485db0faa051c43e89dd10261014277405d969e00ec2c6867f0cc2162434886b50d660eb40b6810b011a15740a9805d06da13340a889f9148224d45108509080a153c3ea44cd91b623dc76a88eb0faa14242a7405d838605a402e4151969e16242c686b50d6619fc1d6803b02da04b4046855d02fa0db42ac83810372054c378810b0cc2070c34884cd0bb60eac3ea887b11020fe43b986c9034205141b1815107aa02ac2e98583038206fc980861f10b2171c40180ad0456013444e44cd925224840c3891886db15740e1853b0a6e0d8c0a883d50b06070400485890b7617cc131847708e6034c1fa8ebb2529054e2c4858d0d662d3c33f803b0d6a0eb40b6812d011a157408586610386291449c8a5d144a06dc379853b06c605441ea836d07060e1c4bd89b9121215640c389fd00a614cc4ad8325038e13340a98a3707ea4d5c26d44cd8bae16ec52a41878a12101424d80f5a1061be2046c58d0cfe2d3c01d85890d6a0eb40b6810b0d6619840e18691011a03d41ea8363028a05a42f684cd0bb625ec484818714b917b648e8a130bb70eac38c40f581ea160c2c48b4f0076163435a86b30cfe0eb404685f90382098c30f855d0a1d17662ec85db14a10f261e489888a1f1e5c268d0db0c1e181c52a44cf923a284c4c48803140103d62c4858d0d6614cc07a43c9927625f44ae88931dd2266a0bfc1c3037e4a1207ac5830b122d3c01d858d0d6a1acc33f83ad011a17e40b6812d021619840e08009038606fc1e483fd0802133c2e0817f0f3203e407d855d0a76029c1b183d504c603d44358e21102e3aca267c58d26ad0f262c69357169e16242c686b50cfe0eb435984db07920e0c1c38106879300ec0e181bf05a60f22266c90d126a061c46d43c986c605a4083417f8386187c1ea853b06c502360e18151070a05a45fa8245198d01761c38362808300242c49181092d00fe31186cd0e46166c32a833d011a0e2c02e828f07b20bb41d9814d0aba0174391808d051e188c2cd86cd0caa0cf401f838b07b20bb437f83b1079205fc90883b3029a17341d485ed0ba618dc2c8832d00f602643c380410ab6133447588f511c223c448488e711ee316424d850f0c1e1ec2266c1b90f9e28cc4fc8a21141e11a452e43c98c46166c36686550b7601720bfc17f0e4602341c586230b361b3432a833d00ba0a3c1ec803f05da0ecc0a685ed0ba616f4358832d099e25144a4894d1282256c03d846887530ef41d786b482ff1b34391808d071601742f6817f00122fd420c80a301ee04ac1d483c91af214121e4c6cd0f0d0ea609581f900b21344462417f8b36188c01f882c819f1da46c2405d807e188c2cd85cd0b221b342e6859b0be2188c32a803f0f0e) (ReplayFast.packedGroup 6 0xe4e20f80090aa6034c02084dd0b1a06fc04d828f0ab61b6423880b1097e12920acc0b101023312026c553008216340048589038606fc0ac839f051a027404c804d0ac6156c2b2828f0d7a05d42f58393198e0d8c29783cf075e2fcc06980f3009e03fa266c913138a02cc4bf432d83861332026c159073e0cb42c18099038606fc30385c70b86013428b828e899b461c1b6898c865b0cb430b8cf30ae60f3c26646178b06171c303c5eb051d0cb61cf8607065918564a480b31215181e2a980410bdf00242b180d2865b160c562832c8ae7160c2b98cf2873f01042b1839e8bb70ad47cb45d9837e3aca2a3ce511d8e37cc01b8ede89173a547f1901d006e38fa1cfc55303820024066826501620a3c2f5839f08a3143c6ce4449a24e1b7c4998665122505660ac81bf049617bc147432d8a8e1122147c0410b1a16242ad8a4882b316342c481590bd60a3c6588cd682b306fc1258553008213742c7858d0b0600242c481c30d2217c429788990726056419680cb07a209b414585630ab6159435e850f18060d8c20f817508a2122c07c8d7908021294058c0b112422274056898c894b37746da8d7512c6374a245c055227a19cc11b4451911e2514252848a846f04ac00480cb038206fc2288237012635d211bc0b1046e248408689c48bab05bc4c64093812630c2245c50f1216223c4a4893b12b625144aa91270166122c43f45738076170a0acc1bf072605622a9c5670081151e01d85468a9f0a3c2e341bd92921d940de45078b0615ca1a2c9c512fe183c4eb416f84ae02a2020c16f008216340e08589038615842b685070d660ec41c48363034a0c3c2b8416f8b1a00ec0b78335039319ec5684137826e223c79788b482df05bc02083d30a9d05be0e48041068a1b340b743458bb6427c0e4803b008216340048345066219ec2a980fd09b615b40d483f50372175474791368bab0f5c1e981bf048e03c40408d168aa701042ec8100868b154c01d80410baa0d122f6c5e92279176e01d85830aa617222abc6cd0cad154e02083390bb6154a0b7c56d02dd07262ab83d30082176c0e4854f8a9e141a2edc56d008117662b681c88a0f16342c485610ada1af2050c0090142257c472893d136626dc44a807d0bae141a2eac58d0382070c2b68559834a19dc18a4557974200ec1eb861f227905be1e983cf0b1a16240e186b50d6605bc1b14555838606fc2ee4553839203fa041c3d504c50206040808312d1153e0e190a48a8f33cc2e3452f8b0616249f245178c9a03fa0e4c58d0b12058c0b086bc837307240dc8a3e839307245228665139506f64ab888f116a25144a88517037914b671389648107020404188de857337246d9845d19850206040807d0a590206444808111d906f60de82b88a5b020c44d44a78bb2129a283c1c1037e33f467581ff1829020e6028083112113be0e081bf0522013411544ed8b1a3172266c1c10512098a253c9770baa25e2245c7150ffe197c070848b08be185a24dd1b90ab2447a246c5550dee175455a86c88163123448780b11119123605980af112511460e081bf1c0637cc0ff8c428893160c2e1442b9c0210ac79184e51e6910ae27384e91e350fa617182eb1c390106020839f8dce2b421cecd811c0d0a1e0e0800904c6099414380cc822f045c46588b086e7243c08788b886db070c1b680a886df39842d48e5a86db20f46c84325811a272a13ecde305c637a20ecc0f701f219720e9c9ed0cc627a20e8c9b90cc626d20e4c6630cd2275a0dcca5b0cda274a0cec0691e99066e0e081c31a8a35f20c2c33902fd054607c817480830104568408d85c202a202ec1c103860fa2020c58d0cc219fc5a7803b00ba0234020892902a224942ae85070b1a16240e186910d7a24b41c483ad06c6151c256816d028a14b408584ed10350546046805d169e00ec2c6867f001216240e1855d0d7a0e241d6836302da05d407c812c808302342ae86610b1a19fc5a7803b00ba023402083b502da04b40cd8185021600242c481c30d221af41c48363028a05d42ed815083370ed40b6810b0b1a16240e186910aba1af41c4836302ca199c0a285db14aa12a445541858b1a19fc5a7803b00820ed40b6810b036e0174330858903861a440c286bd07120d8c33381450bb629145278a550a0e151c37b878e830b15740464041811a01742c6858900820e240cd4041811a01745a7803b0b1a19fc330800903861a4402081b90d5e0eb41b1816d07b205140ba810b025a06142ed8a4f133a256c1d38291033a032c3b68497103210e4297854702a106e6046858d0b12066a020c08d169e00ec2c6867f038216240e1804102160c3c1d6819b8aba1af2020c58d26ae02340048185169e017402080cb0156070c0df864d0076163433f86610d221b640e481b9036e070c1d6836307b2051414685db033626e44ce8a5512f61dcc19283a70dee3b820e4c29507b20eb40dcc55d23bd06160468b4f0076163433f8661001216240e186910806157435e83ad06c605b40a28175025a176c522899d074e06743b7881309de141c0a8c0f9146d01065a7805d011a01040048589092e11440db808d038606fc5a7805d0c9a163433f86610012162434884490d7a0eb41b1814502ea176c4dc899d14aa0c941d386f7033a1dcc770897b0bde027c12540418d12)) (q (ReplayFast.packedGroup 6 0x366c66c8cbe82e301f4054817102de0944027804d0aa601042b1855b0aca033c0a6861503c607fc2668c85045e2434059896c845f02c40408d13038e0fd407586fe80fb013c2a980410b1e16342c180090b1201f412885630ab61594069814d26e2143c6ce80b1052203cc02884190e5e3dc20b8c16f0bb103b60c2817101da07944b482b908be11846d841e58462366a0b8cdd71b963364689407d8aa601f4487804d12ba013c02086910ac6156c2b2898d029a26741d59371132e143c13c849d02e101f60e0828500fa098a0dec1bd0c7a18e44da41bd8c7e18f2049c28f0712033a027c28f03ca0f5c0e083cf04c60f4c020804d0aa600240e1804f0126158c06980cf01e244241b14159934e183c4be40938382098c2a980410012070c2b180d301e2026c2ad88bf019d013e0f283d30db2013c19980410ce617b42a981e507ae07041e782630012032c0278333066a01541e980410aca056433981c30d22158c058855b019e0d8c0a281bd045e14840c281930126182c4dc422f838230c42d58c2083cb010402781c1038608bc1e881e5240d08be027822f07b20eb4067422f809e01040e081c3079a05b40f2c50106210566020858d038216240e181bf17b20cc46a986ff05a619d41c786b4809f01042b1804e81db05bc65f408184623e3a027c553009e0a1c03ec3af019d013e02685530012070c0df80d30102051402780ed02b22574487898d12fe224c0db83a3093e09dc0cf87710ed61c54070807d11c20a6412c897d06ee0c743e28bc3177e0ad45db415981da013c04081450012154c069804d0d220db40c2819302b20d640f28555134e24444cf895f112a06dc1d1826f093e2fdc3b8876b0e2a038411780a9177a0b5c3e241e58012034c0c28193038204ac1c989c5133e05fc19c860d00aa024c49f41598012034c0c28193028a05cc0f2815904b204ac1c94159934224440ac895e84b30e342aa40ed81da033a0f2c91312c226ec0acc3710f8103b6004855301a60204027814503820d64076831b007609640ac8555067204ac1908393127e271430681e51b110e4e00480d306da350c0e0852f05c218346c443218012154c06982998256243c4bf851711710966004855301a6013c0e081bf249203b401d804f010200242a980d3009a064c4ae890f12fe0e844cc8ee306ee1bd419f83211171064e914836c82b3154c026897d134e24444cf895f136a06dc1d1826f0dea2fdc3b8876b0f3e1f141bf89b704b21aa430789b881db013c04081450012154c069804d038205fc58d8291052a03b40ac8d9f030a0ad44d989a7133e119449e4185837e359a0acc95d121e25fc4be893b132e06dc1d1831d06ee3a2c3b5819e81db070c0df8d6906da3b8c4be404f810207bc004855301a6013402080b1099a013c1b6832d121e26341d18565051e033c06183890db20e840c285d301da05fc58d83f5052a0c74268815881db00242a980d306da01040588565133a243c1d1898d03860f5c18d803b01e205644cc807b09061994690404f8aa6133405880810012034c0e181bf009e0d1c14c817307ea2f641c6855505a6062c19c92c301d9013e2a984cd0162020400480d3009a013c487898307460d641c983a1030a056418d831d02fe0fd20c2c95d06ee064c0c283f4874301344ae826d04ea09e458d893b132e08a4562439393060a3c2a980b10012034c35786a90a1e1c2c3bd419392ba02c400480d3038606fc1be837711c20fd45ec855501e6062c96141598aa6243c0db80410d2215ec2b2899c809f154c2668081009a05bc1d08159009e243413781931216078c0544193809a154c48680b100821a441488b1b063600ec19f8339126622c41fa86f503760ddc3e290990892159449c404f82de154c26680b101020024069804d016625b40278193163600ec89e822901e5064e0b780b10382070c0df829117b225241fa81e3038e3a7a027c5530b0607045628295163600ec11485c91292013c0f1812b118e0434701415982b22452040c081019d056605989dc819f01042c685890ab62e52040c39301020564004855301a6013402085830382070c0df8565051e143c1a283890db20d8c2e983cf02fe0e7c2dd868f0b7a10641fe86610a0213cc19684db020e064c03d8469019e0fd40b785a91dc63a6a234c00901a60b843e684cf121e26344c8899d130a06dc234439f8b1a0e7a297c00901a624844638517821a350a1c9c08100821594147850f071217a436c4159801216240ac40818012162404081598a6e114a040c08108aa0e4c2a9828f0012034c20c832d02b202c40df81c10a5e070c1c486d906c60f3c1e8817f07ea145c2ce80f08a5f3a7c2d88ece8a2f0ad47f190012022006484543f592fa269c059891082b307046e14081872600242a980d3009a160c2c48081051e1abc36c85f507ea029c3bd815887eb160c2c486bf03860d8c1e7817f07a20024227841907fa034c196834703260294079852f0b1a160c0df84bf020a13bc09d85c90d02122c2a3904b056a190c3d14081809a00241ea8387014e344c078808087270e4c1c4828e872701040e18363079e0f441d9817f0726145c2ad83f50a5f136c3888ad08a2f0104026858d0b0616242ad86b30db217d42dd839f8cf22b421c9c0090aa6034c0268107020a064c1c988230149) (q (ReplayFast.packedGroup 6 0x163c2c6867703a615740e081c31e123ed4743408f8b1e16340e081c30f4a1ecc3da85610f76023c33b8d8f062a06e47ab408f80121e3c2c4844f0ed2010404785bb0bae17a43698ac30d1219322ebcfb50082070c1b4879f0386010439283e90d2a1e9c52043e9948a10144fe408f8b1e00243c78589089e15842988fb50ed201042c685830382070c0df8265050e03341e683b5011e3d1433f864d0be61d841f4869514aa175c4bd43e9826207040e18a4113aa241449a842b07d2051c741464d8076070c0df864d0f42041a3ddc1c300821ecc3da8fb50e4a263420689928f6b15742c747b38ab6163a3d2c55f0b1d1cbe4c68993080a26122c7c78f0b1e16342c185890f661cbc3d247b38b12002498147a58f1e1e943b4804103860da473e87251f66149c4f147a58b1a00242c48ba509811e5e4ce89950d32260a3c7c7970aba1e946ef87690082070c1b4858d0382158c260878f13c61c9424a836d04ca26523cbc0410f2e15143d280a90b621da402081c306d21e3c4f187251f6a13f456847978ed201040e183690f2e377c3d287b313c614a46988e7c8f6701040e187b19a621c923d2c1c31e991e5e2af85610ab634c43b4804103860da43d28a4513c21a54520879726b22b423d2c7a515a11e9e02081c306d227ac4fc84050e491e969ac87970082070c1b487690f3e0704206930c8f3f2774512869514411e5e02081c100121b541e683d504c6034c196478f8a4614a473f47798b621c923b5c3b5050d1da60e1804103823c2a3b2cba517751d867a893b11ce11d361a6829c8e8b365c12b8ef28e7b3bd412b8d988e7318cc93b441789e249d420b472b8aba1c8a36bd1450dae0e3c58e47259e964bd4735472389aa12ea226c55b0ac61ff42264719a512041a1f8c5a107e11c560208aae8a6701dc29946f98b9e01dc247844e8a67173c4d7444380822a4a203c62f0a6613d426043ef8fde1f74221840707dd192e3f7864a8def15b407046f38c56453a139c01104e51b9e6458eb91a32368c9768f948dbf008c00e8c228db316bc6dc46cb88c235741f746c98e5205f4043447b9ed2341473442eb85d64e1a226c47b0ab61132362c6c5002a003c62b46c599c6004460846b58032004c62d46b1987631b401b8c4a8d5f07fc53541e5997e07946b346a985324a8c3c346a788b61792208c4110e1a48c2246c4a30919122e2458fc88d3f3af47268ed7006e37c22bfc57f22d119d633a86878b5e16ac69e46759a06169c67f46699a56169c69446478c2e0c0c68986418b4e345a1e2c0230789115e174905920760c6a1e2c4c909ce2dca1ccc4c928210dee66a845b15d10ca615f91ea8247065c2728122864719141cc83230f4d042633484572352042426583f906f61a1c1e283290d92191a1bdc6450c820dec36446698de61bd432045418a820f94918466380ee337232fc7010e1a4194325c7dd2165190e1188d1288cb1194154463f8672143231cc07301a507b619981ec8c3701bc34f46178c3215fc59691b105510fee1fd91470c2b0bc41ec460784aa0f6415d82f3228d17de2b6855f02f517b614889008bd7004400a8c0e8bb335540358d828af715ec2b9c0290ae515ee2bd8d41003e306a2bdc025004615ea21fc567087d170e19f91888b3b006c29b457b803630ea2b9c023003a30822aac01d2495154e583834d2255151e0338537800e1c243bb9268882b164c20a452f9fce169c7f445218b4e3d9a28bc5ab1ec513462d58c9a899f0ec4065449f88aa2dfa24ec28d0132432224dc8631b2511c62af935888d31184956446587220ab20f6c28503da08aa224c25d05f2403a218c30d026110b62cc828f85862b848d687a5051e077a1fec6890b2a10dc2e440958b4a02521c6c3d11ffd0dd61ba842c8327064c0c2432d892e0cb213ec38d04f90fc6038872a874701945a843a180261ef21c9c00f1e7d0e360859342837b130c0de43818702126a1bcc35b140d087e2d2821e83430eac0d0403d803200f2190c2d123990c6e00c83f085730eb421842998b2a4d82147c333108509de3158f24800300045f142598d1218842ca8655071e4d8210fc59d08e2090c8d791390b7e3bac10f422f84960a2c5d9405180a24f8a10fcac910a6483456085bf0bed078e1ec8be5043e2b220b8c5a91ce503862b3867e819f16c47ad4093a6e6170a027c26501610136486896d015e2242020c04f009a010454580e1045e024c0558553019e01f463080b080fb070413b404181c208bc04980ab00fa013c2a980410b06070400485890ab62e9414780cf118605c45628277016105c675d843504b103861178093015605c403e804d0aa601040e086910aca099449d890f131a265c287899d06f212748969126812701042b18553008200240498565019e0384069819f875e0a1a070c1c104ca1142049c171009e154c02080090b12070c2ad8565051e033c0498ba5029a392c30f890f01a626344ce83d104da0a541d583631126051424f819f0ee21c54070807b167a078a13bc3af243505c6004855304a208bc0698171008216242ad8565051e033c0498ba504ee11440208565009e156c0a6804d0b06002430f929b150603b213bc04f029a00242a9825101a601340e18b3d1b3a143c30f83d1052a2cfc1b142598c961722117c5630081078e0df8d671b2e) (ReplayFast.packedGroup 6 0x6dc2ad89e3011e0b8c16b86e10d2627ac36a881d0c6e276c3418499087615244f4848908c61cdc2dd842313b1053e02081c306d204444c185630ace0a1c1da89bb079e15944f6800902520eac2ad89e30b122e9402680ab011e07042368b0d11020b843b981a08223013412885670bdd02ce2c684d2809f16ac283404d816601340278e5d0222355a08bce730b5239aa088c0411cf202a40e18369001216242ae852b1ce6095c3cb404f8082070c1b4804d0aba04444f1804f0521044672e80b3015201342ae804f0a0e355c1488257132902ce047804d0aba02cc1a680411b4601340e0856b04ca141c0b78373121d02ce02680b30aba02a402081c306d207044f182651306044429386051f3504460e0873d1f0d02ce026804f8b1a45a2026c041009a013c0598117029e04442a285611af224840a380f911e1053e08b80b3009a01040a78545052228620a7c1bf1c8e023c6bc814f01f6269a0a7c2b509ae39d208bc04f0386010408b87250166023c0a78d57090239b20a7c041069a3e0c2408da2822f02cc6988fb50ace13fc13d4111943202cc027814f0522044449040b38166013c04780411cba2634283816f0a5a368a059c5890012114c027804d008216340e081c30ab63ed4298855f0ac21c9405983351cba141c287811702a616ec33b831107a2187c3878b69086d054e1f4860f0e5d045e2c483350012114c2ad858d0382070c9038143062a187c33b846f01e22af2059c08f0b1a19fc0988153064a13942748f8a809f01040e1836913ba013c004858908a639744c1855f0ac233840c08128809f397408b80410abe156c03c800903860da4027812913ba07044c18ce10166370a08bc1670aca01040e183690012013c09481c104ca045a236c04103860da44f1808f0b1a0704371908d0d261984171866513d62bcc4f487a1097d059e02081c306d21634260836c809f01040e183690ac2278c0888290809b01040e183690012013402784cd08da39740b389dd025233842b089e31f363df42948e7282cf01340b3850688db15b42b2812c82cf023c02080a908da0d347c18da30c0a059a266c04f009a023c0ca812d0ab6159472e81170a0e0dcc1a6846d9cda355c0b7816686e702a40208e790c0a053c4ca41678906263208bc04103860da44ee898319c20602027c04d0082070c1b48009009e044408b816713ba04a41b989e30ab627840878e5d130602cc6a14373801201040e18369022204a44ee8373130602cc6d18d570a52365a1b9c0090082070c1b48111025211b44dd810d0082383c6f285291c35045e0278111009a023c02081c3022e054c1b9846d01520b844e28913029e39b46ab84810f6111b60e081c308d90dce2c6851b0982023c1b9834d0d32355c2b2899d02de39ca1b9c153011e02a4170851b022201040e081c31f06368c73c84cd029e0c5449084eb09021c920a9c08f008237941a68e1a822f013c08881171a86054c2ad8a19125a3974059899482a7070c6a1804103823ed439282651c2a12142ea4117809e044404780410382070c0a9855b0152045c903930106e6141c30282570a5b0d346ab4507811e0104739834d1f350dce1b9899288db481c9804153809e04442c681c10386130450c88d1125a04344e792070aca4c045278153132904462c691a0809f01340208545015209ec21f8567036a0edc1dd829111a2273c51c8111009d09ee020854503860da413d836d93c60a46020829118c639e2148cfe1008231ba13dc0410a8a023c13d834d1f063e3470d8da30a4a065c496427b815201042a2808f0382070c7378e791bca39b46ab852305c2286449689cf0166481c655404d8152013400485892532114c2b0812d011e045c13d404d809a00242c4858f2532114c2b0812d0abe113c2c681c1038606fc18a92070cee4c0401d85bb02da143c1e68d9d016203c4236847106d909ee004858925323ed40e08265009f01040e183691c2a1f344c689830e4a12146a1404d801216242c7929908a61584096855f089e023c2c681c1009a013c02b829101e211b413d82650a1e367405485070cfe133408b82e31c81141e2b0812d0382070c0df8315066605b423883cd06db136c169810484f700242c4844f009e015c229858f009a0a44078846d253215840968fb50abe023c2c681c1038616f433b8315037209ec78a8f351c0e00dc731427b825a07040e18315011e360408bc8cb05c2045c57a404f809a00242c484530ac2157c0e081bf1c0a4f8c0588d9d0a1e16f49b8850708de2cca026c58300b6013456285c6809b016c00485890b1e4a642298561025a3ed42af851b0b0606fc09b85c90b8e00ec027864d0bd221a4125804d03ca14b4614404d837e092c7da858d038202c40268e370cce1c74054867f04f60db2326cfb5011e01040e183690b1a070460e86b1016238dc333867f04f626ec1b68724809f00242c492991f6a114c2b0851b0382070c38785e9009e30722f4c08f008207040e1847b192a31a462091c11931163e2c480090a62114a1b6ce311389023e047836d0b1e023c12885d7801219f2047c58f0ab6023a0e9c5b11f45023e2c7855d0082070c1b4808f0f4a27b40e989dd0bae16ec4f386031ea5175e047804103860da44ee89e10b1e01e44ec84051e95074e2c7855f0082070c1b4808f13c2)))) (q (q (ReplayFast.packedGroup 6 0x13e02680090bed00ee0b080c3037e0704095803b009e058403e822b0b82015c02680b30ab603c42b3870a8167013c09585c1016605841d682368167058403e81bf038204ac01d804f0456015c078804103860d940e8914280fb01040e18256809f2b440b080c3025600ec0d580b300b60584027814f01d201f4562813701621a2461940e9980602ce0b0804f025600ec0a780410382070c07485bb018602cc34481ab04ca05fc1c3836507a20ecc079850f016237720bfc12b007605840bf80fe8187053c02681a9033e18e2059c0c30256058401d805d025e03a421b868f0166141402081c3046e0d940e8838701fd08de0b0814f07660ec4148856e818704ac07485bb02c2053c0268041038200240e18fb5018613fc2b3855b0aca0c5473281750a1e034c1c3836507a203cc05882371a9e242c49f810d116903a602a8161029e01340e08435050e06a431c80e91ca90a1e09585bb037a0584026804103860a1c1b283d107660ec41d680f10e160a462c6855b0ae10a1e0a98583001216241ea8387070a03c42f9925482c30134004816102f604ac01d816983562b420b0c56102c204ac2ad812d007605b42c681638abe15c20b0c04d0ab6053c2c681610c720ed41de857082c3157c2ad814f1f6a070413283d1001201340b9814f02c202c40c580f082c3013429c83d11b3a053c09581530082143c2de85bb00b6479c09b8c37185230ac23f879e809f04ac01d814f009a16340e08009038606fc31b81630d1e06f4061800509b60a1c38981ab02c205ec2ad855f025a19fc903830f076a034c19680f1016247cc6ce822b0a1e013c2dd82b5026e307a0b0c1c30c6e01040b0812b0076058c34781ab009a0a1c07f818d0e26053c06181bd098600241a3816906ca39941e883b301a615bc19680f109ba02c4258818521d6202a0b0c12b0076058c31b868f0356013414380ff031a1c4c002814f018606f40208009038606fc0b082b302f639941b280d307a20a42159c12b02c618dc01d868f000a0a1c0b081ab009a1c4c0a780c3037a16340e08009038606fc2ad855f025a19fc903830f076a034c148c32d01e20ad40588d70835701342c681aa850f03f40bf81c8800b00140264161825618dc01d868f009a03fc0c681610b1a0a1c0d5c1a5035605b437b4287934222ec0a989b7009a0104004817b1222156c2af89ad025a26e408786951c7905860a7804d008200240e1816102d20d9473287110766034c1fa804f1ba5058e31b812b0076070c0df8bec82570134143812b02c6156c2af82b28337053c02680ef217618e2095c19b009a04ac004867083370134095800902f6163456885670ced04ae0268287031606340a780410b1a070400481c302c205a41b28e6507a20ecc1d680d30cf204ac07880b1063a066c6d68d8d05c23542143c04d008203fc0e481d113be0ecc0d5855b05650726026800915b1054e0a981c90ada157c14341538522054c1cf42918522054c026858d0382070c2b3855885230104004804d03920a440b983950daa0a1c0a9858d0b06156c15980f701f2196a148c04103863392143c04d008200240e1817502f60e541b241c982a601342c6800903920a1c16b82b30ab605ec1d682908337066c1728d42863b053c1a28d9c856716340e081c3025a19dc18a82b285af0134004855f076605ea159c58d05231fc45684287835601320e4c04d0356054c143804d0b1a002407c817302ea0eb40e4428780820f3436a83d1009a16342c180090cb603dc0b981750dfe07262ad81c884fb013400480f702e605d437f855b0261054e0a9868915a106f60a7804d001216242fe4153809a010400486d5072a0e2456c414f8ac6053c0de838702a6013400481a5107106f60a9804d0082070c0d2814f02620eb41b241af837a06bc4d5427b972e05ea12bc3d107aa0d920e8c041038606de1c18364835f06f431e863b146106064d689a1135625f40e889b9136e06f41cd855106e905be2b5817482b30cd40b641538ad2053c05485630b1a15c20a7c04d001215742b5817a82230cfc27780410b0616242fa8ac3044e0f641cb81111a222fa44e089a523a2282c44d831d06ee1e52088c5890b0617d425383e6815302341d6816c811f16a4638408d8082070c1e783d306c9014e19f8052809f05644dc404d8152013c0b78153022201040e18369011a2784026808f0b1a07040a789bb030227b433681b70ac206bc26089e304fa39142938e3a836f01040e18369011a27840a9814f137601340b7818113da19b47da8111038204c41ce4181808200242b686ef077a034a0b7c153011a01342c68009029e19fc2b686ed050e034a0a7c04d025206bc0a740398dea0ad4159803882cf07040e18b470629054e02081c306d202342c6855d0982278c02684930521044602081c306d20234026808f0b1a042c05482e1137604440a781290aba49d41b6414f8382070c18a858d0ada0edc33b803b061d04a6004876b01a5044602081c306d2023c05482e11376013400485890222114c2b0876b0bad0446249804c811b023c02081c306d204444c185630ace0a1c1da89bb011a02a402081c306d215944f6804d015600242b3812903421dcc44087710ffe1dbc265876d0fe6158c0888983050e0f444ee814f0c06279c30f85d3076a26ec37883cd0756) (ReplayFast.packedGroup 6 0x16ac68942098b620822229c4532061118e6d08d911726367a229c2af152d11462d78f668413014c104420b8b5636d2104d3fb04120054008834b181908269fd8b310846174422682090a2e00149bf843b16ce4eec2d58a61056a3d4a104c20b27f62cc4211844d08761c1482b870d0ba20f7c104871526fd11361a593fa8877007c38f442380c6019c65f441787be0032208d23b039d082e2d5820a87eb006400a8d0884173e1c2e8862f0886082c8b2844d1ee10fbe26c803e87d318a410543e785aa0f2631086890fe10c7618e8e25022d0ee627181d48763169c6f3431d9cd205c418e432d88b60fba18ec2e3063a4e3c7238e6b05ea0cb41d5c4fd27490e7e3f781ca873b0f6436782cf0f390e6e22d8e708733115487242218c5208821cac25d16f50dee00d904486eb006c0348b0886e70ad4008859c86db086c8b1930f0866165472943518a46139c00e81d4868b116c975432d9cce4f2473a43258c62088218ece6f271e05c413b8e6a81db13ec076404d8c620c040268aec81bf086c06f43198036245a189c0690036197a171d3211cad0b5e00f8a6085830f6c0e4871b09b209642f3878682a30d2c2178150857b07fc0ac41f18c5a0c1428191fd249a07c215bc069004a06e2159c4c9082100160028e90852700142bb4291800a2a52143c00506310a06002831284fb001445b4269800a12e2123c0050fcd08de002902e845700148744221800a217a10ac0052139084e002909a841700145a941d9800a2a6206cc00501b1075e002887683a3001441a41c9800a2ac20e1c0050415070600287e8837f0014571400d800a00320dec0050b2106e600c903503ce2c820c0c5930c521a243668bcf0cae0d740c041af858e2a34356879c8357116c00c86a909860dec1fb86bf055e1e720cfc4f90e56036a0cdc42f082d064e0028732830b116c55541818b9a00fc15e82c10c9e1874543913f048a2d720bfc02527b505b600286170e0505a6168907309b21f420b3c4c30241058e8e5920524061f6c10a863e82c300149e541598992006415a8d651811054e31680bd15c1054600283db0c421a2455882930eae0ccc3f8414f800a0f6c26c8ab104d21e1c12c85e70d4a14049ac413781d6089c02a412b844a456c2fd904d166a03043bd412987a62e2a088c4c3053103c621283988143001405040ed8c560c345dd855f0cfd02a616180a881d3109418d40c385fa1852059c43722a901e603c87748163125420c40a991063b3490540a18b2a2a52046c2c9044101f600283df0501017600b846880a700142f1404f800a2302026c391055101065bc83d8807703ac1098054801313e425d4005809e1634029800900820134002816302e90016002803b028205a2020c00500760504026818d02d2017402680410012070c16b855f03ad01762c680530ae2013e00280b30076053c02681c10012070c19a8e5d009e02a40b69207079a0edc0b9861b01f206f407880b11d7601f2027c03b02760016029803b0b1a013c002878d0cee19ec1dc8158800b013c0a78053016601342c68583001213b4002805d037a06ac0e4861b02f606340cd855f0cee3974058807d056e16ec228407d8166054c2c18589037e11d45fa85f903ca03b44ae405d80fa0014029804f09da00ec0d5813104fa1c1c083400580a6013c276814f1f6a02cc01d8153009a01042c68583038200242c481c3037e130c07d80f9037a06ac00281c902ea04c41a3807d0a36157c1d69301106e03cc196867706ca02c41c2818500ba10dc1a885bb09b20f242fc8193014101760e0803b037e20dc02780b300ba3b8c344819280bb053c0298fb501662bdc82e8dbe809f014c01d804d009e02340d28131066a017407c81c8811b03e40a1808d0391013e01d80c30286160c2c681530076030c3c686550382070c18a8053011a0cec02781af03723e72061c0530b1a02cc01d8153029e01342c181c1001206fc0d28d8f02620cd402e81670c3607242fb83cd07a2066c12380c301ee20dc0588655035e06046bb81931dc5030e01d81530b1a160c3a780f70cb9014e01d8153009a16342c181c1001206fc2b3855b02f605d4046807d01ee014c094865d018620dc0a185010d1e1722061c0530b0604a415b80c3009a00ec2b380090ab605ec0468175070e03dc03e8707037a163402c80e90fe22af43858cb108ea0442094c03b0ab6159c026800902a103a60a780530832156c2b3804d001205ec03e808d02ea1c1c2c684bf00961412061c0b30ab6159c026800902f601f438580f080a700ec2ad856700820134004817b1cca01f4059814f00a6208c0584053807606f4059855b0ace0104026800902f639942b2805309fe0cb4061808d02ea03dc03e870702a616342c181c101f20c7432e874f035e362c1718de080a7030c01d804d0ace00242ad817b00fa014c04681750b1a03e40a189a3097e2cd428240c3883e013401d85670012156c0bd808d02ea03dc0a785650082399403e870709ba02cc0a9858d0b0606fc27985010fe203e40a189a30cba02c421a85bb0a1e1292059c14f009a010400480b30ace156c31c8e6502f502ce01d8153009a16342c18009018602cc0e481a902f6157c07481d90e9d03a60a7858d025219fa059c0c3007601342c681c103862b4433d8677066a0ee4187855f10f1)) (q (ReplayFast.packedGroup 6 0x13c01681e716060ee426184c9065a075c86a8e1683af0b1c01f82991f2506be0f08499035e075c9218e1325d2385a0ebc80b17364b547c8404f87c614940358e0d0052492c9b3880b0fde3dd496a84e9009e3dca0d7c63119462a342ca80a106ba1ab40d78ba7062d04de104831d04164e3409b85b127f638940f88450826f16c40f082e903ae14947b984c92306374422e801f1a1604dc63e42e983c2328c18293988417082c7a642b784621184229420b89fa07c49ad41fb8a4a01ac7a481bf1a0e07ec7a5802d077212e425d85cd1ea107ee1a586b918f211f400f904483cf00b4581904510161f7425784050635075e0f8939883a701a40308d24837307047b540438b6206e40218011089a389463e41b98086005400c820b063a05fe2d58d2903a23f4a021d25b0b62010a0a8d14f1fe9010e02181b903a601a40bf85af27f61eac01281e126fa05449bf82b51696079c81a41b98412082c18e81d3008606e4030859707b608242d781d703b234d20ebc4f304d106e6012859707b607ec15a85af0b561e0413481d7202d010e0dc8043056d0b766ca8d9919e2350a15bc1d304160c742d882b703a2365215bcd95056e007c0148c230702350a15bc2dd056a0ada16eccbf00ca0f7434884691b3e022c0b08d9a856f0adc1c081c100be43fc6a142b7856e01943af42b785ae308a0dcc0430412365a021c5170086074c105831d05ba06e415b85b1056a07447b68ad51ee506e603480250e1a1f74405817f0f561dfc0dc82af00de062c0fe9101068e130c14f90f303ce115490b904285bb0824105831d05ba010a11dc2e920b243cc18d84b1047612ca1a9c4f301410b760e884fc83fb440482a883e83f71c243d58691206240d414d829d03fa07ec16e837106a62f7c5f087be883b065420e423b8a921424250823a870310cc59192c51685010e2348061004a074c104820b063a1a4422c808b008505ae7b9803f1edd010e0e9816b0f56010c7b08121019d022e00387270e1a20cc22f82310bca40c404582b5070104861ee85cd0b260584134846c80870824105831d03a611640308025000e1c9c0c1870d0fde11746fc8b49098616c409081ff01ae29840218087055e04cc98d4121990a082c18e845d1692130c86081d308a604846748f6c82432d24261870d0fba444420f87ef0e0a132427682e116160482276c4ed206a0abc082813b1c2913b60fc81c71686225c70c91b71c2d11660b587ab00c200947ae84ed08b23de2276d09f15aa3dfc27682b509f6225c7c0445980c2009422c84fd8b623daa22cc70d0fba202c27e41d384160c7422c850f03a607642f58015069616c468e41d3802a006468d806f0382074a287c45904160c7400a85ab1a2614ec5c244bb9eae0fa47a4445989764e32084c459021113462e6803f0d9a21442f844bb8a5a496c2d8820b09760c7442782af00d200949fd93310b5640c40e88642897712649fd440788fe491a175c5af1869082e2d8820b04120bac20392530c5e110c0cd8011003e365c0358d930cbe3532203c2eb0416101c00c84bb173a309a25dc2eb0416006431784bb033648e427b86d88977453c6d7440785d6082c1048407185230ac03581e1185618bc0cd84431baa309c617857b0cbd101e10582eb041212ec203862f229e36bc6de8d4900d600a432f84431b810bae28782eb04160064008862f229e134229cc62f1baa30f2296c5ab04123df2295ccb30cbe327a287c20b041218bc8a7935d0886009403385ab0c5e145c32f8f8e833718bc0cd44ed9c1e44747bf42eb8b6213b417545079c4a3d22276c4bb04150bae1758019041618bc8a78f5a89a70f545ec8aea85d70824175879908aa0d2c03380250b6e132e38687ef153e3dc2175c20904160bac25dc4f124710bae1758f5b00ce009431783e10cbe3dbc99485cd09a50bae31785b71baa48e426e84f71c1e0bac7c0449f8b623f42105c5b10415118e3cc849f1d75082e231820a812f025c5824463802216ac23144a78b563f62231cf7108af0d2c642420b8b62082a0c0c52523b1013e0c0804e8417082c90441378c6204ec56381370c0d082e22b84bb0412365c6ca84cd0416118c00f8b050b5610cc6184463a46e16ac22d8dd688af082425d85930b9a115c92983dd09321c5413484cd08c6007c582841f0866309c6128c351dba30ca231c5930b9a09a40a28d6f0e121eac23144578b2617346de83dd09321c541348da7094e37346e78db109922e4c22b87aa8977132c10484ed097638941048067004a1c1482b800720723d7427ec4fd1ac63dfa27ec3dd0e2a13ce2d5878089db009427685971ed613be6e884c30802115491b44ed80ce009438687ef0b6e29c47fd903d1fa513a67b7903d1eb5132e10484e90b9a164c1ee82690e2a126426584bb80ce12ea275cf5525aa3d22265c067004a1c243d584ca89d3019c012870d0fde16dc5388f7089a707841348b6c899b10bc58244a7899a129a24fc4c3093d13363148192899716ac7de90131726404225dc02523d912e622f9236895b107c3c2445388a6001a253c5af1b9d12961ee871489330f74192439f8e1a0e7a24acf870b523db2249c5b11ed9105e1ef81c28413082420b807726411226031806719750826104933488eb130c256871888df3d449758c7888db3d9c5c98f6488d3) (q (ReplayFast.packedGroup 6 0x2b5c78b436d9c4a37ea16dc009062604ac1b686350af60b6a1b6c00902560c4c16d857b01b60a5c15e836d003635ea1b6c47d025631d463b8c4b05ce31c2189c43900ca01a465e88570bb10b6e38687ef0336002416d8eff1bee395c06d847d15ad0b6e14b82db057a350216dcdf701b6215c23e8deb19e9066e0cd81211ddd066e004812b0ae610e40cd82db245e01a42ec42db85b60194034821519790b6e0cd845b001204ac2b98ce88337066c9b18009025609dc16d412b87ba04ac00642db821616642bd8d7b18ca3bf41728b21055e44e467a845d15f608b40ef419b84ee0b6a004c009033610ca16ec8871a0d066e21e844306da066c67884031c2618bc25582dd1c160c4c61e443d84ee10f40cd844d063a0ba4035844306da116c36f8ce8889b13c484f443d888609dc7524433801201e60cd8cf1088610cc1718df70886066c317806b1dee3bbc03c8d7a886743042618ef71dde37dc6bd845b004601a45a440b3a31e02ca0bbc62102ed106e00b92ce8823166c2684041866601020b6c3dd02d9101e00b86ca880b0a142f6438d879e0e321fdc01726790fa61fa92c687732b7c1fd403d807a1b121bdc5cd150d04d6142863e80870714021410f821e1d2409a431b802e2a5a0bbc59922e504b63128d0081f3008c29b4035869a20ac56b40098622002413b93988013048401a8009063901e697b864a801301ac03c84f91f6a48e423e80091d72359c62a852906f5002627c841b083e3ed45c7847d0aba002426183b915ae1f9481c831b1e923d9c1738f6280f309dc1a98277077214a403c8f531c2a0d34544407991424f7a01ac277279a09dc1a9827708720f8401a84f91bb637547da841b00f2161423e855d083e06940049069025a070c261830701f221440bb86ab06ca23341c281f30bf207e417487910f060e8c65b86410c8500d60348277026e00d431283e90b4e3d5c64483731f390fa67a98c8506e63e5a1dccf9b024f169c7d04035a4ee1374034827705d20ee49ef8023024e41fc12885672186169c5af8c89006a06bc28d8feb1a2d049e16a81270b4e3d5c59081af055e1c4c68b43b980d23d4c6428e151f32006c1728b21166e06bc15781330e26344a1b8ce2b0b4e38b21a9cda10b4e3672188c4f10e710ba62908f6285b73cf42d38f38857b375431584f901b6157400481a520d204b419a80f906220eb40bb4269919a199a125cc47003635420fdc68f199e43120bfcb77188105ae7608ec2826f43848b68cdb22c504862788b5a81630ad47b94097802213ba027c0b11f55010e02780430426025a067c065035d03162d78c88812f010c0278073052616c40278097002a00640bf40978086013c10480c5012e4eec09b801f028a3d74067869105023424032808b0e123d843d58120826f082409b8043104a007c140826908d105660b58b48826f3de427e81ff0d22056409b938506a5025e28b80c5241207ec04b85b1009e010c00f824b1e960a04683826980ca4ed2125c1ff003e213c15782c70d5e1dfc81a8065087a13247b982811a2907ee0fd85b1009e010c63e8c7909320a044278c83181a0abc163845b0462321c26483f683f7082463f41e7855e213a062c043009e031403981c1019d0316021804f018a01cc0e08492818b16c404b8043009e01cc00681c1018a342c0dcc18b02a10316021820900f6019422e81b902d6174c06241b9a62a43bc70684dd02762f9a0b5c4c3099205aa0a8c0730a7606a40ba40c5846207ea058c5a71f59025e0278043041216c403981b8809f025c027804302a218bc8a78043009e025c0a88011002a00642d883e1018a08dc69184330161054600a815107b638942d882371a5d054600a80191a4e0a0424f40978b62025c0f3862f0336013c2d581508417018c68640978b62025a0fdc479049625aa04bd3fb041618bc93b84f703f60c7404b84510c5e49dc27b82690886007c317806b0cbe4f0a134c62f24ee13dc221806b0a7200a42d7852a84174fec0fd8097009e3d7c027831d07ba320400f820b0b9a164c134901e841701ac3868b9b1f0907ee02793fb2472482427b939683cf013c90441af8e1a1fbc22e8b9f0395025e104804f0b6e07842d590090c5e3c949a7404f863a010c0278097035e16c47128011002a118c0df8c12835f16c4027804300323d6c14083f4818b1b141408c94812f013c00a80190412010c2d88096809f16c4027831d018a06bc00f8463099a31f20d7d24f09ba2d6c9fd40c5809e08240f085ab269e1e041f4404f8b62013c18e8043018a06bc28b41d7803e321a0d7c5250b563dc47cb82812306117468940c58a4a01ac9fd83dd260a05845828b07083e1c3400f8c7b018a320a060c4c302d5013e2d8804e81430ad4208404f809e082406084a7014216dc09bcf7f057a31fa060c2091eba013c104831d008607849f4803722b610cc06081c0814316ac311878101423fb2060c0c11646383a04bc0971f9e06fc69640979c4a0a04692404f84120c74021804f0022005400c8137012e209209bcf5d037e3432027c209063a010c09b935d009e14940358e090052492c9b3880b0fde3d5c31481fb0a4a01ac1f192d5207a13ac9728f510b9a00fc14884c303ce3d2a027d35d00d6013c0d793fb16061fbc20390d51c2906be71282db1c15013e292806b035e) (ReplayFast.packedGroup 6 0x3b5a253c31d168a15141b48583094e3aa22c1c31d069a2e3c0fd8bab0dba3ada2bdc01f161113d600d84f481b30f7c06c44898056492a042c489010a333227ac06109e91086293834d084115ce1f085728aef08dc01e457380ea00322b8c13b22da086c8b183071ada01522b7c2511abd15661a38a8c8aa301cc149454d85aa192227ac00f101913560328cde890f13542438597012213d48318453154513d629884f50e451526312914e8a730b54651452d81aa028a295cc310046310a0bfcc27004605fa290cb5f06c913f6034837289f738941f681e105ca16bc27d801909fa007c290852309d62c2403582e303a219d2290c5af0b56010c81344fd8696322227dc45107d913b60e18cc087db00c49ca40c989924eb2018c03105d20b9406483ed09da13e67cd84eb1a2513b617285a709d311b47d084e91a2d0fb6172801907da169c7cd837509f50fb617280191f4213f41bac52306e900c601882e880f334546cf845d0a1d00c617293c900320f7406480790062169c23684ed15fa0fb43bf87ab1062130c93382af0242345c2ca81610c463a9432e82310d7e1a9a276c45d08b613b2018c3dd09f200640908d1302c201940408ea519d22bf43bf803115cd143e00c8069211d13e622e845b1a76058469b407981920b9427c85a700f213f61408da080f300641ee830900f113e617284f909f70a046ce44f980320f741ba852500f103261a580c8896306340b944af9eca05847b0408980364f6a019cac30cb900c6019803101110b9600184b103c23894001834b05ca12bc35a8ef51902000c1ee84f900ca13ea27cc00303a213e227dc1c31a1d0b961a584af00061ad418e806b1dea320417284f99a1e11740018f8719d2007470885a7171e3e2a172c0031d5e01ec17282811b310b96035800307ba2ab400d8373268e219c3808f8917361d647c281611f1a14a41a686a10f9e056a0b3c2e509ce008c382816716e513de81f926a89e70b440af44f187ba22b21cfc017073d13be03981c089db34fc12d8d3889d70194274c52308ba084c8168b2684573e5c1158f8e89a32c6414e44bb82fa2182258d20900063bd2257c0031ebd036e31080da894f00dc6f64277802e2df2090cf970b4e3e7201dcc3900760f62001c12109f24c8c001412184ee0482236c0651a2d10560328cf486230194684421d87ae098a090c3110241010623282f1008215341ec4213802e11b20fdc565269106be00b81ae82af005c38b412d843a076a090d3990242055c7a981571c2a055c096821303f509060e18d1283f707ec06f82411ec640ac7be8e731f2e32140358b01256e16cc75940df882a037a24fc6d50be5055e0ab82138426000a0abc1570b660c7223cc5cf24a1055e12093df02422e8c00185a71f423d9c7c08f57069a14a423c81cb0fd61fbc3ad87a902ad11e61408d1688db117482081ca80070904001445980c23342229c5c30285113603083728523173c2c98290888716ac7cd443f8b4e406a21ec53f157110be34785c48007000c13b83128773405c2d3901086273df42d38f80833f019c6cb40c58b4e373a001c311000500261b6831280072e8c13b80030772067c09583b90b6610bc2288009085e004c062443385ce003c684442f801231940098eee87730ee400184f924710ee6001819f00120e3e80c82eb98f6004475442bd969a0e3a001ce25057a04ac15e8003001216cc1dc86d900260baa1dccc21002635fa15ec34b00060024090816b82d6307c00c8c2682d700440098d6a800705ac095800300120af471285af1c5a004c62342bd800605ac2d98df6800705ac095800302d6002415e8c9300263ebc26a88b2857b389415e8003001216bc7d6801319210db60098017181d0af6001816b06da38940048439077240ac10a8e7b087e0af21dccc6700263c021b6c0090b66319c0078cf6862732340078d1a800705ac095800300120484062801308a10b9e606801718f5000e712816b000604ac00482e70b663c5a173c013205631da001c16b025605ac004800305ce327c8158c7485cf002421c800f002634ac10a843f1d120af68cd836908f6065c5b240038012000c1728313057a0b9c1b68215189d0db6004902b042a312a173c00905ce16cc63442e7802e40ac60542bd8012004c15e82150b66396215ec0090026003c2d98cf882d700240b582bd1bde00441a58c3e857b0b9c15e80110b5e0db2173cded00220b9c1a58c4885cf0044173836d8696311a173c019002200541dc834b180e310c1b682e6877337ec7168ccb1c561d1c173c48305ce0c721b6c4d5220244c46b9416b86da05ac004836d00220ee41a58c90877300241b6801106964cea1b6c00902420db475c800307d2085418e8197069a14a41898bd505ca120c773438f9d923a621b6c0190a5e0064001836d042a0c740cb834d0a520c4c5ea82e509063f921b6c019002a19a2189c197069a14a4954415f820e07740af81de85b70b243b3400984ee002215ec5af1be900269cb80088547169c70a428b85e20bf41dc83d9071e0a8a0cdc28b03e5036e2948ad7069a1fac3d48865244902a63a3831c80f3070c18e4009801216cc00480791dda16640544079801216cc03c800905b6036c0958e2516ae35fa06dc009052e066c16d83130e1a1fbc1b68b3b01b60af4217847d1cb2))))) (q (q (q (ReplayFast.packedGroup 6 0x3dbc7b982b50aa23d6c2648d5882f348cc039839506d60f6458d817885d348cc1ca836b07390a769f6802180fe498401082e9053a0c742ef92330c52064c0d085a91ec63e5c00c82f98f5e4b5214ec02100fe0a742ef42ef86b22c6c17c8b16853b18a40c992330b9a0e541b5829d16360f6436886bb05de0c1c93185a91ec638545948c84860f146c01f86890f3a130c2ad82af0966152c43642ef80e6068c25842198d9a188c2e6839505de07d410c8b1b17990bbe366859b0c462e9c58d85a285d3507c7e341a185da0d8c36882ed07061e720c6c4c3072a0dac3ce8b1b055e421c6b0851b21ed0086930941f00fe177c0c6831d1f8e16a40108c8501224a047b180371c2900860088021249e10346d4418da46606842bc818c83433f1c2d48f8f190a0e541b58011163615447b1842508b61a741d087dd0fb201946b090570342344a08ac30d034610c430c84dd16b2068c08a8878853b15e4919818d86d60f640c6815083d3062c38985c31715068615781fc82f306340bc418782323dca08acb611635036e2f28f748143169c2d68f7080ff01fc050827d01b5044e2f685d481b711b4063c2f525e5030e80682e51f89028624a807f80fe030c140827d01420bd406381e909d1031e17a8312814301fc06380a1018609f414080db264a0c4c27d844681b7078418e83e31eb200dc70d8b8f07da10fa063c0c304fa028403f811507c63ae475984a71d4d030e06380a1283e151403f83690bde006408983c3063a1c944f28f77046e030c0008f6b1e963dc45ee8d0b0e2e09dc01b85a7042617cc2638f731eea061c26e80da822717bca0f80a106d2151439d831d0a4e177c089806d001a27941a686128227030c2d48f5303423df203fc07f05ea044c105ce2505d104562c68eb28227031c03f40d9812231f2063c2f50bbe4fb203fc0a101b201fc13e80c70696141c18e82810186149c71283f51eba31ec58484fb003a2e3c2f440c780fe38947b4407f81420364a0f830706d20dc418e80c300fe0e1a061c06b041501fe1a685270a8a030c21081a11eb6342c149801500fe383408981150f56412c14f83e71ee501fe2939205018e02fc2188a7709ba46ac593880500fe4e9a0d0c6610bea0d3429380ab03c2005420790d50efe1eac433829d053e1a8c35082b105aa0e940fa82ef03f21ee43db8ae70ee60fe40d08abb212910867e38f6a81870d34293842108fe3dc47ba90fb0dba472426e8bab0186383223fc47f002a148223fc34d081e1eac14e82af0bb20d34293847f1552457c8be87eb0eb611d2210cf6b1efa10847c043718e763dda183c3690a8a01b40df800d08f62dd44f240d9814217bc140827d0a8a2d1418e834b06d23a9c75c8cdf1d663ab462a8583160e003c2aa8dec818715b437783070261028605082f525e6028417a819b01b209f4061837109d23e021b8d38103d3169c27c40c3833601cc14980c3007a07a417a852f06e231ec7ae801d06224eaa297c073052614ba06cc0a105ea03642db82f51fbd036605080d90b1e164417a93ec8b2302840cd81e90e760bd42c884e5281617cc2fac5a91a2517ce22e8065164d164617a859c818701cc006858b0af2119419480c28b1f01cc1498f5b00e60a4c94f4585994a169c65445218b5a16a469e44718b1e3f4a12ec5ad1ecd066e03981c30316162c1bc846506520bc41ec825d0336039a236cf4f05ca3de2224c5851d7d028603981c101421252223c4eb1a0d028603981c101410e1e3098f4a814302847a980a10b523d2a12fc5910b524fd2050c25f0a360e1c2238449246601cc2bc80a11ee20dac8b683d905aa0634238425f80e6097c223444983460c340254387870e111c919846d0386062c2f981c30b16062c0d18b61240a0c3430d84490fe20e0c344875c88e33854272852120a606545aa438781423dc422380a100e648cc1498387072a0dac1ec818d02f20e0c1c4879d1ec638546428b291f2d111e05085d91ee102862fa807301420034223857924660dac8b683d90ab60634238875d0dfe29f22fac073088e097e91981a904f50286223923304be028423681c3031617ce0948a7c8143111c919825f014220fc0c581288143111c2f785f300e60a4c01e836b089206340bc834707060e243ce85a91eb63dcc15a84c9209602846b084d10f461c743ee86810eee164c88791bb14d517ce0399233072a07cc0fc907f05aa49f414983d9031a05e41a3838307120a7c3ce87a30eee16a47ad80b114d504a61b28383025111b62ae8adc888f16a42dd425f81b2068c0398395171a097c1ec818d02e605d41a38383088e140421844478a3601cc149855b159a0b5414f90530f5640fc82c84b3098644042f984471eb6072c685444789c611fc23684468be716a45b545efa4c23aaa12cd233072a0dac12c83d88b2316447db45ed85ca3f022f4c4cd1c1510fe21f90148bcf13ec189440f80d640fc82c8709081e2b5a2f2c5a91f31178e2d48e148bbf16a42ecc5ad1f31175e2d49008870f068c039838710f1175680590088b3b16a42ce45c981ca01522e3c5a91f0d16ee2d38f748b6f3fdc2d38ff48b3b16b472045918b5a3f2a2c7c5a71fa9148601584e50bbd0e1e0ba83870a411076273936f083a4d9a2c6c2f526d9037e06f9239023219cc8b645899bda2e3c9b6458585ca) (ReplayFast.packedGroup 6 0x3dac22a8069099503e663e8d950526017c1b9408b812201e2002c0791c4a01e40ac8f6b011600147b9408b82b23dac14381731eda36540308015056a03e4706808b02f1056603c8d9500c201ec21c81591ee60fbc2d084d908ee10020acc09102f1022e15a8637002a01ec09d84d3258607e410b81cd221a2fb43bf82d50986416482787c680f305cc03c808b07ba03041a581670386014c18e81591b2631ec17593bd1eb905661ee805303860c749e48037030e096c0ac8b8f0bcd05666a18c3d1c1e056470941679a1232fc60693c91a2a096c6888159023234320acc45b0a1d030623680531a1d022e0b980791eb636547b68d0b02b231f40458e0d006e39ac037818b01823dac09ec54302de07ba060cc7d0116383401b8e6b003202243bf87ab1dca07a2045c01b0032014c7b58069011213f4380870d0efe1eac832880b018239ac93382af0e2607f409e834701162c6a060cdd1207a03020acc1731eda00646ca80531ed601a401d8e0d006e008c9ee81671cd61c343bf87ab1eea202c93382af03fa0d1c177808b853e0b5430c403b80a63dac09d808b1ee600ec06ac2cf2285022e09d86370992022c43792d509661374735851b0f8e1c4c41f82f72509022e15a801925b500ee09d9339007501e60b9801501aa0f740ac80791b2631ec030801b06e61c047b284af0e52221c08c8f5c80f301e4045818d0232068401b8e750443123c0f741a19c2e2e3c090418d811636646408f8904b64bb47c2408ba79236642268c8080f30054348846d2792063401b86df00f2096c0d08d971b36019404541a1802a0184003870d0e121ddc97e87ab0986499c1578221034231fa110c29909f501e603d8f7f00f2321a0c6c18704b606345c784fb18fe365c0d0d2ed1ef506367078d43187a0d1470941879efe385c5c784fa82b30d2c06ac1731eb636547b6806101aa31f40ac8f6b02320dcc7b9415980c2005400d87010e521174443815881ab05cc7b68f5b01aa0a1c73580371c1a061c09d801500f618dc15a84d3258607e4535910d0efe0b5482c90df0f8d03566ca8061002a3dac22e80d51c1a008c067815881ab3dac6ca80d51ee104ce2618107020a05f4099808707ca011206ac13b08ba019400a84831bf20e8c3f2841f0e4e40e402b83f301aa130c25d808682e718bc8a78173000606346858ed11ed506360b9862f00060f847ad8f6b2276174426184d71ee60ad400a81bd1ac21f748798461265105ce001811301da3834317914f02e505e61b98c7c82e705cc317800307c23d6c6ca80190046001c384865f0eee1eac7b78acb24da3ff20b9c00300d2365203ac0750c25033e00a82b680eb01d40208179005605cc0488fc700420f8411b862b07d24a7c2d480ce82f3008402080ed0bc505ce2b9802080eb010401083e100ea16a40b9857701da18ac1f08f631c2a00ac11b80cf819e344a0b9c6f3004101d67e392610082008403a8ea3008200841f08179046e16a43218c851ec6344c2128461080e2e643c28611056a07e48ae8f9680eb01d40b9417980ea0a4a0b9c5cf0a621d92089c00327d9036e0d18172816316b4058407f8006013ea0594068083008400180db0063000c050402180fe00840188499004201fc01883dd044201fc0108b31022601fc0188021093201fc018802107ba0884020804f00fe0084018817909f64e7a0bccb3104b64e749e483b8809f01fc010803107ba08840bc8021008213ec0c6804e808301fc010803107ba08849e6403180620bd4010807f1662010423641939fae0b947d3404183260104018807f00420bd40d08f5127920ba47c841a1831a3d840c9c041004200c45c7818d00fe0f7417a834b0aee064c0d0845b050208ec7048c7919de341a11dc041004200c45c7807f27920ba46438d1519de385a10cc0370639068617a8b311e9a4f241748f7e8327063401083dd00fe00c417a834b0aee01045c7869102f23d2463d8e0b003a0a0468483110972022a0bcc18d004201fc5988f5c80833ac40108031171e06341ee8041069615dc0bc845b18aa37b400e828109aa33a20bcc18d1d5101060c6802107ba01fc598803105ea0d2c2bb8ec50502339c2308b8f05d21a7c76d81790a36460a018c021031a4f340c98031273e010403f419380fe00845988312808318c40268adf04aa01020c6ce250041045600a80111825042616585568043008403f8adf0c620e5423282f104aa0f62058c5a9204500860108f6d0b8e00860108f4b0c26008603f8109063a02c40108115053a18a491981931d563d6c00c81a105f23dca08ad41f00423daa084c0b10ba60084a0f807f0d2208ec75582190cc218a40c980011eb600640c68f73056a13246b0880b0fba213408a886f07e60424706418d8c52064c0c68f5a82131384084421980fe0084058941f04763aac2e9869104321544238801904b2169c80082b509923584405884d248a21ba12cc0191802401415a84c91ac2202c3ee884d10de443c1f98509021108ee0a286911d962ff45fd94070c52064c7e7801904b23fbc15a84c91ac208ec405884d0f56376212cc62903263f3c0c6c0190b9a00fc366818c81630084a0f830700fe0c749f68f6b1d5602c40df82e91f5102c67b78d0b002a117c5bf926509861fbc12c80b11ac10c1e010941f00fe0a741748f6b1d56)) (q (ReplayFast.packedGroup 6 0x48a002c0351d5600d4753834b000a0f740e18035007a0c747128ead00f231540098ea8807b014c002c34b010e000c01a8005050e112462a8d67007a33b476c800f06e900f601e800f19bd00f68ed8eac800b00d46b38005006a021c0428c550036000c712803d0e1a1c144058eaf1c8e1d6c3d49341108a030c6f64087806a001475c407985ca2c1c6b3934718a900e66b985dd220100d601c80351e9500ee3ad87a9010d00d601c8d950072031401d80791ed600d47b887471a1600543a38d0b01760ad404440bb9ee614d455c403580f200e40628f6b01820c7401a8f70811302ec27b8df8806b120c88d803480f300ec1f0803900f202240e18114811300e401d8005018a3dac7bb81031ee20224425801b00d23f0c2d3851b1eea2ae43158f73097e0ad448b84c32441040e01c8c7c80f3001401c80c500763ddc7b58725063a057403c8549020505762948a8918fa02243d58867053e1a8c3358f7501da38320acc82f0e5a221a01dc03b00723db201dc03902b2030401d8019017702447ad403b807203147b580911eb60574685803b017638320aec52300d2072c0ab87ef09861c346b08023055e41d4706415980723db40608039018a3dac0ac801118f905660ac91db1ee102ee034802327ba4ddc386877f0f560c7440592670316475405d41598a4601a4652858502b2120c15782b522fa04446534133839e073411681f902662cfa0accca509ee3d1a062c053018904ce562915c824f019c38087590a4e03e423a81d48207019c63e83191ee5031601c8d0b018a00e4081916322da0ed410d8f7104ce0a248ae85ba820700e4062809102de01848b682d522c600147b982b515f22c84116871d0046173c2c98e0d171a2334333849e818b00e46858039000a018421c83df18fa03147ad92ed22a20dcc7b981c927d903160308373018a3dca06fc4550e3503167b885a705823dd2060c039000a3dda01cc0391b2200e400180c101be0d2c63c8f4d018a3d3a06fc03900063d3c02980de81f3019c91a40df869600e42f58d071c4a3d2463c801b00c23d4c1ee870d0b4e202c3ee8f571ac63d540e4807d253a118423740c580220dd2060c039000a3d6202ec077038100e6002803900ba0d2c6ce80f907ba03046d18d9709f613ac5c78cbf1a86070c10c40c181f2030406f83ab09f6031206fc3dd1c4a36dc06f8db102d60ad427d85230aa62e3c18e8d47003a13b40328b08818338946dd405d80ba3672043d05701850176001805d1b324f246cf80530b2a32fc2d38da100fa1a2428c8d9b03ca024c0fc8461095901767128d928073001401c805d00320304043801b1efa0b9427d806909fa2ab4386877f0f564bf493384c3055e0a641ba902481870d3429391ab02ba0a7a043c0190696021c65682e509f601a42918b8f07fe2c22060c05d003200e400280c10186040c8ed82e4820700e402e800308da4f247bf85a707563e02061c01b0006006406193c91f0613ec03480890e1a1dfc3d592fd24ce130c077c2af05323e7a060c0190696021c63f82e509f601a4241852327922e3c8b588a109ba4e9462240878696322a02ec0390696389400180050326017464d80111fce0dd47ec405d9c4a00e400181930696001402e80111ed2476c008800303260d2c1ee85a71fba2e3c7149377063a021c0e181d2810f0eac0ac405d992e328427d80690906148c3308b8f22fa45ac0bc84530986137458493a5007a32746b982b50aa60c72023c01b008d00e6001834b00723e1c001834b1902030400180610b4e3e2c1b983ab1f1100e6712800500723d8c00c8c850036014c689806101ae2ab43868701000e1dfc3d592fd0e52060c93382af026500e60bf93c9024e014c077805d00722e3c229808707563452043cb8f00364f2400c806101ae2ab438687010efe1eac97e872924ce130c1578103053205f470b841b010e00dc7c884550df239d201cc019000600042d3801b03f6345c03080d7155a1c34382877f0f56202c97e875b24ce13140c38e77007211f430686090bfe3ed453a8a790a66392a01cc2b101ae13d41c98251074e182c129860103e600e453c85bd14f5061e01b834d0a4e0a7c8d58e1902bb15340ae405da792303464385950b4e32245c7868900fa0ffc0498c83083e0172093d3c91f3e014c373807d024d05fe0bf80531a1105fe63d806106e63d942d383ab1ecd011e030804682f305fc5c78c9e82e703ac1418b3e808f035c023416f80320054691416783f215ba07cc00301f1056664b83731fb503e61728dc681bf309c9e48c32800b00147a580051c4a3a9c7a48d910032037c7a6834b00d231e400d80f904b648bc7a840f9869631e400d8f4d1d4e3d2400c80031e9e0f747aa84c901160c7407c8f510b262b2c9cf40f999aa1f5c0e1872905b9037e06f8f5525ca314a06fcf49003236440018f4f01be31e400d808b0442399a045c067041d01e600c8011192900160028eab1ace000c75780791d52022c756834b00d23154815801b0e1a202c3ee8d631d6a096c9178eb081173aa47558d671d66037c1ee8c552056006c0458e471012150c0f783eb038611f422a8cdf0726018406b81950e021b240ba408b80063abc01b858880f300147128eaa800b01e4712800500f23654685808b18fa004400d80f91ee6168426c83f10802) (q (ReplayFast.packedGroup 6 0x39dc04584a51f3902e62e883c5014212940904079808e177c03c40a980c2345a044cf771eea3dac7068c7d00d20d42043c023083901e600282f527da082c023c2f5000900467b68e0d18fa3dac7b78f7100460c240348483063a056405c83610472342c7ba82d500de1072002c00500224982022c069017500460028011008a006494f4011802201e201ac62b04bd004604480a9006a00140088027008e01a424085a9018a009c9ed87ab0efe49b47cb4047810e019c02340878806021c10d916d22c60ed4133828922ba013a05dc481018102a605480350022001405d80d714fe1eac3bf926d01be12042d480c11f0d037e2d49011043645b48b1836b04d2457206bc571026d0306013870d0a82422a01ac0c1006a00442e783df0b2615c40de862b026d030600280c100c216a405840c1800a004401a85a914fe01143d5877f050e15c409b807d24da122a058c0531a2502a60028045253d00d60448035000a011400880d701be02a453f87ab0efe16a4058926d0b6a4082054c0a901be009c53f870d0efe1eac3f7926d030a3dfc26b80c081bf019c0348061063a1d1c68640a98152009c53f877f0f5649b47ae8481208a146c55c8f64808f0c743a380468153019c05481d281af00d400280d700ce100c06f8747022d037e03085f481af00147518005008a4a7c01385a900a6033c6894035806a01140028f4f01be3d240ce80270e1a1fbc07480d71f7503a6386832d1e99037e06f806100a6341a06fcf4900a63d4401380071a0e08c40918461055e0c6a06bc4810a822aaa060c77f0f56499c157926d0b5a3dfc14c8f80817701a47e34035806a004400280bb018201a42eb40c194fe1dfc3d585a91fbe030493340bb806a0114008800501ae01a42d480bb1fb20ad4264840881af00140088035004e011453f870d0efe1eac3f785a924da02ec2408aab0a8209742da8fe2817716a4201804f0b6a404201ac03507be01dc42340358022001401a80bb14fe3f7c3bf87ab24da16d47c440c18b6a2b9205dc0671d2500d60138403007a1bf483b811722da0b542d480350ae2385201ec0530079021e53f877f0f5616a49369010808b0244008403d88461162008c005007a011400c8011018100f61ed80450022005401e80050b52070c60b4045800a184c03c8045000a021c05d802700d21204062c69b208902ee0228087017610f401e40c386361f92043c005008a021c2e3802700d21c04832870d090216a411984550a821c6c7b14087800a021c7e38045007a001406180610b52105c68940c38b8e29fc3bf80270e1a16a42ef8c8500fa030c68982c11ec648c426191030265030e7c792ed25d6037c7b14087800a3f1c08c804580f2053c0028027010e011405dcfc70009021e9ed92b6808f01846994045807a0014022853f0e22177a022c0e9000a01140f08d991846367c0438d92808b001401e80e9008a105c02380bb03c2171c043c425056a021c2648b2901e2258c3ee87d909be1eb440f904b06462d2a05dcc81181a0184159404798f60ad406284851ec50116002803d01d2011420b803c808b01dc05d814501861e4c08a85cf02221094013806101ae011c003870d074208040c187df08aa0114227847d072613d420983a7021d030e2e98103004e30642d480610185031601380c51a11053e93180048247018496840e981d200f208ac5a9204104462d48d3a81d301dc14940c580c213d459081672069030e0038777196a0ad40e78231181900f601e80898c26001201ec03d01120012060c5a9193502ee2d48cb4811300447fc403d807a01e69458004807b001401e831d011202ec01391e50fde030c06080c500f2044464540c5804e479406090dd0f561f742018c7f1f0603a43a684c3055e0a6402740c18fba3f1c2d48c85084a03a434e84c3007e3e3a05dc005007a0c747e385a903023e1a044c00501760c7201ec089000a009c8f287dd007a3fe406080e9098644ec06281118c4a009c8f287dd01d2130c2d480670e0a3e6c1a68ab90a36165499f40c59ff2009c8f287dd01d2130c89d842521ba1eac3bf926d1f3e0d3414f82d503ea014c0fc80471a29030600280c10187152494f40c1a1ba1eac3bf848724da3d9201ec005007a05c2043c4c901d1021661e803718f500f600280850182171c01380670e0a1d6c86e87ab23ca202c1ef80870222173c2cd87f7007a05842d680c31f4100f601e82af018a00dc2ce4111804e019c382875b21ba1eac8f2880b0222014c061811502321b9a08ecf9325da345a08ac1191ed10446033803d055e031401b83a11c26014c2308cc8818b019c70585ad033204447b34087804e019c382875b21ba1eac8f2880b022a174c06280c306e616b496c8086822b019c029837302073d947c892ed1a29031603383731eca00dc70b40c19902001486e87ab0efe009c8f2880b00ce0214382875b18f600dc61e80c3191649b408c8c86810b00140428171017613642d090630802115423585a91f1e4bac68940bb8b52176c01e408982e20012043cf9f048e3e72042c5a918a2021c6408637004e019c382875b21ba1eac8f2880b07c616b429b82b1010a30f4061814f023232e2042c02700ce1c143a18197152202140cc4087804e151c15a8c86810b139428f874b023901e62408ad6807b43749354035804e) (ReplayFast.packedGroup 6 0x2149cc40018b560024000805306da045413e8fc91b563f3414384c9004a03e47404001801216ac2d885af0002014c062810300920f7c08a827d243210ec386870510161f740878f7318fa3ddc5ee80df221e0cdc4378429084e147407a410f9ac63e5a06fcf73021e1c9426485cf0cc5021603e8176801300241629209001202142d785ab022a41cc12182d1018a356c0bb8f9b19123e047b38f930a46007c009845b22a648dc26191011ced0216904935d001204542d58f9b1a263d4c032852305a2356c06280df020602140e587ef0e1a0444581843b09de31f2042c52303961fac3f78111189a00ec04240df85a2356c0628d0918f60c44088811910162dc414c40098b32002206bc58110a9002608e80d7051e037c80f8009058644e49ad85230b5e3e4c5d88f9c81bf037c06bd20901ae0474004935d026a090c89c82af0b563e5c7a9852309921f2c90e8455221639ca09ac5230b6204d47c88f7308b60a041a58d9f0876321c0348013209104d62648bb109663dbc405834b0502320c21d8d9b00264f8206bc1150885030e0c5806f139220fa03bc2cd047e077a004c59900120a3c80f80d700ee002414786870586077c116845d00ca037c29180c30395037e147811501bd035e004828f26b501de004828f0231017e2918076801300242d8811500be3dcc06b834b03ad017e02f8d0f1ef23db400b845d00ca0d2c9a98c808267019422e90a080bf04540628133026a342c68c834b00be040c34241358992045413b80650a464eb47bb41339a1a3dac00b834b00be31fc08893ae81af3e7c7c48f7f1a2a11740328523002e4122004c115018a16c406b8fa31f5e3e947d3834b00be148c64680090af5035e2d880c502663d9408a80c51eba3d7c7ad8d091ed2148c1a584ef18f611ec06b8e68826716c408a80c51eba3d7c7ad8f691b260d2c2918c7b08663f0c7b1412380ca06ba08ac1150243000c4124115822a4e342cc8720822b48244128115023a04849cb8281024607446b7412386960a0421d93bb0026074438684f119d22c1c1cd4121a72e2094992882509e2047402f834b024210ec2d58d9d1c2a32147c78d130026178487f84c309920abc14c8f9682430314412811d069610ec278862900be450428185990ad24d6433f84db05aa057c15785ab03d62c8208ec0c50a2d0466062845080bf017c0e0411797ca076a08ac59903c216ac7be82472731044600f8a6e821f3dcc6ca8f6f1eb6342c26483fa8213112c1128053049d021e0268599075e021c09a82a503b5040e00982e681e3499486b911480e301c42e88188817b188c2d284d92422052c16890a6805b18c405e4029805a00a4a0640478ac2011a074d211029617040b440bd858602f206fc5af1f41035e19b801f14ad02f605e82aa818f089421a8c72818b389441240c18b821b5c32c40bb8c46042205cc00308d901de0328156802301dc00840a984ba11c2050c06d2625022e2e693e4811310547794087809a1b6a039c073216d01e60e284fa80ef019c22c407580d6067a027c075006101060208030809b088c16d4005838a0012010c0210061011e2ad8b68807b4cd474b8031808e00149e640118846355a002c005002214f42ef8031000a0044001853d1ee900c60188011808e0042019c0eb167d00460088f8b2716004600282f506a601e400c8011008a011c00884030066013a008c005002200f417a834b1ee900f6008803300f20064002803d009a3dd40b18e0c809b00141ee82f51f023e6405c8c891c320c247d08441063a148c0e1804d1656117468b403d807a31f47ba8f6b1ee218b418191db06120ab47bb8361063900f601183dd05ea3e0403493cf0e0a001c7d08ce920ae40e422d8d631f2605847ce401180220d2c0504011802200149f582a306022e3457788cd0eaa13fc569401180f200cc00880230216198400c80892702006403493ab2705004603c8033000a004424c93ea802318c42738661003200442be846505aa4e1c18e884f058e139c3308ccf0126107c8cc84c927a500460858019002205b411c803c802318c408582d505164e1c1ea831d06c2213c66b877d0022194487a40338066031c002404d9c2e058c7ce403d9eea39ac7068067032e008c27383c526de14e47b94033800a0bd42ef800505ea0d4c0198f7527d600ce0028079007a00cc0268005010e01dc313846506023862043c2871ced01de00c80051f3a022c5e2877f00ee2bbc18081f503f229ac15782a716be430a03bc34b049501360028079007a00cc026862708ca0c04151404d809a169c1ef8e7300ee0032026c07900324f4c045801b0b4e115a019c0331eea013473b808700a602a2043c02307be006400387052072415c1a58d6319123e7431381c305220472026c0230032022c7d08f9d0ab22112019d3eb003201341ef803300c2169c1208e728067139c011810b078a4d9c5b9851b0986169c7cb862708ca0b549b781951ce601dc043817505720a442ca8032809b139c011806703aa0f14293938705aa11943138f9e807b01e40028287007a02ec06280c1009a37a2062c04d1c69030600c804d06960464125808b1c8502ee14380bb009a0ec205dc0bb009a38ca05dc5d1094a013400c85a71c7e022c00d834b0a5502e60268e18807b0a1c01e80230ba20a1c00c80b91eea)))) (q (q (ReplayFast.packedGroup 6 0xf3c00483e103ae162c1ee83310fe23a34097842b119e2ebc0da810d139903e63898d7301c30b2c26d4085869e058a041c42b147501a600580cd0053158c098400980d20024013858b00520f341e7830b01060b4c02583bf26d5020e004802906160f2400483e107b604ec9384029805200242c5808307b20bec34587f0810704ec01383e107b60f4c06a84db17d900a611380eb164a00262d880090052020c0e58083010a0cd4199805506621a2c01e858b01f219dc02a83e107ba0f7c38980ff0abe038207cc3dd007a0f841ef855b0e2603fc070c3c3023e02d2042c68b0b161fc2041c58b0106085c3f8408386820d0c2e440298b5e0f746c083e103ae009c18a83dd0a0a00241ed80830b623ee47698fd505c200dc4e6831d005208a40a085c881070f841ee8e8480130024034c5af07ba393a014c3dd00520f840418e8507b60f741ef84e51faa37147f8801900d24f7437e87ab20ee0212041c3dd1b01002601383e103ae162c005808301f2002401e80e5206e032c0d3830f0ad20382004c0f9004e0f840eb800b00120c3c0c590068013010c07c80270b16002c37b800904f6162c2af855b0cfd00262c586f7008603e40418027079a00241d9867f0ab6030a07cc08316de072c01383df07c215141b4813f01f2279209fc3dd0ef103e61f083dd07be317a041c3e103ae020c13240f787c2075c1324083804e0f840eb83db0016039407b80f902d2020c09f81a7019a15740fb413f81ca091459f4083875e020c1b240f9808649841ee8eaa81ef009c1ef831d07c20f6c1ee81870392124c1b483df07c215141ee85250ef2279205ac9b112a6071c4ba402783ca0f7c07c831d07c2075c1ed83dd03f603dc01e8d7b00ce02d409f8027028a3c3c78c801905663cac2d681551e59051607c831d03f603dc01e83e103ae35ec05a813f004e0d1c1ed83dd0a4a0514786848123b216b45ea8f15032a0c140254145804e019c1a383e103ae0f7400c818102d6115422d8f1d0b16002c09d8ac7028905ae29284450b721fac261875b0976056a013c3e103ae0f6c1ee858100160f7c7888f1b0032009a0a2c245014a029c075932c804f3c9c240802700ce47643868af30fde0d5c1ae8233030a0f6422a8f312536091477540b59af6019c1a383e107b60f7400583df175e05dc0cb81451e223c6c7938019090212243c486fd0fde05f48358233016a1154296414587be0f741ed8347175e07cc05bc525016e4c2400c8f0c81ef07ec1a383df01f20c741f081d707b60f74005820907a20f5c10080f702d617245b78283156e045409d845502fa2ebc18b8145041601ac29288850889082e7878f191e564b9c00c8e9c82d7002c20240f783f608242c582a9044e0f5c072800b0b9203dc152816a81ef03dc08a42098b160824154820b042f0cd419985c884170eb438383d9070a0452104c0e500160e0c104850d099e0f62104c33b067217220fdc1fb04030f840eb8ef483f707ec10441fd801607f20fdc20b07c2075c1008baf01f20c740fd83db0b520d24789420b87c2075c1ee92611d35080607c831d03f60f840eb83dd0fb6080416c8e9a84031f6c1f081d707ba0804995420987c2075c1ee8ef08403162c15682ff0fb60aac19883e103ae0f6c1008f1522ce11f42408d7b206e1d8c27192e10dc908062c587db00d60aac1f081d700320acc2d682c71e8507f61da83b7019503e60f280f903f70f7c1f081d707ba07ce90a8f1881f30f840eb81e507b63bbc1f081d703ca0f7407c8ef083d7120c78f40f981f200f400c83e103ae07946bd804507c2075c0f28ef483d30f8477a41e587ba209207cc0f903b7002c5a0418f9dde0f1c0c441739d3a0f1c78740f98b160f840eb80f9043a162c07c83e103ae05cc13083d906aa063c4fa811481f30ed407c41d78b02434401041d5842246b20e9c24314cd03060a582d109b210040609210810b0b8414d829f055e02120e7d18f00610736032839e83970004021803c8393383c7a68f5d006e3de20e0c28d163d06f69b18ef283430cec19f81dc833f0cc4506411b823616cc018413f85e604be09f812e833b042c18a8f051cbe36145b18f3483330004104410d821a24aa0c9c455225d06362cf90d08313008474b41878086000499a418395fe334c58e417f80023aac0218f76810b0d1c04241799cae37dc01b8eee82ef009c0118dfc82e33bd4778816f8b52497470180371cc105b611780a482d309f40b4416ba06e15ac065416996de05ac141816882d7098c1e6824902d311cc55b41458d1218840a28263051210148ae41679e0e16a47814163a4ba3c320b0c0650426102c1cf415f88c246fa0aec0330316442c05180eb02b9041e54682c709ae2ae43638106806700cc15d81410e2500ce194818b06f20f64122803282bb092494883850555043e291810e82b30c2c33f415796361af20a7c14d076647720a2c3b524f104de3749358825b2f940968262826b132408cc06527590456036929282230f7c2e790d8821f149c7364109875e040e1ec8be5025903e61ad82ac81eb0894126844a802309f400840df80761c12042c61b0e260654953400182420002024c48109063f4a004c6ed0781000600085ab0b5e10b47cc4001a412047400480010b563d4c13e85ab0092042470a40018012000408a82d103c2) (ReplayFast.packedGroup 6 0x18400b9073251a3bea01dc07b00063bd4779808900aa3a5c2cc812b00a2319477d9073029638941168eef08ba0b147768afb1af613bc72b817924ca2dfc58287eb098616fc01d84f308223bfa02ac05500b73894777405580f6022477980031dea01547768079275a13241d58efa80ab3bcc22e807b0112000c77a80551dfe148c02f8aa70f96130c3f58efb25e221943138a8d058e19741a3937880ab000c77a83dd064a3bdc95980551df606ac9cc405589921cc41fb81e71cad014603d80891de6000c77a8e2501923bba025c23703161d72014c5990051011e2c581c2808b0d340338a8f024d00be3608ba8801300240e14029817a0302013c06f03160b0c06b81dd0e26077c19f8be506b6401c153400d801208da005c00d00131604004808d001200041f081d707ba0f7c013802f0a0a10ac0058d7b092e0f741ef8057142d002e1ee802707c2075c0048001005e10ac28280290b16002c2c383df008a0ef41dd83af008e15740348a3a808b0394014800b0366032a017c02f16de00bc072802903fa162c1de8ff3008d00be07b80290dda0f840eb8009000200a4017800b20660f7c2c38d7b037a0f440138bb507b6162c1ee805703d2014402a8eed09ca2cbc8af85a91e8205bc28d8156805f35ec1ee83df092e0f741ef8057131d00a62c080450011009e2c08009008a06c402d8027001200041f081d7005200bc02583df1af60f341ee816500ae263c16f805480b7158c5b44027801200041f081d7005e35ec1ee83df004e04c41da849707ba0f7c04140278ac6002400083e103ae35ec2c583dd0016161c1ef85650ab6016c03480270107015c4c7889f015a248a034c6bd02f62bca02dca1b125e02bc451402f81ca06b40fe8068805300bc07280090b02002c01480cb035a0112014c02f008e03942b5805b03fa00a202dc58100120f840eb812c808f03942c08009001640dc06683bb008b01dc081402f87ba0f7c24b83e103ae16040048265000235ec02b898f0cc2042c0e2802f044a045c4a5830b04e2080c4e3866f0f15009e2c0800907c2075c71b81088013002401383e103ae162c1ee800b0b0e0f7c023813b0282011407281db00b611f406683bb04c60c3c1ea8283167e15b42b383630ac21af433f8af30105016e00483e103ae0f741ef808b00b607ca045c009008e04ec1f081d7008a076c07280ab0282009c005807b005e033444f83bb04c60c3c1368285138e03744a5831f040e1cd202dc55d008e00241f081d7008a076c2b58141004e162c2c38085063a01ac02d9113125e1fac3ad808b02fa056c1a380990ad21af204ccb871dd9022e1ed83df0142045447d8473028e09141d789e4810b002c25b405b8a4a3bd2022c3dd07be00f46bd849704ca012400c805703d2263c028804500ab09ac78f40518e8a3ca2023c009004e0f840eb83dd07be00bc07c805501d603946bd804700b607e4028805780ae07ac78c4057890a12047944051807a012400c826507ba0f7c24b8d7b03d227c4464898f03761454028845509420f9450a80570e2603fc8a189a9063a047c1ec832712de0e5c09c875306ee09bc3a8818117a20f2a02bc00b00f603f40538bf3252218dc32985d301090146501809b102203fa024c26507ba0f7c24b8d7b07b63c3c24d8049131d011e1ee83df00aa039424b800907c2075c6bd803d01d603e401383db00f600bc20f8051008e115404d80ff02020abc261847309b6174c31b80d50c9e194c1ec839700ae058c3c88275010a3ec404588d714b2241c0dd832b0dea0df43e4408b87c20dfc3e78903115e3bd439f88071501021647987cf1445015e1ee83df092e35ec01e83db12de05cc1e3804880a308b404c80ff02020abc2618084808f01541ee80e500a20f7c24b800907c2075c6bd803d01d603e4013800b2216029c18e819107b2015c5f68105008e00fc2a2836915e6279450d8b871f61011e1f081d707b60f746bd858b0b0e0f7c30f913f22ba2afc023808b1f6205c40d88b69009629245e38af3170e2792045c3dd07be125c0f48a1b1192288c5018a1512de287c08781bb0a260dfc246404787c2075c1ee83df092e0f6c023405787c2075c1ee83df092e0f6c2c5858701fa136c02b8a8b0dd6187c89f915d0f421acc023c55b008e05c42159187142d015e1f083df0169015607c805700aa16fc045800907c2075c1ed85810016161c1ef807b005e170405b80a3014a05b40c582450be2136c3668545013d02de02a80570b82089c07c85bf0116107c004802707c2075c1ed83df00f6115426d847301aa0f6405b8713167e0abc116818e816f0f840eb83db0b160f742c0800b0b0e0f7c017831d013e15142ad80470ac20bb4366837b075204dc5d780cb068e195c116842b033a00f46bd80b7055e05ca04fc3e107be053c5798a471496234c451827f09520cbc54d408b80aa015c004802707c2075c2c5858107be01ec0178d7302022fb42e086550116027c8d3854515e6291c52588d3145a25d445182790952038a045c3e10b02002c1ef807b02da022c2a28af31412291c52588d3145a228c251827f01c70cbc28880e281f30f840eb8ea103b603e41f083db067a1a3493840f9845200241f081d7007a0f5c1ed858107be01542e2861f01f2043407f8105023e026c26d8a8b016b151457980b4821b)) (q (ReplayFast.packedGroup 6 0x18bc03180151ef6384c01581ae806b3d34015865e803b3e0402a8e18800f01642d880071eb23bfc29e86c2800f001c2948160800b00147044007800e007452685b10b5a1d0477e401d80b2001c00e804f281d00760008eed01da2052003c0050c26001c031801700f6005400e8461006a00046fb802b07422e44632841f009608942cc854f089500d6003801d00c616c46fb8e970056033a00ec01525bd001e319853d007200d400b80630056001c81c85ad003a507c01840398a7a1672019c1bf0061005609080151df216a401940158066005429e85de806704840198050806b14f403f40338006005429e93ec802b005402d8015000616cc020801b81da00147a5401580b200e40198467009e074c0018035009e015c2d4818d0036000c6478d1f084a097c08882111f7a0ff4109851b215e0054260405780364b3201cc5b1038a013c2d480571e0d006e00d80390b66006e062801b00b2031402840598b62015e10282970075001614b8069000a00ee2d9804e803b463c0888c891c463e4a00ac673016500160018069007601a402b800300de3dac0398d0b1e7600540028f5b0a923dcc15a805903f240d4886801d05aa45b463e405980d2000c0028f5b0a923dcc0398d0b002a0ad40378f6b1e76015c0fa82d51642007406c4005800601a4037807300ae0714020862b1a163dac091801d18fa000c7b58d0b038a010400283e10436458c42380bf00b2107c109851b0e2101ce034800507c208da037c069283e0012034c23500b7000c0908ef080af38542d480031c190156244864a80a3000c778402380461664108907d085d008e2cc907d041a008a025c59901e9012602b84b4805303a4014400d801a073a023ca8d19460c8401083e1020e08dc018403f811e31aa01dc5b31d5500e637980408067000475340278b660082011d1850b89006e001816680171e6c413400980de062c005801b167e009c01c80330012186c0ba855d04ae03cc01183af01a5008e01c801b00122cfc037818b006605d400580270c36095c07982150aba008c010812904c61fb201cc02700362cfc005818b00de00e42ae85610c3606dc1e8838d0012034c0794039804e002c41f83830185009e29d806f031605d401981d9004d00ce00d8b3f0e2600240d481a501e60f5c0a14027907e0d64037818b0046002c0dc80270072002401f805324f5009e41f835f06b201bc0c581750036442c59f80230016009c1ec82d3052a0dec239856b03dd009e10a80e08037002c00d83cd004e20fc1af80c2804f062c00582150046008420b851b0ac2186c1a3803308aa006c1d7855d013a034402d8ef326c6009a019c01b0ac2186c1d7855d00de062c06980328037002c0c5806f15b20e141b2813d03b2062c037801b00160854011802115b20d1c1c28365039600ec22a8ef3037a009c28d81750ada11cc11e814d09b62bc201dc01b031601bc019c009226d009e22290651dda475c77a401b80de006c1c580270346067c1ec87630381009e0c581a9001a002c30d81510251006e00680230016062c389804b004e2e2c3c683d707a609242cd80bb06ca006a013c00b031601bc06d838502a20d92011c18b00de009c0198175034e008c5f282c90e2644640d04023806620fc0c5802700de05d40d3800d0016068c0948359037e0854073907307b20b240114033882e009c2b0855d0c3600cc88586fb03be45dc2ba82368067158430d855d0ab614ec20b8027001a000410a800b031601bc121823f06ca0f3c8038073159a3bcc89a8b8b09860abc1688efb1dea01a477b402780de062c01380a31706090c0ec805308e5009e20b802703b211cc8d7800927c5009e02a800901e5006e0d4861a80170854005801b004e062c037803b0092014415782bb057e0b1c20b8ef3008e0de40198ead1eba3de47bf83d918fe132402a81ff07310146029801b001601447794049818a1c3c779403b83b2002c00d8027031601bc20b8ef3008e0ca41bc8ead1ef63d747bc804300a200647c182af05760b1c1ec8f7f00aa421426481928047136c880400b808e002c0118713031601bc194837905520cd41ec400b808e10e4011910100aa11541eb83d10986016c00d8027031601bc149885b00160af401d80850a3611cc12280e7037a16e40244023831601bc15d82bf008e0de41ec805500fa03ec21c808300de062c0ba81d9034a01bc0c580232269020e0ec843900fa158430d82a10ab603ec0c5806f08e600cc098913480fb08546b982c703b2136a034d1c31dfd016e0e8882480ab062c037805480a301bc0c5804706f20ca41548713066a0f64028805581460a34885405180de031402391010e26136c154833503a211cc019814302aa1e6a01dc2a90e260cd4013806f024a050c0ae8023806611ca00dc027033600c2007c03b00b612ac007818900363bdc0118efb00a235ec976834b18c90146230801509224e2420c84dd083e21245cc84c3055e0a649cc402380363bdc23084ab001e062403d92b3002a132489283f309ba1f5c91c93890e52319458a8d7a803712ac0078189002a01ec23c8d7b00c201a477d820f0036008c63283811bed003e095803b18ca003c02a8eef00a2118477b84791af6018400d820f1df601a603e939880ab123c35c405180a209f46bd40518256319457d822d0036) (q (ReplayFast.packedGroup 5 0x141a5838f0b56004c00a82811a2500566cb843b00ea47b2009c00b001e000405c800d006e061c002834b071e009403393370026011470d401381be2c1c7c1400f800600340058ef5002a3bcc007834b19ea319400482810026395c9de8d7a802b000c77a800b001e014c67a400d823a0014777400b904a2a92002c003004e002c06280051c4a33ea002c005018a003c552400b8016002418e800b0066031400680531de50036001800b037e00f401980c51af6003479985a91c4a3c6a006c597099a118c8d28097007d002e2d9821f001203140148efb0306005477f800b02a6014c0064015802a002e712800a802b01c4063804d0b4a01dc0f1821f001218a43748e25002e217400a80952269005e062836f1de6130c00b804922f6001200bc6290dd2005401481830986031401680c71df601340d9801b0ac6156c35b83470ff6021c3f880d10d02005c15784d11dd9006e00181b30c521ba400a80c5005a00a477d867f169e0b543fd83b50d021adc2ae80d1002e0abc322884b109a40fc82c87ad01e20a6c7824017963a12745c540158a020562006c00306d215145798eed1cae3bdc1a6802e800f005c00a8007001a2c442d58f9b058e00242d581e12732344c14c84c300bd005e00a8007001a002428b937f08d2132402f85b1023205fa00ac007001a000c00480170042005200bc0090586142c00ac20519ea003c7784007800600540038ef4802b000c904400d800600349dc800d27220034171801500d6005c000801b1ec63acc2d8804300323dc47cd86851f2e328c1638a8d075a0d9c1c4879d2731006e2d58017801a0b8c03580151df23bbc2d48ef1001e33d41408d7b14e2169c8328efd260a07c46328e491bed005600682e3000a031477c8ef3099a0522006c003000f075401040058006031477a4003800600149078883072201a2002c1210006001c02c85a91e0e42bc02740038242001c10280070076011c29e801d234618cc17e82f1002e00c41ca83d923d61a3c00a801b0006086c0f6857f0045000e01883950056001c29e8003001a0c7400280a8802b14f4178801700620e5400a8597012200d200ec53d05e20bf400b8031072a2e22006c00d0c8d006e29e82f1002e00c41ca80150036086c00e4035803607b48d180230aba1a5a015c0150006187c21b85ca80470344069806d0979007634780150126000c21b401b8c3e10ba00bc0150006463c10882c50d1e008c8aa8ac9086d001e02d8113000614f400d40058b62081402c80050e82184a002c007023618bc02c8063002e001429e802b002e018c003862f0b5a0072002c015000a00d47a8402b800e) (ReplayFast.packedGroup 3 0x6009c00785ab000a02c4006800b001e00042d580051d6600649cc807b000e32140088d9d00c20022008c0011d66502423c841f1f1e02040af40098006007c00085ab1d6600647c383dd04e608c404085cf041e08aa003c00303323e6c7c3805d195e48e40088e731c2a137429393a8800b003c2d5800d000a00240038f7c8013003c000800d00160d2c05c8009271a061c0098c7f09d6322a009c001003e004c0998eac802716ac7be801f030e01e40328119026a073416b84c30a4603ba004c00f0b563d4c007800100260c7400484688027002c00780010172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36864 : (runProg 6 (evenMask 217) (s36864,get4 s36864 0) p36864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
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
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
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
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h66 h67 h73 h74 h85 h111 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s36864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,(R Z7791 u119 119),(R u1 Z3 1)⟩,⟨Z1003,Z4590,Z1003,Z1003⟩,⟨(R Z1763 u66 66),Z6593,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u51 Z2794 51),Z7325,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z263,Z3885,Z263,Z263⟩,⟨Z1224,Z4907,Z1224,Z1224⟩,⟨Z1990,(R (R Z6822 u21 21) u85 85),Z1990,Z1990⟩,⟨Z3052,(R Z7440 u119 119),Z3052,Z3052⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4178,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1400,Z5004,Z1400,Z1400⟩,⟨(R u111 Z2234 111),Z6968,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3321,Z7578,Z3321,Z3321⟩⟩,⟨⟨(R Z692 u10 10),Z4376,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1535 32),Z5356,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2509 113),Z7098,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,(R (R Z7665 u21 21) u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R Z7843 u119 119),(R u1 Z92 1)⟩,⟨Z1029,Z4642,Z1029,Z1029⟩,⟨Z1819,Z6735,Z1819,Z1819⟩,⟨(R u113 Z2921 113),Z7346,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z294 u66 66),Z4026,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1281,Z4931,Z1281,Z1281⟩,⟨(R u48 Z2041 48),Z6847,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7498,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z536 u9 9),Z4222,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1419 32),Z5046,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2304,Z6990,Z2304,Z2304⟩,⟨Z3353,Z7602,Z3353,Z3353⟩⟩,⟨⟨(R Z749 u47 47),Z4426,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u32 Z1577 32),Z5410,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2556 113),(R (R Z7116 u21 21) u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3551,(R (R Z7687 u21 21) u85 85),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z161,Z3831,Z161,Z161⟩,⟨Z1139,Z4686,Z1139,Z1139⟩,⟨(R Z1893 u33 33),Z6769,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7393 u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z330,Z4080,Z330,Z330⟩,⟨Z1340,Z4947,Z1340,Z1340⟩,⟨(R Z2135 u73 73),Z6891,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3163,(R Z7518 u119 119),Z3163,Z3163⟩⟩,⟨⟨(R u74 Z605 74),Z4274,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1457 96),Z5176,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2340,Z7055,Z2340,Z2340⟩,⟨Z3425,(R Z7629 u119 119),Z3425,Z3425⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4478,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1624,(R Z6155 u119 119),Z1624,Z1624⟩,⟨(R u116 Z2674 116),Z7140,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3595,(R Z7714 u119 119),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u85 85),Z4733,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1943,Z6804,Z1943,Z1943⟩,⟨Z2999,(R Z7419 u119 119),Z2999,Z2999⟩⟩,⟨⟨Z377,Z4134,Z377,Z377⟩,⟨Z1374,Z4976,Z1374,Z1374⟩,⟨Z2193,Z6948,Z2193,Z2193⟩,⟨(R Z3234 u47 47),Z7551,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z647,Z4322,Z647,Z647⟩,⟨Z1511,Z5241,Z1511,Z1511⟩,⟨(R u112 (R u111 Z2431 111) 112),Z7079,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3451,(R (R Z7647 u21 21) u85 85),Z3451,Z3451⟩⟩,⟨⟨Z936,Z4530,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6463 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7170,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3654,Z7753,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3704,(R Z7799 u119 119),(R u65 Z29 65)⟩,⟨(R Z1015 u52 52),Z4604,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u51 Z1773 51),Z6717,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u51 Z2804 51),(R (R Z7332 u21 21) u85 85),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z270,Z3978,Z270,Z270⟩,⟨(R u96 Z1236 96),Z4916,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1999 u47 47),(R (R Z6827 u21 21) u85 85),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u116 Z3080 116),Z7451,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4186,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1404,Z5016,Z1404,Z1404⟩,⟨(R u48 Z2247 48),(R (R Z6972 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3325,Z7586,Z3325,Z3325⟩⟩,⟨⟨(R Z697 u10 10),Z4386,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1549 96),Z5362,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2517 113),(R Z7103 u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3506,(R (R Z7670 u21 21) u85 85),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u116 Z1035 116),Z4652,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1833,Z6739,Z1833,Z1833⟩,⟨(R u113 Z2930 113),Z7354,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z299 u66 66),Z4044,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1304 u73 73),Z4935,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u48 Z2050 48),Z6854,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3135,(R (R Z7502 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z557,Z4230,Z557,Z557⟩,⟨(R u32 Z1426 32),Z5057,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2315,(R Z6997 u119 119),Z2315,Z2315⟩,⟨Z3375,(R Z7608 u119 119),Z3375,Z3375⟩⟩,⟨⟨(R u111 Z765 111),Z4440,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u32 Z1581 32),Z5745,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7123,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3559,Z7692,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z165,Z3847,Z165,Z165⟩,⟨(R Z1143 u85 85),Z4698,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1899,Z6778,Z1899,Z1899⟩,⟨Z2982,Z7401,Z2982,Z2982⟩⟩,⟨⟨Z346,Z4092,Z346,Z346⟩,⟨(R u74 Z1347 74),Z4951,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2144,(R (R Z6920 u21 21) u85 85),Z2144,Z2144⟩,⟨Z3182,Z7530,Z3182,Z3182⟩⟩,⟨⟨Z628,Z4282,Z628,Z628⟩,⟨Z1472,Z5196,Z1472,Z1472⟩,⟨(R u48 Z2350 48),Z7059,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3432,(R (R Z7633 u21 21) u85 85),Z3432,Z3432⟩⟩,⟨⟨Z895,Z4486,Z895,Z895⟩,⟨(R u32 Z1639 32),(R (R Z6353 u21 21) u85 85),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7147,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,⟨Z3616,(R Z7727 u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3872,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1199 u119 119),Z4743,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1950,Z6808,Z1950,Z1950⟩,⟨Z3009,(R (R Z7424 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z385,Z4144,Z385,Z385⟩,⟨Z1379,Z4983,Z1379,Z1379⟩,⟨Z2209,Z6952,Z2209,Z2209⟩,⟨Z3250,Z7564,Z3250,Z3250⟩⟩,⟨⟨Z654,Z4334,Z654,Z654⟩,⟨(R Z1517 u85 85),Z5327,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 (R u111 Z2435 111) 112),Z7084,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3456,(R (R Z7651 u21 21) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u51 Z954 51),Z4542,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1727,(R (R Z6475 u21 21) u85 85),Z1727,Z1727⟩,⟨Z2774,Z7305,Z2774,Z2774⟩,⟨Z3665,Z7768,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3716,(R Z7812 u119 119),(R u1 Z38 1)⟩,⟨(R u116 Z1019 116),Z4616,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u51 Z1785 51),Z6721,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨Z2840,(R (R Z7336 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z277,Z3990,Z277,Z277⟩,⟨(R u96 Z1244 96),Z4923,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2016,Z6837,Z2016,Z2016⟩,⟨Z3105,Z7460,Z3105,Z3105⟩⟩,⟨⟨Z522,Z4202,Z522,Z522⟩,⟨Z1408,Z5029,Z1408,Z1408⟩,⟨(R u48 Z2254 48),(R (R Z6977 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3331,Z7590,Z3331,Z3331⟩⟩,⟨⟨(R u74 Z714 74),Z4394,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1559 96),Z5367,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R u113 Z2521 113) u115 115),(R (R Z7107 u21 21) u85 85),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3515,(R (R Z7679 u21 21) u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z147,Z3816,Z147,Z147⟩,⟨Z1114,Z4662,Z1114,Z1114⟩,⟨Z1848,(R Z6744 u119 119),Z1848,Z1848⟩,⟨(R u113 Z2937 113),Z7365,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z310,Z4054,Z310,Z310⟩,⟨Z1309,Z4939,Z1309,Z1309⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6875,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3151,(R (R Z7507 u21 21) u85 85),Z3151,Z3151⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4238,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1440 96),Z5070,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u111 Z2332 111),Z7008,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3384,Z7613,Z3384,Z3384⟩⟩,⟨⟨(R u111 Z769 111),Z4452,(R u111 Z769 111),(R u111 Z769 111)⟩,⟨(R u96 Z1601 96),(R (R Z5981 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7129,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3564,Z7697,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z186,Z3859,Z186,Z186⟩,⟨Z1148,Z4714,Z1148,Z1148⟩,⟨Z1922,(R Z6789 u119 119),Z1922,Z1922⟩,⟨Z2990,(R Z7407 u119 119),Z2990,Z2990⟩⟩,⟨⟨(R Z351 u67 67),Z4102,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u74 Z1353 74),Z4966,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2162 u10 10),(R (R Z6934 u21 21) u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3193,Z7536,Z3193,Z3193⟩⟩,⟨⟨Z638,Z4294,Z638,Z638⟩,⟨Z1489,Z5200,Z1489,Z1489⟩,⟨(R u48 Z2360 48),Z7066,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3437,(R (R Z7638 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨Z920,Z4498,Z920,Z920⟩,⟨(R u96 Z1645 96),Z6419,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2724 113),Z7153,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3620,Z7734,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1206 32),Z4751,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1969,(R Z6814 u119 119),Z1969,Z1969⟩,⟨Z3032,(R (R Z7429 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4158,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1388,Z4994,Z1388,Z1388⟩,⟨(R u111 Z2226 111),Z6957,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7569 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z664,Z4346,Z664,Z664⟩,⟨(R u32 Z1521 32),Z5337,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2461 48),Z7088,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3464,(R (R (R Z7656 u21 21) u85 85) u119 119),Z3464,Z3464⟩⟩,⟨⟨(R Z984 u115 115),Z4560,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6485 u21 21) u85 85),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2781,Z7312,Z2781,Z2781⟩,⟨Z3671,Z7774,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3735,Z7816,(R u1 Z45 1)⟩,⟨(R u116 Z1024 116),Z4630,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6728,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R Z2865 u52 52),(R (R Z7341 u21 21) u85 85),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z287,Z4010,Z287,Z287⟩,⟨Z1255,Z4927,Z1255,Z1255⟩,⟨(R u48 Z2032 48),Z6841,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3121,Z7491,Z3121,Z3121⟩⟩,⟨⟨Z532,Z4214,Z532,Z532⟩,⟨Z1412,Z5035,Z1412,Z1412⟩,⟨Z2266,(R (R Z6981 u21 21) u85 85),Z2266,Z2266⟩,⟨Z3339,Z7597,Z3339,Z3339⟩⟩,⟨⟨Z741,Z4410,Z741,Z741⟩,⟨(R u32 Z1573 32),Z5394,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z7111 u21 21) u85 85),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3533,(R (R (R Z7683 u21 21) u85 85) u119 119),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z154,Z3827,Z154,Z154⟩,⟨Z1133,Z4674,Z1133,Z1133⟩,⟨Z1871,Z6765,Z1871,Z1871⟩,⟨Z2958,Z7375,Z2958,Z2958⟩⟩,⟨⟨Z325,Z4066,Z325,Z325⟩,⟨(R Z1333 u10 10),Z4943,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2112,Z6883,Z2112,Z2112⟩,⟨Z3155,(R (R Z7511 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨(R Z591 u10 10),Z4250,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1450 96),Z5078,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u111 Z2336 111),Z7029,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3397,(R Z7623 u119 119),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4466,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),Z6119,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u116 Z2670 116),Z7135,(R u116 Z2670 116),(R u116 Z2670 116)⟩,⟨Z3578,Z7703,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3864,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1172 u21 21),Z4724,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1929,Z6797,Z1929,Z1929⟩,⟨Z2995,Z7413,Z2995,Z2995⟩⟩,⟨⟨Z359,Z4118,Z359,Z359⟩,⟨Z1363,Z4971,Z1363,Z1363⟩,⟨(R u74 Z2182 74),(R Z6942 u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z7542 u119 119),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z642,Z4306,Z642,Z642⟩,⟨Z1502,Z5205,Z1502,Z1502⟩,⟨(R u48 Z2364 48),Z7071,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3445,(R (R Z7642 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨(R Z930 u66 66),Z4514,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z6455 u21 21) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2750,Z7164,Z2750,Z2750⟩,⟨Z3637,(R Z7744 u119 119),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3881,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1216 32),Z4900,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1975 u110 110),(R (R Z6818 u21 21) u85 85),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3047 u115 115),(R (R Z7433 u21 21) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u74 Z498 74),Z4168,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1395,Z4999,Z1395,Z1395⟩,⟨Z2230,Z6961,Z2230,Z2230⟩,⟨Z3317,(R (R (R Z7574 u21 21) u85 85) u119 119),Z3317,Z3317⟩⟩,⟨⟨(R Z669 u73 73),Z4362,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1531 32),Z5345,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2469 48),Z7093,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3489,(R (R Z7660 u21 21) u85 85),Z3489,Z3489⟩⟩,⟨⟨Z989,Z4582,Z989,Z989⟩,⟨Z1752,Z6561,Z1752,Z1752⟩,⟨Z2785,Z7321,Z2785,Z2785⟩,⟨Z3679,Z7781,Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3699,(R Z7792 u119 119),(R u1 Z4 1)⟩,⟨(R Z1012 u52 52),Z4592,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1765,Z6705,Z1765,Z1765⟩,⟨Z2795,(R Z7328 u119 119),Z2795,Z2795⟩⟩,⟨⟨Z267,Z3886,Z267,Z267⟩,⟨(R u96 Z1229 96),Z4910,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1993,(R (R Z6824 u21 21) u85 85),Z1993,Z1993⟩,⟨(R Z3074 u52 52),Z7442,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4180,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1401,Z5006,Z1401,Z1401⟩,⟨Z2235,Z6969,Z2235,Z2235⟩,⟨Z3322,Z7579,Z3322,Z3322⟩⟩,⟨⟨(R Z693 u10 10),Z4378,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1546 96),Z5357,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2510 113),Z7099,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,(R (R Z7666 u21 21) u85 85),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3760,(R Z7844 u119 119),(R u1 Z99 1)⟩,⟨(R u116 Z1030 116),Z4644,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1820,(R (R Z6736 u21 21) u85 85),Z1820,Z1820⟩,⟨(R u113 Z2924 113),(R Z7349 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z295 u66 66),Z4032,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1284,Z4932,Z1284,Z1284⟩,⟨(R u48 Z2044 48),Z6851,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7499,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z538 u9 9),Z4224,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1420 32),Z5049,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2312,Z6992,Z2312,Z2312⟩,⟨Z3355,Z7603,Z3355,Z3355⟩⟩,⟨⟨Z761,Z4430,Z761,Z761⟩,⟨(R u32 Z1578 32),Z5416,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2557 113),(R (R Z7117 u21 21) u85 85),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3553,Z7688,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z162,Z3832,Z162,Z162⟩,⟨Z1140,Z4688,Z1140,Z1140⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6775 u119 119),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7395,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z334,Z4082,Z334,Z334⟩,⟨(R u74 Z1341 74),Z4948,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2136,Z6896,Z2136,Z2136⟩,⟨Z3164,Z7520,Z3164,Z3164⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4276,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 Z1458 96),Z5193,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2341,(R (R Z7056 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3427,Z7630,Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4480,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1630 32),Z6159,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7141 u119 119),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,⟨Z3613,Z7716,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3869,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4734,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1945,Z6805,Z1945,Z1945⟩,⟨Z3005,Z7421,Z3005,Z3005⟩⟩,⟨⟨Z379,Z4136,Z379,Z379⟩,⟨Z1375,Z4978,Z1375,Z1375⟩,⟨Z2203,Z6949,Z2203,Z2203⟩,⟨(R Z3235 u47 47),Z7560,(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨Z648,Z4326,Z648,Z648⟩,⟨(R Z1513 u85 85),Z5252,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 (R u111 Z2432 111) 112),Z7080,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3452,(R (R (R Z7648 u21 21) u85 85) u119 119),Z3452,Z3452⟩⟩,⟨⟨Z941,Z4534,Z941,Z941⟩,⟨Z1712,(R (R Z6465 u21 21) u85 85),Z1712,Z1712⟩,⟨(R Z2758 u53 53),Z7294,(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3660,(R Z7763 u119 119),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3706,Z7801,(R u65 Z30 65)⟩,⟨Z1016,Z4606,Z1016,Z1016⟩,⟨(R u51 Z1775 51),Z6718,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u51 Z2805 51),(R (R Z7333 u21 21) u85 85),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z272,Z3980,Z272,Z272⟩,⟨(R u96 Z1238 96),Z4919,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2001 u47 47),(R (R Z6828 u21 21) u85 85),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u116 Z3087 116),Z7452,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z512,Z4190,Z512,Z512⟩,⟨Z1405,Z5018,Z1405,Z1405⟩,⟨(R u48 Z2248 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3326,Z7587,Z3326,Z3326⟩⟩,⟨⟨(R u74 Z702 74),Z4388,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1556 96),Z5364,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2518 113),Z7104,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3508,(R (R Z7671 u21 21) u85 85),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3787,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1036,Z4654,Z1036,Z1036⟩,⟨Z1840,Z6740,Z1840,Z1840⟩,⟨(R u113 Z2933 113),(R Z7358 u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,Z4046,Z300,Z300⟩,⟨(R Z1305 u73 73),Z4936,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨Z2083,Z6855,Z2083,Z2083⟩,⟨Z3138,(R (R Z7503 u21 21) u85 85),Z3138,Z3138⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4232,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z5058,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2316 u47 47),Z6999,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3378,Z7609,Z3378,Z3378⟩⟩,⟨⟨(R u111 Z766 111),Z4442,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u32 Z1582 32),Z5746,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7124 u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3560,(R Z7693 u119 119),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z167,Z3848,Z167,Z167⟩,⟨(R Z1144 u85 85),Z4700,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1901,Z6780,Z1901,Z1901⟩,⟨Z2984,Z7402,Z2984,Z2984⟩⟩,⟨⟨(R Z347 u67 67),Z4094,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u74 Z1349 74),Z4952,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2158 u10 10),Z6922,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3184,Z7531,Z3184,Z3184⟩⟩,⟨⟨Z632,Z4284,Z632,Z632⟩,⟨Z1478,Z5197,Z1478,Z1478⟩,⟨(R u48 Z2351 48),Z7060,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3433,(R (R Z7634 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4490,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1642 32),(R (R Z6401 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7148 u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3617,(R Z7728 u119 119),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3873,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4744,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1956,Z6809,Z1956,Z1956⟩,⟨(R u51 Z3017 51),(R (R Z7425 u21 21) u85 85),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z391,Z4150,Z391,Z391⟩,⟨Z1380,Z4985,Z1380,Z1380⟩,⟨(R Z2210 u47 47),Z6954,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u111 Z3253 111),Z7566,(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩,⟨⟨Z658,Z4336,Z658,Z658⟩,⟨(R Z1518 u85 85),Z5328,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 (R u111 Z2436 111) 112),Z7085,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3460,(R (R Z7652 u21 21) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R Z957 u17 17),Z4546,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1730,(R (R (R Z6477 u21 21) u85 85) u119 119),Z1730,Z1730⟩,⟨Z2775,Z7307,Z2775,Z2775⟩,⟨Z3666,Z7769,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3719,(R Z7813 u119 119),(R u1 Z39 1)⟩,⟨Z1021,Z4618,Z1021,Z1021⟩,⟨(R Z1787 u33 33),Z6722,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2861 u52 52),(R (R Z7338 u21 21) u85 85),(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨Z281,Z3994,Z281,Z281⟩,⟨(R u96 Z1245 96),Z4924,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u111 Z2018 111),Z6838,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z3108,(R Z7470 u119 119),Z3108,Z3108⟩⟩,⟨⟨Z529,Z4206,Z529,Z529⟩,⟨Z1409,Z5030,Z1409,Z1409⟩,⟨(R u48 Z2255 48),(R (R (R Z6978 u21 21) u85 85) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3333,(R Z7593 u119 119),Z3333,Z3333⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4398,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u96 Z1560 96),Z5368,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z7108 u21 21) u85 85),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3527,(R (R Z7680 u21 21) u85 85),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z151,Z3817,Z151,Z151⟩,⟨(R Z1116 u21 21),Z4666,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u116 Z1854 116),Z6745,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2939 113),(R Z7366 u119 119),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z320,Z4056,Z320,Z320⟩,⟨Z1312,Z4940,Z1312,Z1312⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6876,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3152,(R (R (R Z7508 u21 21) u85 85) u119 119),Z3152,Z3152⟩⟩,⟨⟨Z565,Z4242,Z565,Z565⟩,⟨(R u96 Z1444 96),Z5071,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u111 Z2333 111),(R Z7012 u119 119),(R u111 Z2333 111),(R u111 Z2333 111)⟩,⟨Z3385,(R Z7614 u119 119),Z3385,Z3385⟩⟩,⟨⟨(R u111 Z770 111),Z4454,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u96 Z1602 96),Z6043,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R u51 Z2600 51) u52 52),Z7132,(R (R u51 Z2600 51) u52 52),(R (R u51 Z2600 51) u52 52)⟩,⟨Z3566,Z7698,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z187,Z3860,Z187,Z187⟩,⟨Z1158,Z4716,Z1158,Z1158⟩,⟨Z1923,Z6793,Z1923,Z1923⟩,⟨Z2991,Z7409,Z2991,Z2991⟩⟩,⟨⟨(R Z352 u67 67),Z4104,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1355,Z4967,Z1355,Z1355⟩,⟨Z2170,Z6935,Z2170,Z2170⟩,⟨(R (R Z3205 u110 110) u128 128),Z7537,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R Z639 u9 9),Z4296,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R Z1490 u21 21),Z5201,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2361 48),Z7068,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3439,(R (R (R Z7639 u21 21) u85 85) u119 119),Z3439,Z3439⟩⟩,⟨⟨Z922,Z4502,Z922,Z922⟩,⟨(R u96 Z1648 96),(R (R Z6449 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2734,(R Z7154 u119 119),Z2734,Z2734⟩,⟨Z3632,(R Z7737 u119 119),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3877,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1210 32),Z4768,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6815,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3035,(R (R (R Z7430 u21 21) u85 85) u119 119),Z3035,Z3035⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4160,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1389,Z4995,Z1389,Z1389⟩,⟨(R u111 Z2227 111),Z6958,(R u111 Z2227 111),(R u111 Z2227 111)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7570 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z665 u73 73),Z4348,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1522 32),Z5340,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2463 48),Z7090,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3465,(R (R Z7657 u21 21) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4564,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6487 u21 21) u85 85),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2782,(R Z7316 u119 119),Z2782,Z2782⟩,⟨Z3672,Z7775,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3737,Z7817,(R u1 Z89 1)⟩,⟨(R u116 Z1025 116),Z4632,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6732,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R Z2866 u52 52),(R (R Z7342 u21 21) u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z288,Z4014,Z288,Z288⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4928,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),(R Z6844 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7492,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z533 u9 9),Z4216,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1413,Z5036,Z1413,Z1413⟩,⟨Z2295,Z6982,Z2295,Z2295⟩,⟨Z3341,Z7598,Z3341,Z3341⟩⟩,⟨⟨(R Z746 u47 47),Z4414,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u32 Z1574 32),Z5397,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2553 113),(R (R Z7113 u21 21) u85 85),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3534,(R (R (R Z7684 u21 21) u85 85) u119 119),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z158,Z3828,Z158,Z158⟩,⟨Z1134,Z4676,Z1134,Z1134⟩,⟨Z1873,Z6766,Z1873,Z1873⟩,⟨Z2959,Z7381,Z2959,Z2959⟩⟩,⟨⟨Z326,Z4070,Z326,Z326⟩,⟨(R u74 Z1336 74),Z4944,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2131 u73 73),Z6887,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3156,Z7513,Z3156,Z3156⟩⟩,⟨⟨(R u74 Z593 74),Z4258,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1451 96),Z5080,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u111 Z2337 111),(R Z7031 u119 119),(R u111 Z2337 111),(R u111 Z2337 111)⟩,⟨Z3399,Z7624,Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4470,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),(R (R Z6121 u21 21) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u116 Z2671 116),Z7136,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3579,Z7707,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3865,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1174 u21 21),Z4726,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z1930,Z6799,Z1930,Z1930⟩,⟨Z2996,Z7414,Z2996,Z2996⟩⟩,⟨⟨Z360,Z4122,Z360,Z360⟩,⟨Z1368,Z4972,Z1368,Z1368⟩,⟨(R (R Z2183 u108 108) u110 110),Z6944,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3211,Z7543,Z3211,Z3211⟩⟩,⟨⟨(R Z643 u9 9),Z4310,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1504,Z5206,Z1504,Z1504⟩,⟨(R u112 (R u111 Z2428 111) 112),Z7073,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3446,(R (R Z7643 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨(R Z932 u66 66),Z4518,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6457 u21 21) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2754,Z7165,Z2754,Z2754⟩,⟨Z3639,Z7745,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z247,Z3882,Z247,Z247⟩,⟨(R u32 Z1218 32),Z4902,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z6819 u21 21) u85 85),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R Z3049 u115 115),Z7434,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 Z501 74),Z4172,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1396,Z5000,Z1396,Z1396⟩,⟨Z2231,Z6962,Z2231,Z2231⟩,⟨Z3318,(R (R Z7575 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R Z670 u73 73),Z4366,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1532 32),Z5346,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R (R Z7095 u21 21) u85 85),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,⟨Z3491,(R (R Z7662 u21 21) u85 85),Z3491,Z3491⟩⟩,⟨⟨Z990,Z4584,Z990,Z990⟩,⟨(R Z1760 u66 66),Z6569,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2786,Z7322,Z2786,Z2786⟩,⟨Z3680,(R Z7787 u119 119),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3701,Z7794,(R u1 Z8 1)⟩,⟨(R Z1013 u52 52),Z4600,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1770,Z6707,Z1770,Z1770⟩,⟨Z2796,Z7329,Z2796,Z2796⟩⟩,⟨⟨Z268,Z3974,Z268,Z268⟩,⟨(R u96 Z1232 96),Z4911,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1996,(R (R (R Z6825 u21 21) u85 85) u119 119),Z1996,Z1996⟩,⟨Z3075,Z7445,Z3075,Z3075⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4182,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1402,Z5013,Z1402,Z1402⟩,⟨(R Z2239 u108 108),Z6970,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3323,Z7581,Z3323,Z3323⟩⟩,⟨⟨(R Z694 u10 10),Z4382,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1547 96),Z5358,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2515 113),Z7100,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,(R (R Z7668 u21 21) u85 85),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,(R Z7850 u119 119),(R u1 Z100 1)⟩,⟨(R u116 Z1031 116),Z4646,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1822,Z6737,Z1822,Z1822⟩,⟨(R u113 Z2927 113),Z7351,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z296 u66 66),Z4034,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1287,Z4933,Z1287,Z1287⟩,⟨(R u48 Z2045 48),(R Z6852 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3132,Z7500,Z3132,Z3132⟩⟩,⟨⟨Z544,Z4226,Z544,Z544⟩,⟨(R u32 Z1424 32),Z5050,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2313,Z6993,Z2313,Z2313⟩,⟨Z3359,Z7604,Z3359,Z3359⟩⟩,⟨⟨(R u111 Z763 111),Z4434,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u32 Z1579 32),Z5592,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2558 113),Z7119,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3555,Z7689,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z163,Z3842,Z163,Z163⟩,⟨Z1141,Z4690,Z1141,Z1141⟩,⟨(R (R Z1896 u33 33) u53 53),Z6776,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7397,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z336,Z4086,Z336,Z336⟩,⟨Z1342,Z4949,Z1342,Z1342⟩,⟨Z2138,(R Z6897 u119 119),Z2138,Z2138⟩,⟨Z3179,Z7523,Z3179,Z3179⟩⟩,⟨⟨Z618,Z4278,Z618,Z618⟩,⟨Z1463,Z5194,Z1463,Z1463⟩,⟨(R Z2346 u110 110),Z7057,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3428,Z7631,Z3428,Z3428⟩⟩,⟨⟨Z883,Z4482,Z883,Z883⟩,⟨(R u32 Z1632 32),(R (R Z6245 u21 21) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7143,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,⟨Z3614,Z7717,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3870,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4737,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1946,(R (R Z6806 u21 21) u85 85),Z1946,Z1946⟩,⟨Z3006,Z7422,Z3006,Z3006⟩⟩,⟨⟨Z380,Z4138,Z380,Z380⟩,⟨Z1376,Z4979,Z1376,Z1376⟩,⟨Z2204,Z6950,Z2204,Z2204⟩,⟨(R Z3236 u47 47),(R Z7561 u119 119),(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨Z652,Z4330,Z652,Z652⟩,⟨(R Z1514 u85 85),Z5263,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 (R u111 Z2433 111) 112),Z7082,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3454,(R (R Z7649 u21 21) u85 85),Z3454,Z3454⟩⟩,⟨⟨(R u51 Z943 51),Z4536,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1723,(R (R Z6467 u21 21) u85 85),Z1723,Z1723⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7295 u21 21) u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3661,(R Z7764 u119 119),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3708,Z7802,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1017,Z4610,Z1017,Z1017⟩,⟨(R u51 Z1782 51),(R (R Z6719 u21 21) u85 85),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u51 Z2806 51),(R (R Z7334 u21 21) u85 85),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z275,Z3982,Z275,Z275⟩,⟨(R u96 Z1241 96),Z4921,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2002 u47 47),Z6829,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u116 Z3093 116),Z7453,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z518,Z4194,Z518,Z518⟩,⟨Z1406,Z5019,Z1406,Z1406⟩,⟨(R u48 Z2249 48),(R (R Z6974 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3327,Z7588,Z3327,Z3327⟩⟩,⟨⟨(R u74 Z703 74),Z4390,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1557 96),Z5365,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u113 Z2519 113),Z7105,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3510,(R (R Z7672 u21 21) u85 85),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,Z4656,Z1095,Z1095⟩,⟨(R Z1843 u52 52),Z6741,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2934 113),Z7360,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z308,Z4050,Z308,Z308⟩,⟨(R Z1306 u73 73),Z4937,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨Z2084,(R Z6859 u119 119),Z2084,Z2084⟩,⟨Z3140,(R (R Z7504 u21 21) u85 85),Z3140,Z3140⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4234,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z5060,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2318 u47 47),Z7001,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3380,Z7610,Z3380,Z3380⟩⟩,⟨⟨Z767,Z4446,Z767,Z767⟩,⟨(R u96 Z1599 96),Z5777,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7126,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3561,Z7695,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z184,Z3849,Z184,Z184⟩,⟨(R Z1145 u85 85),Z4702,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1918,(R (R Z6781 u21 21) u85 85),Z1918,Z1918⟩,⟨Z2985,Z7403,Z2985,Z2985⟩⟩,⟨⟨(R Z348 u67 67),Z4098,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u74 Z1350 74),Z4958,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2159 u10 10),Z6932,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3189,Z7534,Z3189,Z3189⟩⟩,⟨⟨Z633,Z4286,Z633,Z633⟩,⟨Z1485,Z5198,Z1485,Z1485⟩,⟨(R u48 Z2352 48),Z7063,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3434,(R (R Z7635 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4492,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z6413,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2712 113),Z7149,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3618,(R Z7729 u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1201,Z4745,Z1201,Z1201⟩,⟨Z1957,Z6811,Z1957,Z1957⟩,⟨Z3018,(R (R Z7426 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨(R Z400 u80 80),Z4154,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1382,Z4991,Z1382,Z1382⟩,⟨(R Z2212 u47 47),(R Z6955 u119 119),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u111 Z3256 111),(R (R Z7567 u21 21) u85 85),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z659,Z4338,Z659,Z659⟩,⟨Z1519,Z5332,Z1519,Z1519⟩,⟨(R u112 (R u111 Z2437 111) 112),Z7086,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3462,(R (R Z7653 u21 21) u85 85),Z3462,Z3462⟩⟩,⟨⟨Z967,Z4550,Z967,Z967⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z6479 u21 21) u85 85) u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2776,(R (R Z7308 u21 21) u85 85),Z2776,Z2776⟩,⟨Z3668,(R Z7772 u119 119),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3725,(R Z7814 u119 119),(R u1 Z41 1)⟩,⟨(R u116 Z1022 116),Z4624,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1796,Z6726,Z1796,Z1796⟩,⟨(R Z2862 u52 52),(R (R (R Z7339 u21 21) u85 85) u119 119),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z282,Z3998,Z282,Z282⟩,⟨(R u96 Z1247 96),Z4925,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u111 Z2021 111),Z6839,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3109,(R Z7483 u119 119),Z3109,Z3109⟩⟩,⟨⟨Z530,Z4210,Z530,Z530⟩,⟨Z1410,Z5031,Z1410,Z1410⟩,⟨(R u48 Z2260 48),(R (R Z6979 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3335,Z7595,Z3335,Z3335⟩⟩,⟨⟨Z724,Z4402,Z724,Z724⟩,⟨(R u96 Z1561 96),Z5379,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z7109 u21 21) u85 85),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3528,(R (R Z7681 u21 21) u85 85),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z152,Z3823,Z152,Z152⟩,⟨(R Z1120 u21 21),Z4668,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u116 Z1860 116),Z6746,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2942,Z7368,Z2942,Z2942⟩⟩,⟨⟨Z322,Z4058,Z322,Z322⟩,⟨Z1316,Z4941,Z1316,Z1316⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6878 u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3153,(R (R Z7509 u21 21) u85 85),Z3153,Z3153⟩⟩,⟨⟨(R Z588 u10 10),Z4246,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1445 96),Z5072,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u111 Z2334 111),Z7014,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3394,Z7616,Z3394,Z3394⟩⟩,⟨⟨(R Z771 u80 80),Z4458,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 Z1603 96),(R (R Z6053 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u116 Z2668 116),(R Z7133 u119 119),(R u116 Z2668 116),(R u116 Z2668 116)⟩,⟨Z3572,Z7700,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3861,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1165,Z4718,Z1165,Z1165⟩,⟨Z1924,(R (R Z6794 u21 21) u85 85),Z1924,Z1924⟩,⟨Z2993,Z7410,Z2993,Z2993⟩⟩,⟨⟨Z353,Z4106,Z353,Z353⟩,⟨Z1360,Z4968,Z1360,Z1360⟩,⟨(R u74 Z2171 74),Z6936,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7538,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R Z640 u9 9),Z4298,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1498,Z5202,Z1498,Z1498⟩,⟨(R u48 Z2362 48),Z7069,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3441,(R (R Z7640 u21 21) u85 85),Z3441,Z3441⟩⟩,⟨⟨Z924,Z4506,Z924,Z924⟩,⟨(R u96 Z1649 96),(R (R Z6451 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2748,Z7156,Z2748,Z2748⟩,⟨Z3633,Z7739,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1212 32),Z4825,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6816,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3044,(R (R Z7431 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4162,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1390,Z4996,Z1390,Z1390⟩,⟨(R u111 Z2228 111),(R (R Z6959 u21 21) u85 85),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7571 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z666 u73 73),Z4352,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1523 32),Z5342,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2465 48),(R Z7091 u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3467,(R (R Z7658 u21 21) u85 85),Z3467,Z3467⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4566,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1749,(R (R Z6489 u21 21) u85 85),Z1749,Z1749⟩,⟨Z2783,Z7318,Z2783,Z2783⟩,⟨Z3675,(R Z7778 u119 119),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3756,(R Z7827 u119 119),(R u1 Z90 1)⟩,⟨Z1027,Z4634,Z1027,Z1027⟩,⟨(R (R Z1817 u67 67) u115 115),Z6733,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u116 Z2879 116),Z7344,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z289,Z4018,Z289,Z289⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4929,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z6845,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7493,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z534 u9 9),Z4218,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1414 32),Z5042,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2301,Z6983,Z2301,Z2301⟩,⟨Z3351,Z7600,Z3351,Z3351⟩⟩,⟨⟨(R Z747 u47 47),Z4418,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u32 Z1575 32),Z5403,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2554 113),(R (R (R Z7114 u21 21) u85 85) u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3536,(R (R Z7685 u21 21) u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z159,Z3829,Z159,Z159⟩,⟨Z1137,Z4678,Z1137,Z1137⟩,⟨Z1880,(R (R Z6767 u21 21) u85 85),Z1880,Z1880⟩,⟨Z2962,Z7382,Z2962,Z2962⟩⟩,⟨⟨Z328,Z4074,Z328,Z328⟩,⟨Z1337,Z4945,Z1337,Z1337⟩,⟨(R Z2133 u73 73),Z6888,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3157,Z7514,Z3157,Z3157⟩⟩,⟨⟨(R u74 Z594 74),Z4262,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1452 96),Z5158,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2338,(R Z7032 u119 119),Z2338,Z2338⟩,⟨Z3422,Z7625,Z3422,Z3422⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4474,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),(R (R Z6123 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u116 Z2672 116),Z7137,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3589,(R Z7708 u119 119),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3866,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1180,Z4730,Z1180,Z1180⟩,⟨Z1931,(R Z6802 u119 119),Z1931,Z1931⟩,⟨Z2997,Z7415,Z2997,Z2997⟩⟩,⟨⟨Z374,Z4124,Z374,Z374⟩,⟨Z1371,Z4973,Z1371,Z1371⟩,⟨Z2189,Z6946,Z2189,Z2189⟩,⟨Z3222,Z7545,Z3222,Z3222⟩⟩,⟨⟨(R Z644 u9 9),Z4314,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1505,Z5226,Z1505,Z1505⟩,⟨(R u112 (R u111 Z2429 111) 112),Z7077,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3447,(R (R Z7644 u21 21) u85 85),Z3447,Z3447⟩⟩,⟨⟨(R Z933 u66 66),Z4522,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6459 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7167 u119 119),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3641,Z7746,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z261,Z3883,Z261,Z261⟩,⟨(R u32 Z1219 32),Z4904,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,(R (R Z6820 u21 21) u85 85),Z1977,Z1977⟩,⟨(R Z3050 u115 115),Z7435,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u74 Z504 74),Z4174,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1397,Z5001,Z1397,Z1397⟩,⟨(R u111 Z2232 111),Z6966,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3319,(R (R Z7576 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z671,Z4370,Z671,Z671⟩,⟨(R u32 Z1533 32),Z5347,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2507 113),Z7096,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,(R (R (R Z7663 u21 21) u85 85) u119 119),Z3493,Z3493⟩⟩,⟨⟨Z991,Z4586,Z991,Z991⟩,⟨(R Z1761 u66 66),Z6571,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u51 Z2792 51),Z7323,(R u51 Z2792 51),(R u51 Z2792 51)⟩,⟨Z3682,Z7788,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3703,Z7795,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z1014 u52 52),Z4602,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u51 Z1771 51),Z6715,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨Z2797,Z7330,Z2797,Z2797⟩⟩,⟨⟨Z269,Z3976,Z269,Z269⟩,⟨(R u96 Z1235 96),Z4913,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1998 u47 47),(R (R Z6826 u21 21) u85 85),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z3077 u52 52),Z7446,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4184,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1403,Z5015,Z1403,Z1403⟩,⟨(R u48 Z2243 48),(R (R Z6971 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3324,(R Z7584 u119 119),Z3324,Z3324⟩⟩,⟨⟨Z695,Z4384,Z695,Z695⟩,⟨(R u96 Z1548 96),Z5360,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2516 113),Z7102,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3505,(R (R (R Z7669 u21 21) u85 85) u119 119),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R Z7851 u119 119),(R u1 Z101 1)⟩,⟨(R u116 Z1034 116),Z4650,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1831,Z6738,Z1831,Z1831⟩,⟨(R u113 Z2928 113),Z7353,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z298 u66 66),Z4042,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1301 u73 73),Z4934,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R u48 Z2047 48),Z6853,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3133,(R (R Z7501 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨Z548,Z4228,Z548,Z548⟩,⟨(R u32 Z1425 32),Z5055,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2314,Z6994,Z2314,Z2314⟩,⟨Z3372,Z7605,Z3372,Z3372⟩⟩,⟨⟨Z764,Z4438,Z764,Z764⟩,⟨(R u32 Z1580 32),Z5728,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z7120,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3557,Z7690,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z164,Z3845,Z164,Z164⟩,⟨(R Z1142 u85 85),Z4696,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6777,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7399 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z340,Z4090,Z340,Z340⟩,⟨(R u74 Z1343 74),Z4950,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2141,Z6898,Z2141,Z2141⟩,⟨Z3181,(R Z7527 u119 119),Z3181,Z3181⟩⟩,⟨⟨Z621,Z4280,Z621,Z621⟩,⟨Z1466,Z5195,Z1466,Z1466⟩,⟨(R u48 Z2349 48),Z7058,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3430,Z7632,Z3430,Z3430⟩⟩,⟨⟨Z894,Z4484,Z894,Z894⟩,⟨(R u32 Z1635 32),(R (R Z6301 u21 21) u85 85),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7145,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,⟨Z3615,Z7725,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3871,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4738,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1948,Z6807,Z1948,Z1948⟩,⟨(R u51 Z3007 51),(R (R Z7423 u21 21) u85 85),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z382,Z4142,Z382,Z382⟩,⟨Z1377,Z4981,Z1377,Z1377⟩,⟨Z2205,Z6951,Z2205,Z2205⟩,⟨(R u111 Z3249 111),(R Z7562 u119 119),(R u111 Z3249 111),(R u111 Z3249 111)⟩⟩,⟨⟨Z653,Z4332,Z653,Z653⟩,⟨(R Z1516 u85 85),Z5319,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R (R Z7083 u21 21) u85 85),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3455,(R (R Z7650 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨(R u51 Z945 51),Z4538,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1725,(R (R Z6473 u21 21) u85 85),Z1725,Z1725⟩,⟨Z2768,(R Z7303 u119 119),Z2768,Z2768⟩,⟨Z3663,(R Z7765 u119 119),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3710,Z7811,(R u1 Z36 1)⟩,⟨Z1018,Z4614,Z1018,Z1018⟩,⟨Z1783,Z6720,Z1783,Z1783⟩,⟨Z2807,(R (R Z7335 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z276,Z3986,Z276,Z276⟩,⟨(R u96 Z1242 96),Z4922,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u111 Z2014 111),(R Z6835 u119 119),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7454,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z519,Z4198,Z519,Z519⟩,⟨Z1407,Z5020,Z1407,Z1407⟩,⟨(R u48 Z2253 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3328,Z7589,Z3328,Z3328⟩⟩,⟨⟨Z705,Z4392,Z705,Z705⟩,⟨(R u96 Z1558 96),Z5366,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2520 113),Z7106,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3512,(R (R (R Z7678 u21 21) u85 85) u119 119),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1112,Z4658,Z1112,Z1112⟩,⟨(R u116 Z1847 116),Z6743,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2936 113),Z7362,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z309,Z4052,Z309,Z309⟩,⟨Z1307,Z4938,Z1307,Z1307⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6874 u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3141,(R (R Z7505 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4236,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z5062,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2319 u47 47),Z7002,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3382,Z7611,Z3382,Z3382⟩⟩,⟨⟨(R u111 Z768 111),Z4450,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u96 Z1600 96),Z5800,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7128,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3563,Z7696,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z185,Z3854,Z185,Z185⟩,⟨(R Z1146 u85 85),Z4706,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1920,Z6783,Z1920,Z1920⟩,⟨Z2988,Z7404,Z2988,Z2988⟩⟩,⟨⟨(R Z349 u67 67),Z4100,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u74 Z1352 74),Z4960,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2161 u10 10),Z6933,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3191,(R Z7535 u119 119),Z3191,Z3191⟩⟩,⟨⟨Z634,Z4290,Z634,Z634⟩,⟨(R Z1488 u21 21),Z5199,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2359 48),(R Z7064 u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3436,(R (R Z7636 u21 21) u85 85),Z3436,Z3436⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4494,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z6415,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2713 113),Z7150,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3619,Z7733,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3875,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1203 32),Z4746,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1960,Z6813,Z1960,Z1960⟩,⟨Z3031,(R (R Z7427 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4156,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1385,Z4992,Z1385,Z1385⟩,⟨(R Z2214 u47 47),Z6956,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R Z7568 u21 21) u85 85),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z660,Z4340,Z660,Z660⟩,⟨(R u32 Z1520 32),Z5334,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u111 Z2453 111),Z7087,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3463,(R (R Z7655 u21 21) u85 85),Z3463,Z3463⟩⟩,⟨⟨(R Z983 u67 67),Z4558,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6481 u21 21) u85 85),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2780,Z7309,Z2780,Z2780⟩,⟨Z3670,Z7773,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3733,Z7815,(R u1 Z42 1)⟩,⟨Z1023,Z4628,Z1023,Z1023⟩,⟨(R Z1812 u115 115),(R Z6727 u119 119),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2864,(R (R Z7340 u21 21) u85 85),Z2864,Z2864⟩⟩,⟨⟨Z283,Z4002,Z283,Z283⟩,⟨Z1254,Z4926,Z1254,Z1254⟩,⟨(R (R Z2026 u104 104) u119 119),Z6840,(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨Z3115,(R (R Z7489 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z531,Z4212,Z531,Z531⟩,⟨Z1411,Z5033,Z1411,Z1411⟩,⟨(R u48 Z2261 48),(R (R Z6980 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3337,Z7596,Z3337,Z3337⟩⟩,⟨⟨Z735,Z4406,Z735,Z735⟩,⟨Z1572,Z5390,Z1572,Z1572⟩,⟨(R u116 (R u113 Z2551 113) 116),(R (R Z7110 u21 21) u85 85),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3531,(R (R (R Z7682 u21 21) u85 85) u119 119),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z153,Z3826,Z153,Z153⟩,⟨Z1121,Z4670,Z1121,Z1121⟩,⟨(R (R Z1866 u104 104) u108 108),Z6747,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2946,Z7374,Z2946,Z2946⟩⟩,⟨⟨Z323,Z4060,Z323,Z323⟩,⟨(R Z1328 u10 10),Z4942,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2110,Z6882,Z2110,Z2110⟩,⟨Z3154,(R (R Z7510 u21 21) u85 85),Z3154,Z3154⟩⟩,⟨⟨Z590,Z4248,Z590,Z590⟩,⟨(R u96 Z1446 96),Z5074,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u111 Z2335 111),(R Z7027 u119 119),(R u111 Z2335 111),(R u111 Z2335 111)⟩,⟨Z3395,Z7617,Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4462,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),Z6115,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u116 Z2669 116),Z7134,(R u116 Z2669 116),(R u116 Z2669 116)⟩,⟨Z3574,(R Z7701 u119 119),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3863,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1167,Z4722,Z1167,Z1167⟩,⟨Z1925,Z6796,Z1925,Z1925⟩,⟨Z2994,(R (R Z7411 u21 21) u85 85),Z2994,Z2994⟩⟩,⟨⟨Z354,Z4116,Z354,Z354⟩,⟨Z1362,Z4969,Z1362,Z1362⟩,⟨(R u74 Z2172 74),Z6939,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7539,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R Z641 u9 9),Z4302,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1499,Z5203,Z1499,Z1499⟩,⟨(R u48 Z2363 48),(R (R Z7070 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3443,(R (R Z7641 u21 21) u85 85),Z3443,Z3443⟩⟩,⟨⟨Z927,Z4510,Z927,Z927⟩,⟨(R u96 Z1652 96),(R (R Z6453 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2749,(R Z7163 u119 119),Z2749,Z2749⟩,⟨Z3635,Z7741,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3880,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1215 32),Z4854,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6817,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z3046 u115 115),(R (R Z7432 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u74 Z497 74),Z4166,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1394,Z4997,Z1394,Z1394⟩,⟨Z2229,Z6960,Z2229,Z2229⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7573 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z667 u73 73),Z4354,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1530 32),Z5344,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2466 48),Z7092,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3488,(R (R Z7659 u21 21) u85 85),Z3488,Z3488⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4568,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1750,(R (R Z6491 u21 21) u85 85),Z1750,Z1750⟩,⟨Z2784,(R (R Z7320 u21 21) u85 85),Z2784,Z2784⟩,⟨Z3677,Z7780,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3758,(R Z7828 u119 119),(R u1 Z91 1)⟩,⟨(R u116 Z1028 116),Z4636,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1818,Z6734,Z1818,Z1818⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),Z7345,(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩⟩,⟨⟨Z293,Z4020,Z293,Z293⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4930,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z6846,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3128 u57 57),(R Z7497 u119 119),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z535 u9 9),Z4220,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1418 32),Z5044,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2302,(R Z6988 u119 119),Z2302,Z2302⟩,⟨Z3352,(R Z7601 u119 119),Z3352,Z3352⟩⟩,⟨⟨(R Z748 u47 47),Z4422,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u32 Z1576 32),Z5405,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2555 113),(R (R Z7115 u21 21) u85 85),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,(R (R Z7686 u21 21) u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z160,Z3830,Z160,Z160⟩,⟨Z1138,Z4682,Z1138,Z1138⟩,⟨(R (R Z1892 u33 33) u53 53),Z6768,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2965,(R Z7392 u119 119),Z2965,Z2965⟩⟩,⟨⟨Z329,Z4078,Z329,Z329⟩,⟨(R u74 Z1339 74),Z4946,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R Z2134 u73 73),(R (R Z6889 u21 21) u85 85),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3158,Z7515,Z3158,Z3158⟩⟩,⟨⟨Z599,Z4266,Z599,Z599⟩,⟨(R u96 Z1456 96),Z5163,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2339,Z7034,Z2339,Z2339⟩,⟨Z3424,Z7626,Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4476,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1608 96),Z6127,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u116 Z2673 116),Z7138,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3591,Z7710,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3867,Z194,Z194⟩,⟨Z1191,Z4732,Z1191,Z1191⟩,⟨Z1934,Z6803,Z1934,Z1934⟩,⟨Z2998,Z7416,Z2998,Z2998⟩⟩,⟨⟨Z375,Z4130,Z375,Z375⟩,⟨Z1372,Z4974,Z1372,Z1372⟩,⟨Z2191,(R (R Z6947 u21 21) u85 85),Z2191,Z2191⟩,⟨Z3233,(R Z7548 u119 119),Z3233,Z3233⟩⟩,⟨⟨Z646,Z4318,Z646,Z646⟩,⟨Z1508,Z5235,Z1508,Z1508⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7078 u119 119),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3449,(R (R Z7645 u21 21) u85 85),Z3449,Z3449⟩⟩,⟨⟨(R Z934 u66 66),Z4526,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6461 u21 21) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7168 u119 119),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3651,Z7747,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z262,Z3884,Z262,Z262⟩,⟨(R u32 Z1221 32),Z4905,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1989,(R (R Z6821 u21 21) u85 85),Z1989,Z1989⟩,⟨(R Z3051 u115 115),Z7437,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4176,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1398,Z5002,Z1398,Z1398⟩,⟨(R u111 Z2233 111),(R Z6967 u119 119),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3320,(R (R Z7577 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z681,Z4374,Z681,Z681⟩,⟨(R u32 Z1534 32),Z5355,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2508 113),Z7097,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,(R (R Z7664 u21 21) u85 85),Z3495,Z3495⟩⟩,⟨⟨Z992,Z4588,Z992,Z992⟩,⟨(R Z1762 u66 66),(R Z6585 u119 119),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u51 Z2793 51),Z7324,(R u51 Z2793 51),(R u51 Z2793 51)⟩,⟨Z3684,Z7790,Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36864 ok36864)
