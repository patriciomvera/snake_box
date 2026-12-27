import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s28689 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 100066833784966) (lf 9298239963929923944478) (lf 100066833784966) (lf 100066833784966)) (node (lf 113263121064070) (lf 88520753037334) (lf 113263121064070) (lf 113263121064070)) (node (lf 17047617710) (lf 693636814174634006) (lf 17047617710) (lf 17047617710))) (node (node (lf 9887797121271134789642) (lf 5756068777307456864272) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1360113478899384334) (lf 9372080995515052818484) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 13893165199) (lf 1062958374515998790) (lf 13893165199) (lf 13893165199)) (node (lf 14093889002893308837950) (lf 7231871364596804927524) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 46732801187861) (lf 8043537104443686584344) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639127) (lf 9150666037728258162766) (lf 12416639127) (lf 12416639127)) (node (lf 16711885015) (lf 76974001389580) (lf 16711885015) (lf 16711885015)) (node (lf 3178789) (lf 129750157590610) (lf 3178789) (lf 3178789))) (node (node (lf 85835946946058649289785356) (lf 9371765730346996776988) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228309039) (lf 725164211797442572) (lf 4228309039) (lf 4228309039)) (node (lf 729169) (lf 1044913186661007374) (lf 729169) (lf 729169)) (lf 3342667))) (node (node (node (lf 10134610055) (lf 711654505380560924) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 7822320299542938452008) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906183) (lf 1157552657918656538) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727329169461) (lf 891795197779296278) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171471) (lf 7379409277394614468624) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 9372080996614564446262) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 141303082811500) (lf 16174948557) (lf 16174948557)) (node (lf 3252619) (lf 1044925280483426340) (lf 3252619) (lf 3252619))) (node (node (lf 118209782210711) (lf 9298059816646293913624) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639529) (lf 9372081016405773746266) (lf 8120639529) (lf 8120639529)) (node (lf 122060556427418) (lf 891789697536802828) (lf 122060556427418) (lf 122060556427418)) (lf 3375405)) (node (node (lf 52231030431771) (lf 8043735265026314502172) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 141296640409612) (lf 516157) (lf 516157)) (node (lf 1712289) (lf 738675003700232212) (lf 1712289) (lf 1712289)) (lf 3440993))) (node (node (node (lf 92918464454791) (lf 1080958476085461027) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118009301034123400) (lf 9372026945722454507560) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7181295627) (lf 1157552658589745188) (lf 7181295627) (lf 7181295627)) (node (lf 66528305946681) (lf 738675009471676442) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 96217938911367) (lf 8043618164838932889616) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174686381) (lf 9372026955618059157562) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158293) (lf 7305586267904576503816) (lf 64327135158293) (lf 64327135158293)) (node (lf 3244301) (lf 891803991187963942) (lf 3244301) (lf 3244301))) (node (node (lf 828750302635278472) (lf 6346391615862070296604) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1414164371881811994) (lf 725156514947497992) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14832853149) (lf 7305586271203111387150) (lf 14832853149) (lf 14832853149)) (lf 3473719)) (node (node (lf 270367) (lf 6862963501421172195358) (lf 270367) (lf 270367)) (node (lf 1515697) (lf 1062938032275816462) (lf 1515697) (lf 1515697)) (node (lf 131957033337000) (lf 90167872618516) (lf 131957033337000) (lf 131957033337000)) (lf 3285391))) (node (node (node (lf 7379454317793297612932) (lf 1135019264605519907) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15906250925) (lf 9371909854331165917228) (lf 15906250925) (lf 15906250925)) (node (lf 1062970472298815684) (lf 141298385207334) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 2072701) (lf 8560181047596826542106) (lf 2072701) (lf 2072701))) (node (node (lf 82209907429036952849072140) (lf 7379400274593406222360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987297813) (lf 9150666034429723279432) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 747672313121783816) (lf 119311441649815) (lf 119311441649815)) (node (lf 3424537) (lf 891820486546735172) (lf 3424537) (lf 3424537))) (node (node (lf 10404369013426501148682) (lf 7600815248872875294748) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107741) (lf 141296371646472) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 738668412133474318) (lf 8523604047) (lf 8523604047)) (lf 3293509)) (node (node (lf 95119098552453) (lf 9150422816960100646942) (lf 95119098552453) (lf 95119098552453)) (node (lf 116561924391109) (lf 141300398063636) (lf 116561924391109) (lf 116561924391109)) (node (lf 13429734148749316948012) (lf 8187953172) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 8855211866882985787432) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 88520753315862) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974385) (lf 738672810179985430) (lf 1974385) (lf 1974385))) (node (node (lf 112710479126669) (lf 8043465042451602014224) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702671) (lf 9371846809433940754486) (lf 11879702671) (lf 11879702671)) (node (lf 5436465169) (lf 141302814277714) (lf 5436465169) (lf 5436465169)) (node (lf 1056893) (lf 8707610890496253411364) (lf 1056893) (lf 1056893))) (node (node (lf 1237015) (lf 7527046284777389129752) (lf 1237015) (lf 1237015)) (node (lf 12282290327) (lf 9372026969911710318676) (lf 12282290327) (lf 12282290327)) (node (lf 14564368537) (lf 8707556834106585333772) (lf 14564368537) (lf 14564368537)) (node (lf 3326245) (lf 8188248146) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663781805736230924) (lf 8043618171436002656284) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341871) (lf 882794047046451212) (lf 8523341871) (lf 8523341871)) (node (lf 1827033) (lf 78073513803790) (lf 1827033) (lf 1827033)) (lf 3359055))) (node (node (node (lf 13355901063) (lf 981870486713819164) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 8855355982071061905448) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769540) (lf 141297579884570) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69827109511255) (lf 82471560036374) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 43432789811215) (lf 9371657637358869921808) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703087) (lf 8043699252721969889338) (lf 7583703087) (lf 7583703087)) (node (lf 16174948497) (lf 17247977588) (lf 16174948497) (lf 16174948497)) (node (lf 3326211) (lf 90168141430820) (lf 3326211) (lf 3326211))) (node (node (lf 7896026202252887867526) (lf 9298077831044803428376) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 9372081032898448162936) (lf 12416639129) (lf 12416639129)) (node (lf 14899962010) (lf 76974002176012) (lf 14899962010) (lf 14899962010)) (lf 3522861)) (node (node (lf 86441664234464075638292494) (lf 9150566931048665137180) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 499761) (lf 1157507577135939598) (lf 499761) (lf 499761)) (node (lf 1908841) (lf 84667898478612) (lf 1908841) (lf 1908841)) (lf 3539297))) (node (node (node (lf 92918464454789) (lf 981883680853491747) (lf 92918464454789) (lf 92918464454789)) (node (lf 12483674284) (lf 7527082324569524437036) (lf 12483674284) (lf 12483674284)) (node (lf 1486246156383649802) (lf 882796797234806822) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 140754200363224) (lf 8707610884998695272474) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 927828394321764486) (lf 9371846788543219826704) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12550856885) (lf 8855355999663247949896) (lf 12550856885) (lf 12550856885)) (node (lf 102762974726248130400518164) (lf 7231817306008113594376) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3408145) (lf 891803993872318502) (lf 3408145) (lf 3408145))) (node (node (lf 1269787) (lf 7379409283991684235292) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 88519813005320) (lf 1564859) (lf 1564859)) (node (lf 16980353229) (lf 675618017618608142) (lf 16980353229) (lf 16980353229)) (lf 3350935)) (node (node (lf 1319071) (lf 8043564129339985739806) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 88520216494094) (lf 2105521) (lf 2105521)) (node (lf 893035) (lf 91264968343572) (lf 893035) (lf 893035)) (lf 3457393))) (node (node (node (lf 1812045835) (lf 1135023662652096547) (lf 1812045835) (lf 1812045835)) (node (lf 12684992653) (lf 7379508373079091216430) (lf 12684992653) (lf 12684992653)) (node (lf 1062970472097415308) (lf 1157533969039278148) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 114852675792889672658288700) (lf 1044919782925287450) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114908697059465) (lf 6198817661073102192664) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593222676) (lf 9372062992111659581512) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118761685827734) (lf 1044909888528777224) (lf 118761685827734) (lf 118761685827734)) (node (lf 3244315) (lf 107760327475268) (lf 3244315) (lf 3244315))) (node (node (lf 120407060603027) (lf 8043555121041219354652) (lf 120407060603027) (lf 120407060603027)) (node (lf 16980091067) (lf 1157554855733985288) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 747675611388231694) (lf 17114587355) (lf 17114587355)) (lf 3260743)) (node (node (lf 98967322140804) (lf 9150485867354883948574) (lf 98967322140804) (lf 98967322140804)) (node (lf 1630279) (lf 17247649812) (lf 1630279) (lf 1630279)) (node (lf 132507057627309) (lf 129750291808276) (lf 132507057627309) (lf 132507057627309)) (lf 3506553)))) (node (node (node (node (lf 13221568645) (lf 711647908310794256) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 7896026211044618059816) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 141297311498262) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577380161131920359472) (lf 747680007018823702) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 112711552835717) (lf 6420169578360718196752) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745419407) (lf 9371900852629469298742) (lf 11745419407) (lf 11745419407)) (node (lf 7583965257) (lf 10805493842) (lf 7583965257) (lf 7583965257)) (node (lf 2105597) (lf 882795692421578788) (lf 2105597) (lf 2105597))) (node (node (lf 47832447049751) (lf 7379508360984463310872) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 9372026971011221946454) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 738667312890281996) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 129750560309356) (lf 3260711) (lf 3260711))) (node (node (lf 8117414157133615939724) (lf 9371783744745506291740) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 141296640081932) (lf 12819325087) (lf 12819325087)) (node (lf 1810649) (lf 747680004065902612) (lf 1810649) (lf 1810649)) (lf 3227987))) (node (node (node (lf 40133852274697) (lf 954849988058570782) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168319113) (lf 8855364989270316662824) (lf 101716168319113) (lf 101716168319113)) (node (lf 6107553869) (lf 141297579933722) (lf 6107553869) (lf 6107553869)) (node (lf 1684415537923154006) (lf 82471560331286) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 9961593097067841052682) (lf 9150341744470226436112) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3288670225) (lf 8043735281518988918842) (lf 3288670225) (lf 3288670225)) (node (lf 185823505580115) (lf 630578722809937928) (lf 185823505580115) (lf 185823505580115)) (node (lf 3482023) (lf 90167873273892) (lf 3482023) (lf 3482023))) (node (node (lf 13745439023113) (lf 9298140881439586730008) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 88520216551438) (lf 16711622837) (lf 16711622837)) (node (lf 8389369941) (lf 891790796242714638) (lf 8389369941) (lf 8389369941)) (lf 3457327)) (node (node (lf 87421577519247) (lf 9372026939125384740892) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564857) (lf 747675612126429198) (lf 1564857) (lf 1564857)) (node (lf 66527500509225) (lf 84670314397716) (lf 66527500509225) (lf 66527500509225)) (lf 3260771))) (node (node (node (lf 110512261111941) (lf 981886979388424227) (lf 110512261111941) (lf 110512261111941)) (node (lf 1417261) (lf 8043618180232095678508) (lf 1417261) (lf 1417261)) (node (lf 7315497029) (lf 141298384912422) (lf 7315497029) (lf 7315497029)) (node (lf 1153058409375531192) (lf 7305793443383040573466) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1187857) (lf 9371900831738748370960) (lf 1187857) (lf 1187857)) (node (lf 1532085) (lf 8855365006862502707272) (lf 1532085) (lf 1532085)) (node (lf 14497259716) (lf 8707556831907562078216) (lf 14497259716) (lf 14497259716)) (node (lf 3522833) (lf 91267653058598) (lf 3522833) (lf 3522833))) (node (node (lf 50029725442059) (lf 7895918118056491204636) (lf 50029725442059) (lf 50029725442059)) (node (lf 4094124077) (lf 738678858701897736) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 693632413443768334) (lf 1826911) (lf 1826911)) (lf 3473729)) (node (node (lf 303139) (lf 7896026205547059920926) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 84664610144276) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792478797) (lf 91267652698132) (lf 68726792478797) (lf 68726792478797)) (lf 3178869))) (node (node (node (lf 221195) (lf 1144031961552699427) (lf 221195) (lf 221195)) (node (lf 130304812884133) (lf 9372026949020989390894) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 1157554859760517188) (lf 44535523106831) (lf 44535523106831)) (node (lf 140754468700348) (lf 84670583291930) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 7674638256168252850312) (lf 7600770210677578252312) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1499191) (lf 8855419052257054507084) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 5682236762817187397644) (lf 5973401625) (lf 5973401625)) (node (lf 3440925) (lf 107760327770180) (lf 3440925) (lf 3440925))) (node (node (lf 981871590655615122) (lf 7379481341585722294300) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12684992669) (lf 141296371941384) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 882783600478027790) (lf 14967038111) (lf 14967038111)) (lf 3457353)) (node (node (lf 1324083581899038754) (lf 8043708244528061857822) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 179225630408775) (lf 17247928340) (lf 179225630408775) (lf 179225630408775)) (node (lf 131957301805228) (lf 6051225692985136201750) (lf 131957301805228) (lf 131957301805228)) (lf 3277179)))) (node (node (node (node (lf 9597689991) (lf 711652306357305368) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826477860678565896) (lf 7379535391378320605224) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455614661) (lf 891801247240732698) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445818463007429755056) (lf 882787995840184342) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 918828891648401540) (lf 8043483056850111528976) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433743) (lf 9298239977124063477814) (lf 1433743) (lf 1433743)) (node (lf 14027448521) (lf 1157554862176436328) (lf 14027448521) (lf 14027448521)) (node (lf 3187075) (lf 891802891676336164) (lf 3187075) (lf 3187075))) (node (node (lf 118207768879251) (lf 8043618169236979400728) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639465) (lf 9298239996915272777818) (lf 3825639465) (lf 3825639465)) (node (lf 6107586587) (lf 747674511876603916) (lf 6107586587) (lf 6107586587)) (lf 3424553)) (node (node (lf 34636696870935) (lf 8043699236229295472668) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325175) (lf 88520082227212) (lf 17114325175) (lf 17114325175)) (node (lf 1777873) (lf 1062931982679457812) (lf 1777873) (lf 1777873)) (lf 3391829))) (node (node (node (lf 1188989885655154697) (lf 954855485616750627) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 6789194545579406164104) (lf 9150548923247225389096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6107537419) (lf 1157516374705487908) (lf 6107537419) (lf 6107537419)) (node (lf 2039929) (lf 738675006787321882) (lf 2039929) (lf 2039929))) (node (node (lf 113809185431687) (lf 7379508356586416799760) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702697) (lf 9298140900131284402234) (lf 11879702697) (lf 11879702697)) (node (lf 64327672045651) (lf 675614712372822024) (lf 64327672045651) (lf 64327672045651)) (node (lf 3178761) (lf 882796791933206566) (lf 3178761) (lf 3178761))) (node (node (lf 84628054252200188107194376) (lf 9372026936926361485336) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9150418326558640242840) (lf 17247928353) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389369885) (lf 78073513017358) (lf 8389369885) (lf 8389369885)) (lf 3424565)) (node (node (lf 8191210140627843104918) (lf 7379454321087469649950) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548473) (lf 891801246435426318) (lf 1548473) (lf 1548473)) (node (lf 132506789159081) (lf 891802890870751252) (lf 132506789159081) (lf 132506789159081)) (lf 3309929))) (node (node (node (lf 110512261243017) (lf 1135017065582231587) (lf 110512261243017) (lf 110512261243017)) (node (lf 11068532865974057410572) (lf 8855355984270085161004) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100344827939109294114897932) (lf 91270270582822) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727731871803) (lf 882790197145141274) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 26939175854089) (lf 9372080975723843518480) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499283) (lf 8855419050058031251528) (lf 1499283) (lf 1499283)) (node (lf 65426781003847) (lf 738665111182671880) (lf 65426781003847) (lf 65426781003847)) (node (lf 3211543) (lf 1062940779712708646) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 9297870667660967264284) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 1157532865501102088) (lf 4094074909) (lf 4094074909)) (node (lf 6376087583) (lf 693632416128122894) (lf 6376087583) (lf 6376087583)) (lf 3178821)) (node (node (lf 1315075283132653602) (lf 7527109338470707314718) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 178126521466949) (lf 141298250317844) (lf 178126521466949) (lf 178126521466949)) (node (lf 68727060930605) (lf 108859570569236) (lf 68727060930605) (lf 68727060930605)) (lf 3211639))) (node (node (node (lf 42334217707533) (lf 1144034160575987747) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189316623) (lf 8855355988668131672116) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104501263) (lf 107762945048644) (lf 52232104501263) (lf 52232104501263)) (node (lf 69827243728959) (lf 1062934182642941978) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1269907) (lf 9371657641756916432920) (lf 1269907) (lf 1269907)) (node (lf 65424633159703) (lf 9372026965513663807564) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973286937) (lf 693631310173995020) (lf 5973286937) (lf 5973286937)) (node (lf 3408159) (lf 1044943973389238342) (lf 3408159) (lf 3408159))) (node (node (lf 1286173) (lf 6863008536317934354460) (lf 1286173) (lf 1286173)) (node (lf 4228341815) (lf 88520081440780) (lf 4228341815) (lf 4228341815)) (node (lf 778333) (lf 891790799732785166) (lf 778333) (lf 778333)) (lf 3195211)) (node (node (lf 96218610196615) (lf 8855419026968287068190) (lf 96218610196615) (lf 96218610196615)) (node (lf 113812943986823) (lf 738678859641421846) (lf 113812943986823) (lf 113812943986823)) (node (lf 17114734767) (lf 693636811490279446) (lf 17114734767) (lf 17114734767)) (lf 3441021))))) (node (node (node (node (node (lf 17314365450) (lf 3383707) (lf 17314365450) (lf 17314365450)) (node (lf 100067236438150) (lf 9372026940224896368670) (lf 100067236438150) (lf 100067236438150)) (node (lf 117661167575174) (lf 1044923634303172630) (lf 117661167575174) (lf 117661167575174)) (node (lf 16107815086) (lf 6125057705276382412822) (lf 16107815086) (lf 16107815086))) (node (node (lf 86321394720901) (lf 5829855753602429288464) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142112670088899641358) (lf 8043618185729653817398) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 999913480378695822) (lf 141300532674630) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140754602934462) (lf 7305658340891777351716) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 1243039678521868309) (lf 8855193843688383250456) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 101717107859607) (lf 9372026966613175435342) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384921) (lf 6051207673089068548108) (lf 14564384921) (lf 14564384921)) (node (lf 3195173) (lf 129750560243794) (lf 3195173) (lf 3195173))) (node (node (lf 85837127537679366701088780) (lf 7379535384781250838556) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228309023) (lf 738678858970333196) (lf 4228309023) (lf 4228309023)) (node (lf 1056849) (lf 1044913187063660558) (lf 1056849) (lf 1056849)) (lf 3391821))) (node (node (node (lf 11208351879) (lf 900805692213190684) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824393) (lf 7896107275837910876200) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 1062938033081122842) (lf 128106595147913) (lf 128106595147913)) (node (lf 1675407239156768852) (lf 1044917583902031894) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 17043571204107) (lf 7600770206279531741200) (lf 17043571204107) (lf 17043571204107)) (node (lf 3288719405) (lf 8043681238323460374586) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 129753177604204) (lf 14027432081) (lf 14027432081)) (node (lf 3260675) (lf 1062939679261343780) (lf 3260675) (lf 3260675))) (node (node (lf 6715326495144419672198) (lf 9371846792941266337816) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120639513) (lf 9298276037806919712880) (lf 8120639513) (lf 8120639513)) (node (lf 122060556427418) (lf 891789700221157388) (lf 122060556427418) (lf 122060556427418)) (lf 3391789)) (node (node (lf 34636696838159) (lf 9371900838335818137628) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 88520215658510) (lf 516153) (lf 516153)) (node (lf 9445732885817342951584) (lf 747682203089190932) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473761))) (node (node (node (lf 110510650499207) (lf 1135001672419213347) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560118009301034107016) (lf 9298275998224501112872) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7181393931) (lf 141298250973220) (lf 7181393931) (lf 7181393931)) (node (lf 113643749955258445950812216) (lf 7231871359099246788634) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 113810124955783) (lf 7822320286348798918672) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879653521) (lf 9298276008120105762874) (lf 11879653521) (lf 11879653521)) (node (lf 64327672045637) (lf 675614716399370248) (lf 64327672045637) (lf 64327672045637)) (node (lf 3211535) (lf 8707755006783841157158) (lf 3211535) (lf 3211535))) (node (node (lf 972878685320454294) (lf 6420178592157042720796) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1414197357364871227) (lf 1157502079175065608) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14832804045) (lf 675618014934253582) (lf 14832804045) (lf 14832804045)) (lf 3522871)) (node (node (lf 270365) (lf 8043555122140730982430) (lf 270365) (lf 270365)) (node (lf 1515681) (lf 1157554856136638478) (lf 1515681) (lf 1515681)) (node (lf 136355079848104) (lf 90168141053972) (lf 136355079848104) (lf 136355079848104)) (lf 3375473))) (node (node (node (lf 7379454317793767399558) (lf 1144026463994478627) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12684992677) (lf 9372026947921477763116) (lf 12684992677) (lf 12684992677)) (node (lf 990906280989720716) (lf 91270270631974) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727732084845) (lf 891797396399898650) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 82209907429036952849072136) (lf 7895909108658213191704) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11363464596172608667668) (lf 9298239987019668127816) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 122060287959238) (lf 1062924286098554888) (lf 122060287959238) (lf 122060287959238)) (node (lf 3473689) (lf 1062957271447388228) (lf 3473689) (lf 3473689))) (node (node (lf 87421711769747) (lf 8043537106642709839900) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107381) (lf 1044923633363648520) (lf 12685107381) (lf 12685107381)) (node (lf 6375989279) (lf 738668412401909774) (lf 6375989279) (lf 6375989279)) (lf 3342661)) (node (node (lf 99517145063557) (lf 9297996769550045495326) (lf 99517145063557) (lf 99517145063557)) (node (lf 112163609419908) (lf 108862456250388) (lf 112163609419908) (lf 112163609419908)) (node (lf 13429788191944845393964) (lf 127551134302228) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3424633)))) (node (node (node (node (lf 9798992004) (lf 3539327) (lf 9798992004) (lf 9798992004)) (node (lf 31338833174537) (lf 8855220874082240544808) (lf 31338833174537) (lf 31338833174537)) (node (lf 40136939708425) (lf 141297311449110) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722499121) (lf 738672810448420886) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 112711552868493) (lf 9371630615761105649680) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450159) (lf 9150503894947532996662) (lf 1450159) (lf 1450159)) (node (lf 5436448841) (lf 141303082745938) (lf 5436448841) (lf 5436448841)) (node (lf 1056889) (lf 747687705881919524) (lf 1056889) (lf 1056889))) (node (node (lf 30238650343447) (lf 9371720692151699734552) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 9372081013107238862932) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 6125057699778824273932) (lf 16711885001) (lf 16711885001)) (node (lf 3162407) (lf 1062977063596425320) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230797) (lf 8855274910680699322396) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341855) (lf 1157532865769537548) (lf 8523341855) (lf 8523341855)) (node (lf 1827025) (lf 78073513820174) (lf 1827025) (lf 1827025)) (lf 3490127))) (node (node (node (lf 13356032135) (lf 1144000075715076124) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 9150503887250951602216) (lf 128104447402121) (lf 128104447402121)) (node (lf 7969930299079227113608) (lf 88521021767706) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69827109511223) (lf 1044917584841736214) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 43433863553039) (lf 7379454313390888255504) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288703017) (lf 9298077849736501100602) (lf 3288703017) (lf 3288703017)) (node (lf 50033618231379) (lf 17247977590) (lf 50033618231379) (lf 50033618231379)) (node (lf 3350935) (lf 1044925281691566116) (lf 3350935) (lf 3350935))) (node (node (lf 7896026205551489900678) (lf 9371864807339775852568) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16711622839) (lf 141296371245064) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 76974002192396) (lf 6241869901) (lf 6241869901)) (lf 3359023)) (node (node (lf 86441664369572614550798358) (lf 9298140883638609985564) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 466993) (lf 725164211931660302) (lf 466993) (lf 466993)) (node (lf 66528037642313) (lf 1044919782924828692) (lf 66528037642313) (lf 66528037642313)) (lf 3162467))) (node (node (node (lf 110510650499205) (lf 981884780365135907) (lf 110510650499205) (lf 110510650499205)) (node (lf 1425580) (lf 8855247897879028072492) (lf 1425580) (lf 1425580)) (node (lf 1486246157188956170) (lf 1157532867514368038) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 140754200363192) (lf 747682208323780634) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 927837190414786694) (lf 9150503874056812068880) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12282405011) (lf 9150503904843137646664) (lf 12282405011) (lf 12282405011)) (node (lf 120960776315076) (lf 7305604282303086018568) (lf 120960776315076) (lf 120960776315076)) (node (lf 3440913) (lf 1062940778772971558) (lf 3440913) (lf 3440913))) (node (node (lf 17044376608779) (lf 7526983236581629083676) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325083) (lf 141296371138568) (lf 12819325083) (lf 12819325083)) (node (lf 14832738461) (lf 6051225688587089690638) (lf 14832738461) (lf 14832738461)) (lf 3375425)) (node (node (lf 1319069) (lf 7379508364282998194206) (lf 1319069) (lf 1319069)) (node (lf 2105505) (lf 141296774627342) (lf 2105505) (lf 2105505)) (node (lf 1007723) (lf 1062940778772611092) (lf 1007723) (lf 1007723)) (lf 3482023))) (node (node (node (lf 106507) (lf 1144030862041055267) (lf 106507) (lf 106507)) (node (lf 15906349229) (lf 8043618181331607306286) (lf 15906349229) (lf 15906349229)) (node (lf 8707854109071898083468) (lf 107762944720964) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 114852675792889672121417788) (lf 1062934181703204890) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6493974569610265067656) (lf 6420178589958019465240) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416622757) (lf 9372081006510169096264) (lf 12416622757) (lf 12416622757)) (node (lf 999917878962077846) (lf 1062924287038291976) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3277083) (lf 1044942873877610564) (lf 3277083) (lf 3277083))) (node (node (lf 102815008776339) (lf 9297933718055750565916) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058221) (lf 88519813791752) (lf 12685058221) (lf 12685058221)) (node (lf 14967070879) (lf 747675611656667150) (lf 14967070879) (lf 14967070879)) (lf 3293511)) (node (node (lf 98967590576260) (lf 9371846796239801221150) (lf 98967590576260) (lf 98967590576260)) (node (lf 47834058006599) (lf 141302814277652) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127393965) (lf 129750560243732) (lf 139104127393965) (lf 139104127393965)) (lf 3539321)))) (node (node (node (node (lf 11074117765) (lf 954842291477176336) (lf 11074117765) (lf 11074117765)) (node (lf 89462576903014139050622984) (lf 8855256902879259574312) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729796874249) (lf 738678859909857306) (lf 57729796874249) (lf 57729796874249)) (node (lf 111225898279994892218925104) (lf 747680009300525078) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 112711552966797) (lf 6862891436130552741904) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433767) (lf 8043744286519220420662) (lf 1433767) (lf 1433767)) (node (lf 5436416017) (lf 17247944786) (lf 5436416017) (lf 5436416017)) (node (lf 2105593) (lf 882795694703280164) (lf 2105593) (lf 2105593))) (node (node (lf 1252047979033067543) (lf 7379517368183718068248) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825655849) (lf 9298276023513268551766) (lf 3825655849) (lf 3825655849)) (node (lf 6376087635) (lf 7305658327697637818380) (lf 6376087635) (lf 6376087635)) (node (lf 3309863) (lf 129750560325740) (lf 3309863) (lf 3309863))) (node (node (lf 990895282853224588) (lf 7822320292945868685340) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325179) (lf 1044923633632083980) (lf 17114325179) (lf 17114325179)) (node (lf 1810641) (lf 882787994900283412) (lf 1810641) (lf 1810641)) (lf 3277139))) (node (node (node (lf 40134926016521) (lf 963857187447529502) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160357) (lf 9150512894450206359592) (lf 128105521160357) (lf 128105521160357)) (node (lf 7181295693) (lf 747687700647411745) (lf 7181295693) (lf 7181295693)) (node (lf 1684415537923153974) (lf 6125057707475405668378) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 9961593105863934074890) (lf 7527046280379342618640) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 7583703081) (lf 8043744288718243676218) (lf 7583703081) (lf 7583703081)) (node (lf 185823505596499) (lf 6051171642093026263048) (lf 185823505596499) (lf 185823505596499)) (node (lf 3514795) (lf 90168141709348) (lf 3514795) (lf 3514795))) (node (node (lf 31337759301641) (lf 9371927857734559154200) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416524441) (lf 10805583892) (lf 12416524441) (lf 12416524441)) (node (lf 6241820701) (lf 78070828662798) (lf 6241820701) (lf 6241820701)) (lf 3506479)) (node (node (lf 122606218043535) (lf 9372080982320913285148) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564849) (lf 1157516373229092878) (lf 1564849) (lf 1564849)) (node (lf 1621361843598065704) (lf 84670582833172) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3309923))) (node (node (node (lf 92919001391241) (lf 918844280247222307) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403915789) (lf 7527172396562072010796) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167947789) (lf 1044926383820439590) (lf 5167947789) (lf 5167947789)) (node (lf 69827377979499) (lf 882790194863439898) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 9346855575561) (lf 8043744265628499492880) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482899) (lf 9150512912042392404040) (lf 1482899) (lf 1482899)) (node (lf 14765695172) (lf 693629117190586376) (lf 14765695172) (lf 14765695172)) (node (lf 3178773) (lf 1044926380800540710) (lf 3178773) (lf 3178773))) (node (node (lf 50031738724379) (lf 8043492070646436053020) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 747686057956655112) (lf 4094124061) (lf 4094124061)) (node (lf 6376087639) (lf 8707556835206096961550) (lf 6376087639) (lf 6376087639)) (lf 3506497)) (node (node (lf 319523) (lf 8043600158137004769310) (lf 319523) (lf 319523)) (node (lf 1459212463857270853) (lf 88521021014036) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 68726792478765) (lf 107757643005972) (lf 68726792478765) (lf 68726792478765)) (lf 3277173))) (node (node (node (lf 1155085) (lf 1080983764853276707) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 9371765743541136310324) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 141300398456900) (lf 6375989319) (lf 6375989319)) (node (lf 1153060608667254972) (lf 1044919783730774042) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 7674638256168252833928) (lf 7822131139562495524888) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65424767508519) (lf 9298140910026889052236) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901717) (lf 6124958620587021942796) (lf 8120901717) (lf 8120901717)) (node (lf 3473693) (lf 1062958370959016006) (lf 3473693) (lf 3473693))) (node (node (lf 981886983952629915) (lf 8043564128240474112028) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091053) (lf 88519813840904) (lf 16980091053) (lf 16980091053)) (node (lf 17114587343) (lf 891790797048430606) (lf 17114587343) (lf 17114587343)) (lf 3490121)) (node (node (lf 1324087979945549858) (lf 8043735266125826129950) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 179226167279687) (lf 17247944724) (lf 179226167279687) (lf 179226167279687)) (node (lf 1135039063399170220) (lf 6125012669280108625942) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3375485)))) (node (node (node (node (lf 10134560903) (lf 954846689523687448) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824421) (lf 8043618178033072422952) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 88521021472794) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727597867093) (lf 882787998121885718) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918828892453732493) (lf 9371648630159615164432) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819226791) (lf 9372026953419035902006) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 141302814376040) (lf 16174948559) (lf 16174948559)) (node (lf 3195139) (lf 891802893958037540) (lf 3195139) (lf 3195139))) (node (node (lf 118208171548823) (lf 7527172385566955733016) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639449) (lf 9372026973210245202010) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694811) (lf 747674512145039372) (lf 67626072694811) (lf 67626072694811)) (lf 3457321)) (node (node (lf 52228882915351) (lf 9298077833243826683932) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 141296640360460) (lf 12819226783) (lf 12819226783)) (node (lf 2105561) (lf 82471156891668) (lf 2105561) (lf 2105561)) (lf 3318163))) (node (node (node (lf 1188989886728896521) (lf 981877083783626787) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8560118009301034123428) (lf 9150566937645734903848) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7181279243) (lf 882795697723179044) (lf 7181279243) (lf 7181279243)) (node (lf 66528440393833) (lf 8707601877799440515098) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 96217938927759) (lf 7379517363785671557136) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702673) (lf 9371927876426256826426) (lf 11879702673) (lf 11879702673)) (node (lf 51132995624981) (lf 693629111150739464) (lf 51132995624981) (lf 51132995624981)) (node (lf 3211529) (lf 882796794214907942) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462601) (lf 9298275989428408090648) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 10805583988) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 5682272792713718054926) (lf 14832853205) (lf 14832853205)) (lf 3359031)) (node (node (lf 8191210140627843104910) (lf 7895963155152276619294) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548465) (lf 88520216166414) (lf 1548465) (lf 1548465)) (node (lf 136904835670185) (lf 90165456699412) (lf 136904835670185) (lf 136904835670185)) (lf 3342697))) (node (node (node (lf 6198790635083801870468) (lf 981896874993221667) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90673421238059478307602444) (lf 9150503889449974857772) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 141298385190950) (lf 130306960629957) (lf 130306960629957)) (node (lf 69827243499579) (lf 882790197279359002) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 26939175837705) (lf 5829873772398985314328) (lf 26939175837705) (lf 26939175837705)) (node (lf 1532051) (lf 9150566955237920948296) (lf 1532051) (lf 1532051)) (node (lf 47834326425623) (lf 738665113867026440) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277079) (lf 91267384901670) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707979) (lf 9371657643955939688476) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107765) (lf 891801246032773128) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 6125057700878335901710) (lf 6376054863) (lf 6376054863)) (lf 3195205)) (node (node (lf 1315079681179164706) (lf 7600896314765679738910) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 117111747322053) (lf 91270269943828) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129722466349) (lf 108859839004692) (lf 62129722466349) (lf 62129722466349)) (lf 3252619))) (node (node (node (lf 42334217805837) (lf 1135039055815114787) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770711055) (lf 9371864822732938641460) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322848423588720590862) (lf 141300398506052) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 14093889002893577470046) (lf 84670315135002) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 29139004497941) (lf 6715371531134182948888) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437260579666835849238) (lf 9298276018015710412876) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 8120901657) (lf 747674506507747340) (lf 8120901657) (lf 8120901657)) (node (lf 3440927) (lf 1062958371898753094) (lf 3440927) (lf 3440927))) (node (node (lf 15944730714125) (lf 7379517370382741323804) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341807) (lf 141296639574028) (lf 4228341807) (lf 4228341807)) (node (lf 778329) (lf 78073110872078) (lf 778329) (lf 778329)) (lf 3244363)) (node (node (lf 819750800968704134) (lf 9150566932148176764958) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118210990497927) (lf 1157515274254319638) (lf 118210990497927) (lf 118210990497927)) (node (lf 16174932143) (lf 8559982887014198624278) (lf 16174932143) (lf 16174932143)) (lf 3473789))))) (node (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 9372080983420424912926) (lf 1384489) (lf 1384489)) (node (lf 117661570228358) (lf 1157552657650221078) (lf 117661570228358) (lf 117661570228358)) (node (lf 139654084542638) (lf 7305649325995941199894) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 95117487743109) (lf 7379382255796850196496) (lf 95117487743109) (lf 95117487743109)) (node (lf 1360121175480778766) (lf 8855337975369133785142) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1712209) (lf 108862456643654) (lf 1712209) (lf 1712209)) (node (lf 2105473) (lf 747687703600218148) (lf 2105473) (lf 2105473))) (node (node (lf 1243039680132481045) (lf 9297915701458217795608) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819292327) (lf 9372081009808703979598) (lf 12819292327) (lf 12819292327)) (node (lf 14564368585) (lf 6051225687487578062860) (lf 14564368585) (lf 14564368585)) (node (lf 3260709) (lf 7919796306) (lf 3260709) (lf 3260709))) (node (node (lf 85837127663781805736280084) (lf 7527109337371195686940) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341879) (lf 1157515273583230988) (lf 8523341879) (lf 8523341879)) (node (lf 106390194915959185433296928) (lf 1062927585573175310) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457357))) (node (node (node (lf 13355835527) (lf 954848888546943004) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289447) (lf 8043681228427855724584) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 1157554856941944858) (lf 128107132035269) (lf 128107132035269)) (node (lf 1675405039931916340) (lf 1062931982679949334) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 25839664226315) (lf 7895918111459421437968) (lf 25839664226315) (lf 25839664226315)) (node (lf 3288719401) (lf 9298059835337991585850) (lf 3288719401) (lf 3288719401)) (node (lf 16174948553) (lf 141303082860652) (lf 16174948553) (lf 16174948553)) (node (lf 3293443) (lf 90167738777636) (lf 3293443) (lf 3293443))) (node (node (lf 7895918115861830975622) (lf 8043699234030272217112) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639157) (lf 9372063014101892137072) (lf 12416639157) (lf 12416639157)) (node (lf 122060556427418) (lf 1062926485121810444) (lf 122060556427418) (lf 122060556427418)) (lf 3457325)) (node (node (lf 52228882882575) (lf 8043744272225569259548) (lf 52228882882575) (lf 52228882882575)) (node (lf 516145) (lf 141296773791758) (lf 516145) (lf 516145)) (node (lf 876579) (lf 882790193923571732) (lf 876579) (lf 876579)) (lf 3490145))) (node (node (node (lf 92919001325703) (lf 981880382318559267) (lf 92919001325703) (lf 92919001325703)) (node (lf 12550791341) (lf 9372062974519473537064) (lf 12550791341) (lf 12550791341)) (node (lf 1486246157188972620) (lf 90170759004196) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 113643749955258445145505848) (lf 7305658335394219212826) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 113811198697607) (lf 8043681215233716191248) (lf 113811198697607) (lf 113811198697607)) (node (lf 16174686377) (lf 9372062984415078187066) (lf 16174686377) (lf 16174686377)) (node (lf 51132995510293) (lf 675614718815289352) (lf 51132995510293) (lf 51132995510293)) (node (lf 3244303) (lf 891803993469665318) (lf 3244303) (lf 3244303))) (node (node (lf 7969822190145161576584) (lf 6641539521041959993372) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548475) (lf 725157614459142152) (lf 1548475) (lf 1548475)) (node (lf 16980353237) (lf 675618017215954958) (lf 16980353237) (lf 16980353237)) (lf 3359035)) (node (node (lf 270361) (lf 9371720695450234617886) (lf 270361) (lf 270361)) (node (lf 2105529) (lf 141296774578190) (lf 2105529) (lf 2105529)) (node (lf 1117024664621220008) (lf 882796790993436692) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3408241))) (node (node (node (lf 7379454317793767399556) (lf 981897974504865827) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611185293) (lf 9298276000423524368428) (lf 11611185293) (lf 11611185293)) (node (lf 1062963875027648652) (lf 141298385240102) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 68727329366109) (lf 891797396534116378) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 82209907429036952849055752) (lf 8043483061248158040088) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11363716799950966136868) (lf 9372026963314640552008) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 999917878962077846) (lf 74774575988744) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3490073) (lf 107759924822084) (lf 3490073) (lf 3490073))) (node (node (lf 102815008792731) (lf 8855193845887406506012) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107373) (lf 1157552656710696968) (lf 12685107373) (lf 12685107373)) (node (lf 8523603999) (lf 747675608972312590) (lf 8523603999) (lf 8523603999)) (lf 3211591)) (node (node (lf 98967590600869) (lf 9371783745845017919518) (lf 98967590600869) (lf 98967590600869)) (node (lf 116561655931012) (lf 141300532297748) (lf 116561655931012) (lf 116561655931012)) (node (lf 139104396091597) (lf 127551536955412) (lf 139104396091597) (lf 139104396091597)) (lf 3449251)))) (node (node (node (node (lf 9463472261) (lf 684626310546522128) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 7379508369780556333096) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 141297311465494) (lf 48933166964745) (lf 48933166964745)) (node (lf 13577380161132188991536) (lf 7231871356900223533078) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 95118293049477) (lf 5829873768000938803216) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 9371864823832450269238) (lf 11879702695) (lf 11879702695)) (node (lf 7583965261) (lf 10805477458) (lf 7583965261) (lf 7583965261)) (node (lf 1056881) (lf 747687706016137252) (lf 1056881) (lf 1056881))) (node (node (lf 47830836387863) (lf 7379481339386699038744) (lf 47830836387863) (lf 47830836387863)) (node (lf 855785096552431766) (lf 9150666042126304673878) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564270233) (lf 7305649320498383061004) (lf 14564270233) (lf 14564270233)) (node (lf 3211559) (lf 127551537053800) (lf 3211559) (lf 3211559))) (node (node (lf 846764701413228684) (lf 9150422815860589019164) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325111) (lf 891801246301208588) (lf 12819325111) (lf 12819325111)) (node (lf 2105567) (lf 693636807732150292) (lf 2105567) (lf 2105567)) (lf 3162451))) (node (node (node (lf 1122313) (lf 783713199668355102) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 9298077839840896450600) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 141297579900954) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528440148023) (lf 1062931983619686422) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 25840603750411) (lf 8043537100045640073232) (lf 25840603750411) (lf 25840603750411)) (node (lf 3288702993) (lf 9371864826031473524794) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846528083) (lf 5682227753418909384712) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3416479) (lf 1062939679932645412) (lf 3416479) (lf 3416479))) (node (node (lf 7896026205551422750854) (lf 8043735262827291246616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416622761) (lf 88519813898248) (lf 12416622761) (lf 12416622761)) (node (lf 8389369947) (lf 738668406630416398) (lf 8389369947) (lf 8389369947)) (lf 3408175)) (node (node (lf 86441664369572614550798350) (lf 9371927859933582409756) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 96718788214909369626001440) (lf 738678859104550926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528037642281) (lf 1062934181702746132) (lf 66528037642281) (lf 66528037642281)) (lf 3195235))) (node (node (node (lf 92919001325701) (lf 954865381221548067) (lf 92919001325701) (lf 92919001325701)) (node (lf 1523884) (lf 9150404810258172526636) (lf 1523884) (lf 1523884)) (node (lf 1486246157188972554) (lf 891803996489564198) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 140754200232120) (lf 747682208457998362) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 927837191354318991) (lf 9371864802941729341456) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1499317) (lf 9298077857433082495048) (lf 1499317) (lf 1499317)) (node (lf 120960776315076) (lf 693629114908885000) (lf 120960776315076) (lf 120960776315076)) (node (lf 3457297) (lf 91267250405414) (lf 3457297) (lf 3457297))) (node (node (lf 32437673631771) (lf 7600770212876601507868) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532059) (lf 725162012505718792) (lf 1532059) (lf 1532059)) (node (lf 16980353181) (lf 6125012664882062114830) (lf 16980353181) (lf 16980353181)) (lf 3408193)) (node (node (lf 1319065) (lf 8043591150937750011934) (lf 1319065) (lf 1319065)) (node (lf 9445588753034933305504) (lf 88520752545812) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1941613) (lf 91267250044948) (lf 1941613) (lf 1941613)) (lf 3506545))) (node (node (node (lf 1812062219) (lf 981902372551442467) (lf 1812062219) (lf 1812062219)) (node (lf 15906218125) (lf 9297996778346138517550) (lf 15906218125) (lf 15906218125)) (node (lf 1695823) (lf 141300398178372) (lf 1695823) (lf 1695823)) (node (lf 114852675792886373586534460) (lf 84670180638746) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7674566190327676371080) (lf 6862900447727854010392) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685058213) (lf 9298113888429124780108) (lf 12685058213) (lf 12685058213)) (node (lf 122060220711062) (lf 74774978920456) (lf 122060220711062) (lf 122060220711062)) (node (lf 3375389) (lf 1062957272387125316) (lf 3375389) (lf 3375389))) (node (node (lf 120407194820755) (lf 9371720694350722990108) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685058205) (lf 141296371925000) (lf 12685058205) (lf 12685058205)) (node (lf 14967038159) (lf 882783597793673230) (lf 14967038159) (lf 14967038159)) (lf 3342663)) (node (node (lf 1368103) (lf 8043699237328807100446) (lf 1368103) (lf 1368103)) (node (lf 1468220762757857351) (lf 129753177489428) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 138554573168844) (lf 8188231700) (lf 138554573168844) (lf 138554573168844)) (lf 3187075)))) (node (node (node (node (lf 13221601413) (lf 981863889644052496) (lf 13221601413) (lf 13221601413)) (node (lf 89464347826477860678582308) (lf 9150404808059149271080) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 99135754527527676485877768) (lf 747686059164614682) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175177961) (lf 747680009434742806) (lf 16175177961) (lf 16175177961))) (node (node (lf 774704907479523460) (lf 7379400270195359711248) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819226767) (lf 9371909859828724056118) (lf 12819226767) (lf 12819226767)) (node (lf 7583965201) (lf 10805526610) (lf 7583965201) (lf 7583965201)) (node (lf 2105585) (lf 882795694837497892) (lf 2105585) (lf 2105585))) (node (node (lf 1252047979033116695) (lf 9371765728147973521432) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825655833) (lf 9372081014206750490710) (lf 3825655833) (lf 3825655833)) (node (lf 6376087579) (lf 747674509460684812) (lf 6376087579) (lf 6376087579)) (node (lf 3326247) (lf 8188248180) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 8043681221830785957916) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 1157552656979132428) (lf 12819292335) (lf 12819292335)) (node (lf 2105565) (lf 891795194289242132) (lf 2105565) (lf 2105565)) (lf 3293523))) (node (node (node (lf 40134926082057) (lf 981871586225446942) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 8043744278822639026216) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302231051) (lf 747687708901818404) (lf 5302231051) (lf 5302231051)) (node (lf 1684412239320891446) (lf 7231862351899992031258) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 9961593105864873598986) (lf 8043555114444149587984) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7583703057) (lf 8855419042361449857082) (lf 7583703057) (lf 7583703057)) (node (lf 1744981) (lf 639585921662042120) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 90168141725732) (lf 3547567) (lf 3547567))) (node (node (lf 84628054252200188107210772) (lf 9150666008041444212760) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622825) (lf 141302814277665) (lf 16711622825) (lf 16711622825)) (node (lf 8389369933) (lf 1062927584632930318) (lf 8389369933) (lf 8389369933)) (lf 3522863)) (node (node (lf 7010483411371519295630) (lf 6715371534432717832222) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564833) (lf 882794047180668942) (lf 1564833) (lf 1564833)) (node (lf 136905372803273) (lf 747687700647411732) (lf 136905372803273) (lf 136905372803273)) (lf 3342691))) (node (node (node (lf 110511187435657) (lf 981894675969933347) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068316686594672459788) (lf 9150485875051465343020) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7315496973) (lf 1157552658723962918) (lf 7315496973) (lf 7315496973)) (node (lf 69827377979483) (lf 8560172040397571784730) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 26939175854093) (lf 9371909838938003128336) (lf 26939175854093) (lf 26939175854093)) (node (lf 12550856851) (lf 8855401035659521736776) (lf 12550856851) (lf 12550856851)) (node (lf 120960776315076) (lf 693629117324804104) (lf 120960776315076) (lf 120960776315076)) (node (lf 3277077) (lf 1044926381203193894) (lf 3277077) (lf 3277077))) (node (node (lf 32437673615371) (lf 8855148809891132719132) (lf 32437673615371) (lf 32437673615371)) (node (lf 8389107771) (lf 1157516372826439688) (lf 8389107771) (lf 8389107771)) (node (lf 6376087631) (lf 693632415725469710) (lf 6376087631) (lf 6376087631)) (lf 3522881)) (node (node (lf 1351717) (lf 9371765731446508404766) (lf 1351717) (lf 1351717)) (node (lf 178125984563269) (lf 84671052595220) (lf 178125984563269) (lf 178125984563269)) (node (lf 59930564993069) (lf 107760058925076) (lf 59930564993069) (lf 59930564993069)) (lf 3309941))) (node (node (node (lf 24740957921293) (lf 1117012562409111587) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 8043618184630142189620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302181903) (lf 107762945015876) (lf 5302181903) (lf 5302181903)) (node (lf 1153060608667254972) (lf 1044919783864991770) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10403111059) (lf 7895918115857467949080) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 9150666036628746534988) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385241) (lf 639588120685297676) (lf 5973385241) (lf 5973385241)) (node (lf 3490077) (lf 108859436449862) (lf 3490077) (lf 3490077))) (node (node (lf 981886983818403986) (lf 6862999529118679597084) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16980091037) (lf 141296371974152) (lf 16980091037) (lf 16980091037)) (node (lf 14966972575) (lf 891790799330131982) (lf 14966972575) (lf 14966972575)) (lf 3539273)) (node (node (lf 1324087980348203042) (lf 9371900839435329765406) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 179226167328839) (lf 17247977492) (lf 179226167328839) (lf 179226167328839)) (node (lf 138554371571884) (lf 7231817313704694988822) (lf 138554371571884) (lf 138554371571884)) (lf 3391869)))) (node (node (node (node (lf 11208302727) (lf 981868287690563608) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335525) (lf 9297996775047603634216) (lf 101716168335525) (lf 101716168335525)) (node (lf 110514274869385) (lf 141297579606042) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727597867061) (lf 8560181045397803286550) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918828892453707908) (lf 6198817656675055681552) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745419407) (lf 9298276005921082507318) (lf 11745419407) (lf 11745419407)) (node (lf 14027448465) (lf 141302814392424) (lf 14027448465) (lf 14027448465)) (node (lf 3219847) (lf 891802894092255268) (lf 3219847) (lf 3219847))) (node (node (lf 118209782161559) (lf 7822320290746845429784) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639541) (lf 9298276025712291807322) (lf 8120639541) (lf 8120639541)) (node (lf 8255135771) (lf 882782498282045452) (lf 8255135771) (lf 8255135771)) (lf 3506473)) (node (node (lf 34636696870927) (lf 9371864809538799108124) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 88520082243596) (lf 17114325167) (lf 17114325167)) (node (lf 1777825) (lf 82471291109396) (lf 1777825) (lf 1777825)) (lf 3375457))) (node (node (node (lf 1188989886728962057) (lf 918828887084204067) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8560081976655523119240) (lf 9298140890235679752232) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7181393999) (lf 891802896977936420) (lf 7181393999) (lf 7181393999)) (node (lf 66528440393817) (lf 738675009069023258) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 113810124972175) (lf 9371765723749927010320) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686313) (lf 9150666026733141884986) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158341) (lf 74774575480840) (lf 64327135158341) (lf 64327135158341)) (node (lf 3293449) (lf 882796794349125670) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507017) (lf 9372080980121890029592) (lf 119307280507017) (lf 119307280507017)) (node (lf 67624059232283) (lf 17247977505) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853197) (lf 6051207674188580175886) (lf 14832853197) (lf 14832853197)) (lf 3408183)) (node (node (lf 8191210140627843072142) (lf 8043537107742221467678) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548449) (lf 141296774299662) (lf 1548449) (lf 1548449)) (node (lf 136355549880520) (lf 1062939679260966932) (lf 136355549880520) (lf 136355549880520)) (lf 3178861))) (node (node (node (lf 7379382255801213173892) (lf 1080976068271767587) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686309) (lf 9371864818334892130348) (lf 11879686309) (lf 11879686309)) (node (lf 130305886822541) (lf 91270270599206) (lf 130305886822541) (lf 130305886822541)) (node (lf 13946297033705294348346) (lf 882790197547794458) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 82208726765350394861289480) (lf 6198808653873847435288) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 102266796671122) (lf 9298140907827865796680) (lf 102266796671122) (lf 102266796671122)) (node (lf 65426781003799) (lf 747672312719130632) (lf 65426781003799) (lf 65426781003799)) (node (lf 3293463) (lf 91267653337126) (lf 3293463) (lf 3293463))) (node (node (lf 10404368998033204142090) (lf 6862945485923151052828) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094009373) (lf 1157533965012746248) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 738668409717555214) (lf 8523604055) (lf 8523604055)) (lf 3227973)) (node (node (lf 1315079681447600162) (lf 8043618172535514284062) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 112713432342661) (lf 141298384551956) (lf 112713432342661) (lf 112713432342661)) (node (lf 68726792233005) (lf 129749620506644) (lf 68726792233005) (lf 68726792233005)) (lf 3277175))) (node (node (node (lf 9887797112474236461066) (lf 1135043453861691427) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11142112670088899641358) (lf 8043744285419708792884) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448519) (lf 108862456348742) (lf 14027448519) (lf 14027448519)) (node (lf 115457138711704186634616894) (lf 84670583570458) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 46731190542357) (lf 7379454317788934766616) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544570728486) (lf 9372062994310682837068) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564384981) (lf 76971317035020) (lf 14564384981) (lf 14564384981)) (node (lf 3490079) (lf 108859570946118) (lf 3490079) (lf 3490079))) (node (node (lf 33537051025429) (lf 7896026204447548293148) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341791) (lf 725162012774154252) (lf 4228341791) (lf 4228341791)) (node (lf 778321) (lf 78073245089806) (lf 778321) (lf 778321)) (lf 3260747)) (node (node (lf 100067236446375) (lf 9298140884738121613342) (lf 100067236446375) (lf 100067236446375)) (node (lf 118211393151111) (lf 747686058896179222) (lf 118211393151111) (lf 118211393151111)) (node (lf 17114456239) (lf 693636813771980822) (lf 17114456239) (lf 17114456239)) (lf 3506557))))) (node (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 7527046293573482151976) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 1157554856673509398) (lf 1646665) (lf 1646665)) (node (lf 17047339182) (lf 738672807764066326) (lf 17047339182) (lf 17047339182))) (node (node (lf 95118293082253) (lf 7822104113566684741648) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 9150485880549023481910) (lf 11879702695) (lf 11879702695)) (node (lf 7583965263) (lf 108862456676422) (lf 7583965263) (lf 7583965263)) (node (lf 1056895) (lf 8560036937906308562980) (lf 1056895) (lf 1056895))) (node (node (lf 1243039680132513813) (lf 7379472332187444281368) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819292311) (lf 9371927890719907987540) (lf 12819292311) (lf 12819292311)) (node (lf 16711885013) (lf 693631313932140556) (lf 16711885013) (lf 16711885013)) (node (lf 3309861) (lf 8188231762) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736280076) (lf 7600896313666168111132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 747686058225090572) (lf 4228243487) (lf 4228243487)) (node (lf 1827037) (lf 78073245368334) (lf 1827037) (lf 1827037)) (lf 3490125))) (node (node (node (lf 11208417415) (lf 963856087935901724) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 9371846801737359360040) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595131529) (lf 88521021751322) (lf 128106595131529) (lf 128106595131529)) (node (lf 1675407238955171892) (lf 82471157383190) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 25840603766799) (lf 8043492064049366286352) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719377) (lf 9371846811632964010042) (lf 3288719377) (lf 3288719377)) (node (lf 14027399313) (lf 10805526644) (lf 14027399313) (lf 14027399313)) (node (lf 3318163) (lf 90167872995364) (lf 3318163) (lf 3318163))) (node (node (lf 7896026205551489900690) (lf 9150503878454858579992) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639145) (lf 9372081028500401651824) (lf 12416639145) (lf 12416639145)) (node (lf 14765744282) (lf 76974001897484) (lf 14765744282) (lf 14765744282)) (lf 3506477)) (node (node (lf 52231030431767) (lf 8855419025868775440412) (lf 52231030431767) (lf 52231030431767)) (node (lf 499769) (lf 725162012908371982) (lf 499769) (lf 499769)) (node (lf 23757406242) (lf 891797393312530452) (lf 23757406242) (lf 23757406242)) (lf 3514795))) (node (node (node (lf 110512261111943) (lf 954862082686615587) (lf 110512261111943) (lf 110512261111943)) (node (lf 12483674284) (lf 9372080988917983051816) (lf 12483674284) (lf 12483674284)) (node (lf 1486237360290627594) (lf 141298251022372) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 113643749955257345633878072) (lf 747682206042079258) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 783713206245908614) (lf 9150485859658302554128) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16174686353) (lf 9372080998813587701818) (lf 16174686353) (lf 16174686353)) (node (lf 64327135043605) (lf 675614719083724808) (lf 64327135043605) (lf 64327135043605)) (node (lf 3375377) (lf 891803993603883046) (lf 3375377) (lf 3375377))) (node (node (lf 972878685320454280) (lf 6862900449926877265948) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107355) (lf 1157503178686709768) (lf 12685107355) (lf 12685107355)) (node (lf 14832803997) (lf 675618017350172686) (lf 14832803997) (lf 14832803997)) (lf 3391803)) (node (node (lf 270353) (lf 6862972508620426952734) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 88520216461326) (lf 1450145) (lf 1450145)) (node (lf 8255283307) (lf 891803990382395412) (lf 8255283307) (lf 8255283307)) (lf 3441009))) (node (node (node (lf 1006739467) (lf 981901273039798307) (lf 1006739467) (lf 1006739467)) (node (lf 15906218149) (lf 9372080991117006307372) (lf 15906218149) (lf 15906218149)) (node (lf 1062970472298815628) (lf 891820489163980868) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 68727329366077) (lf 891797396802551834) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 79724190736521) (lf 9371648634557661675544) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363716797751741415444) (lf 9298276015816687157320) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 122060287959190) (lf 74774978641928) (lf 122060287959190) (lf 122060287959190)) (node (lf 3522841) (lf 107760059039812) (lf 3522841) (lf 3522841))) (node (node (lf 102814874558611) (lf 6862963500321660567580) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 1062938031873163272) (lf 12685107357) (lf 12685107357)) (node (lf 14967070935) (lf 747675611254013966) (lf 14967070935) (lf 14967070935)) (lf 3227975)) (node (node (lf 94569275629700) (lf 8043681222930297585694) (lf 94569275629700) (lf 94569275629700)) (node (lf 116561924366468) (lf 10805198868) (lf 116561924366468) (lf 116561924366468)) (node (lf 139104396091565) (lf 129750157590548) (lf 139104396091565) (lf 139104396091565)) (lf 3473785)))) (node (node (node (node (lf 11074084997) (lf 702640709056036880) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 7379517376979811090472) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259986953) (lf 88520753365014) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577380161132188794928) (lf 7305658333195195957270) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 112710479093893) (lf 6198808649475800924176) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 9371873831031705026614) (lf 12819226791) (lf 12819226791)) (node (lf 5436448785) (lf 17247928402) (lf 5436448785) (lf 5436448785)) (node (lf 2105599) (lf 747687706284572708) (lf 2105599) (lf 2105599))) (node (node (lf 47832447000599) (lf 7600842268271616311320) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 9298239994716249522262) (lf 1515577) (lf 1515577)) (node (lf 16711884953) (lf 738667310205927436) (lf 16711884953) (lf 16711884953)) (node (lf 3227943) (lf 127551537070184) (lf 3227943) (lf 3227943))) (node (node (lf 990895282853224602) (lf 9297996768450533867548) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325103) (lf 88520081948684) (lf 12819325103) (lf 12819325103)) (node (lf 1826977) (lf 738672804676943892) (lf 1826977) (lf 1826977)) (lf 3195219))) (node (node (node (lf 22541666230281) (lf 918821190502735902) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289445) (lf 9371864816135868874792) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 88521021800474) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826975031351) (lf 82471560314902) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 43433863667727) (lf 8855193839290336739344) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703085) (lf 8043708259921224646714) (lf 7583703085) (lf 7583703085)) (node (lf 185823237144659) (lf 630578720125583368) (lf 185823237144659) (lf 185823237144659)) (node (lf 3449251) (lf 1062939680201080868) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 8043744270026546003992) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 88520082333708) (lf 12416622745) (lf 12416622745)) (node (lf 6241869853) (lf 747675606019375118) (lf 6241869853) (lf 6241869853)) (lf 3440943)) (node (node (lf 86441664369572614550765582) (lf 9298239962830412316700) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564861) (lf 747686058359308302) (lf 1564861) (lf 1564861)) (node (lf 62129453998121) (lf 84670180179988) (lf 62129453998121) (lf 62129453998121)) (lf 3228003))) (node (node (node (lf 110511187370117) (lf 963872580610506787) (lf 110511187370117) (lf 110511187370117)) (node (lf 1523886) (lf 9371765739143089799212) (lf 1523886) (lf 1523886)) (node (lf 1679437) (lf 91270270304294) (lf 1679437) (lf 1679437)) (node (lf 1153058409375531192) (lf 747682208726433818) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 927837191354310790) (lf 8043708236831480463376) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12550840467) (lf 9371864833728054919240) (lf 12550840467) (lf 12550840467)) (node (lf 14765719765) (lf 8559982879317617229832) (lf 14765719765) (lf 14765719765)) (node (lf 3490065) (lf 91267384623142) (lf 3490065) (lf 3490065))) (node (node (lf 50029859676187) (lf 7822131141761518780444) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124085) (lf 725164211529007112) (lf 4094124085) (lf 4094124085)) (node (lf 9298154428528259072156) (lf 7305604285601620901902) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3440961)) (node (node (lf 1319057) (lf 6863008537417445982238) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 141297310679060) (lf 1613893) (lf 1613893)) (node (lf 68727060930667) (lf 91267384262676) (lf 68727060930667) (lf 68727060930667)) (lf 3539313))) (node (node (node (lf 122891) (lf 1135024762163740707) (lf 122891) (lf 122891)) (node (lf 130304007577765) (lf 9371783754641110941742) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 1157552660737228868) (lf 5436465223) (lf 5436465223)) (node (lf 140754468831420) (lf 84670314856474) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 7674638256168252850316) (lf 7379409281792660979736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103366442524836) (lf 9371900864724097204300) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120901719) (lf 74774978936840) (lf 8120901719) (lf 8120901719)) (node (lf 3391773) (lf 107760327753796) (lf 3391773) (lf 3391773))) (node (node (lf 837756402579759250) (lf 6862972507520915324956) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16980091061) (lf 88519813808136) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 882783600075374606) (lf 17114587351) (lf 17114587351)) (lf 3424585)) (node (node (lf 10846928735012546469922) (lf 9371864810638310735902) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1468220762757857351) (lf 141303082745876) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 138554573168812) (lf 8188248084) (lf 138554573168812) (lf 138554573168812)) (lf 3219847)))) (node (node (node (node (lf 13221798021) (lf 702645107102547992) (lf 13221798021) (lf 13221798021)) (node (lf 89464347826477860678582280) (lf 9371765736944066543656) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485861384) (lf 882794047985975322) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175177905) (lf 747680009703178262) (lf 16175177905) (lf 16175177905))) (node (node (lf 918820095555379332) (lf 7600761199080276983824) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1564847) (lf 9150666024534118629430) (lf 1564847) (lf 1564847)) (node (lf 14027448525) (lf 17247977554) (lf 14027448525) (lf 14027448525)) (node (lf 3162371) (lf 882795695105933348) (lf 3162371) (lf 3162371))) (node (node (lf 100615582834835) (lf 7379535382582227583000) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639543) (lf 9150666044325327929434) (lf 8120639543) (lf 8120639543)) (node (lf 8255135827) (lf 747674511742386188) (lf 8255135827) (lf 8255135827)) (lf 3375401)) (node (node (lf 17044242358287) (lf 9371846795140289593372) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292319) (lf 1157554856002420748) (lf 12819292319) (lf 12819292319)) (node (lf 1810593) (lf 82468875190292) (lf 1810593) (lf 1810593)) (lf 3342675))) (node (node (node (lf 1188972293469110281) (lf 918826688060915747) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 128105521160329) (lf 8855401018067335692328) (lf 128105521160329) (lf 128105521160329)) (node (lf 7181393997) (lf 747687706754334756) (lf 7181393997) (lf 7181393997)) (node (lf 1684415537855774774) (lf 7305649328194964455450) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 96216999387271) (lf 7379481334988652527632) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702701) (lf 9150566947541339553850) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369429) (lf 639585922064695304) (lf 48933972369429) (lf 48933972369429)) (node (lf 3383707) (lf 7305793449980110340134) (lf 3383707) (lf 3383707))) (node (node (lf 84628054252200188107210760) (lf 9298239960631389061144) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 141303082745889) (lf 16711622809) (lf 16711622809)) (node (lf 6241755165) (lf 78073110364174) (lf 6241755165) (lf 6241755165)) (lf 3391797)) (node (node (lf 8191075032088930599054) (lf 6862945487022662680606) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105535) (lf 1157532865903755278) (lf 2105535) (lf 2105535)) (node (lf 136905372803241) (lf 882795691481792532) (lf 136905372803241) (lf 136905372803241)) (lf 3211625))) (node (node (node (lf 110512261177481) (lf 1080973869248479267) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068532865974057410596) (lf 8043699245025388494892) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 59928551661581) (lf 1157554857747251238) (lf 59928551661581) (lf 59928551661581)) (node (lf 69827377979451) (lf 8707745992987516633114) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 44531361898509) (lf 9372026932528314974224) (lf 44531361898509) (lf 44531361898509)) (node (lf 1532087) (lf 9150548940839411433544) (lf 1532087) (lf 1532087)) (node (lf 1761367) (lf 693629117593239560) (lf 1761367) (lf 1761367)) (node (lf 3326229) (lf 1062940779310055462) (lf 3326229) (lf 3326229))) (node (node (lf 50029859659787) (lf 9150296715071022415900) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094074925) (lf 882794046778015752) (lf 4094074925) (lf 4094074925)) (node (lf 8523604059) (lf 693632415859687438) (lf 8523604059) (lf 8523604059)) (lf 3547567)) (node (node (lf 29140078370853) (lf 7379535385880762466334) (lf 29140078370853) (lf 29140078370853)) (node (lf 178126521434181) (lf 90170758299668) (lf 178126521434181) (lf 178126521434181)) (node (lf 68727060930637) (lf 107760327360532) (lf 68727060930637) (lf 68727060930637)) (lf 3342709))) (node (node (node (lf 42333143965709) (lf 1135026961187029027) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 7822320306140008218676) (lf 1433647) (lf 1433647)) (node (lf 6375989263) (lf 141300398473284) (lf 6375989263) (lf 6375989263)) (node (lf 2089087) (lf 1044919784133427226) (lf 2089087) (lf 2089087))) (node (node (lf 1237139) (lf 8043492068447412797464) (lf 1237139) (lf 1237139)) (node (lf 65425170161703) (lf 9298239989218691383372) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901705) (lf 675616911396077580) (lf 8120901705) (lf 8120901705)) (node (lf 3359007) (lf 108859839103046) (lf 3359007) (lf 3359007))) (node (node (lf 981886983952621714) (lf 7379508363183486566428) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564735) (lf 725157614727577612) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 891790799464349710) (lf 17114587295) (lf 17114587295)) (lf 3162443)) (node (node (lf 100617059377319) (lf 8043744273325080887326) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 725164212468531222) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114734799) (lf 7305604289999667413014) (lf 17114734799) (lf 17114734799)) (lf 3416479)))) (node (node (node (node (lf 13355786375) (lf 1134990677302861848) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 7600959370658021179432) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 1044923634571608090) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528305913909) (lf 891795197510860822) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7527046286980976582788) (lf 6862900443329807499280) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12819226767) (lf 9372062982216054931510) (lf 12819226767) (lf 12819226767)) (node (lf 14027432137) (lf 141302814425192) (lf 14027432137) (lf 14027432137)) (node (lf 3227907) (lf 891802894360690724) (lf 3227907) (lf 3227907))) (node (node (lf 118208171532435) (lf 7896107267041817853976) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825541145) (lf 9372063002007264231514) (lf 3825541145) (lf 3825541145)) (node (lf 14899970267) (lf 882782500966400012) (lf 14899970267) (lf 14899970267)) (lf 3522857)) (node (node (lf 52228882915343) (lf 8043708243428550230044) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 88520082276364) (lf 17114325151) (lf 17114325151)) (node (lf 2105553) (lf 82471559544852) (lf 2105553) (lf 2105553)) (lf 3408225))) (node (node (node (lf 84122371432583) (lf 981879282806915107) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118005452542083208) (lf 9298239969427482083368) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6107553803) (lf 1044925284308811812) (lf 6107553803) (lf 6107553803)) (node (lf 66528440393785) (lf 738675009203240986) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 113811198713999) (lf 7379535378184181071888) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686289) (lf 9298239979323086733370) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 74774978134024) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 882796794617561126) (lf 3178765) (lf 3178765))) (node (node (lf 119309428007063) (lf 6198817663272125448220) (lf 119309428007063) (lf 119309428007063)) (node (lf 67624193450011) (lf 10805583994) (lf 67624193450011) (lf 67624193450011)) (node (lf 16980353243) (lf 7231799294908138962958) (lf 16980353243) (lf 16980353243)) (lf 3424567)) (node (node (lf 1318945) (lf 8855193846986918133790) (lf 1318945) (lf 1318945)) (node (lf 2105533) (lf 1157552657113350158) (lf 2105533) (lf 2105533)) (node (lf 136355549880488) (lf 90167738400788) (lf 136355549880488) (lf 136355549880488)) (lf 3244397))) (node (node (node (lf 7379454313395251101828) (lf 1117004865827602467) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686285) (lf 9371900847131911159852) (lf 11879686285) (lf 11879686285)) (node (lf 130306960629901) (lf 91268123115558) (lf 130306960629901) (lf 130306960629901)) (node (lf 13946306040904549089338) (lf 891797394118197274) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 82209907356971112272592904) (lf 6862891440528599253016) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1482805) (lf 9371927884122838220872) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 747672312853348360) (lf 65426780905495) (lf 65426780905495)) (node (lf 3408153) (lf 91267653353510) (lf 3408153) (lf 3408153))) (node (node (lf 10404369013426366930954) (lf 7379454319987958022172) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8389107757) (lf 88519813513224) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 738668411999256590) (lf 6376054815) (lf 6376054815)) (lf 3260741)) (node (node (lf 99517413531813) (lf 8855274911780210950174) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111478853765) (lf 107762944606228) (lf 117111478853765) (lf 117111478853765)) (node (lf 13429788193594314408012) (lf 7919517716) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3375481))) (node (node (node (lf 9887797121270329483274) (lf 1144052852273938467) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1360121175547961382) (lf 9372026952319524274228) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14027448463) (lf 1157552660871446598) (lf 14027448463) (lf 14027448463)) (node (lf 14093889002893577273406) (lf 84670583586842) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 46732801155093) (lf 7895963151853741735960) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639143) (lf 9372081008709192351820) (lf 12416639143) (lf 12416639143)) (node (lf 14564384969) (lf 76973598736396) (lf 14564384969) (lf 14564384969)) (node (lf 3522847) (lf 127551536955474) (lf 3522847) (lf 3522847))) (node (node (lf 51129237069845) (lf 8043600157037493141532) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341883) (lf 1157507577001721868) (lf 8523341883) (lf 8523341883)) (node (lf 761937) (lf 78073513525262) (lf 761937) (lf 761937)) (lf 3293515)) (node (node (lf 95668787273862) (lf 9371927861033094037534) (lf 95668787273862) (lf 95668787273862)) (node (lf 117661570236615) (lf 882794047717539862) (lf 117661570236615) (lf 117661570236615)) (node (lf 17047617742) (lf 693636813906198550) (lf 17047617742) (lf 17047617742)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p28689 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ec0e28691154201cc07286c90d961b3435686af0d621bbc39186e10ea21e8c09b90151302024c52785d906be096280ac1090d221a3c55086850b1a0f2c1db853906c216140c383ad034e05240dc89d48c1b40443069015202540463478693153e166c1e583c506464074801460d8d1e1a4c54f8a910d222a8430d8b6d0d1e1a4c54f8a9109e61a44550861b0d0a191c3f186af0d961a5454d860d0bae2a342ec8a4f0996167c2ca9019202211ac2138c9aa02301cc04588bd038e4042306c4cb0d1e1a4c54f869515361a44550868516d2406430687c70d5e1f8c80e901b1522186c2798646a03b0c841918a1700b2245280dc4cb16d2326421390128c1b1a3c34a8a9b0d0a183280cc2b3056a285c02b88bca02f166c1e583c5028d4056265868f0d2a2a6c3488aa107b62a342eb8b69084e3262809c59b0b2a1352808c49501c9132e3478693153e1a54348859b0b2a17b426584f309ee2a44544900f87b61332806c2b5092a184a7b1c35b0cd9132e34a86910bda17bc347859507960efc7b184cb2017260404981928997132c2e6868f0d262a7c34a8a9b0d222a84342859b07960f1429c83610cda402c3fa83ab06420c8c3568a17122a1f140a3861300b212445444f638d1e1a4c54f86911542166c2ca861b1ec5402e1b085390c8e19b4804c7e1200f1fdc3fa5005a00222f40179003828e2452800c59f07960f2404580f29fff1c1c7fec79b0ec13fee7fb8a7289971a3c34a8a9b0d262a7c2d58a890d2217bc2f684cb08ba3fe61ed86910d1e2a843498a9f1522186c7f344cb8d1e1a5454d8693153e16b450b83c5077e132c7fbc1df05dd3fd635a86e689971a3c3498a9f0d222a84539861d191e166c2ca84cb18e62a4425f8bf097e72fcc31d8bea951f2a3c2b189d49fe70f547f8c5a70eb23fb63f687aa9fcf1a3c1df85950796064c4c08bf10b363f9c7f5891501fa3d8a7f5c59b07960f140a1801b028d3f9e347859507960f141df8feb1fda002c5f8819313023f9c1778fe89fd72e6c3478fef1fd626027f7c59507960efc0c94feb81f23fac6144fed98522e6c3478595077e0f2c0c889811fd705ec5f84fe9869a0b727f3c68f0b360f2c1e28f49001e2a440a380fd12291e4e03784488d47000c3c987c10d453f962cf859b002a00342174f7d8e161ae63f686b883eb3d4c0fa47158e2a3df41f94fe385c207727f0c6950d2217b2328c5b70ca13f7e15e81df04713f767ee835506a225aa7eec96706be263a7edc4ef0d160c5c1c0862d075a19147e2874e9f9f127c7e74fd98d1e18027ebc3b70b1a06ea0b3c16700153f560e5818e9fa70e547e8c1f7061923ae05580a911d53f3e1ed842a8c331a5425286189f9b2e245c583cc97b30f6c2a184628a7b1a5430c453b8a7614f41f3490f97b22f5c1e648f191e2029c4874fcb8e9a0eb27dfcfbf07593f261fc800a9f8f1ad43d44fc58d5e1f8a7e1c7f70e450b8e1bc82e28f4b1acc3d285849f830d7c3c3c5350bba096c22c87270f4e1e1a7dfc74b1003200c40046d98fde1b627dcc5191d510b8e1a78311075a3ee41714fbd8fee1cda7ddc241005610b27dcc7370fee1d327dbc1610f221ba63ed86e89f6b0af41b581df17072e145c183cc988b311462383cc9f6707347d4859b07991bc60c482e90de21ce63f287389f630dac15e83cc828307340a041b5839206d27d7cbdb17ba0f3233ac5490ce93eb60e481cd11d13dae7b586d89f57073428681449f5307340a24fa783920e440da4fa59ed61c327d1c77b0f211c3e3878fa18fb61b123a2c8030e891a0634385610d013e7e34386809f3b1fdc3774f9b8d1a18447ccc3ad0f921f2c3a84f978fee1f127cac26501291e2640187888f7b1fb43de4f939ea607c27c8c7ad0b4d1c4638886db8f821b6a7c7c5950b1a03e42914f8d8b3e165400d800b00223e2e006846a9f13146c7b84f8787920efc00b801504e93e162cf83cb0792022c077476b8f361daa7c1cf430e153e062368f22961b1a543498b0c8d571aac38a4f7f8e2a0fd47bec6ab0ed91b0e3f786c29ed311d47b44f7b83a63caa7bcc1d30d2a1a4c2de85bf080e08141f881f10ed61e6c3894f778d46000a7bac01100153dce34a86930b5e16c454b4b0d8b5e16c45864f7189b23dbe1fa84b31edb1d947b5c7ef0f1d3da62e48f228ef71f6c3bd4f6787b23d963ac86990d2f1a5c0014f63899e2a42384c6ab0e113d8679b878c9eaf1a543488f569e63000c79881dc8da71fb43694f5f80d205ec0af4f5d8036002a3cac79b0f291ec63d885a68c4318847adc5a709621ec63d88f598f821e4a7abc2670bdd3d5620d85bc9ea7169c38687ef0f593d4610481f29e9f00540054f4d81fe2fc27a5c04704813d262cd8595002e13527a3c17b020d3d163d885a69e871fb438046bf8fda1afa7a0c5c90d413c86790877a8d3f1f6c34f4f239e4611323bfc79b0efd3cfe012800a8d43112c3bd86a11e7b1a7c0014f239e461dea79dcf250ef13ce63bb8f378fda1d62794cf290e193cd62d387b30d4b1a9c35280029e6703dc010800a9e631c043f686969e5f00640054f2d87ea3cae3b28f298d3a1a6e34d80029e4f1eb4792c7ef0ec93c8e35087af8f5e169a790c7db0f5d3c7e02e80e708cd3c763f7870c9e371a5434782930c013c660e981f49e2f124415985af0c21) (q (ReplayFast.packedGroup 6 0x6a47f085cf077e0f2413a868f0d262bf434a8af90b1a0f2c1e283b7048608ec00e800d00161c3456785ab0eb2308407b8981180a06e402e89ef152b039c0cb8bbe8eb306a42e783c9078a090c11d801d1fc20efc13a800d0e4303e4005470d9fc20efc1e481a904ea003400585950796015c04b86f181f2063a2e7c1a91fc21a3c3498afd0d222bfc34a8af907920f1452e85d9193216ac2d68acf145e090c02b8051119a2a444ce80991fdd06a62e780130352079c13285ce87db0fb479385a68353173c03981d50d1e1a4c57e869115fe1a5457c868503522b3c27b84910b561a7452e81df14f618741ad831d0c8e1f84172c6ad0e6e0b9234ec2af0bb20d7c12d86131f2e1c8a0d4c68f0352015c34e88cc83531a3c3498afd0d222bfc2cd85950352186c2678aee8353173c009807303aa1a4c3478afd0d222bfc2cd83cb078a1a7446681a9133a027429c836103be29ec18e86f101f62d72378c1c30de106a62cf83c9079603c405085cf00e607547f0868f0d222bfc34a8af90d0a166c2ca83c5077e021c52e82af0bb20d7c59b8b6904b61c8439286b70d621bdc3fd814717de063c336892b026205242bc8c07035206c44f7469d81a2173c0098a948b9f0754349868f15fa1a4457f869515f216541e583c9078a0efc2e785a90b5616b45678a2f0e1a23343ac81c70d3a077c53d835b0326267459c8fbb9e36090259cc31d005a016449584fb01f604e41748fbd0dbd1eb62cf859b07920f140238fba8ecb00ac120469d8d1e1a4c57e869515f2173c2d58acf0b5a28bc38688cd1fc21a4457f859507960efc52e85d9172e01d434e47598d1e1a4c57e869515f2173c2d58acf0b5a28bc38688cd1fc21a4457f859507960efc30e8a7b03be078c52e8a910d391c362cf83cb0792015c079469d832626722e7d0030d1e1a4c34a859507960efc0c9899d0b7e1a3c2e78a7b20063f843488aff0d2a2be42cf83cb0792077c0f1823514ba03cc54888cc8d331a5434982210b7d173e7f086930d1e2bf43488aff0c3a3284347869515f21a4457f85cf10c6169c3d6869d0eca1c343d586990eb21a4c3478afd0d222bfc30e8b3906b6400c431869515f2167c1e583c90b7e16f410282350442101c0798c5b119a07c40f982b507aa3f6c63983f30836320a801cfe10d1e1a4457f8c991936198c64f4ffb8f56169a790c5a71e4211227fcc6930d1e2bf43488aff078a0efc30e8fe785de29ea7ebc6ef0fee1b7a621c6b10f912d760a3892a953f0f141df82ee9537003413a4a9182f209442ec8075013e2e5a547c6950d26326c62182350b892a365ae8b5908122d923b8c647082e1f9c3e587709513005c539c0110485293e0ea82ee942f1a5434981df0b89132e26589d58b36165426749818b360f2c1e281431fd6245607b800a917b050c306c0f71f19132e3478693153e18343488aa11522186c26583e5002a3f9a265c6910d1e2a843498a9f1522186c34a8a9b0c1a2a242d584cb0b3e16541e283bf122a2a34235807319421764527808b012622f44c08fd706420c747fd8a16922b175c1e88c708c1b132c3478693153e1a5454d8691154229cc54685d70c1a2a4430d8ca08c1b167c306802d0b36245421685a920260f3c3478695153629cc546848d0d222a842eb85350d262a7c34283c5077e275403984590f061e1435686b10f8a1fec30983a9055e0acc3368a4f142e18747fd4915a0260f7c1e784cb0d1e1a5454d8691154229cc54685d7166e123429a860d005a1a4c54f868507920f1420d8915193216b450b82430482080c4ea807308b23fe43c186ad0f3e16145478a9584ca0262547c68f0b3e0f2c1e480f1017e02ec54749d58d1e29cc546860d005a167c1e583c901e6405445e49158d1e1a5454d8691154229cc54685d70c1a00b4265858d07960f241e283bf076e009401483fb037a3ecc6038a9513aa043448a4a738c1a00b434a86930b3e166c539900307b616fc21750038d1e1a5454d8a73142e183401686911542166c1e583c5200617648028a4ea01700a400550038d221a3c5508693153e2a4430d84cb1941400607a800a94e729cc2658ca10d1e1a4c54f86911542166c2ca861b201e2a42539c60d005a132c347869515361a44550859f0b3616542ec9011149e400445e8a7308d610bc03980930b5226047eb84d515213fe6306802d0d1e1a4c54f859b07960f1427d90029faf1a443478aa106c214e434a8a9b092a0ad40e38693153e1a141e5861b09e6191c3f087e30d5a1abc37786cb0f42061c07085850292067c0508fd713a929ce347869515361a4455085d9149e4044306802d0d262a7c342859b0b2a0f2c1e283bf079e0f6c548861b09e614c453985a90c8e1f8435687990992051c48a80fd201529ce306802d0b3e166c1e483c5085a090401586b38526080a306c4cb0d1e1a4c54f869515361a4455083c9078a18342d485ad142e1acc5b482430bb2293c0ef8a730c3a2db2359c68f0d2a2a6c3498a9f0c1a16b450b869115421a1480c805900ae245445e81c5092a3fe454685d7202a01cc07286cf0d661f3430750158d1e1a5454d86911542175c2658b9700ee406a7fcc68f0d2a2a6c3498a9f0c1a16b450b8057117a016448a901d2032132c2cf8595202a3fe4235501b9fde260280ac68f0d2a2a6c24a8693153e) (ReplayFast.packedGroup 6 0x31618684ca81872d1c01180a1042e1eb42d4868f0d2a2ce449c88d705d205943498b25064613ec0e280730d222c9c342859b018603145018a71070e0a9c35780e101ba15f42478131010606bc7e786f716121adc30d87df0c8d1abe34786930d2a2c9419184fb038a1a445938685078a1b2c36686af0d621f8c3a88647075a18741af8a7f1fbe298a5a3c68f0d2a2ce449c88d7042e0ba42cf858d09061c3634a868f0bfd0ba600480050d2a1a3c349858d07960f241e283b70052009401581bd0482280c60385bd16223f240868b0301522ea210bc68f0d2a235c0048005167224e40e28073148200bc15882e90eb2085c35786cb01ca037424480a116063f245b44217856200bc34786930d2a2c9419184fb038a167c2cd86e10e3204dc084870d085a16a410b81ed1e4d1c3600480050d2a1a3c2c683cb076e3f240128b03168e06f40548a0285d31a3c34a88d714820ac459c8939005e1a4c592832309f6071403980190036007c00e82e901ca1b2c35786e11e4e04da174c68f0d2a167c5ae41658d1e1a5446b8009000a2ce449c859f0b1a0594174848909262c0c5728fc90e1a29040178b4b0032120a386c0050d2a1a3c0048fc9008e2da4062860082cb1a3c34a8b3912720a9c15882ad14e2290453181f902ca2d2c00d801f1e4e2f3a174c68f0d2a235c0028693164a2ce449c832309f601cc3488b270b3616541e483c51ec600b4018802f15ca29043d685a91f2e08e40b28a6301320ba430d900f16110ba6348868f0d2a2c9c1af81d50d262c9459c8939064613ec03986850c8e1f84356872304a9059601683c507921a3c34a802f14823e5c11c81d500622b943d685a90d262c9419184fb0d222c9c34281651fbe29fc30e870d05d13e5e34a868f0b1a0f2c1db8023004e07e45d281bd14e2029c50141658d221a3c34a8b270b2a0f2c1e283bf06c20d6c1aa89b114fe2b040c78fdf02ca008c0fc8a03174a029c5384f63838a04e40728f4d8dc21f943654f278d2a1a3c2cd858d078a0edc275830d1622043c2654c698a3a2c6a603c6950d1e167c1e583c907fa007c1fd8b0301e22b9446b803101522d1a5b4c68f0d2a167c1e483cb01e2235c5aec58d0912120c5814b399fd62cac07b8b388e871ad43a14b39966e002a39dc8030e752cde2cd83cb078a00340a34b2b87960f142cd814295fb1e9c3724af996da102c639499d8b5e2672546c361031128be30e8f62835306a45468c69081e31ba4f7c6950d1e27bc2d58a2e93df1a5434789ef15c92a562d68a9495df1614567c6e10fca1e82556c6b10d992a4637b81ac94f7200c37b4a5d82723f5c0c447d98fde1f623b0c09704e906a654684110ec102e634a86910d1e06a405c8b26945f16c45204a2788a231da4f7c5ad144d26760198b6492571a44347869316521a54593859f0b3610bc57585ab00622d92466c62d1621218e34986910d1e2ca43168b148173176c53340b7816e02e430241a98d2a1a3c0d44761881631fa3acc6950d2617143478b251272290457285b1006a2d920d4c5d70bba298a041c1a90d1e1a4457f80830d262bf42cd8595078a0efc1778981099e29ec4958aef0e6f18747a6470d8c8e1cdc3fb87e08d4f109c1f145cf810606a47f086950d1e2be43488aff077e0f2413a8a5d0b9e23345488fef1339173e1e480830b3e0f2c07980ef0032002c3478fef133a3f8434a8af90d222bfc1df83c9035209d452e85d9172e2fbc0bd80f91849020e2e781a91fc21a3c3488aff0d2a2be4349859507960f241df80830d4e09d452e85d9172e2da40c9899d00ea2334024804b0b891a9e04185cf0b5206a47f086930d1e2bf43488aff0d2a2be4342859b07960f14039800d1ff22da459581470bb224ac52e84fb0646021432388cd0fd60ad424a80e50d3b1ad4368408383523f84347869115fe1a5457c859b07960f141df802d0eb2051c495869d119a02140418a5d133a17645f780fb1fcd1a76349868f15fa0f2c1e2802d0b361d640a3892b064613ec00a80730b9e1c342d48fe110c61a4457f869515f20ad424a80310d3a2974046899d0d4e29ec30e80fb17e11a9e1df81a9078a0bba34ec6850bb21a743098c710f8e0f5435787610fc61a9c32387070c3a076a3acc02d078a0f240d4868f0e1a28bc11c80051fc21a4457f869515f2167c2ca83cb077e09d40798a5d119a17645cb807501a626745e181910522091c0b280c68e1b1a4c10285cf0d2a16fa2e7c1a91fc21a4c3478afd0d2a2be41e483bf0b9e09d43868a2f0b5a1d647f2800d010a2b3c5b2803311991d66349868f15fa1a5457c870d145e16b45f5875903523104005898112562ab460289ef026200645b24aad8036009c5b2820718a927be347869115fe06a43498afd0d2a2be43868a2f0b5a1d640058b3718420d345568355130224ac27d83210d0a16341e583b7037a27bc7fc837d0c8e0d043a287de966f06a4349868f15fa1a5457c870d145e16b4620858d07960edc0a48b3918aa081c5b2801b00322cda59cc6930d1e2bf434a8af90e1a28bc2d68c210b1a0f2c1db802700462cde60281b9177e065c4f74a95805e2d923acc0070d261a3c57e869515f21c3451785ad03523f842e783bf079209d42ca858d07960edc07c80f713022fac0c78c21180a06e44958097026227bc54a8b648e1b))) (q (q (ReplayFast.packedGroup 6 0x1a44593804d02120d8429c859b07960f1410b84f303860c8c07e81391fae061218ec0f902e9085e0a1893883f30d8429c86692012190a026c6910d1e1a5459385390d262c9434283c5077e013435687f503f20f44264804d0d5a02dc34a868f0b3e165423584cb16fe13bc7c68217063a2c241ed8ae489df02dc07b8b7e8997132c3478695016e0efc1e481f904ea298c2cf84c9079601d412988d717f6183407944cb8d1e1a540fc804d0d5a1fd43488b270a721a4c5928685145e2a7c53f44c983f202dc34a868f07920efc04184c904ea298c05c807b172d13260fc804d0d5a1fd4348868f0d2a2c9c29c8693164a1a141e283bf07a3173451782ef14fd07e6348869503f217b434a868f0d222c9c3498b2506c2013435687f50a721a140fc85cd0cda186c58483d10b36165480741f987a207e402686ad0f321a443478695164e14e405b8693164a167c2cd859507960f14265846b079e0f6c584861b09e6132407e88bd1271132e02686ad03f22754041800f0fea1a443478695164e0d8429c8693164a1a14584861b09e619b426587990dde14e40e18a8d08ae1322265c6950d1e03f426543d183f2003c02686ad0fea1a443478695164e0d8429c80b70d262c94342859f0b2a2b944ea8b090c3619b42e683e508d6020c1e88c728997260449c41f9809a1ab4348868f0d2a2c9c3498b2509de187453f857b09961a3c34a804d0d5a085c0fc8b088af71a5434782171612167c1e483cb016e03cc46b87830d222c9c29c859b0b2a0f142bd814709aa24e41e783db010601dc24785cf08b113be34a868f009a1ab410b8b090fea1bbc3488b2706c214e4342866d0b9a13bc0fc857a8b9f02e45a181df005e29022bdc68f0d2a0f2c1e2859b028e24e407d8a7f0b3e0f2405b80f311ae2b943ac831d03be01d453144ef8d1e1a542cf83c9079602dc07988d70d222c9c29c81c30b2a2a3403b85cf08d60f6c265cae50d1e1a542cf83c9079602dc07988d70b360f140a38b4b006224e210bc68f0d2a167c1e483cb016e03cc46b87f50f321bbc3488b2706c214e40e18693164a1a142ca861b09e619b42e68217151a132403b83cf08d6173a10bc6950d1e166c1e583c501fa085a18ec68f0d2a167c1e483cb016e03cc46b859b078a2d0c0188217828e24e20fcc68f0d2a167c1e483cb016e03cc46b804d0d5a1bbc3488b2706c214e40e185950b1a404c1ed808300ee061c0a48ba10a4a31a2026c6910d1e1a545938361038602dc3498b250b3e166c2ca83cb07921b7c0268a7f03f224e427d8323026e04d401680fd01e62c2446b802f006229045728a9f03aa077c531807509aa0ab41e783db0106123c3c341f98d1e1a540268a7f0b360f2c1e283bf028e013e4c0800f05dd01363a686f90dbe1a443478695164e0d840e180b70d262c94342859f07960f2418e81f9127201342bd84ef09ee2c445728b2b0236047450184cb07060eb40d780a101de235c10b804e8d63166c1e583c50232050a10bc6950d1e166c1e283a50562035452081af00b2280c08d8fa8809f1a3c34a8693164a013427b8ae509de2c442bd86df03f224e418e874d0df21a445938361038602dc3428b7f0236047450184cb07060eb40d782b101b2290402c8b42809b1a3c3498695164a0c743488b270c3a1a143f086430c8e1b7c0fc89390b360f2c1e281470286013410b8119022e2c4431684ca809b013c02689ee842f3fac00541f9863a070c27d80fb026902de348868f0d2a2c9c3498b2500e62ce449c81c509f60c8c10b8a7f15221ac454881f90d1e1a5439b8a03016e2ce449c81c50b2a0f2c1df818f0292059c581800b15821fcc0b4837d0d6e2c6c37b855903552c0e348868f0d2a2c9c3498b25042e29fc30e835b03f202dc342816700162b040b48b1b0a5a19643344af9838a14e407d8a8c95231a543478b3912721cdc501810d162204243efc59b0b1a139a10bc68f0d2a07e405b8b391272002c07b82cb042e1f7c2654a71984218ec6164a5d97e62fc238dc7cb0e3523360e28a5c8fbf1a3c3498695164a166c2c68c0d09ce23323d6c7e50dc107e6347869503f11cde05b868f0d2a1c8c00581f9802a004c59c89390d222c9c3498b250b3616541e283bf03f11c8e2c683cb076e03dc07c81b88d932be464146b1936214e407d8a8d1fae04d2357c74f07590ba65b6813117e10b4e2ca83cb077e058c0c742178d2a1a3c2c683cb076e0b2c07c84cb0372042c50141f989aa0bbc584873714fd059616981ea818b1a547ec40c18902181205bc68f0d2a2ce449c80c1016e1a3c3498695164a167c1e583c901e2006c00f801d008601044f785c51e4e3012060c6950d26085c06080470b7a1a3c34a88d7042e03040238ae50926007401683c9078a08ec0ea868f0d2a2ce449c81c500e61a44593826514c60d7c156825501ca1c8c3fb86c88183085c34a83c9078a0304061824103f23f62061c6950d2616f2060c21702ca1a3c34a88d70d262c9459c8939064613ec0e28691164e1a142ca83cb078a0efc3d685a9168e0284010802301862c0c24482e914e203045018563018a0e941568a631fbe29fc30e80fb0c8e26c43ef818f0d6e052454840c58d1e1a5459c8939038a01cc1e283b701c21abc1c180c485d31a3c34a8b391272071403983c5076e0a9c07086af0702) (ReplayFast.packedGroup 6 0x51c49e83cf0d6e2bac21685810d2a2d2c04f85be8d6f13ec24a82b5038e16ac01880e5082e1b443ab87748b8b1a3c34883cb078a166c0a3893d0b3e165421584d515d62c2c01880fd16951606348868f0b3e166c00a801308561bfc3648aea895700fc348868f0956002c00a808f011a130c53344ab8d221a3c2c08aeb0b3e0f241e5804301e2236401f80070d221a3c1e5859b0b2a16341e283bf028e063c49e900102d200c426784e516422d8458584ab1629160601f80430b36167c215801500ab0f2c2ca83bf0de9010e348868f0d262ca402683cb0b3616341db802d008616ac2d68aeb148e124402c8057127a23640e2832309f6125402a80e50d9a1f2c3718137021206f44c88a04813f1a4434783c5077e26cc07e80fb16162a041ed82ef03be027a02ac68f0d2201343498b29008616ac57585ad148e015c46c8059127a167c2cd85a90852124401683cb0b2a0efc03980550b02064c4d9807501f6299c0ef8a808b0301cc02684950d221a3c3498b29127a13ec19181c50d0a04e437287a70f9a183c7f789b30d6e01dc5338aff03be0f6c5408b0b0c3e2fc202ac073009a1a3c34886931652010c2d58aeb0b5a291c02c893d0b520154243c6910d1e1a4c52e8b2880ab1a4434783cb0b2a0f141df819305de26cc07d8a8080871a4434786931652010c39b80430922121c21380550d1e1a442e287c90f961f9c3498b290d0a16045238059046a24f427d86ff0c8d171602686850c21160610285ce89871a3c3488aff009a1a5412885db0be63284638804517dd015601686910d1e1a4c594804d0796167c2cd8595079216042bf8495091a236457f80ef00ae0154045808900e6291c49e8a6713660c841ae87831199121e0218491009a1a4434786850b3e16342e28611090e130a2e2c0431936124401686910d1e1a4c59483c5077e1f243e787cb0eae1c7c2e2893d00b2291c190821903aa1b9e5f582ef05c22a022e2c6e30fce2cd463f86910d1e1a4c59486850b36163419184fb0c8a04dc26f81090fc1124602686910d1e0acc15a8a4700ae2362021c02d0d221a3c3498b29009a1a14575849109ee010c49e80c319362fac02284170ee61e9c3e686111e2e0ad4523805311b10116348868f0b3616541e784c70ee1010e02181090d221a3c3498b2915d613dc0268491005a1a5434281c5064604dc37286e70f4e1d5c3f487750c8e105c1e780450b8a08d437fc6910d1e1a4c594859b0b2a0f141df82ef09aa11e6540861f16150116348868f0d262ca4342832315d613dc01680430212071409b804d09221b9c3ab8775082a1ea42cf858d177e01142c284790987120c5824045809a1a443478aeb092200b43498b2909ee04240e28323026e1b9c3ab8775082e0f3c34286e50f4e1fa4323859b0b2a130c3b840438d221a3c1e5858d076e06f45028b2b127a010c4ce8c0480871a3c3488b2b127a2bac01686950d26171411a80450d221a3c3498b2906460134342859b0b2a0f141df82ef1502010c37f8bf1079e03fc3b840458d1e1a44595893d0b1a0edc1e581bd140a26745fd40438d221a3c2c683b7079606f450282e1133a2f3a01fc6910d1e1a4c594804d0d0a0f2c2cd858d076e218c57584910b5613dc46b801f003606f4502804318fe30144ce893d007e011446c8a47056a0c8430887c90f961f9c49c8644933b1a44347859b0b1a264608687e080871a44347858d076e0f2c46b801b037a28140e0801f005a01343498b2910c62bac2d584910d2a1a1402185c511b2011415a893d0c221a44347869316520c8c27b804d0b561244342859b0b1a1f243e687cb0f4e1f9c37187730c8a04dc20a893989be1f8246bc04d0d221a3c3498b2910c62bac2d583cb0b3e166c1e483c501e2236446b8029028a24f401880c316c9235e02686910d1e1a4c594886315d616ac2cf858d117a2efc63f848308ea2c1245ec0c310c7167c2c6870d07f2120a367c7a70d9d010e34a86930796167c1e480f1008601042e247f5856a125407047f3837a069450247e189d62c523ccc98112791e1e3478691127a0f2c2cd8595077e40040c789b30f0703f43b8c4cd16151d6654a8a4683531a4434783cb0b3e166c1e4842f12562bac46c81a9004a03c23a6c00d00151cde1908323148e016449e46ff892216ac27b87708deb1c840c746ef933a2baa05cc6950d2202e404146b7809a1a4434785d900ea26ca35ac011083a0f8a356c45318e113be348868f10c613bc58a460d8f4e1bd22e7c6950d2616fa2bdc41d00c113be0878c0c816f02dc4d6899102b2256a05bc0b713ca053c55d44cb972a30840bd8bea89931ad437f43d1984a2e5c0bd8bee842f3e643094185883a017a05bc153029a27fa026c6950d1e16541e583bf016e01340c989b0809b02dc34786950b3e0f2c1e483c5077e0edc0268109030a03cc7d988d71272085c0418077168604c45bd40b98be602e45cb42e99fc209d210bc68f0d261a5459283c9076e0efc1e2804d021206147d989390b3e0f2c05b80f311ae1a4459382170c3618745848a7f17b22b943ac8031168601d47fb8a62842f1a3c34a83c9076e0efc1e2804d021206147d982e9127106163478695005a06144ea8b08830b0134084868f0d2a16542c683cb076e06140a481b91406053c2928b1a830b1a3c3498695164a)) (q (ReplayFast.packedGroup 6 0x12642d140898042031a02ac1c306ba01d40c44051864613ec2c28acf0269013e2818142808b006c48a403f877e0f142ca859b07961a3c3488051007e011449e84d5011201545858193136604040278a80808b015402886910d1e0f2c2cd8595077e13540448044807f0144348868f0d262ca41e5859f0b3616541e483bf011203cc46c81c7007e042480b893d064613ec05c87e50dc204d426a8045832611aa01fc68f0d22167c1e483cb011203cc46c81c700a21a4c59486850b360f140a2893d064613ec49585a901721f943f186e10c8e00fc575803116b2011409c403f8d1e1a441e583c50b36051449e859f0792022407988d900a224ac34986950b7e1a3c348859f07920f2c04480f311b201441e2859b028a24f4495842b007e1a4c594868509f60c8c2d480b90fca1f8c323816902ce0f7a0b4c0250b3e0f241e580f30b2a16341e283bf076e08e414880c703720d3423182e9048d059e348868f0d262ca40f18f4908f102e634786910b3e0f241e5808901e62364028892b0b5201340e3803f01421a1436587c70fea02e48064089892200fc05086910d1e01341e58595077e0224016801901ce002c46c8219038e0ad424a80e313661b1c0c7816705a605a44018149158e281459086f706fa15640d640898d221a3c2488321078a0efc34786910b3601442ca84d516161a4c59484cb0c3e2a041e58147127a1054248803f00e6167c0c780f9001600940d4842b15d6285c2558a6711b2022426144cb8d1e1a441e583c50b36051c49e80510b2a13545858491007e0efc5b68bf101fa04c44d98c0b031e1316010900089230144006801308290f7e7f783219366086602886910d1e166c2ca84d51616015407e879880ab1a44347859b00a2165426a8b0b17e216045f0405180a21a44347869316520f2c2cf859b0b2a0f241e283bf0022005400b819301e60bbc0a389b311b22a0449e80fb17e22d2c30f803116160f7c575405180aa002c1e2803f0042008c1db830d00a1034638a81f280a31a3c34883cb078a00fc010859b0032051449e805100862a84277859b0b1a139202ac05500a21a44347869316520f2c2cd83c501a22fc42138147127a2754585861f15020b2c07b872315422f3c0858a0480ab002402886910d1e0f2c2cd83c501a2109c0a3893d13aa2c2c07e80551365014601f80a10d221a3c3498b29009a0f2c2cf859b0b2a0efc10c89d5161613cc19085ab0b5a2bac523842d008e015c0288059005a124400588d9127a071c24a80e306461b343e586e3027203f437889b286432fac347869113aa2c2c64d84c11911086610c832101a3166c2ca80d08433004400b8218890f0a4412743218d1e1a4420e8219002e0f2c2cd8595077e0c8407c8981099e121c0c7893d08d72c2c07e89b28643107401f80250432005c00542198d221a3c3498b29009a0f241e28243148e16b410c40438d2a1a4c7aa403f807e010c190846b0846106c20ac6910d1e0f2c2cd8595078a0efc17781470dfe1354540893d082a2fc2235c321007e010c348868f0d262ca4026859b0b2a0f241e283bf05de086454085ad148e090c20e8059090e135449e841581fe2c2a190c03f0d221a3c3498b29009a2bac2d580c30433326c62086910d1e0f141df86e6817301cc348868f0b3e16542e68fef08d626cc03b8afe813f0c8410c403f83aa010c348868f0d262ca402686950796167c2cd8595079200fc46c80f1001e027c57585ab151e03442de80b881a3133c1f2409f8d221a3c3498b29009a107421180570172291c2d68c9a807f010c348868f0d262ca402683cb0b3616541df809f001e10540c989b3007e107421184d501722c2c64d8bf1173604042d680751502291c0ef8a66807f1a4434783bf0b2a0f2c04f800f082a064c4d9804d01a200fc3498b290b360f14575805d00be16ac0a182352002132a20ac02d009a125415a81c700860fa4348868f0d262ca403980e50da21b343ab87cb0f521dd437184c515d616ac27b8414898b00b4021803f0d221a3c3498b29009a1a141e5859b0b2a16341db841d0846135458584f314ba02e45e28c9b18e616b42628a470b0a016449e878706461fcc09b40b98d221a3c3498b290b36165426a8b0b14ba13040228c6c813f010c348868f0b36165405c8073002612ac575809f17e2121c20d84d517c22c2c2c0c4bd17d1027e348868f00e612ac57583cb078a166c0a3893d01a2010c01f8693165201342ca8055136603f458584d50836027c3ac44ab8d1e1a441e583c50b36051c49e86931652013401886b716da01145a540b98d1e1a441e583c50b36051c49e81d5009a16541df81930b0226cc07e80fb16162a0426a80b900ea01dc5338aff03be0f6c52385cf0ddd02e61e786910d1e1a4c594804d078a0edc5a186b7005e2bac52383db1f6a02e2021c6910d1e0f2c2cf859b0b2a0f241e283bf008603c446c84ab028e064c49e89b30b0203f42678b0a8b032dec5a580d3174912ae021803f0d221a3c1e5858d076e12ac50281bd0376160480044ab8d221a3c25589b300e6167c1e483cb008603c446c8693165201342cd83c5028e24f42c085c5079e1adc575842d0d9200bc523809f174a2f9405380a91ef23c6c5ee46c980861a3c348859f07920f2c07888d9095626cc2e2859b009a1a4c5948073078a) (ReplayFast.packedGroup 6 0x13641f94b4b8a86119a5a3c22103fd2d0e7df867e967310443e94b358ef6112a594c32d0481186600b8619058a0b040f34b27895e2c9620384d708052c8601580251ab52a7e2138a9e96373cf4575877b132111f6195864c883f11f420f8400962b0f54588cfff03b123ae23a88eb07e12c3610681f29617106c1f14991880e2642584c3350c992c161f1844f08912c0e00a83e296031ef47fd4aff9e862a82578cf3707a927a625787910f1a1dec79b844913d20f4a575cf6507a92ba6114830304012b962268ae39f4612c256bce59098236920c5c1710396062c2d14ad5898212ba502c51914092b4e7d1844c95a30f9c25a84b0959f00ac5434ac785f20452560c011083a0f9255dc41908012aae20d84009543081c0ec4a9f80220f92548c2f91e312a3e37e83ac951b3cec2264a878836100a542c44f096a0f9a540c4511e4129fe7f887d294cf14043264a63880e12d41f24a5d840e11aa52bc9b10cfd291e20783f2948b18ec31249819302169a520cf6d095d28e609881130db63dda51bc28d043607fa519cf3707a528c623a8f2c945f136426e8e04943f126c50f499193221002512c4bd098236da511ce93097e36fa50fc2c50a79285e22884bf07b1285610881d89427135c2368404941f1464200840308da135c502c44d1f461f42501c7950e0d27be14e81fe93d3101c4eac46d08011fbe25f87ee80ff034c79e86c100fd18d63ec86349367310c30749b18f4a20224cec01707cd1f6e01487da932311b422449818f2a12ba478c01703d523ae2248407089e0f8a3fbcfa308951fbe2578f6107b11fb620e801f00b91f962248f3907a51f6e00990008fa711441ea47d18a3212ca3e5c02920011f0623a83f48f7f183c3dbcc430f3d08660e1821883f31a240fc4051838a01423d3c3271fa51e6e47588f08af700442bd4185802206120b4c68902d11e2e3458a2e8ca31a4c3284757865a3ec2323c68b0c8d19163458644830f070c0c34181838606020c1c1c3030506260e181888cfb1a1c33e467f8d0e19fa33dc6870cf503760e380dc81bf071c06f46438d16190a0ecc1d103b1076e0e881da81cb071c07240e1838e0382309c68d0c2504e60e28138826b071409a4137838a04da334c6890cd119b6344866c8cd71a24335460f8d1a183a39ac7570e691ca63ab87288e931e9c3c546fd8f4e1bf2001c74900051b5e3a486d68dbb1e6c36e46bd8f361af23c2c7cb0f091cc63e587308e4b1f2c392476f8fca1dba39fc7e50e7d1d1e3fb87468f671f043e946eb8f821baa36ac7c10da91ea63ed87be8d831f6c36047a38fde1eda35dc7ef0d751e863f687d08b4f1ecc2d345858f5216123cfc7a30b091e763d085848ea71e7c2c247518f3a16121d6c75307591aa63a883ac80071aa400141ab838206aa0d6c1c10359038e0e380e283e7074c0f941ef83a607ba0f8c1d303e106be0e081ae83271a440c942e98d220ba2027c1cd009d24f600b83e48feb071c3fa49398d1a4032495c1d11fc523662828fce91af0cb47ef449f893e2f623d5c0131f2919d6348867481e7073c07940ed839e03b2075c1cf01d503c60e780f081df073c077418d839606320c8c1cb032106f60e481bc837307240dc4147839a051a0a1c1cd0285193e349864e8c9b1a4c326464b8d26192a324c6930c9106de0e481b6837707240dd46838d1e1a0a339c6910ce519c634886708cdf1a443374321839e0c823a7c3ad0e9e1c663f287188eab0eb42c28fc70ea91b462d386d10f551d2e3a583ac919b0eb43ab8754918f1204012840490c7039c04c480383a63d423eec4d90fb91fce0378f688e57200c39547f183a603423f4c27504951f8e128824c8fc30d3412747dd8a2e3dba3e4c06f1e451f1e136824c8f6b0a4401182028f331a54347859f0b1a17fc300829909051e1e79583f08f07137c1fa47158e2a17123bac01f09dd019603680648ee718ec31a477193d202a446345cf8d2a173c3b885b10b5a2b423b8c6950d262c042d78ad28e2b1c542a2475987ea18d43b487378f821f720eec1d103b91c7e3e087f08e2b18bc30f4701815602bc45245cf8d2a1a4c2e746ff80223d7237bca3b0b5628922a2c6930a8a1bda362cc6505f230422a2c6930d8a2c342a243cb8796166c1e2814300c51bde3628ad70b5a288a37ac5a71fda1c02378c5170a3a3072377c6950d22013458c865715691b9e28c8c968dcb005c0f346e19efe3c62368c7ed0e020762366c34d0a491b262e580710a3a1132363cb371fdd07d60e981f48d8b1a5436244cb8d2a1a4c34884ca8d8b28dc5868ad48b8b1a4c347804d13de17142d78ae88d4f03d40d881768d3f1ec4259461f8d2a1a4c30f8f73150a16b4543461f8d2a1a4c5098a150b56283a308cf5303e5173e5188a330b56287a2e2c6930d1e27bc5224581804206c406745458b5628e2279c7b50b4d13be007800a89972c8c51f85b115c5130e00c8f748957196c32c803e89231a440418aab0caa2aa223ccba108aa3292235c1d31f25105605480ab139102d65798af10bb2295a032c197016a000c34f86c480c70194002806287bf0dc40c7432189520b1c07842e986ea19ca10cc1ad0dee200c36386ed01c20ea40c341a98d1a18420c9c5450ce1063e0e5819282d30d84335416780221a9a0a2c5870b16119a05cc4ff0ada)))) (q (q (ReplayFast.packedGroup 6 0x132c2d485ab0b62101c1e483c518ca074c7fd85a70f7a1dfc02786ad048211b405e85e108d61124128827700e2091c1a68c30817b113c35a87ba809f2cf42d5804d0aae101c3428a430a5a02f45ba801f001e013a05ec1d309e61aac27b85b108261e9423581f310120e2433c405f9e361e642d5804d0996155c2d485b109ee122c20386950d0a0f241e2823b148614b450480a1004a100402f9017120607145ba84130062161445784c9017e02f450589bf07121b9c0d6405f8f32101c504802508063c6c2d483c9078a08ec26585110b6216ac06186950cfa018c02f81850d8e001c59b83cb13aa259408d817107a119f63cc84071412009420080c307920efc05f867c9413132c78d85a907920f1411d8a430a5a1e642d5804d0aae122c2038a09003e100c36689d5002215ec358800a93ab3c6c2d483c9078a08ec2d885ab01861a542cf859508c227545144a09948616ac02684f70b621a54342859f079203c445781c709261d4c3d29007101219fc33d83a10c7619a23f4c38b0cfd1b360618ca48cfb039c3f446798c5619f21eec00f07b9132e24580c3194a16ac20385a90d2a1a442e48679099621ec7fd87bd0bbe113c54489d48d5b0f241e286ac8cf317242d885ab080e16a4366844f0bba19e44eac48b0f77114463d46cd8916101c36686a103a61d9678d8c648d9b000403785a717961dfc3cc802513aa1112356c401003e1d92245c6ad009a1b342e3848b0caa198c3dd85b114c928061f0801508cd1eee34a86930f762c5a33cc0c30d2a0f8c7c38a891411122e36685c70d5a101c2d486950d261a442658b2310f613dc7fd87bd0bbe113c2458a890d2a1a442ca858d0a3e2c6429586f1029201342ab869316461a142cd8a270cf218ac3148a99161e139c084811d024224dc50081c5035613242c246cd8d5a101c2e586cd0996081450e46cd8b961ab402686570caa1b342d88a1c94e7135c25946cd8d2a1a4c2ca858d162e1b3455e46ad8b5e1ab453886630b9629960628f1b04ee2992538c5cb143b030c0628f1b04ee11ac62b46ad8b9616ac20385a901861a4c348859f0b2a163443e8a430d5a28742ed8afb08c229cc25a851f163a145c7a287b30c46323a532c46b18b528762d58ac28d5b1a4c34885a901860f241df8a6514e22afc57d8a1d04ea2e5c5f486ac9587030c34986910b2a1634645851f0a2e2c7255fc6910d262994061859f0b2a28742334a718d261a4443e85cb0b5229c42f1cb010bc529c6227845108aa29c4544c5f307c529c6348869314ca2e2c50ec3c9078a099450e45f387920f1454440c38f321c342408ac30d2a1a442f78fe108ba113c7ab8f1b018611b42f981d1157e2ecc0378a711e412afe386846d01863d5c78d8fe1089e2b0c22e85f30d2a1a442f7825104122b14538c5cb14e117ce61c8b8503a601ac79085cb188d013e027840281871e64386848108da030c5df8f5700de31040e88adf0be62afc7904adf8f321c3424080c3177e3c6c62a8f5707920f1411d8c4100de11b406282770d2a1a447f085ef089e3e1456f87791e3a07c45aa801f030917ce06185f318dd2c7e10481f09487101c3498691099616bc2d58a4287bb087c0f340c387ba101c06143dd95860f74021879895bb0b840ed43dd87ba326c38683dd1eae31045618fe108ba2e5403586950d2217bc128844f08da2b7c3bb8f4315b92b7e55f844895bb24ac5f54ac583a21b42561c6950d22167c2ca85ef184217b22f9c6950d22113c22985f304da2e5255fc5cb193d2a9623686e08f7716542c6851e87bb0f743dd8ca894e3094406282771eae3c6c6238c65147b08240ec8f8303e11eee1ee8cab018a09dc31d8f571e36311c63282090b6607c435587ba8ddf091406243dd954a1a54348859f0b2a1e643778a3d0f8e29c41ee84630bd90f761ee8fe094e33f243864a3d818a1a543488a3c8ddf031434a86910dde28f612285ee8ddf3e3c7ab85a907920f143e38fef0e4629c43778a1d9e3608ea377c6950d261a4437784ab0caa2afc56185ad14391bbe34886ef158a16b451e865714352b163498691163a195c55b4a71958a1a3c0b980b714e230a2562c6930d1e2c7c2558ac4954f166c2c680f709cd2a9606286950d222a9c2f7824515492a9e06286950d2216542c685ef048a147c5534aa589561a443478aa4954f1a443478aa315be195c56e4aa5954e19545524c07980e183a520ca4107e918c631d86309b6f09440ec465f8e3e197a650c06d0d49320e59283d698ff007c201411984da092a027c3c50016018408c804e98e3007c0054c69a00e1d4a616c517096529ce1e483c5127a29cc1f2407f80ce01fa612c7031e3a07ca610c26d08c530763d185b298173ca40f94c079886201a602c21f17f5300e2048b1497f700740ff4b6588123fca5aacbfb16ca08245aa4bfb840e084462a4bf3810619542254bf18656193a5f7c1c70f3e1e7455687ad01c60eac09c4be9802e0f8a5f2c02b04052f861cd81ba97bb141427e83fe976f2ed45db85a297b304bc0304bcf980a300c1e64ba989ba28e25d2d0071f951b0626e84ae810305ec04086c11e792e4617c81f296ff0dac15b83cc96db2e445c783cc96d3307460d83cc96c318ec2d9461983ce08140f844a1802e186416283e3094214f25aec4bd1b992b1e26e8ac696b3) (q (ReplayFast.packedGroup 6 0x182c3a9464592da022c44d45b1834a068c03784fb064607142cf859501860ff40418461079e119c03985b1007e01342e4868f0d0a0ad424a86b7015211243c086430eaa0d8441580028c8714e4298899707b6268a31bc3cf00e627144ad808b06c214e445481870d6e18344f587fd07b619a430d89f4834f12ac0fc80c30b3e16541fe808308ce01cc026803f0bb21a3c0d389c512b6022c1b085391152061c3fa861f955a1bca0d3c4fb064607142cf859501860ff4041846108ce0054039804d007e04242e4805f0d1e1a14085810d0c22022c30f82b5092a1fd43658aad1f8a069c32186370e6e3d140058aa710e1069e33386650d52069c3cf461f8d1e1f7c46a46118b3e165406183fd0106119c039804d007e176405a868f0b3625b41b08539030e18343fe86690c36133c52f44ab8b3e165406183fd0106119c026803f0bb204243478093138a242c08687df14c107e62ca83bf02923f540a4803f0b2a163429084ab03f2186c64980710b3e165406183fd010611842e4879900be1a3c507851907b62c1a255c07107fa04242e4879900be166c2c684e7080a11b425585c589ba2812255c0b5192d07e62ca81490b1a148401f80b50d1e07e428c8c9283f326b4499832309f607e21fec0c3016a3292041c5b1010502d63cc80b50d261a542df83c90b7a108c1e283fd1e3608e21ffc1d11fe10ff61ff80b50d2a1a4c2de84070b961a6425583fd0c22198c2e28c5a8c23167c2ca80c30f3202d4021846108a21a5434985bd080e172c348886114fd0ff63498695016a16fc10285bd0f32010c2e586910d1e31cc625866303a600fc7c8846b1e3a09dc0f986050c5e18ac1fe44ab816a1e640218c77016a16a43cc80430d2a1a4c2de85bf040a101c2cf8595018611841ff84ab0f3202d434a86930b7a108c5b844ab88a2172c3e9875b0eba1aec3bd803d007612ac3318bf300de031414c8bc489571a54349869115ee12ac57d45c583a629fa255c32309f6125415a86450352310c3f3449183a618421ffc0b50d2a1a4c2df820514e10ff61fb8b12816b02d464485170b961a543478f1b018a315414c85ff03a612ac5df40b5816a12421fdc7af0ef63d147ac83fd088902d61e880b50b2a163428f80c30b3e0f241e28015001a004c1fd89bf08c2090c28b865507fe1a7a248c5950b1a147c2e5805f001612442e285cb0d2a1a4434780c5053217fc236861f10ee21e432b82db10a1187e3d78f5b0ef612d4226844500de113c1f389e48b8b1a543478f1b018a314414c85ff03a62ef4255c46d0f91124602f800b01f21bc205ac5950b1a147c2e580c30b3e119c24884ab016a2e5c03580c30d2a1a3c78d8c570bfe074c7c040b58186167c2ca84670b961a5434880b508aa17147ad88770bae21ca2e2cb9b09822dea05ac0b50dde240a255c5cb01860f241e283bf076e322c5b6806b08aa22ba248c0c30b2a163428f851709561bc4645834d0186167c2ca83c9078a0efc1db846716da115424843ff8186322c2288c6c87fb11b4539840487f71a5434983c9078a3f94006801315b62b6412185ad0ded0fe650984ac80bf1e641ff802b004a2ecc2cf83c9003e03c42c683b7005206f434a8693078a0c3463083f907fa0fec2de86ad18aa0f4402f85c50c3e18ac3b843f987fe00ac1e283b700520c3434a86930e1a16fc1fc8a0a8e1b00ac1e28025003e0f2445e824087ff1a5434983ff0b7a0fe43cc40d183a6137c17c80d087ff1e641ff83f987f21c322a2c9b51422043447d43ff8052166c2c684e707920f140f6801f048200942c683b7005206f40e9800501860efc1ff846d0a8a2efc64c8bcf193a031403785c905f209dc78c871315021dfc5828c6e8a8b0f141db81ed061a0f442a287150c3e30345b88111041a26e2505cc550e2a3182060c6950d1e0302047c0c30b3e1654047846694132ae40a689aa93cb030c2cf859b0b2a16345e18451176d275636180b2937f0f241e2800d1fca090c2e247bb81861eec65249658ef22bd2481c69101062bcc32b8490915f216c35040b58d2a1a4405a4863841211aa42cc34d0499215e184812290a7003443147798d261a4457d85d914b51b9e28c84b08d9b01c422646c5897a0f5a358c02b04011a9e7fe83d68d3f1a54349869115ee28b42d68afa8cfb10742bd86b1080516be2d781d88cf32c441eb45cf84ee092a2d8c04d0bae00fa0bbc0f9069a05da27bc4dd0d3d132e00e800a899319544f242d385a63d3a245c6950d22216442b85d710a5104e34a86911592176456643ed8c520fb21e8c799017f101c05f846d07fe100401487de817f101c24583d10826017c26487791e3a02fc201801f00562dd45868c64817f122c02784070826017c264877d1eb2325c2ca858d0a3e135c05f87d1186102fe0618ca50b1a0edc07c834d02ee12040de8f1b024202fa264c0c3194a17243c9848117950f4664b85950b1a147c20980c3194a17241e880290806100426b846d1e3631940e987af1e8a1dec7ac87d118621e4c5e5834d0d4d104e0618ca5089e1eec581847887a332ac2cd858d09ce1b141e5c02b080506162d3806f0d49046e132801303cd02fe2d480c30d2a1a4c348859f0b2a0f241e28a9d152e187c2ec85d704762934545826508cd017e2d486ad0b9d013e24586cd0916172402f8f1b0f32) (ReplayFast.packedGroup 6 0xfc60887990b2a0efc0b68c9f0d320f4412883b7034905b605f804f07fa02d40608c7b0b921a542d483ff07aa3cdc0b680b5188e02fc02780c118f601341fe83c9078a08141218b1504a20694209805701310ffe2d480bf009e0ff405a80c118f617242cf859b07fe087c21787d309163fc21ffc0b5017e013c1fe80c118f6172434a8af102d90f4605a86950d2616fc34c8205162a311a05fc0bf0d26217c06080b5080e31ec062c3fd0b923fca060c0b50f321a4c1e483c500861ad464f8b7501823c6c6328241041a28aa060c7990d6a0f241e280430182013406282511f76079a1dbc7cb03f33f5404e40c58f321ad41e483c500863eec05a879907fa010c64f85c90d2a05b43de85e10b5a20dc27986ab016a031478d827703e231920b6c16d0b5a21747fd416d906e3fea060c3fd016a1e6402186b50b921a5434883c9078a311c121808f03a228a451685d90da101361fe80b50f32030c2cf859b07920f141e883ff009a31ec02186b51f0e005c06080f303f2051c0b6404d816a0ffc5d0806b07a20ff42e486950d260f241e283bf076e0134622800f17ea2dd4255846d08921ddc79b83d51672101c28944ab816a1e6402f840509ae1fbc64b404d816a0ffc5d083d107fa1e64061869507920efc0ea825304ea013452c804f162a294c25585ad0846327a1ffc3d1016a0054006801318f62fd462383ff0956013c1ea87630e122b74654404f816a1a543498407009e144e2de8c9e895702d434a8693040a16fc04743ff816a004c623800d16ea005463d8b3707a20ff434a86930d222bec57a892703f202fc2ec8085080e232c0178b1487a302d406187bb002a11e2169c0c30b3e1654233801508c107e634a869312c9069e2ee85db147d00fe0d3803f02120ff405a87990d2a1a4c348859b078a02f47d48b7517ea04c449a85d71275069e0d3803f07fa172405a80c30d2a1a4c347859f0b2a07e42308c7b15ea1de405f840704ca2e8403583d50eba1dec224846d0bfd02fe05a87990d2a1a4c2de8acb017e327a0fcc1a7007e0ff405a879901861a5434986910b3e16540218c9f07a207e45658ae715c2119c2ec826514a907e605a8799007e042406186930b3e166c2ca83c9078a10747d48b7505a6119c0798927119600bc0fc42d3834e046c10281f8834f00fc02681a70b3e16540618461002a017c0058799008602d402f81f9040a19f404741f987fa172405a80c51e3609dc2358c64834f00fc1fe80b50f321a54349869115ea2bec2ec8c47034e16fc2de8043040a101c58a8c7a834f02d41fe803f0d2a1a4c57a8c470d222bec2ec8799034e1ad463d8c9f07a22c541048764834f0f2401f8693016a0f141218a2b011f327c5ba8211188d01361fe80c30d2a1a4c2cf859507920efc233827512c900fe08487990186167c2cd859507920f14047803f00863e1c00a8011002e03040a1846701e601340b6c16d034b0ff405a8ba104a6311a0b6c695121222cc52c8a95140d0136047803f002a02d40618478807f00fc026859f0b2a030c23083fd0b9202d43cc86950d261a443428b3d195632a463d87bb0c7618fc31e8c9f0b7e16f42118205080e2dd41ea875b1ffa1aec2d3803b10c220bc42e82b5092a199c332856507161d520b1c3ff07b1030602185f28127254408588e2811f017c3cc800b02120ff42e480b50b361634273840508da03e46188c97195601c42e2408d933227b40a68aa8810725044e1815313810136084805f0b1a0edc0dc8083009a058c00580b50d2216541df808f0d8e02343dd8929031e2fd4098800d16e902362ca83bf002a063a026c08d010604242c683b7037a02d42cd83c502862fd4049813116ea00440468799016a2fd4084858d076e06f4041859b078a050c049813116ea107402f80c30b3e165478f804c81271e6402180b5193e0f4434a869107920f1449b89210b5a10744828241053a0302026c0b517ea166c1e2810902860ff43cc808d010616341db81b90b921a4435a804d16ea05b4098881f125224c421c8f34811b02340418109016a030c348859f0b3616541e2846102862fd426687bb125203f4576408d810602d406186910b3e165404684610f76266a046c0830e461a5434889af07fa017c061800b011a3e1c4cd85db12d5023602f80c30b3e16542338f4f08c1020e05a8ca907fa04242c683b703721c8c02685950a3e0d340ba808f0b2a0efc0c78013011a1a541e283bf0c3a0bbc0418a4b0bba29e2041c5d70bb22922026c05f001500fe084858d076e00fc59581a5037a06e40268361034d0136061859f0b2a0ff40418467014211841e7801500e6013401f85d9016a017c347868503f2024c473800b0c8a071427d816d092a1adc3fa89ad0c861a7464b85130b0907e634782d312d9069e061859f0b2a0ff4041846702920284039803f009a02d40bc8539030e1bcc3068aad0ffa1fd4334861b034e022c30841a78d1e166c2ca84cf11a10696061859f0b2a0ff4041846700e6013401f85d9016a1a3c34281f90956069c47c88e7121607041b08539030e022c379860d1f3a222c55687fd056a12543fa8669034606941d686410ea5069e25581f90186167c2ca83fd0106119c0398461009a00fc2ec80b50d1e1a140e2832309f6069c31b81a3034a16c432283610a72061c3068f9d075a))) (q (q (ReplayFast.packedGroup 6 0x2d045c3820712be26e447e814b026203ec5c08b7d141a05bc1648122920b16741e181cb077a165c1e383b5039a3f346248b57002630ec11c8bdf040e257c47e890381fa23ee2668a2091f30ca41004325865a0c9410048e78a3612ca471c16f0a82063a46ac423003e1002468cd2d032e3682465c06100b613fc25380c4917b0ad424a81a889db0c8c27d81371e9a038a274c4ed0b1213a2459c4ff09c522be0538387035d226e19382b903ee0902445c577037921ee28d84b08a0b141427e840290c309c413780c290bf12bc7b083d686df0dbc0c940b987ee02e45f4854312792176280864880771ae401d430b804e0c2c101485789b612ba421c6d70ec5210625380f0907b15347ea483784ca0932417c39f0aee06ea415c25d105520b614780c29057098c1108245168e07f4002838d03d20c9406147df84ca1f7a24dc49b0bf6092c12e82670a791f7e3ef824a904f195c32d8876904715a43414821873a0e4c127481f8a16141c49e45f3872a17ca40cc0170f75205e2b983c4902315cc407c3930d0502e605c856d127a13f4062480d8ae22f823f3c0ab015220b23efc297049a1ee6009826502361d4c3dc81ea8fb7169428c8ae30d991f5628b84b08fa718542f747c9800a1eee126824b03ce07ac3b283630f751ee61b187b88f770e3c3dcc2b901851e662a5818e8ef31d6c1eb47718a8e063a3b2c1eb065a079a3abc00f046207a23a9c2650026046c19681ea8e9f15c40dd472380561002386c00f043e1c3238ac54301891c360f3836b03d11bde01584048deb098c12646f185261bba234c36304991196234859308c9176e2ed885d107a176443045db8de2176c2eb88428de321042ee887a8d331cfc35745b3826200f223cc63b08f216ca348c5170d31121e14880230d22121a377c24f06ca092a160c2870582092a368c29304951b1e0b786b786e2093234fc321058e03bc08c869f0a791ab60e881d3005e0c7c3a782128d3f08ac5fd4699889a3e8c2594695852607fa349c7c7031d1a3e015868e8d2307fc125838d064e1842347c1ff064e093c1c686378c6e093a342c397024215c40de46458526191422f8391037a092c013820303fe0c0c30846458aea15dc303463f851e091a31ec28f049d18de1258611857a0d94061460b89621b5c3cb45f3871a093a2cac25d049513be011858c89cb16742c781cf0392072c0e681d103a613bc003800901f203dc2ca8c1517b630d45fe87ab170e05ec40b8821026204340cb8b53104e2ebc02e84e507ee03222cac59d0786073c0e481cb077a165c1e383b5039a07442cd85f30c1616545eb8c13175a2d440cb805d104220640bd80fd170620c480780968c172fe42cf8b4c8be7166c0e781cb03a217cc5fc8bf7179a2e9c3d5861116f917ce2cd81c9039a07442ca8bd71826182c5d6459f839e073400e859e89df073c0e581d30b6217cc3d586370c7e18f433e86450d0a13bc5a94685839e07342e2859f169919f65c385c516f919160e781cb03a6034c40786430b8a2f340bd8bf68c8730540bd8bda8c7b16c42f981cb039e1eac31b863f0b3a07242d081cd03a6190c60a8bdb170e2ff45d7863d02f60494064802d102e203c018800b1046005c1fb842a8c87166c320c5c5174d18fe0e581cf0f5607240e681d30b2a30545ed8b8702f6205c4108131032e18f22cac1cb039e1eac0e6859b0b2a167e007859e8c7b074c5d78b53001e3cba31bc1cf0392072c0e681d30c6e30545ed8b8702f6205c40788210c7a2ff4098819716a600645d7463d800a00840228baf01a62d4a31bc1cf0396008c013801d0b2a2e9c5e68bf716fa2d34308c17b01a6203a2cac1cf039a16545e98b4f17562e0409880d3101916560e581cd0b2a2ddc5a28ba302f604c440b45958392072c0cb88210b2a2d040bd8b488b2b07240e68197103216540988b788be716c40e481cd03a2074c61a8bd7182617cc0118027003a2eb45fc8b510c17065c09888188be7002c0e885b118262f5c0e98c35078607240e583bd078e0ed40e680050b362eb42e28bf9032e208440c817b02622e0c0068b508b8b07240e688568b6307240e585a3869a05ba2cfc21f00b5166e0e781c90b1916560e781c9032e034c40845138a260f622c6c291018d144e7b084b08a1b081c0f88aff0e1512ae2f785f106de122e2a4867088f31dac3dc445f8526093a224c5a50d35104e3008607143e07fa1ffc007000a3c9435d8f1d07e600f40f984d7025e0bc409443fd81e60aec12543d189fa139a1e6cfc304b10f262b783c587321a0a1dfc4ff0a1a04a21dbc50f028504ae7eb8134824f049c004812a85a70a4c08c426188ba2c0a0fcc6150c05069e22f81a58c2a17c201fc03f16fd062e01f818a817300fc05c416d807e1d5a062c03f0b45030e01f83cc8183098412540bf807e092c0ff820304c20c9c1e640bd9eca0f5a05aca0913f9023e0a7898e80bf29b4537865514d5013e31384b10f2a1f52026ca030961010e1eb8fff03b500fe02f80b5007e304402182d31229010e01f80b518221e64061804f08f2010c3ed804d0b2a0efc13281f880871e6405a804f0f76010c1fe8c9f017a2dd42e483c9078a311c121808f03a202fc37a8a14817f1a5434881a6809f02d40608c7b017e013c0b68c6503a603120b6c0bf009e02d40608c7b009a) (ReplayFast.packedGroup 6 0x76205ec1e3007a242c5ef81cd039623840e488ef017a052c0a68917000a06b427281cf048a026c2278aea835b07340e488ef039e031c4868187814e2e8a05ec0070396072401e8bd3014b05c4048c58f0b2e147a01ec1e3001a242c002859d0b1e073c0e485a10b2e073405288ef017a028c01e89050b1a2eda01ec1cd0392029447781cb11c2242c0f180bd0296004c003803d0b46304a01ec1cd0392029447781cb11c2242c0f180bd02960034003803d0b622d3a01ec1cd0392029447781cb11c2242c0f180bd0296028c00382f502e205bc01e8533020224441648913070602441ae82ad030e1bb43798a7b155a06b42be80e0812307340e480a511de24440f182c912260e0c48581cb11c202f40a580a3076a241c048891b091e08642b28823124500f61eb875b0ec61aec36b803d020a0ac41ac81d7120e024448d8537091e061c30f80e085eb07340e480a511de072c470890b03c602f40a582f5098e309a17ac59d0b2e0734267891c817b00140038013001a0bd40e681cb11c21394353810101791a9e1e183bd039a0bbc488464189ca1a5c7a181cf03962bac0ee844f07a3094404d42f589ca2d5c61d82f507a22ffc34b86b9007a08141038c4904020bc451c84d70806319c26f8c7487a307340e588e10392048c493891d02020b2448842f5839a072447781cb11c205bc48b814d182d02960f1800d0026242c0038005014a2d5c098802f17fe17142ce83c30396165c1e382391206257a052c005000e078c009800d07a207240e68641005e1a9c07e83d70eb63c7417a8b4d02460bc43bc80a511723c645a942f583c600140038013001a0f44320802f05ea2d4c3bc88b9839e072445c81c9039622fa17ac6a7000a001c0f18013001a0f4407d80fd07ae1d8c38481dd06ba1d6c78e8641056200bc18f81c903961de405282f5117f01b42d18b4e85eb2cb40df80dd0d9e0eb417a8f18814b073c0e48277014a031c5a246a7800a001c0f18013001a190401783d112161a9c2ce81cb0b2e22fc164897701fe13344c948bf8392072c4a4816f13062d3c0aa8778917316345a2477989ca073c0e580030d2e2bac3b18f43089e0f5c04d80ff04a20772353c1cb039225240e6812312f6042c5a6464187a213941e181c903960f1c0e68937123e25244af82390c8207dc091897b02161a5c05187b5174d19060e581c91292073c0638971014e2d14098864087a30f0c0e781c903960f1c0e68b51026200bc5fc812307a225244af823903ee031c33e897087a307340e48b5102622fe4091802f0786073c1e380fb07a228344e5823903ee031c534867d814e2eb21e8c1cd0392048c1e181cb078e1714164823902de28644dc814d1825078e48583c3039e07240e583bd078e0ed45c483d10cfa22844a488fd13722de407d89371396078c5c1467d87a2242c5c4800709ca0f0c0e781c903960ef41e383b516f21de419d867d02de22543538b8111fa2d040aa800f122a1a5a3bccb7907a2073c0e588fb112a22fc3bc80fb11760b2445c48fb96f20f444858b8907860ef41e383b5126223f44848b8711f6248435382f1168207bc007870b122b247c5c1490987a223f45bc890b17120f0c0e783bd078e0ed40e689091682167c0318b83126e24540fb8920921307b45bc890907a1247e79b8f4307ae03fc0ed48fd839e0734102802f00c62d021e8c1cd03960f44470467d800e07240e5833b029a05bc5c043d191f607b400380050b1e171433e8b9d123e0f4447e491f839a247c20184df171923f60e6890b171224744998b788ef323ec00282f10ef208141004779800a001c0e681c905e2048c5be88fd11f6242c5c48935043e078c5a08b79026200f448886bb02021de249ac1cd039223ec4858b8909ca0f0c0e783bd078e0ed45c18b79126e22144778927123a04040ed87070d4a028c49a8b76926f03f407d8042926b00142cd48fd839207344dc810b11f923ee47d8b78926300140e781c9126123ee47d81cd12162e24493891d1267131c5cc49278b3a165c26648fb924e073c0e680631682242c2ce859701fa24cc01788fa926716740e78597125313544614927970e001c00281c9039a2de449382f102462df417c8b9c924f081400281cf03920734493888511de24a4498c277014e031c5bb492992162e241e183bd078e0ed44948b41001e2e0c0f787130e163ff47a183d70202076a494c03d1efa07ba493c20512162e242ce83c3077a165c1e383b501fa03ec0218b8303c6133453b46a7805a242c5c483c3039e072c1e381cd112a2384017895f122a09dc49082f103ee08e45c381e303de2de44bb871301fe1a9a490c1cd039623840e48949000e0014091897b02162df248ac1cb039225240e78895000a031c49389709217004400a8b41076a0f1c1e183bd002e2e0c48a8205040e242c5c34915802200545a08b79122a04c44904927814e2dda490c005000e07340e4801516fa048c1788011079e13942e2867d120a302a48ac011002a2d0400b800509ca0f0c0e781c9078e073444288fd11de08e401e86bb0d36028c2c68b76921700541da83c707860ef400b8b8303da001c002859d121608445c985c308fa0802484c007000a2422485cb79039a23f4484c1310cf924160038005078607240e583bd078e0ed40e68905002e00545c1823916f2)) (q (ReplayFast.packedGroup 6 0x27e4346849502560de44e985bb13f616b413a8f6301ca03ec36589cd0e32293c04f4275863e0ac401781c903960ef41e3807300ea05ec041813904ea1b8c0ea871b013d04ae18f82b1005e0eb409586cf0cc91be60e781c9114e06fc2fb85f913e203344e48489082a0dec59886f88e8b037c18f81cf0392053445382b1005e0d4c0df868706fe04ac46683ad02f6202c36780e50afa19fa1a1c1c900b6053406f8343062a0c8c4e989fb0b77167423e43438392072c1a1837f110a02da2b0c3bd0b2e19ca1a1c05b029a16ec0e781c9114e017c0df81cb077a165c1a182a7056a27244fc88ab0bf617e44f389f1016e124c2b086730cfe0fb44d8434380b605340df85bb06a61d2c3a2805b06a6017c1a148ab8b420f1c2dc853c914300c424987eb827219960bd80e48b770724346868b13f21bec4fd405b83960ef42cb805b0ce626aa095c02f056204ac09c405b8392072c4a9837d01be0d5402d89a9064613ec34481cb039e22640e4895300be163c0df85a1078e0ed46518683016e15942dd85a90a7a269c15a8b428b7707240e589530aca1a240e78899037e16ec4d382b5092a23343aa87eb0cca191a2ddc1c90396254c2b28689039e22640df867f100a20244058fc5119a191c153866512e61e942fd8489133d016e06f859d0786193c02f8ca30396073c44c81c912a622844d385d70bb202344b4805b16e600c401789950b76258a02dc1cf0b42165c0e688ab046a16ec2138f8b00b508d60e783bd078e0734031805d046a2a6a455c01900362f240cb8c0e9143072c0e78899039a1bec2da8963112b018c0178b72910b163c1da868280bf163c1da868300bd217e0e481cb02b2054c32c89589047073c0e4889f056a277a3bcc1c9039627840a7898c811f07240e5808e8eb7073c0e4889f092a12244ef85f713b51b5e0e481cb039a237c0a788ec826b1fd40bd81348ca726a40a689fa87db053429c89fc81bf07240e581cd11ee0534472405f8b2e0ef433981cf039206fc0e585a1078e073405b86870dae1aec4ee88c11572262448c85650a720fb415a82b1054e2ad450d805f0a7a16dc2dc85fb156e2a8c55784fb0062124c054879f17de2ab40bd80de87db072c4c48597077a19cc55c853906c207244ee85650716073448c81cf11821a1c0df85a1078e1d6c1d688cd10161fac7cf8779156a14f42d483ed156e16d4551849309f21d521f6c1cb1312165c1de8673157214e432981c913ba15940e68919039e230434384e5037e18a427d8ab30f4a191c24984890cc62a8c1f68aaf07ee32023bcc1bf119a1f3c0e68919039e23042ce83c3092a22f43aa85a909f6193c55b475b839227742b281cd1232073c46086870b3a0f0c0df831f0646286c55b86fb156a125432785a90b7606a455187cd09f21e9237dc5a1078e16dc29e46f981c62ab435446ed82160c5454781ae8daf07240e5865b0cae02d235dc1c903961954047c08f13c51abe0e781cb077a0f1c13a8015012d1a9e5c0845518451a8e26c8ad48cf316343b683f08c8300242008405080e135c42f461f91a2363a306ca251445178e35184b082bb1ba40ae45d38ae206e22d8c2bf01e5168e03680028b1b074c00144f58ba6189a1e8c8e70a363eda1d3c41d18fd0bd63c0844c852b1d7c7ac8218851315dc341423b852a0a240614219897e12c2107c00d1e5d078e20d85c083af073c0e484ee835b06b4033806d170106b65bb8069175506ae031805d001e08ea0d1c2930c05061e26b81248307048c09381818052138a099c663009d03f607c85b0817b30642058b4e815b0a6406340a38532093a021c6630bc500f62ce81cf0396165c0e6890b007a2254442804301fa24a2021c1cf039200f445081cd110a072c44a81e3001a004c485800707860ef41e383b516922ccc5ef890f0146249c02188c30a6613d405680bd026606ac2b28823119104ce0e781c91142073444281cb112a06fc0a581ad0c820c7c1078359026a04ae3d686ae817b1be437d8f9d0f5a06241d38134815b0e841d1812b0311028e0e781c91142072c44a8171118a053c5e94043800a0f0c0f183bd076a0f1c009890f001a2d2401e890b17be010c1038faf041e073c0e488a1039a22140998b33039622540df8927118614cc051864106b2062430683ad0346075a051c03d1216078c00283c3077a0ed41e38013121e00345a48bdf0086081c7d7820503fe01bc14e8ba28087073c0e488a1039a221408588bb077a0f0c1e383b5121e22ac0d6823903ee031c45b80ad174500f60f1800d0026242c003800507860ef41e383b5007a2d245ef890f017a00bc0c381830afe14cc021867906b20ab410c81ad0146052c070861f030108665a4802f077a0f0c1e383b5121e2f7c0e482188307001400381e30026003401e80bd0306061e5a4802f078607240e583c7039a25244af8239030e07dc091897b02162f320c3c1cb039225240e780c7030e25c20c1c1e3001a00f45a480bd005e0ef41e18013078e0ed4487890b17be001c00281c9030608664dc8239035a073c0e4806f03af16345d1418397be0ef41e183c7076a243c0e781c9039616842cb81ad0146052c5d18bd30306031c0b786f30e4a075c58a825106ba0ab404d84610b9a09620ebc1cf0396113c122809a835b13940e781cb0d2e2bac7a1844f07a2) (ReplayFast.packedGroup 6 0x2a42b141a1839e23040238189016a13e455a85e9155201dc0e6891907860ef43798af9034229d227cc68906c2073c46081cd123207244ee8173008e17342ce83c3037e01441f7864f0dc616a449c87cf119a0e0e18a85bb070506261b081cf1182073448c80470bce17ac55a8aa900ee14dc27c86f30312154c07d8a748aa7011c1e183bd034113e60e788c1092a0ad402385cd13650d861de859706c213b63388ab8842f0ad424a82168993072c0e78899131205cc02382ad056a25a42f3842a892712543db8938885707240e589a7029a27e21f7c17307de2ada05ac1730392072c05a441784ce09221f7c1c90396194a1c1c1730392072c54189cf029e25e20f7c1c9039a001400381248353073c0e588b500ee25a20d0c26705dd05ce0e481cb02e6117c60a81c9039605cc0d080a3175506860e481cb02e630bc1da83c3077a0f1c0d0851716d106860e481cb02e630bc2e580470f8e2e04033858f076a1a0c27281a104ee3e0430341a18392072c0b980470342304c133824c834307240e58173185e172c2c783b50d06011c0d4846d0bfe18540d041a98392072c0b980470f8e2e0461785cb00ce139479141a190c6307a0adc6150c0104d615a860e817b0ad424a87be807b305c2ce85a1017a10ac01e40478392072c0b98047185e309c0e481cb02e6011c611805f09ca1f8c021409f8412300a021c5c70085017e61181cf0396113c353845101361eac3578c1680b7016c32c865713fd016e26489dc808f16741e181cf039206fc0e583bd0b2e073402f805b026a05640a988db111a027c4aa868d056a12540238885016e0dfc339867f12b2201c400852d18861d440d484fb0b52193c4ab40478396016c09a815302b207241de8597008e0d543398958808f04d402d815902a607240e58557016e15544a685fd12860dec0e688db0aa6254433289570646073c446809f12aa125415a815b00be16740df85a11f3616a42d585ad129224fc1fb842d008e0f24643820307de3dec631409f80b604d40a981590392072c04f85570aaa02dc2fb894c813f016c09a815902a60e0c0d081c9039616841e3853d0ac225641aa852d0d1216a40e7888d039a236c02f859d078606fc3d2879d0ffa1c743b78669013e25240188417079e07bc326895683df07240e5859d0b2e186c26a894e813f07240e585a1078e14f42b089590b52073c44681cd11b60f0c1de81ef1156255c49f861d005e0ac404f8a4f12890e0e0e481cd0396236c27c84fb129207bc4ab41a1826a072402d815902a6072c2b0895906aa1a240e7888d039a236c02f81bf0afa1224249894d129217dc2fd81ef016e250c4ab837f054e0c8c5a1413580b6017c0e781c9037e072c1de85970dae04d44a3889f034219943bc8323070615f424a848913be276c2fb85fb0ce602dc4e3808f07120a9c1b08b428707016c36b86650ef213ec19181a10392072c09a89470a5e073c44f805f037e221405b85570f4a1614404869d1fea0e0c33f83a511420a0c4eb802f115626da1c1c05b0dae19943bc84fb037e07240e58135128e14bc0d08885016e155c3d287cd0ffa20240e7889f00be0ef42cb89df117a19fc33d8673074218ec334808e85073fd434e87ea8343072409a83bd0b2e1a240d041ef8b420f1c2da853c834319cc4f14135839e072c02d814f112607bc4c58495056a07240d080b70d0e04d42ac86d700be16741e181bf077a165c33f88071012310c0d485a90ce6023c29687a509f6193c3bc41ef8392072c0d080b70d0e04d40e7805b029e224c2ac86d700be16841e381cd0a7a16a42b0867f011e2014404880b0a5a328c7e281ef0ef21bec2da889512b907be0e781cb112606fc19184fb0c8e1e943338489119a261c15385fb12dd06860e781cb00b6053c449805f039206844c585f90bee25bc06680a71791068609a805b03420e0c0e781cb029e224c4b780a7092a0ad434681570ab21b5c27281bf09f607bc3d287510e661f3453d8283035222bc2d6810b1815068602d81cf0396053c44985590dae17f44c380a903de06841c1c6650ef1068627d81a083df072c1de85970a5a19cc4c741a1839e072c4498495056a1a342ce81bf0b421e943a885850f9a1e2434e81a908f6038c2d485ab07d200b42168982826b073c0e5805b029e224c0ab86d700be13940e483a5071606740cc8387070602dc4b789790bf216ec4c58779092a13b401786a512ba1c4c0fb81ef18c5016e0e481cb00b6277409a8ab503421b2e1c58387016e17e453541a18396016c4c481c913ba04d455a856114120d8429c81cd1232199455b84fb06461be40e788c100be06fc0d080b70aca19fc404880b0f4a233424482a70ac72abc2fd8a6a8343073c46081c913ba06fc2fc85f714d62abc153856309121d520cdc5650fd104d60e6805b1232199455b86f9039626240e788c1039227740df83bd0b2e1b2c028c2b509f60c8c1b080510342067c0cd83ad0d9e2bf409a405186c214e424a82b509f60c8c3aa8585033a066434e87f502f6014237cc05f167d1b8e0e489dd070616ec54146cb8ce6282213acafd0d9e13e4450405b8392037c02d814d04ea13ec4fd86658b3a0f0c326434383920de42dd89d284eb072402d814d039e229c1a980df00be0f0c0df81cb077a0d0c4de802f05620c7c3a280b70df2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c19184fb0d16011c2e681bf011a036c2d486150926277a06dc1c90396251c0e7889f0b3a06fc2d080b513be17dc3ad85f913b61d442c289c70f121a747fa8283015611ec450802d07d210b44eb40b58b9a06fc05e408d82e61454028405b82e6014402d81530392053c33289e080b705cc02886650392072c3bc815912ad01460b9859d0786073c0e580511312226402d82b1056a258c215808d0ca20fba046c04700a2016c0b981cb1312073c44c82b5085602341588963054e25cc1d581c912a6073447283c3076a13ec05a81370212042c7e8897e816b014402d84c9016a072c0e78899055a25a4023817313120ad421585e9133214d41d485cd0dbe401c06f866a81b3065c0cf8aef026d02360e581cf11320ac44b182a712e60ab44b481cd11ca0f0c1e3802d0062036c06c89950b72090c1208273053a2dda02dc05b00ef0ef42cb867080b7016c0e58051131205cc0e4895302aa073c44c80b501ba14d4298808d1342037c09c818900ee038a0c4c1cd039623940e7889909ca00c44ca8aeb07b631e203bc1cb00a2262405a83550d1207244a9837d039a23942ce83c3037e1b3c03b83ac827301440e581c912a6073c44c80a9133e029c4b98173027202dc06f805b1312011c2e685fb0336301c2154139839607240288953039e226409c899f0312029c2fe8972831301440e58139133e02d406e8531134207240b98535011a15e44c483550d12016c4a9837d039a23940e78899037e1bb44bf85bb07de0c8c35483ad155a1bf407181af005a00c40868995134a0fdc46c41398396014405a80dd0a6226840e481730a6a02342bc898906aa1a2402d895306fa073447281cf113206fc05486ed12fe16ec1f783230d522ab407180e1006201cc24f899482570a6406640dd816a037406fc58f076a07240e58173016a01444c486570d0602da06ec1cb00a226241aa86890392254c1be81cd11ca011c2e6859d078606fc33587ff119a01de191864d07dd016e0e58051131207244a9837d039a23940e7889902e6011c2e6859d037e160c2bf848f092a1224046842b133e17a42f280b51fba016c33587ff119a0c7c18a832312c625fc1f785b717e1016e0b981c90396195c02ac5f7016d01460b980470b9a13940e781c900a2037c0a688a700b604ac02a83a3067e0dec1a183ef09f601dc05a83ed02d21fe43fd87ff0f5a2ab40c48139050604dc0bd848900ca03720c4c17300a205340e481cf114e037c02d812b00aa0e8c02385cd067e01dc1f680b502d21ff413a89e70ff6310c1bd89c906f2274c016802f137a226c2d485b9127210aa03bc17300a2037c0a6805b025601541a183ef09f607240e5837f016e0dec4e4837913a6073c4538353008e17340df85f9085612540c480830bd627b403b853703421f3436787a501c211dc2fe89f08343073c0e488a7092a04d20c4c49500ea09643938fc30d9e1f140728613005a00bc2d4889b137904ae0e781c902e601440a688a7008e072c3468689085627f42f285e713da026c03b8b2e80b7073c0e4817300a2053445382a7056a272421585f9039e07240b98051029a229c15a842b008e072c15680830bd227b403b85e7016a016c3e38b9e80ab05cc02880df00aa13ec33283ee80ab07240b98051029a037c02a83150646274c2dd83ee80ab073c0e4817300a20534453835301be011c2e6859d037e072c2d086a9119a3f2c1d687250f0a310c3ff8f9d15fa09d44f381890256068402a875507da14dc0bf8533011a04e44f985e5005a0f6c215842f0b52085a02ac17300a205340e481cf114e0d4c02385cd0af2183c2158055016a19ac02d85f70bf210544f84055839e07240b98051029a229c1a980df008e17340e585e70bca020c4f6807504b6015449b8458834306fc02883531f9606243548c43155a073c0e48173029a229c02385cd0396038403a8077010602342f48135085506260e781c902e601440a688a706a6011c2e681cb091e1254046842b0bd2020c03a83cc80a3073448c84f907de1a2c0e788c1039227740b981bf077a165c0c48ab500a213b20c4c1c913ba05cc0e586cb09f20fbc345838305de0d840e788c1008e17340df81cb031223340d087ff14a201d45cc809b0bca02d429c866c8313073448c84f907de13ec34582ef06c2073c46081c913ba05cc02385cd037e072c15682a714a229ac0c485e90bf202d455480b70a7219b4247856518d113e61c182ef06c2073c46081cd1232011c2e6859d078606fc3718b3b0c9e16a410b8ab50ca216d450d8063005e2daa1c1c1cd12320c8c1c183ee85df0ef42cb84ed09f20fbc30d8ab10c3a29d40e68919064615840e788c10aa6294403a82ad06c205cc02385cd0b3a0f0c1de859705de13540ea83db04b62a8c13a872689f3073c460855314a20ab427c8ab50d120d840e6891902e616741e181bf0c9e1b8c32885b514362a8c18f8275075915860e788c10aa6294415684f9156a01d40e689190b3a0f0c0e58aa9013615841f7864f0ca216d447e8a1a8ac3073c460848f0aa6294403a82ad0b3a0f0c1de85970c3a186c53a8ab105de13540ea83cf1f81154e0e788c10b3a0f0c1de8189016a068415882b514362ad432883ef0c3a3fdc53a41a1831202d40e788c10392277402384f9156a17a4554848f00ee068455680e1014e) (q (ReplayFast.packedGroup 6 0x169c3d78ffb1ffa1ea47a184d307a914a61b9867287db09641f6452794062b7228ac70915b90f6e26d83da89f7102c1f844f9897a13d628c80710bc513b617084c7020a210c1ec4163898e058a269c5af0bc10fd626d83f489a30a6412544c9966a1d7224fc4db07e5125617f820289270a5c061448f87ae12bc20384d70795121e2288b1a88d3072c0e78094845308a40fe436b86d611a223bc6630cb911663b683f28893007410041438652050a21dc7b30c4910e61498216885f1464225406184560182215c1d1084301c479a441583a213cc384820715420ea423543fd89b226021fbc5a709e63ff47ad83d90872000a1f7c0290842138420143ed8e0e076a1edc2ef0f2e1f42177c07100050ba617782e91af50bbe25e82ee879b092c1dbc27703e10eae1038aa103e20ea612885ce874b3e9425743a3803e108c20143a18a3201c4350439f87b210e4258438b8052100a1c1c4d30b2213421a1c38306860f643b1875f0e121ecc27a81dc868717542e881dd0686189a1c1c1d11e8a13cc0b187b30e12189c2ee81dc86d316342794361886e10ec2f143438f661c1219fc5cb0b923612191c1d30637145c2e58f5a85df131c69942e9897a12fc69b429d80de23aa144c071141d0a0e0378a3084eb071c356425b871e1ee212cc1d10d49036624b80d8847f019c224423d8b620ff210bc68f17c906861438594833f12a434f419b804627ba0ccc23f078208f20b2c00702c9062613387c882e7121c3da416981ee17120acc1c90c89055614986068273007c2bd4137873e0a2209ac39f1115039619b83b681c7009c57440df8a9a0ba206ec2010406087410d882c81b718542df40d989320f8a05ec345047502de29485870a4d02d62608f5a811f009c046c28d0405020e26f83f280ef14fc338405b86d219c202ac1c506363f2a028c01304e6079a023c1c90396011c2e6817300a201540a98159016a02dc041805b0af215f42aa894d00ee25641aa866b0ff6310c0e581cf039222342fb813512a9020e1de85970ce2217a02dc1c9039605cc05a80b700b6014402a8153039a056446d84fb039e223434580470b9a06fc06c83a106f6250c06d808312b219ac3fe87a5092a17e44aa4083808e016c345817300a201540a98159039207340e588db09f603641d080db011e1ca41d281cf111a17340df808d1296037405e808281bb01e412c40db8392072c1de85970a5a19c44ac40d98392072c0b9805b00a201540a981cd02b2236c27d81cf111a1a2c02385cd01b21f3c06d808306a20ab4047857f0a5a14ac4ac894b0bca183c4aa408f8ffe17340e481bf03961614335808f12b1036e0e581cf039222340df80db0b0a123c24a894b0bd2255206dc1c90396037206cc05b02e6014402a8153039207340e5815911b60c8c0e7888d0d16011c0df80db0106036406ec52d0a5625642f5894a81b305cc0e581c900a201540ac81bf00b61a2c0a981cf111a073446d832301b6020c27d80470b9a03644ac80bd8bce02f44aa40db86a20ab446640d980b605cc028805502a607240e681cb02b2236c19184fb039e223434580470b9a06fc1aa866b119a1ff415a82ad0f4a2554041848f0bd2252a05ac05b02e6014402a8153039207340e5815911b60c8c27d81cf111a1a2c02385cd037e196c2ab837f016a256429683550cd61ff43ff87a5119a123c24a82ad129625542f48082816b01541bf80510aae196c02d817302a607240e681cb02b2236c19181cf111a1a2c02381bf016a14ac4a585e50bd6255404182b506a22d0a05ac04702e6014402a815302b2023c1bf85570cb6016c0e481cd0396236c27d868b037e295a047c1cb039e0724446848f092a252c2f28954811b17ac126405580a205cc1de859700aa14b406e4055839e072c0288173011a053c44980551316156402d86d709f61a2c05a804680ab073c0e5805102e602340a788930ab2016c36b832309f61a2c02385cd039206fc071805512ba03642c2879f0f4a1a743c287fd01ca259c15680df130a179406d808f1fba19543aa80b7070e17e44b740e581c6072c2e683c3077a179c047878b1fee25d206fc1cf0396224c2ce85a1055a01e40728459005a00c41e789830b7210ba06dc0e30b9a072c2f485e51fba19ac04740d980a205cc046814f0396073c449805b0dae0c8c34580470392123c2448985130e17a44b385f7055a02dc1c580db01bd0156023817300a2053c07181cf0396224c2ac805b0dae0c8c27d868b039206fc06c848f091226144c385e5011e04dc32a8054826f053c0e581cf112606fc36b855901c6036424789850bca023c2f48fdd005e0ac42e680df0cd606643fc87ad026d038e0e5852d0a56023c2f2898481b300bc15880d90b0a1a7407140df839e072c44985cd037e15fc24789850bd217947ee808f119a1ffc335408d8392073c44f8173008e072c0468823055a0a9c04189c70bd2276424785f901bd023602881c90396251c29781cf113e016c0b986d706461a2c02385cd037e023405b80db01be123c24a848913b2277c4ed85e90bca17ec041808f138e0d7433583891749037e0b980510392072c05b80db0aae251c297805b0dae13ec34580470b9a06fc1de85970f4a1ff40b480dd8ce2023a06dc3bd0b2e19c435d408d80a207240e589470a5e073c44f805b02e6) (ReplayFast.packedGroup 6 0x1fbc1ec875f1eb20b2c26e8df310f6385a165cedf10f63932110c59f0d49054e0e981d11d11019616583d501f202dc16782db0f8e15941e78383097e115c032884d104a054c433406581ee0b2c1ea80f9059e0b6c12682510f8e115c27c82210e12194c236824f04ee12fc032811f0a6224ac2438d888a63358c243c071090d13e6110870909f224ac2e88e2e89f31744705445784420934128811f0e1212fc22b892b1a0a3904035848688af19442438e7c87bb074c0e88e3287ab0ba416782ca85d3099c0b242cf859e047c329846d044212fc22b87db07b90b3e07c816b1cf2172c16742cb8cf60b6c1268267079e0b2c2d2800103a2370c30685c485970b6400486b3023e0f54298867b05b6093c13b87c705961904236806509f234da165c4bd05d215846f68dcd08a6172c16543d58cf60b6c126826701f2177432a8daf03a212f41ea45318cf60b6c3e385eb0af601a4298467b81f205ac6f5867b1bd236b428d84dd09661e3c3cb86d90d3a36f40e885a3023e34d234ec0f902d636b45f6811f1a6a065c56386471b9517462e584568a63174c298848689a709ac1a3c3470499121e2e585c487ab172c26985c4859f03e40b58dad184639e425f851709621e347a185d100de01ac6a98d09059e38ec24383d51c9117460b58dad0ba239e2347c2c301e119fe33b815a8cf703dc6cc46738c2a17022cfc4dd0dba1e542cf466d8262044a322c5a70f2a1f4428c80710c8919ae13386d0834f09b40d346698b963aa2333c5cb1e0519962e58ce6885f1464571842e8cb7172c65f465180de35522e2c5c50c81191626b8f810809189e00382670f75179e25e8f5a8bab172c6e845d1897e194c2e2c51708da2b922dfc0f71c2116ae07c8df28a6b1aac384853482670b8409943dd8b460cfa0b5c3dd02d50f563da819b05220b541028db7048d05ae1ea816b023e16fa1eac16b07aa19420b5c4510b9205ac0e885d087bb05ac0e883dc8b3f1714563411580da065c08a8f7687ab145c22885c907a90586036819702c23dda1eac0090b3e11b422287770efa3cdc7ac83d5164a12ca2cfc0090802101420384d70c4d0e9654884dd0749166e07b8d9c8a5f03dc6c843fb81f203dc6ff43f981ee38521ebc0f91c990f4e07c8da2856f03e46d841158db60452110c4bf07ad05ae1fd816b0b360fe400480070b3e0adc07c822107a62f4c21c43d388a2172428c85ab0bce1ddc3be8f371eb20f4c65e8b390a5d167e07c8da30b56373215bc59f056d0fe62e484510baa11442e484bf142e1d743bd875f1eb20fe428b864501f230bc21c45d5897e002400384c9023e1754037806b19e5166e2cd83fb0b9a001c1e78db508720a4c1e385970b420ef40e581cf049611843b0459b87f605ac25f85c908a2285c3ae875f0ef63d641fc85170b35196607c8e328b3712fc00485d500de3a3c2cd8bad08710a5650b85170529194e25f86408ba703dc6cf43d380120f4a1fdc16b0ba6194c22885c903a6002432a851707f5195607c8db28ca71724243465181f2047c6ac410582620b7c082448783a6121a327c26503d5174e0e9816b0012172422885d28bcf11442174487897e00242f385a687bb172424342cb83a61742110c009000e088416542b78e1a301410f83dd040207a415b8395064a030a2acc325007d05ae2e4816b0ab205ac3278651090e139432346518ab237240e984868c9f05ac6dd42cb83d20b2c100416b8b9205aa264c7df04ca11a20b5c4c90c9e05ac0e984e501f2191c723459b801206162cd8291042d05ae0c2811f823e05aa0c2c1850b7d193e26480f91c7115560e985548993172424381d30002114400482d90d663b44766851d098e1322243c009090d191e00482d902ca098c06e42cf800e09943a981eb059e0bb411d82468c8b146403885c908a213222f5c0f701f23632269c39f0b4d047e004811e88af12fc320846d0bd5094e22b825309a5189e2598f6107a9047e2408299118e047c06745bf81f23542208c41115d505ae0b585be8c3711442e485f68c2704c4082448780e2121a2fbcffd0efe26441ea439f9ffa1e541cf44c989920f622f5c5190d9a3e8c10c45e793023ff46414535841214d21fcc00907f211122f2c25104ee28f22f1c1d303a23a0a1e9c3d3164a12b22f0c0f91b4d177607c8da082c31bac0b045d593d2135c2018405080e11b43f245d38a320fea0b5c00901460a64240816b019d1746004806f16350f5e00487970ec62c9c1eb45cf89ba26022e2c157096516fe00484810146231c14c80cf0722174a2ddc0f71b2516ae2e485aa885f01c421745b9898212c22d5c4510b550bd603884750b460bd22dbc391037114e607b85388b6b11d454687c087eb136c1fa443f848a18021fac5a70ed61e541fa84b3087e3cd22d7c4db0fa116b614c81188b5701c428c87f70b0b12f4373458381ee381a2bfc0f701f237e22bec575037114c625f84bd0a6115ee07b8cf68af3127c7b688568acb06341b386b68ac712fc25e8de68a5f12fc2974561897e12f467f455981f236a2058c6c301610d0e26382e10685155e61281da8aab01b479a4553840a2f6229fc20903b514e607c8df48a6f082438387130a6b07641d48b1e8a671c44563453181ee366a297c4bd1bc504be09781048a5b07fc1018327048514ae1048adc89a7))) (q (q (ReplayFast.packedGroup 6 0x42c701402f908a00bc15482a710e6063c40a402f908a067c03c84e503a2074c0708815035e20d4053827d0e5e1c6439f811d068a0d24061830f04fe212c193832910762074017821284ff0c3c0e982fb05fa0444085886d103a0cdc43a862b10f215bc40741c781be153408c8190823b21140e9819f01c220540d78835014e09f439687470e5605dc0e3807909ca214409a882904fe0b1c43b868906aa1d2c187811d018509fe1b88248823b21140cf81af106a074c0708815014e09f4396874710a204d4414872f0e7e1cac0bb81c7075e0474425827f10a20b1c43b868906aa1d2c18b831501cb21d4072881c858f037c2a687c7032104764288845033e038440a81af106a029c0bb81d103a60e6418288791ab635346b58417029a047441341af908a067c0708815035e093a13fc84b03a6042417d8317062a21d440e825f8a1e193212bc1d307620c3c0da8109060212220d7c19f00f213940e9834d068a0d247d380c30376042418783010aea212c43282fb01561d04398827c833f0e241bd838710f2214441a834d105d038642281d301c209fa0c7c07903a2074c254819f01de0464377824b04ca3a2c3378e8f02a6198c43b40e18e561f0c03c824b01c203bc08c808b04ca09a442d81af031e21ca12ac34d063906be077811901e207440e9819f0a7a054c0b3859e831f1cac3e1848d0c1e175c3378876826b05341a9834081c3164c24284a30952216c439860f0b9a175c294887680f30a841dd828b00f2205416382bf06ee038441a84b7105e15d430240e186ee20fc42281d103a60e1c13f872d01c23f0c039811904aa0d7c1ae8877023b037c41440e190e620fc0e8872d1f860384414835d04aa095c03d85cd0bb2216c33a887681c320fc0e881910a96153443b85db06be095a03cc28b108a0eec15081d3023a20ec15e82c5107e0ddc43980e1106a029c1c3827d0e661b3c3fa807300ea01e4414885b0a96064208ec28b076604740d781b5037a04d41bb887904be063a0d7c3c1023a0c64102828b108a07440e98835014e06bc6ad8bfb19650c6601785a5103906be145884503a60a8441a80a7070e09f43958177038e0eec12e883f03422ec40d7884b062615743a541af907e0a2c42281d3054220d4053838704fa1cac0e38bb1035e0b24424835706321d2a0d7c28b048d0476102828b108a0eec15081d103a606bc18f8d5b04ba20fc1bb80e1106a2ec408e431f8516211405388350fc203820d7c027061207ea08ec55d023903861458845076620bc0dd88790aa215d42b8847b10ca21b40708828823b04240e381d3014e0e1c13e831f0e661cac40e86fd0e9606bc189855f1096047443645a5805a00cc7d588548abb0d7c1ae835190ee20f4414431f83a2074c017831f04ea084c1ab83510e2e2124428873b0592122617d884a88f7161c1dd8fd4831f0eec2c385510aea15c4432886d031e064441480e105162112070c489054207440e980ab071209fc39987310d9e1d2440380e108f61a0403a84d9107e09746ae418f87760d3407c818f02e912ee2d28e84896f0ecc15d82bf03760dde1a6824681af21b40e881d30b5616bc6b48e8d1a32034c06a80d719be003c25b857509761f84422882f037621e41bb855d1f3e09fc39a880a89770a5c02281bc896f074c7678c5f08da071c4368177106a3934053855f033a21142fe88791f3e20246e787db097612dc3d245af83a60a4c0ac8845106a0a9c1c380a70abe0a04398845f100e3e7c40888788b5721b40e988650ab616bc14981590dee21143f38835054e35dc6be828109b61ccc37e88ae8aef21942c481d30aee05642b8887910da16ac2d7cd6908ea35a47638d1901a6101400f8cde8b5718a4317887508fa212a2d2c4d90bc5167e2288e808a17142c32441938c2a17c42f683730325166e20787868af70f941f184fd0e2915e612888588aa701bc2da4275856209d2030c01d00c1075e00887ec82e7075c0b94169804e05a2298c4bf1b4d126e24d860089f30a2c06144c98daa040a243c2650da1112600984c8830b00ac0c2422b8456112223bca330f19115e07b85aa886703dc07c8dfa87f718542de43f983a6074407b8e0287ab198412885f485b303e473242d58c72170a165c4d9095d08862e3847680cb0194089c00905b21aca032c2cb00ca03dc27483d503a6044c6ec82b70b3637bc26d83f88227074c07b8065022636542f585d309b20fe2089c1d301f201940898db30bc2172c1fa411389ba0be40e980f9016e01941fd8113097a08843898a9104ee093c16a8a930a3637b2089c1d30012001c25789810af21e3c203840b0db23c7432d81130aa607ca1fdcddb07f3239c2e587b087ab03e405b80f709d2371c1e9852f0baa373c26c85190b5e21b43d842cf8c2a17fa165c4bf01f20b2c0e983d5059e13d41fd42cf83a612fc03283f909b60b3a1fcc4f51cc90f560e984bf01ee01941ea83f909b20b3a1fcc31b1c410f560e984bf09ba0b3e3f7836113010b2e07c80b7097e019407b84e9059639341fc8ec709b6115a165c0f701f20b2c25f806509d20b3c07c80b701ee385c70785170b9613644368f5a859f12fc07c806509ba12bc3c787911e4a1dec16784bf095e3d6407c80b7086610c41ea44578a3221b427a43d590da3d12167c7831c8a1b2476442cb897e) (ReplayFast.packedGroup 6 0xb244248349068a014c01780a109ca07440e98e8d049601d4061830d057e0224090886d118e12ea03ac1d103a60c3c180832b06520c9c7018875103a20ec15282810e5e1c6439c8213042a04c431d82e680a705cc0174001805e05cc029884b00aa21141c0802f10920c4403c81d103a63a3c74287e1049e3a341ee833b00ea1cbc39f82fb0212137443680a103a200040e983d109d206545908481019d015614c802e80a701e4425802f03a2074c0728291186630dc029885106f23a1405e832d00aa20ea05ec0e5005e13941b5823a80ab07440e9802f052230dc16f832f103a3a2c6da84c1009e12c41aa878d04ea1b4c40a8107017605dc41a814d07b9014e01784e5068a015405e8245061e0cbc196883f103a20ec02982ab01a904761a4824e81cb01e401780e5065a139412783490c6d03964258845070202840e881d310760a94189827d0e5e1c6439f821305f6039409a832f023904d6084802d03a2074c0a0811d9b6a04c440e40e5804607ea03cc84b005e028427281d103a601e417682eb047621141c080e504fa1cbc38c873f026a20ec1898213042a0bec17e802d0b5204240a0864b103a21d4085811c81ff03fc41a4135805e139417682eb0476077c12540e5854a0a8c41d81df107d01e6425805500f21cbc03a407980f22074425804100aa212418881d30e7e0bf4072833704fe21d408ec8350c5603fe09b887881cb212c020805503a62124188873f05f6042403c881d0692047427280c304ba0794116814080f3212c020805506922124188811d005e028427281d3038a01e411d80c3108a0a8412e827d107e07943958357058a1d2c346887280f3212c020805510920c4402987410e6201d601780a103a60a64142884480ab00bc1c082991089014e1a4834d03a609fc17d88350212043c0dc857110d90106051802f80a6015401782ed023900be02a884b00a60104017807909ca074c03a885106f2039417580c307360e740bb883510f207043438135103a0c5408580ff05f504d634381c1109621441bc81d304be21d418b862b05fa03fe39e873b0e8e1d2c09a835506a1039602a884b00ea21441bc8053008213940e8884905ba0c4431380f901ee20dc337818d10ee20a434481c305c6021c07d80e480eb014c017807909ca0d2412280c305d6079410e8333103a01e427283490186014c017824505d607941188849107e0d340e9825b01d620540c6882900ea03ec67d405580aa0b5c428405580f200bc1ca84e500a60594061832b10ea1a2c18080e1106a0bac194881d109201041a7837d00aa03fc3a3834082cb0d1437a411d868a098c0b282dc8203139432382dc81ff20d40e0802f072a014c020807909ca030c18782eb0656212443a808710ee0b5c41a817710a220dc0a688290a9a0642070c39501e206f40da8587069a05d4126883707bd014e01781d103a6014c1498d5a810f07441ad861d05ca3f2a029c08700a5035e1b580c2810f0a4c017405380a600bc03c84e5010e20d406b884b01c2030c07880ff069a20345f0882f10da15d443c8865070a18bc12b86810e86202a07fc84b03a2074c16e83311d1a04dc43a862b10f103c607c80f7036903861a280d70d6e20a4126834510a20ee442581d103a630dc6198053008200bc272803f04d2212416e8d0b05c605ec32c40d780a601e427281d103a61a144368e8501c2030c1a286b701ae0932070c1d103a60c0470184dd1d19035e134831d005e01e45f0858b0aea15dc0778814810f014c017807909ca07440e9819502ee0f740cb819d1c06021c18080c3068a21440a6882906e20dd443b8e8f0cae3a2c43c86630bf217bc7444087832a05dc1ee81d103a630dc6198053008200bc03c84e51096021c1a28245018620fc187827f01ab1cec3a5835f06ba21dc414854d0ce1021e42581d103a60fe461b8c3309ca214416e814d1d1e20a419e836d01860c3c34c82fa80a700bc0e881d3075e0d241cd828f073a21440bb883507ba21e40a68829058e209c7474041805e0a5c0208815056220ec01782ad107e0914029808710a201e427281d103a605b4061837104d220a406b82dd03ee356c06a8d0a81af074407c80f7036a20d40a68d4b01aa3412043c1d107620ee4199832d064e207442482dd01f203dc0da88350c3e03ec07f882910ce151c7ea4053805e010440a82ad107e091415a8873056220ec03c81df04ce09940298327066a08cc42582dd10ea14f42fc80f70b16166443c84e70c56035a029c041102a0ab441f8263005e01e42728492808300bc03c84e503a6038443982af056620fc41d808704c6077c0f08265109203bc07585930b16010402980450462087c390881d036e030c0c88835072a20a442580fb02163642043c02f048a01e427281d1023a07dc147816d10920b7407c80f7036a20d430f808700a6089c40e80c301f60dc4414408781d603c404385930b3220a4267810110cd047603c81d103a60474075823911ae021c19988491052207407d8db4823b07440e98d5b005e010402480450e42380c1ee8197106a0e6c0da40e1805e01e40e881d3064212a407780e10f8e14f414985fb11aa20dc43285e308ea356a070c32100f212a4077800d008a00bc27281d103a60d341a28349048a3e9c061883f106a0aac41d8053064e089c118881d1096)) (q (ReplayFast.packedGroup 6 0x2eec17a836d06c20d541b5876d07e22f9c238855b039a07242c781cf037e0ed414187131e3207cc13b827904f602bc055820b0626220c341817f02fa13c445486870ea90dae036858c85eb0db43f8820707e61db417a80fd039e072c1b58bad0f5606b42c6436d86aa0fa418d41878042061c17a431b81ee16742c781c9039a138c18d8b5e86d70fcc3b6828106c30d5407e8c1a85eb03dc0e481cd00420bd4178812286ab0fa407b816901fa16742c781cf0392072c0e684e303060494178802100360d5460a8b4f175630ac26c8b590fe21db410386ab18263c643d58701035a19e21aac1cd039203dc2ce83e90b1e138c092802102d20d8426c835518ba01b423a867886c307340e480f70b3a0fa42c784e3024a00841f987690eda3d641b04369840e076a1b0c8e705022f221a9c35303e10d7e0e781cb001a025a1aec1cf0392072c44b88a3029e233a1adc1cf03920a64044435997c605ec5c6419186b206446294359840e083461f4355978e13645dc4353831e1c4a1a8cf5903a10bd601081cf0392022417a80c8869f3c940e04341863a12ca19ecf5f0dd20792173c1cf039a0b9a197c0b30e1e07c2196c20707d906ae1e181cf078e073400d81aa864b2d5c62483ab18750c8628c8c16863f106c1f2431d80061e5a18dc01b02490c660018458862f001c2c781c90396165c023816f0a410c5622982bc836f11540db4313839e07240e58891015e2232188c4db09be3242187c4df03790bf623a8bae85f71dcc39b81d085eb09dc55242ef87e2000c3b642e780360172172cc4f0a323052171c47507e10b1e0c78706857f01c45e942bd898e05d2000c0010b350ad600083fc856700041fb42b180020da2157c0010c890ab6000831a8557000421042a980021042153c0010b9d0a9600085e68543000427b411580020452147c00105e9094e0008252851b00041fa428b80022d92142c0011e610a0e0008ca0850300042d1427f80020e8213ec00109e909d600082ee84d300041ed40b5800202d2021c0010085097e000836084af000479a424780020a0a11dc0011eb508c60008f22845b00044c0422580021a8210fc001175108560008b1a8427000479041fb80021a6a0fbc0010d2d07960008f3c83bf00047bb41d3800213ca0e8c0011e89071e0008ffa838b00043d741c38002169a0e0c0011f21000e0008002837b000479641b980021fca0dbc0011e8106be0008620810300040404161800205820cfc3cf033b16842cb8c2108c10646108820d186901fe000807e831f0004352417580023d9a0b6c2bd0481054e2a184ce826b0874175813503d1053610e82eb0179050e2b684e6828314240a14135800a0802090c429085a00441f3411f858603ca083c01b0245040607f8ef70a3a397a07fc5190a2e399a078c265048d03ae002861881cb185c25540e18982182c7a340df85360c2a06ec11f0015035e146822503f9014e14b84f8805f00bc28c851d1dd100be72e85171ca5000600081d1005e014c06ac0bb1c82145c71c40bb8a3a3ee2050ca2f09b63a7203bc2c10c0101561a4863c80a70d34000802f03a2074c22f8e8f0a2e3a12017c0010a22074c02983b107820bac0178077069a05dc07c80a100aa0b741948327026e1f8405e80e1010e0e0c05d8869108e204c40d884d107221ac344834f06fe09d203bc053005e01da05ec01703d100be01780d481430004288834d01f205d437a80df0a9a1a4a029c0010a221394050834d02ee1bd405e839700a6030a05ec0f9000214440bb834d09ca0b743f0824d073600fa050c4e50142097413180c3052e0472050c16500ee13940d080c3069218fa03bc00103a601d603a8ed10a3a391a03ac5170a32393a017c349068a13940d080c305fe0d241a284e501ba001416887c903d2091410e8636800300bc1a680b7000100be000824f005e028c22f80d700ee03dc14b828b09ca01d406186c7016d01d6000824f005e028c22f80d700ee03dc14b80a100ea093203bc0a103a2074c6ad8e03017a03940cb8e330d8e05bc2a08e8d1d0a01dc26e851f0ad2159c43788710cae213a072c1d103a6380c7468e8509ba20cc2b384e70b22147a06bc001049e00bc05180a103a2074c22f8e8e81431394050828f050e03540b280c281ab0bac17f81008143028405ec0f9016d028627281d301420b7437a8395106e093403b825d00aa030c3d383290eae07a407580170706021c423883110722134434881310360d3c1be868904e9028627282eb049a0a5c01f408780f23ae475d84c11b8901e603c8b5d1b9101e626384bf1d9900be051824f073600042b584e503a2074c07881bd005e0a2c126805500ea030c01f837304d60b740a98e850d0a3a3c09b8e8d1d16198c437887f0c52136443e8e830c960fbc23e407589ca07440e9830105ba3a2c7468e8f1d0a0b7c0b683311b6a130402784b10cc61e3474487a101b62914743405589ca1bd406182eb06020b72029c25d049900be2728309004e0a1c16e832501ad0006017800101450106063857d019500061a48345008200bc272800104761654061400180aa21140008389070e03fa000c001064e20ec02a8845054a0ca440e81c5065621d4345830f059221241a2834d005e02840e9827d010e1cac43b874b038e0d644144041805e0a6442280010082) (ReplayFast.packedGroup 6 0x309c0668c8c818f16842cb803d08c6060404dc09b0a22031c04ac03d0b3a163c0e781c9039616842cb8463033a062c0038094818f026c1908c6a81370244052809b1712031c5da803d033a11a40068b5717be04c400380c908da113c2ce858f0392072c2d081cd031623dc4728c17029609d43c08446818f026c5c4803d0b42165c230806f018e004c0068c3b04b21c1c38982d30649031e01e819d013611a45c4409b8b2e168401e807308c501ee2e381c280bf136c0de403d8b1e073c0e481cb0b2e06ac03d810d007a0524292804700be026c1368183048a00140638171012e06fe28e8bc882e302940b08bc1067e01c4228822480bf02940e781c9173e14740b08b7704ea1e04364846d025500f6086807b039e072c0b880fd170230bc04d826d030606042e5805f000a085401e41718392072c04881710122011c0e781c903962e0404d818300de091400280c71755043603580fd00f6043461784530b96089428b8c1a821b03f403d81c90b1e165c29280a5039a114c0568c950a320432056c5cb015904361a089ed021a24920d4c5cb02bf145c1124097814a057c04b8c9482bf029428c8160819b172c13f40ad8a3a089204bc51d02c101ee0d580fd012e2e2460b806918f2163c0e781c90b2e149428e85cb008e02b400181e50f021ba4226844b02be11b403d80cd048a06a204bc0fd182e31e40d5858f039e07240e585970136025c00285250a3a011c0568245018d06b626e834083570cec0b7415d832e05740f2416f808e163c0e481cb0b2e148c07c816e833f172c348418789b60d020b8c0f902e1060e0e781cb03050606006818106bd03260e781c90192001423440a5806602946044183812e06060cf846882fb072c0e787aa814b00cc0528c0082d3101c49e40a580662f3426081c9039609f45fb80f9014902b60198c17176a05845ff40ab84ce079a054cf1d0381029e0c7853680c701ac0c74035839e07240564033806602ac203803503de0b9c5b980910156101c0f782e7006607340e480f7024a00845a2802916b62dbc07e8b4f039e0c6c28d8f8909b227dc05488d2806b16742c7818109ae02ac20380a7006a018c173800d16f1018e0198b48806b00d40e481cd01ee048c178803301fa073c0318b4f16e62d040b4818f0e263c6413b8119018e2d9c5a285c70aa905a601980fd020701c45a74063806a02ac20383c3039e0ef41e383b5039a0b9c031800d001e08145c181f317321c2c7a18adc814f07240e680f702460bc401a80ab080e05a407e859d0786073c03980a700c606ac10281f30c9a1c4c1fd823504960a640d6818e814f00cc07e8b4f16e601a4001879711ce2d7a01ac0330156101c0b480fd039e07345a98c1505ce018c006800f040a2e1c61a8bdb00d2063c3838add18b100ce055816901fa163c0e781c90396165c0e68033182a061c05583c702d20f0c0168035047206fc07e8033182a30d45ed80a7006203ec13d83ec814f02ac0df816901fa30542c781c90b2e0734474814f0a4a240201ac16901fa00cc60a80ab080e073c0e587ab170e2f6c321806902fa313420581f718921afc3698be9127a113c25a807d0062040a019c0ab01fa16740e78597039a029c60d8183006600d41038c1317a6082c60b84cd097e221a105c0ab080e16742cb84cf1279060e05380f701fa16742c781c9039a0b3460c8279030603f460d82f103e630ac38984d90f2a082a13cc0fd04f2306a166c0fd183603dc0e481cd0052049409184d705e207cc3898795041609e628b8c2e841703f42598c1a814f05f405341bf839e072c0e6888f00622372053c0ab01fa163c0e781c90396165c0e680a7030f00cc01a88811106053c2918888814f00b4055816901fa163c1e181cf0392072c2d083c7039a06fc11c87ab041600c40538359030e06b4166817b06a62ddc13b84830f35029e055820b00620f1c0b483c3005a06fc11c81cf03961eac20380fd04f2102c0c381ad014d0b365bc80d31745029e0e681cb0392236c1a981f7014e1b4c5d18bb5020612d449e427984160f1c0b483c3005a06fc11c81cf03961eac0e48b8d00d2034c0c78bb90e2600841db80c68417082c07e858f0b2e148c0df81cf03960f1c0b483c3005a08e43d580fd030e06b4055858f0b42120c13c835d07d616343cb88e708ea2f220dfc1bf01fa163c0e781c90396165c166888f113a053c29188ac859b02ac0e781c90396073401888dd11d2052c16687ab06b2052c1a98187014e2ddc0bd8ba2859b30f41a981870cf906fe01680ab02d20f0c0e583c7039a07541038239037e024413d803111ba0544480427b8122073c0e5888f02a222b20dfc207031e06fa0c3c0f7039207340c342798b1e165c5dd8521171e11d4069835c837f03dc2ce858f0392073438981f305e2060a055c17d037e02ac07b81690b3a163c0e481cd189a138c0c1820b03de08141038c3d059a07a2105c169189a03f460c80f70b3a163c0e481cd09c6060c09282f1004207cc5dc82830e2505fe036817e837f02ac07b859d0b1e07240e6817d16b6006c271812482fb05f4057417f8a360d020bec1c9039a03dc014812305ae0c5a057c0f7201502ae0e481cd01ee02ac178859d0b1e060a055c16901560d841ad8baf05021db417e83f081570d5407b81c9039a0bd426b81250042)))) (q (q (q (ReplayFast.packedGroup 6 0x120a1cac4751aad0e3e22784b508963e8c3ea438d84e6069204ec015013907fe2c38589099d04b613381fe806700cc0964389802e025a1c3c34500a50e162c98599099e10641f283e1000a125c55d4381800e0f921bfc22d14c605721bec4e101210dee13388f086f319b47b58ad486eb11dc25840e581ca2ca210ec4c70069075e0eb808a8437086c10e808a86e70b84783414d829a1404094415387ca054c1f14371893e298c42b436f89b21f021b6cebf0a2e3ae21b5c04b04790d86038806f19e10d7e3a7812886bb1304111435b8b960aaa060c08b00a60302177c06f08ea0bba1acc20905f2155a1aac34d01450cf626c81c30f2a239a19bc3c9102e101219ac4d9098206fa194c4750fb90c96383871307550b1e1638aa08643008406742c387660b0a160c2c10a790c6e18e85b8825f0e9c26b812e85870b0c02043178b96074a189c06f00e2353209cc5cb04ad04be26082e115aa0c443c682050da604bc09c431195ba280c56a430d866623e2183c06f04ad0bfe03381de85fb149c2dc42f595a616e2173c53503a50b9628c85b885a717240e942d183be1b5430942cd889e10ba164c51701990b16015801102170e9c20e82c502161002162c0d915750aa6035845305510afe10881da821f12f408740ad80e202b20e5c2630395037601280dc8143042405041ff83fe23c2026c4c100990a1e07c8fe8807b005c01e4077850e01da13dc48104f505660b98158857b129c02b868e83ff005c1f3836f0be903b625380ec81871acc14986d103fe1254061824e82bf171c22a806b02bd03be1218199064e2f92066c3510965017602e80910a0603bc07682c301990aee70f84751a8d0a2e029824e809f013c1ea804d809a24aa052c7c7014a04620a7c40f029d09ee0128400823f01ac2298212808f011c08f84a707c509e601581fe82e3106c2de850702e1049620d812484b7365412d8d9c84df09bc6cd8e1b097e389a137c26f1b2e131c70c426f898212f46c9425b89b2365a11cce8b19ba0844769423592c610c44b0422789fe14041fd422580d60892111c2e1148a082428a87d6844301ac12b404f89820b840274133898204ca10ac51d042a113210bc017063d085613a8780824b100c20081250215050e20181430801082e2e5811083df00847a741e78b9611d408841e58812053a0ebc22f03cd05060338140826b0bfc09a403f85d600fa0e7c06f031d02c603380d3016207ea0e6c0690679072e12e88210115042e2b6810a839300441d18a9f0d6a235427e85430ada049404841bf863a12ba030c42700222a7c03084ca837b171c0e8871f044105a600b88f103ce0b7c10286130b6612d40b441ab8c7630740e040ab81ee0c1c1a482dc812f099c055824d049607ac3b282b9012d02e639183cb092e02e20d0cbe10259067614c8580832300a4200418b8b921144145418986122f92021c4550085060e15d884083030e74341417d8a3a172c1184171863e3d540f18005066a299c54340c3871a030a0b7c06f0461011e2518046829b143c19b864c812f0d8c1c7808a8033005c01581ff0d6202f40f383950031015604b8263034201540a6808a82bb0d3c5ac41578cbe07420a8c57109c5053e1a783f0829718347488ea5098e36ea0a0c17b02b904ae11182270115049624b842507c5045e27e84e28223145c118410f88ea2902086c06f08ea067a00cc0190ab1014e00c8052821700642bd4103803210e207ec01910c103ee00c8188819b006446540b9803202e2064c0191055031600c86368187006430840bf80321f22052c01904b5025e00c8818812b006410b4093803202fa01fc019007d024600c80c48117006406140618456018408b8140808f022c2d8403d84de0b140f3403587b23cdc0e34033824a0ca40a3403188ea1e4a00cc0fd014a00f400c8c851832040463e80710359006605281cf03920c4400c8c2f1856306c28b87dd068211b409580948033163c2cb8525008e0294188833b012e032401e858f0b2e14942ce803309d60ed4023833b012e029418883c3039e07240e581cd037e13bc1868019012625f200cc03d0b1e165c292859d006613ac1da80470676025c0df80350032073c0e484ef05ca0f0c18680a5062207340a8814f0122274447a88a500620be45b740c9876a163c2cb8525008e1674019803d09d602941e181cf0392072c0e6892f13ee26940858a93061a0b242778a7d01f62e8a063c4df048d02460528311063100f6048803d002e16742cb84cf02de0c7c16882db001600ac0634091839a00f40e781d7006616742c783c3078e139c06482390206024406680a48193163c019859d09ce073401e81cf03ae0f1c0158acf0191040e2c780330b3a139c0e6803d039e075c1e183c7076a0c3411c81030123043420d8090821b06445b18b5104122d4a081c0a5039207342a240cd819a04440878fac819b02940e481cd11fe042c4dd40c9852614b2063c03d07860f1c00b800b017a3d2c49e409b8a2e112a04ac07100de2eaa048c0330b3a163c1e183c70c9a139c2e183a3079608e202dc05b0bdd00f60668091012a0afc06380cd01220254081809b0b2e168401e846302fa167406484d5089e02940e481cd098e04c4276892d11e6055c60940cd8192026c01e844f057a05d425e8be6819303f401e844f194e) (ReplayFast.packedGroup 6 0x2d2c1f241f382e6094a077c02b01de1aca062c00d020607cc00682d1018a0b540b182b5021b355c73f8dff021a39ba15ac1c11e4a0bcc23a82b50f810bce69d828d1aa10b5614981f902b6204422f42d19cca040472f8d4f00de06b46fb82c5804e0c2435942b58f0613646fc42539c8238fc71b8d4b065238e20f9c1730019079e6a8837f1a9d078e3b5877f0539062e26c8246830b117442940ff81fe0a820b5c2e105a1043626d810c82af01bc23a8230806300c40b581571cb613640178e5d096605be2e5835082af00340ab8e7f0a2e172c0b98d57072a05ba049c02305221ed437785f30125055e26c824702ae172c0b98d5882af13640e182b50f2a12fc0ab416b806206bc7288e670a620ab2071c5cb0416070c236879507921bda041cf2509f500c600680311cde394c71c8e691ce2172c0e18ffd010639ac0c582531672397c6838ccd005605ac3a640839cd239c42e581c30ed6394c0c28e5f0812020c1718df901c635420c2c5cb030a0c1c6a840e3804e0a4418586ef012500c600681af1ca6397c73885cb03861dfc0718e6b08a200c2071ce710b96397c0e1877f07a200c60b98030818b009c071829301be031434a41db8c6a0702018c0311aa106be081800c83570b841424167953e0e3c0b3415d80d60cb20abcc2d1b6504be18e87d4823f01bc0f3400d801a391c72780750b96392c05a8da2801b047c73f85cb1c7e003473d812f1cea08240d5412f9cde04bc28b85cb040e0bf415b81d303a20b14384871f05e2076c16f82dd067606bc32e412f99aa2a7c25a8322823f07cc05b81e3001a0574097815705e6172c18b85170382074438486ab0fb23d6408f801105ee08245c8804505a90bde6d58e610d4639ca08fc1991996334c08f8ccf09b208241ec863085e739dc104839882af00b410381990546172c18b8517058a1c2417882f903b60b7c1ec815706760b7429a8432854739f473383af1ced04be0f1815d001a07cc151812f0b960c5c0e887091eb20bcc1a0412f99ae39f40978db285e7107400f83da8547078c0ae81f3016e00b410381990732172c18b851703a20b143848f5905e20be40ed82d505be03dc01482dd07b60cec28581570c5628ea0aec1f303c600341d5815d0546172c28b82f30776334a179c3d5153d0a8e66b8e7d1cce2a7c26c84b51b660da419a8441148105761d582070746172c18b81d1058a11ac3848f5905e60bdc55081db06ae0a8c0ae82e1185a1364731415d8a2e172c6d78bd517a2369c1d687dd09b205742378473095a103425c87a4875707241d58cd319ae172c28b83bb816a32ea1d5c3ab0747081c1ccce7d062236ca1b4ccd70776399a0f9c1e3001a07cc1cc4341999e334c2958cba85ab37ec6fe852b1b19097e10282d483e739c42e583411cda397c18b81d1038e1c2435587b30f7a07cc735866304be33342138a9f02ce12d422786230bbe18e430485bc83e739b40e1877f03821f6479281f30afe097c6668011053a3cbc6a8425f840e097a1a0ce71039233347368207062e1c2412fcadd1b51078e7208e390a2e172c71e80b51b4105c60f18f5502e22c2210cc4d9068106ae0e9870915ba36c2085c011003e042a006c00d1cb6397471a8e430b96086412f8e5503a23d641b485cb062e1aac1048b911bea07447ac802907b6101c0d58e5884bf397428b8e5b0b96071c18b81d11e861aac7ac825f19920e8c1b4c3c31ca1097e10382c508d6076c5c882f104ee0b7c29c82dd1cb20cec0de81570cfe395a10cce53001b003412f800d06d2393c03a85cb03a23d6410c8da286d300341b483cb078d0f5625a82ac8797145c2e581d11eb208646d382c98b960b221e1c4d9185905d625f817486d30f0c00680b707960f542e5851703a23d6410c81c71e6e3d0c03283691976007c1ed84070d8a36ba1edc3c908050da60168207058a0da40cc82f105be0b7419d815707b318ac3178a3b10ba28d21eace7d1cee12f41118db287970f1c28b85cb03a23d6410c83a319760eae18b86ab0b96071c7a183aa87470e8c1e4c4d718590f1e1598e7c8787003406a83c28593136416443c39c82172c0e88f5904323682006ce6f1c8e003471c83999cd239c418b87090a7e39b41708da88687114401841638b96172473c411f9006333a006ce391ce2172c18b87090d56003408f8e6b1b520d0c736411f9cbe07043ec811f03e6058c6fc41f385f207ca08fc1c30efe354423a8031023e113c1e541638756333407b820f1cda36a40b18d06801b0c5c35587090b960f1c2e58e6b079237e417c82c5199a23541cc846d001a0f0a1e4c5cb1cd605ac18b86ab0e12070c014861b00de0f246a843c787aa37e417c8a91058a09dc6668119078e23521eac1c3005203dc1e48d5100de17dc1e8c44f08a60f2e683826d03490f261d58ccd11aa083c1e3c46d0787047c683416388a6058a0f9cf1903e609dc102815b01b619dc31c8632856712f40ba425f82ea12fc6d841758566097c0ba84430a250b16103849081df0a4c01582c5066e09e403b80ee8783048c4068128877b103c0ae40b981722fa21ddc01106ff13641bf43b7884619ca09ec13d02a50ed60088044875f13642078479148d0e860148124862313041708add0622155c382862d08750e762a48462873305ac638439794260d021bec56d06fa)) (q (ReplayFast.packedGroup 6 0x16e23a806f00b63a9c7588eb51b82145c2e582f480b701bc030808f0c2a064c04a81fd00de11d4687830f1c0e02843f080e904ee3364069805a8143003406a828e811f0184037806d011e025633485cb06c1023e23a814f03fa0282036cea106523aaa030cea506523aca02dc06f08ea02cc1978fa1040a1d9c0e285c0803b18543e3826d034e016a000c01d000201846ae806d00c200040f683411d3101b603080011d220004030806d058a381a036c00100c23a9c26f81471c7201b418c8115081610241788cd904563a82030c06100020b1469e81891ac10186000808f012a051c03040959d3a038c75a408f828e000404782c505260254077408f8002003403680d503590076000801d00ef35746b185170b9634b405a8d5e803b000403b801d1d32023c75340a199b200440f1408f8cd20b140a38e0701aa137c2a9401d828e000403b801d1d3a018671f806d08ea0b140cf401d828e0072018cdb91d36145c05a401d8062007403080770002035c5178df102fe382a018c0770002042405084e9001a035405b819702b227da00ec01d000201dc01880ef01ee009c184808f0402080c1218333078103be70283291c1500c600e8077021213a400080a1001a035405b819713ee06d41d883b3060a00c203bc14301dd00c614d80308003000403b8d7f062e09d40a38d5080ef00040818077025611d40378f09042a0582095c5cb1e11040e03b8001020601bc23a82c5028e38a40be800c8207031c03bc0010206008c77b400180ee00040c5816f059204aa0c5c00104d20582015c28d052206b421e805e800301dc01580011af20d0c698402b831600ac000418b80ee06240818d768313051c0068071031101de0c5824700ee0b1471881470b96066c006418b80ee000403781df1eb2051c00685851e2a038c77e4077831601da0b0c147001901de00082c5028e00340d0802b02c23882015c2c505260f3c015827917ca0cdc24a8205060a01dc0458345049209440ec870904de0e3a0d0c06d031314640d6416f858a351a095c2c51a91030e16f82868003030c000812b1ada05bc1628e1882df031c773412b8002030c0958d710b960a341628d3e8257030c000812b028f0a4c3f0412b805e0034140806d04321e040d08ef08003007400080c305261f84006812b06b635fa095c2c5028e0b540958cc31c52388c23a85cb029d051e0958e251c5214740dc412b85021db43c0847503421e0c78440d78612009c07b81468003000400ec061003a1acc34a8293060a04ac1a2824904d6104c1e288170b160b040d1400181860a4c16287e1001a062400082691a8d000616280d705021e5c3b6816f0002291c4738f0e83130b140c582ab04d20c320b7c11f19dd000626d806f0001030e06181031ae635e46bb8293058a1f846a08d4f09ba05bc473416185020c5a061c1030186035e14986f1049e0d2416b80d70451030e16282930fc2030c00e86d1049e094419d8101001a05840368e1d04be33020a1c02b08362b3c5558227028606242fd8170844f049420d841f0b2214141138a00833f3ad40cf8e08861b172c6a440c5800603120c9c01508ba064c1f340c58eda03120cfc4db033d08a6114808a857733a42058eea834311d4364400187d238ac66282bb0001051e10183c1061a051c2c4850303410af620f831c81330af404c43959dee0194770438f8f2e1d8c24740e380de038a01dc06701a600ea049c2050125038628c80e086df116c1f0414b82960ab21b5c06b069d087e17c821e83f714640e6407f80ce01fc1d481fa847b127411e4183802a1174130826d030604621b4c519043107ee06989d503f503163cb80c486c30cd46e14357881e0c620edc4dd03b50d3e1cb8230863b185418e81a480bb004420e801f074e10042b681430b3201720d4c45303510d0e25f82ac8683040c742405d8a06164402e425f831e1c1c50a41db83a61aac17c8b9104be076a191c0130c9d06060fc8181059d02b622980ac863b0e742f743119c2e0584727400f801e025a0b6c1e902da07aa185c5c90b963bb2072c0e50dc90bf62e485cb1d5d0bde0e7853685e717242e58e2c85c717242e58f1282ef0d340bb816511c50b460358314859b129c1b5408580d60d82027c4c1009d012e06e848104f60a6401286030196092c252804b010a16c201bc131006d033e2db80ce84ff09fc542827c85970ffc0fd42c3840e0c420a8c22702a10ad60c783248547106c144429d84a206aa123c4db048d0a4622184411ee1094e26c810e83fb0d3c1b741f38a662e420f3c44f15a1078e0f181c2838b101c17141af8b920d0a0c1c1830131066e28c828e827b1ad456084b50599043630a817081c30b84070403b807607da07fc4df05f21b82074c0f50dfd039e3b58795018b0b2c5318b5880b3137c02c4093880e2d82046c31d0961016617c811480af01ac11840498b960a32018c24303f9008e2e58306801b06bc0628031001a008c0248057021a399202bc04903e6015c00e80590b9638047338e7d1ab239dc35984df08ea18ec178875880b300440e081c51e4a1dec0f3829d1bee03fc72f405785a20ad42e58cd71ce239dc10882a28093009c18480f70406080404683c1061a090c00880590279008e011819b01261ed41488309060a0b0c020852d0092015c07380e907c6) (ReplayFast.packedGroup 6 0x22404d85c9005e3c0c04c8dea8137026c20a8ce68113367c6a48e2f0112331a04dc1db1bde3c5404cc00309820b8413e800d10b21f841288277050a0e940378d8a8123000c13d8022811f012c0114089840e0b8403783ec810713641de829106ad02062e5833c80f70d141a480c080cf019c12c404f9b8e013c76240638f8e0e1c08c405b853e0e4404440518b96026a023c40b0a2e1f541ba808d0f1e10d404140418362045201fc713079900f60348080805f172c2e48f10802700bc009805104e6117404c8260805f09cc0c281028007000c007826710b2029401f8085005e0104042803d1a0e36a473881091cd90106020827d097a12fc2b080ad1bd901060ba8db3035233e201ec0ab0067095c2e5817e805f000c1338859014a00fc0428033007a0104017800304ce2164052803f010a005c1bd80470dc90106052808503da0104017c02f03be3d6404785cb1dde0b946eb403d800600fc019826710b2029404281ed007a005c1bd86e50082011e3b282ed040a03f41a4841704ee0d4a01ec02f1b4a016c72c403384ce2164052808501f60ba401e804700c600bc68e8d6d1ba63ba40a085cb1c3200cc118406384ce0dec30a84aa808f07b402081391dd1010613380e506f500f613381ed1ca60dec37284ab007a043a01fc00304ce1342001c0630892011c020803f0142000c0b185c90ac609f201fc449012202a404e819502560d343f0824d01aa0a5c171803f00f60a1c38983010dba2b1c1794091889201ec78e8147038101062248047079e11941c181650cde0d5405b818d0a9e010401080f702ca0a64051824b022a0d2412e81b301161a0c17583010c0e3ccc23f81e10122053409f8338815733f40568de08083011c1aa8449008202ac050404182ca0bcc14c804b0146092c077834904ba022c0578005008203cc2c5847f019d02be17583cf030207a4088820501a20b8a055c1c304ae08842b0839e814302ac0e98221014102ae2e4814b1bba0b4478040a9815201ea023c04700c70624031816500a5028613a8d06808f1124023406382ca03641254047808e018c18581d30d5601ec017808f8386063c11d807115ad018e224801700c61b94478876505da023c117808b00a60d24124408f80c623c437281ed16520ae408e406384c6005c031818100a6005c03181810141018e1318017028a059c0b0825503da018c05e816d040a12841d88333064e023c05580af04ee11ac0f882f30e263c7414c86dd05c6021419f8ac7043e08fc0cb8cf8815f051405740ab828a02ac05882f3015e0b8c14c81f3032e0cfa047c01701ee002c79980290376023c09340b184fe02aa057c6830c0102ae66b8cd102be32b2050c25d04c602c2047c8b3022e0f9203dc0f9069a027442c87e104ee0e6c78c803f011d018e12e816505d6050a023c0471dca3b8c774830b00c601ec13b846b040a046a03dc26501e20ddc19d802f0379018e774807b00c63472023c0470156112400b81771de603bc69081290142094408081d306ee1c8435580b281571124023801703da05140c580bd11e205b4250825107620c9c0718129015e0a1c0258683015617fa0a1c08b06920a2a094cef31dea34840218ef6823b04a412440d984ba02c608e808a815711b40428257067e0bcc0a58143032e02c2023c017008e06042248151017a23c41178263011603541a480ab01460564171833f05e601640a14047802e07b40c58323017a23c40b68145040a011c25083b1064e0a1c1f486830326002407b80d904ee0a64042835281b3181402080d8832710fc16e418b85d605461768053049e04a617582ed00a60d242ca808a81b30364241412382520544091418985d61d5a0c0c2eb046607a20bfcf07062a349a0bec5170faa3e8c2224177870a005c20d82171616054c2a1881f07f6119a0b7c0250e4100ce23682cf030204dc2b785890065059e29d851e828b07fc0a283e682c31dc43cc83e68213114c2e5821c8207004c081810882b30214158414f8b96335a0a5cd270b8e34920a3c5c90ccd050e73885c71cd5035602980d48007074c04280028257098c1a34115864208f404440d581aa092a088c4090b960aea087c6151651042622e827300a21d942f8803d0481040e22e838c81fb03f40eb40ef8b92172c77d40eb83f215cc0ad40e98fc20d3413b824d04a21432071cce3195e33940218ce681af07040e88f591e4a0dc206ac24f04ba0d2c04540b384ee03aa050c06b036d027607c8176812b3a1403bc1730001008e011807680ff0a5c13580c08047008c3348306804700040118e8f0a2e01bc6da831b1d1501b628b8003069e1e5c3c0800503ce112a02dc58d0f2e16e2018c51702cd008e011814b1d660acc74b4023804600c4037805b00c20bf4158405b9d6601bc6888dc305fe000c7ac85b915aa135c1d38cdb03a610f421b807e8063016c74f85cb0061018600a845d0f8e09b41f3809d0bea151c1b3867080b7016c03082fd03861dfc0368e95035e3ab2036c2fd03861dfc0fe8e91035e3a8a030c05b00da025402d806109b20ca40878e9680db3a44753866908ea01bc10981e508a601b400e8d0e812b047c75a405b8002016c7478e8506523a32047c2f105b9016e02d82fd08ea01bc0478ea702223ad2047c2fd03fa01bc23a8ea30426078c22a80151a1d))) (q (q (ReplayFast.packedGroup 6 0x172c0028e17009600fc03781f70d72007409880370072081410884070ce600ea02dc05d001e172c00280271c2e00f4022804b007e01bc0fb86b903be1b5400e826700b63afc0b485d480b7009c02e85cb003a029468d826701f600f4022800f079e0aa415e803a807b01742e58027000a00f4029ce17005700ac76f403d8b96009c768402f80060032013c0270006172c6e18003004e19a400180270046028c19d801d09a209b414c804b000a1f8400680710a3207ec68681871a05009e017800300f5001602e8005004e172c01e80419ba205d475f403d800a172c0208003001a09f403880531b8612fc74b402780ba010400780590006003433485cb00e237841b9832c800b003c016801d000a1174013829909a204542f4809e804f009c001801d000a11740208023010a014a013c027003a001422e844f00b6175401e80410b96393a01ec069001e00f40bd81f704a21afc268807d01a600fa02dc5cb1a3500ee2e58ed4804f01dc00e8017004e09c40f583630526105a002c063133a01dc020801d07ce00541f08407001e00b416680050046017c03f85d5007e077c7ac805b008a106c02c80750b72345c11c803a80b7018c4ce801d07ce00541f082cd000a01dc011807f007e101c177400587ce001c00283e101460a6402584d106ca016c06580c109320c041df8061024101fe0318041133a01ee006807100a5018e031812d0039018e03184b50082003403b827d00b1018e0018041001a12d4038806300a619a2031c003011a014c05d405f80820074007802d0306021202ec0ab0039014e15a800e804f009c51b80df01160c0c0294055810e0232029c0df04360802020c053005e0154020405380aa014c020c0410045014e02a807710b2094407a801d09a61f841a6805305320c0401f82dd05be01bc142404190b20074136800f005a0a6402040598b963b4202ac01d04ce2162022c5cb1d9100fe2e58d6a8067015403b402f81d2003a00ec0b1003a003c00182fd040e0c940178277053207c419f870b1e862a84128885905060032017c0b1003a003c00182fd049609443f0800d00e20b1a00ec5cb0b923b6200dc92b14061a8a007c00f013602c42e5800f0b923b640018033067e01bc00d8f1105c60cd4781401b8b96003c07780b10b923b64781802f061605d46f5400f803a003c01985cb00ba006c050803f005e011402c8eeb1dfe05d46f24059846e0eda022c023013a029c038800c807f003c011803f008a029c77c404581420ee404882370ce6036c213833106560e54044824505b9006e00d805f00de01142e58eef1de23ba419a8dd68037017c2e5801b00b205d41238d9e80b3006c02f847500ba172c02c87e104ee3c2407f8e2880b3006c00e800f00be01742e5800d1c520164784401b803a003c019802300ba172c00d80f700c601ec07b801b07d2134c3f0809d00a63bfc180813b0245018e02f85cb02ea37b41298dee80bf01142e5801d001e00cc6b88d7f02ea34e2022c5cb003a003c019801100be01141868d8b005635fa02fc47500de172c00e806300fe017c1878f0880ff004471880c51c51018e1da801c80bb172c058807f1d7e0074008800f0066018c6b580451c2e3b7c063805d1d9101fe05885cb0baa05d476840638162007400780330b961f1c19d81191ad6018c1a680b300ea0c4203dc07f00f604ec180810706920d7a03fc24f00fe02ce00d80f702760c041e040a180f601fe126807f049d0246048824e803b02840018033004600740a7885904a2172c65b806f19da0a141708cbe803b199405080030066008c2e58071014e33a400e8ced1962038465f40a1814202c603b80af8da202bc09a81ca815f01dc3688293049e032424d8154815b121c03b40ab8cd601da054c51104a902460ad839300c100ce04c803305320244054820f0b963402054c5cb0b9232c408c8cea812300cc048865a8143172c670409f826e1802048c0330122026e2e485cb1bd5024604c84c30066134412880a306920a64025807700c2172c6e88dc31bae376c6f28453013d00ce2e5803301460a6426885c906760d341288ceb19ae04640488cb08067026426180a306760d34107800d00663ba40fd8d1e806701c40ba803281330b6c0514091839a10dc01e40898fa6122c0d2406181d61a0c0ad403f80de01ac6bc85ad1a4500be0448091007e107404c81ed000606642e4804b005e379465f8def1bd634e40c180ed1a02142c6f680d30c7622c2017c04b0112024401f841d0132101c030802e813308241038ce880c30b8456e87030f4601847848b611dfd018638287b30e0e13040e786251b1618ec6c1402f9e1a00bc6768d890412018401d8d288123000c047403f8122022404c8385007e3c2477f8de11e0e0b84111827b06b212d4714836f07160df40c8403f813209840858091007e37bc6778f151a560b840ae403f82160244044809b040e00fa04ec8590bca1f8204dccbf19da0d74674403f81320984048809b04a200fa04dc1d90e0e063c03584431a520134680403f800621640068071031e00fa04cc0910b920224785827b05ee3612044c10d083602440e480891bc23c0c7838ce705a6081c28a4089883602440e4808905c617240178deb058633aa044c41b012209ec0b881c9000602240148191051217ec3f0800c8113) (ReplayFast.packedGroup 6 0x404f80550002001404a80630e1237242bc892a800b00040028eb900b201e401a40058002112468a80170712002c05f825100123b2c0218054800300fc02a800109820ab40044001800233ec2248db4800301540ea80070012145c0078011002601ec00280270072003400a80571b2200840008dc4802b11b40ce8d90802712f4023401180120154003806d0a2e0754003808701460d3400680110102005466f400f805a001e003804b0155001e7608055001e344c15980070026113c22a8ec30712013c74140139d82015400c800f1a2601ac76080510011003e76080131d6e371c0538451001e3b0a009cec100aa004c76184491d06002428b81331b8d00662608dc68003000404e40158002130a005c001001500460138e42800f001c75b4009802200247478017002a006c764401580123a3c0088ed1002e012401580391c2e131404b8e4e8013000400880490072130c768801100123b24670802501063b7a004c01900223b44014800880230104768400980020044727800900721f2c7a78e171ba2007c670806f1da20154260816a8023002404b8ed0801300e400a8011002e346c6708e8f1ba2019c38380091daa0afc17080548053000400a8f3f03de014c764402580123b5200dc00101ba3b4400587750052338402a8e171ba200ec76f40098012009c72740098012006601f8d1a80133b4422480011ba200540048ec91e7e07241d0831f0072338470b84b500de02840468179015100267478dd110b23b7c02a82510035001e0038e0d06da3ae40148008800f3ae41b6800700720094004c09b011202bc721400780de3ae40d68ebc8003001c00480f701320064000857f00fa350a00cc007001203dc04c80f91c0201f46a4400180ca0b6c12782770032001c00480f7000217ac2dd851b011e024c65c810b04b5000600c81d501f2003400c82db049a094400380990a3601340004007801203dc08985bf00ca38340038456803300bc00180090226006429784570a3201ec02a402f8132008a00cc009022603dc70880030b0500260898009005e000c02f8018805f00640048113005e372404a807105b63b3414e824c805f0064004809905b601c4011824d049e094413b818f0e262a446ef81ab1e090066004811301f200bc72340098012019400c80f9004e396200cc065001203e400c8da51bae146c03f8dd48033019400480f9098201d403984dd1eb2396c43d8ef0800301f400040098012001e00380968013002400c80f91b5e001c73d84dd00d201cc01b80751cc61b6c35e84b507022b042038cd30b6619b4102820d05e21ac402a4019801203e40038069003239940308da68033006426080f900c601d438484dd00660f5c001852b1c7d006607c8db10116011417c87a307a6006403b400981f202440048dab09820ab473b4009812200c40048007024a0adc16c84c10149024601880f91cf500c607c8009000e00c473981250122398a018c4dd006203e400480071b5604940488da6815f0d3403780a30071022e26e808a801f004c0078eb6802711740098e831d82013e02785171d9102ae024803880c3130403040a7897e00d2052c4db00e901662298059014a3452050c1310992077a02fc44900be345204fc0271c8d02767a78cfa800b00140ab409b800a0d3a04bc00504fd024e00280cc80af001402b4091800a0dfa047c00514b9022e00282fa806b001401a4089800a0aba043c005054901fe00282a080fb00142aa407b800a02d203ac005045901ce00281d080db047c01c4055800a3b740398ec51d9a015401c806f00da015401c806f1d9a3b74043812e80ab00140398ec51d9a3b7428b802500aa0dac68b405580e63b1402a8e4b02de3b74766834d002a1f1c75d8ed7052a3732039cedd1d9a0b2476d40559d9a1464039807100a901ce03a80731d8901d6766807106d23b6a039c0731a2e01d401480f71e9d01d6766851900e2384c0d68eda80e701c4766851900e63b1410c8eda80e737340028ecd0a3201d403d807300e205240bd8edb035a384c01482a304720664118822508da159405b823480eb0014766807d0a320044038807500723ccc0c38e1280fb04f4762407b80f6112468b8ebb08a601ac76e8ecd010e014628b8ae300a101ee2248ecd002e345c04b8edd02be3b5a03ac11f1db901a600280d680c700140e9403180622b52030c005054d017e034801c80bb0014215405b800a07d202cc4511d9501260028306803302e40498018808b00140e0403f800a088201cc0011a5e35942608038807b00140e3403b8982137436083790f1a06fc17886d3062604141434039855a35aa01bc005038500c60028350800300e46bd80050002359c0118037007a33d4035803f1aea16343c087971b1200ec6c080310092082c61687d500a232d46a283eb096a113c10382cb07cd00fe002803d19ea01ac01b8d8900da35ea01ec0051b1200dc01d8d81002a00f46ba841b16160c7c6bd8153089e12d45ee846d02f900f60028037002a070c6bd80e71b0d00ee00280390002359c17380228073000c0578d66806f36246b78d7b068634da016c0050519009e00282aa803b001412b400f85663b12002c5cb004e017402c8041004e00f402e8045001e172c025803f003a00b40c18d1b01a63744013803d00ba011402d808f001e)) (q (ReplayFast.packedGroup 1 0x32002c0050001001e0008003004e0d54006400590b21f841288277007a016c7a182f101860772000c01d000202b40b986f100ee021409a80d48003) (ReplayFast.packedGroup 0 0x1000600140038022800b0014000800300ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28689 : (runProg 6 (evenMask 217) (s28689,get4 s28689 0) p28689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h69 h74 h85 h89 h117 h119 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u55 := (R u119 Z2787 119)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s28689 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z986 u81 81) u115 115),Z5308,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6266 u105 105),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7306 u125 125),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z272 u2 2),Z4733,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R Z1171 u21 21) u55 55),Z5652,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R u119 Z2022 119),Z6582,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z3236 u55 55),Z7491,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z478,Z4947,Z478,Z478⟩,⟨(R u89 Z1389 89),Z5832,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2274 112),(R (R Z6916 u74 74) u125 125),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3488,(R (R Z7824 u105 105) u122 122),Z3488,Z3488⟩⟩,⟨⟨Z692,Z5137,Z692,Z692⟩,⟨(R u32 Z1577 32),Z6042,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2465 48),(R Z7160 u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4121,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,Z5375,Z1019,Z1019⟩,⟨Z1852,Z6328,Z1852,Z1852⟩,⟨Z2965,(R Z7369 u125 125),Z2965,Z2965⟩⟩,⟨⟨Z300,Z4774,Z300,Z300⟩,⟨Z1201,Z5707,Z1201,Z1201⟩,⟨(R u112 Z2070 112),(R Z6680 u122 122),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3322,(R Z7546 u105 105),Z3322,Z3322⟩⟩,⟨⟨Z557,Z5019,Z557,Z557⟩,⟨(R u32 Z1431 32),Z5868,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2343 u101 101) u105 105),(R Z7002 u105 105),(R (R Z2343 u101 101) u105 105),(R (R Z2343 u101 101) u105 105)⟩,Z3527⟩,⟨⟨Z740,Z5173,Z740,Z740⟩,⟨(R u32 Z1627 32),(R Z6100 u125 125),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2485 112),(R Z7188 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3760⟩⟩,⟨⟨⟨Z173,Z4353,Z173,Z173⟩,⟨Z1040,Z5414,Z1040,Z1040⟩,⟨(R u37 Z1887 37),Z6380,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z3068,(R Z7410 u125 125),Z3068,Z3068⟩⟩,⟨⟨Z343,Z4854,Z343,Z343⟩,⟨(R u96 Z1242 96),Z5749,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2146,Z6770,Z2146,Z2146⟩,⟨Z3375,(R Z7598 u105 105),Z3375,Z3375⟩⟩,⟨⟨(R Z612 u74 74),Z5058,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5954,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2378 112),Z7059,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3577⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5211,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z6150,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7213 u74 74) u123 123),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3823⟩⟩,⟨⟨⟨Z191,Z4613,Z191,Z191⟩,⟨(R u85 Z1125 85),Z5498,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1971 u101 101),(R Z6444 u123 123),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z3158,Z7455,Z3158,Z3158⟩⟩,⟨⟨Z377,Z4911,Z377,Z377⟩,⟨Z1327,Z5783,Z1327,Z1327⟩,⟨Z2224,(R Z6817 u125 125),Z2224,Z2224⟩,⟨Z3434,(R Z7740 u125 125),Z3434,Z3434⟩⟩,⟨⟨(R Z644 u9 9),Z5080,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1535 32),(R Z6004 u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2409 48),(R Z7093 u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3639⟩,⟨⟨Z921,Z5265,Z921,Z921⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6196 u74 74),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R Z2757 u50 50),(R (R (R Z7277 u74 74) u105 105) u125 125),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,Z5323,Z993,Z993⟩,⟨Z1821,(R Z6282 u122 122),Z1821,Z1821⟩,⟨Z2840,(R Z7318 u123 123),Z2840,Z2840⟩⟩,⟨⟨Z288,Z4746,Z288,Z288⟩,⟨(R u85 Z1177 85),Z5671,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2039 48),(R Z6632 u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7496,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z512,Z4957,Z512,Z512⟩,⟨(R u89 Z1400 89),Z5849,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2281 112),Z6941,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3496,(R (R (R Z7832 u105 105) u123 123) u125 125),Z3496,Z3496⟩⟩,⟨⟨Z697,Z5143,Z697,Z697⟩,⟨(R u32 Z1581 32),Z6062,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2473 112),(R (R Z7171 u122 122) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4169,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1024,Z5386,Z1024,Z1024⟩,⟨Z1865,(R Z6340 u122 122),Z1865,Z1865⟩,⟨Z3005,(R (R Z7382 u105 105) u125 125),Z3005,Z3005⟩⟩,⟨⟨Z309,Z4783,Z309,Z309⟩,⟨(R u32 Z1210 32),Z5720,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2076 112),(R (R Z6708 u122 122) u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3327,(R (R Z7551 u105 105) u125 125),Z3327,Z3327⟩⟩,⟨⟨Z562,Z5027,Z562,Z562⟩,⟨(R u96 Z1445 96),Z5872,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R (R Z2347 u101 101) u105 105) u125 125),(R (R Z7035 u122 122) u125 125),(R (R (R Z2347 u101 101) u105 105) u125 125),(R (R (R Z2347 u101 101) u105 105) u125 125)⟩,Z3534⟩,⟨⟨Z746,Z5184,Z746,Z746⟩,⟨(R u32 Z1633 32),Z6108,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2628,(R (R Z7195 u74 74) u105 105),Z2628,Z2628⟩,Z3764⟩⟩,⟨⟨⟨Z179,Z4449,Z179,Z179⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5434,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u37 (R Z1894 u33 33) 37),Z6410,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R (R Z3099 u122 122) u123 123),Z7418,(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨(R Z348 u69 69),Z4867,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u89 Z1281 89),Z5757,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2162,Z6783,Z2162,Z2162⟩,⟨Z3393,(R Z7604 u125 125),Z3393,Z3393⟩⟩,⟨⟨Z618,Z5063,Z618,Z618⟩,⟨(R u89 (R u85 Z1503 85) 89),(R Z5962 u74 74),(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2388 112),(R Z7067 u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3613⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5230,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),(R Z6166 u125 125),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 (R u37 Z2687 37) 49),(R (R Z7220 u74 74) u105 105),(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4665,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1129 85),Z5511,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1975 u101 101),Z6536,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z3181,(R Z7468 u105 105),Z3181,Z3181⟩⟩,⟨⟨Z386,Z4921,Z386,Z386⟩,⟨Z1333,Z5787,Z1333,Z1333⟩,⟨(R (R Z2239 u105 105) u123 123),(R Z6873 u125 125),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨Z3445,(R (R Z7753 u105 105) u125 125),Z3445,Z3445⟩⟩,⟨⟨Z651,Z5097,Z651,Z651⟩,⟨(R u96 Z1549 96),Z6012,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2430 112),(R Z7105 u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3647⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5274,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1765,(R (R Z6208 u74 74) u105 105),Z1765,Z1765⟩,⟨Z2776,(R (R Z7285 u74 74) u123 123),Z2776,Z2776⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3981,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,Z5357,Z1005,Z1005⟩,⟨Z1834,(R Z6292 u125 125),Z1834,Z1834⟩,⟨(R Z2865 u55 55),(R Z7325 u105 105),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z292,Z4754,Z292,Z292⟩,⟨(R u85 Z1186 85),Z5692,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2047 48),(R (R Z6646 u105 105) u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7524 u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z531,Z4981,Z531,Z531⟩,⟨(R u32 Z1414 32),Z5859,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2295,(R Z6958 u125 125),Z2295,Z2295⟩,⟨Z3503,(R (R Z7847 u122 122) u125 125),Z3503,Z3503⟩⟩,⟨⟨Z721,Z5147,Z721,Z721⟩,⟨(R u96 Z1601 96),(R Z6076 u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2477 112),(R Z7175 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3701⟩⟩,⟨⟨⟨Z159,Z4225,Z159,Z159⟩,⟨Z1029,Z5393,Z1029,Z1029⟩,⟨(R u37 Z1873 37),(R Z6348 u125 125),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7397 u123 123) u125 125),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z322 u3 3),Z4796,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1218 32),Z5733,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6730 u125 125),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3335,(R (R Z7564 u122 122) u123 123),Z3335,Z3335⟩⟩,⟨⟨Z567,Z5049,Z567,Z567⟩,⟨(R u96 Z1452 96),Z5883,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2360 48),(R Z7044 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3540⟩,⟨⟨Z761,Z5189,Z761,Z761⟩,⟨(R u96 Z1644 96),Z6119,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2648,(R (R Z7200 u74 74) u123 123),Z2648,Z2648⟩,Z3771⟩⟩,⟨⟨⟨Z183,Z4533,Z183,Z183⟩,⟨Z1095,Z5459,Z1095,Z1095⟩,⟨(R u37 Z1930 37),(R Z6424 u105 105),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R Z3104 u122 122),Z7444,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z353,Z4888,Z353,Z353⟩,⟨(R u121 (R u89 Z1287 89) 121),Z5764,(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),Z6788,(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,⟨Z3399,(R (R Z7617 u105 105) u125 125),Z3399,Z3399⟩⟩,⟨⟨Z627,Z5067,Z627,Z627⟩,⟨(R u32 Z1521 32),Z5974,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2401,(R Z7075 u105 105),Z2401,Z2401⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5252,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R Z6173 u74 74),Z1723,Z1723⟩,⟨Z2742,(R (R Z7226 u74 74) u125 125),Z2742,Z2742⟩,Z3842⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4689,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1139,Z5583,Z1139,Z1139⟩,⟨Z1984,Z6552,Z1984,Z1984⟩,⟨(R (R Z3207 u122 122) u125 125),(R (R Z7473 u105 105) u125 125),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨Z404,Z4929,Z404,Z404⟩,⟨Z1360,Z5807,Z1360,Z1360⟩,⟨(R u48 Z2249 48),Z6886,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3454,(R (R Z7768 u123 123) u125 125),Z3454,Z3454⟩⟩,⟨⟨(R Z666 u69 69),Z5105,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1559 96),(R Z6024 u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2434 112),(R Z7136 u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3656⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5287,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6224 u74 74) u122 122),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2783 u114 114) u117 117),Z7293,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4053,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1015,Z5363,Z1015,Z1015⟩,⟨Z1845,Z6314,Z1845,Z1845⟩,⟨Z2892,(R Z7355 u105 105),Z2892,Z2892⟩⟩,⟨⟨(R Z296 u69 69),Z4763,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5703,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u112 Z2061 112),Z6656,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3318,(R Z7532 u105 105),Z3318,Z3318⟩⟩,⟨⟨Z542,Z5007,Z542,Z542⟩,⟨(R u32 Z1424 32),Z5864,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u37 Z2313 37),(R Z6969 u123 123),(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3510⟩,⟨⟨Z736,Z5160,Z736,Z736⟩,⟨(R u96 Z1605 96),(R Z6090 u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2481 112),(R Z7183 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4285,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1036,Z5405,Z1036,Z1036⟩,⟨(R u37 Z1880 37),Z6352,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z3052,(R Z7404 u105 105),Z3052,Z3052⟩⟩,⟨⟨Z333,Z4828,Z333,Z333⟩,⟨(R u96 Z1232 96),Z5745,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2142,(R Z6748 u74 74),Z2142,Z2142⟩,⟨Z3351,(R Z7590 u105 105),Z3351,Z3351⟩⟩,⟨⟨Z591,Z5053,Z591,Z591⟩,⟨Z1463,(R Z5942 u122 122),Z1463,Z1463⟩,⟨(R u48 Z2364 48),(R (R Z7052 u74 74) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3566⟩,⟨⟨Z773,Z5198,Z773,Z773⟩,⟨(R u96 Z1648 96),Z6134,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2673,(R Z7206 u74 74),Z2673,Z2673⟩,Z3799⟩⟩,⟨⟨⟨Z187,Z4581,Z187,Z187⟩,⟨(R Z1119 u21 21),Z5477,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1950,(R Z6438 u122 122),Z1950,Z1950⟩,⟨Z3115,(R Z7450 u122 122),Z3115,Z3115⟩⟩,⟨⟨Z359,Z4903,Z359,Z359⟩,⟨(R u121 (R u89 Z1296 89) 121),Z5779,(R u121 (R u89 Z1296 89) 121),(R u121 (R u89 Z1296 89) 121)⟩,⟨Z2203,(R Z6799 u105 105),Z2203,Z2203⟩,⟨Z3424,(R Z7626 u125 125),Z3424,Z3424⟩⟩,⟨⟨Z634,Z5071,Z634,Z634⟩,⟨(R u32 Z1531 32),Z5992,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2405 48),(R Z7081 u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3632⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5259,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6180 u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2749,(R (R Z7263 u74 74) u123 123),Z2749,Z2749⟩,Z3852⟩⟩,⟨⟨⟨Z263,Z4705,Z263,Z263⟩,⟨Z1154,Z5621,Z1154,Z1154⟩,⟨Z1995,(R Z6566 u125 125),Z1995,Z1995⟩,⟨Z3224,(R Z7482 u125 125),Z3224,Z3224⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4936,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1380,Z5813,Z1380,Z1380⟩,⟨(R u48 Z2260 48),(R Z6902 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3462,(R Z7786 u125 125),Z3462,Z3462⟩⟩,⟨⟨Z671,Z5127,Z671,Z671⟩,⟨(R u32 Z1573 32),(R Z6034 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2456 48),(R Z7144 u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3663⟩,⟨⟨Z968,Z5303,Z968,Z968⟩,⟨Z1798,Z6238,Z1798,Z1798⟩,⟨(R u119 Z2822 119),(R Z7300 u105 105),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3881,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R (R Z988 u81 81) u115 115),Z5309,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R Z1815 u97 97) u115 115),Z6270,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7307,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z284,Z4734,Z284,Z284⟩,⟨(R Z1173 u55 55),Z5658,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z2025 u101 101),(R Z6592 u122 122),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R (R Z3260 u123 123) u125 125),Z7492,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4948,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1394,Z5834,Z1394,Z1394⟩,⟨(R u112 Z2275 112),Z6918,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3489,(R (R Z7826 u105 105) u125 125),Z3489,Z3489⟩⟩,⟨⟨Z693,Z5138,Z693,Z693⟩,⟨(R u32 Z1578 32),Z6046,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2468 48),(R Z7162 u125 125),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4149,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1021,Z5376,Z1021,Z1021⟩,⟨Z1854,Z6330,Z1854,Z1854⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7377 u105 105),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z302,Z4776,Z302,Z302⟩,⟨(R u32 Z1203 32),Z5712,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2071 112),(R Z6686 u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3323,(R Z7547 u105 105),Z3323,Z3323⟩⟩,⟨⟨Z559,Z5020,Z559,Z559⟩,⟨(R u32 Z1432 32),Z5869,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z7008 u125 125),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3528⟩,⟨⟨Z741,Z5177,Z741,Z741⟩,⟨(R u32 Z1628 32),(R Z6102 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2487 112),(R Z7189 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3761⟩⟩,⟨⟨⟨Z174,Z4361,Z174,Z174⟩,⟨Z1041,Z5415,Z1041,Z1041⟩,⟨(R u37 Z1891 37),(R Z6392 u122 122),(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨Z3075,Z7413,Z3075,Z3075⟩⟩,⟨⟨Z344,Z4861,Z344,Z344⟩,⟨(R u96 Z1244 96),Z5750,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2153,(R Z6772 u105 105),Z2153,Z2153⟩,⟨Z3384,Z7600,Z3384,Z3384⟩⟩,⟨⟨(R Z614 u74 74),Z5059,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5956,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u112 Z2385 112),(R Z7061 u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3579⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5217,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z6152,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7214 u74 74) u125 125),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3826⟩⟩,⟨⟨⟨Z192,Z4617,Z192,Z192⟩,⟨(R u85 Z1126 85),Z5505,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1972 u101 101),(R Z6446 u125 125),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z3163,(R Z7458 u122 122),Z3163,Z3163⟩⟩,⟨⟨Z378,Z4915,Z378,Z378⟩,⟨(R Z1328 u25 25),Z5784,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z6864 u105 105),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3436,(R Z7749 u105 105),Z3436,Z3436⟩⟩,⟨⟨Z645,Z5083,Z645,Z645⟩,⟨(R u96 Z1546 96),Z6006,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2410 48),(R Z7094 u125 125),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3641⟩,⟨⟨Z923,Z5266,Z923,Z923⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6198 u74 74),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R Z2759 u50 50),(R (R Z7280 u74 74) u122 122),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3886,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z997,Z5336,Z997,Z997⟩,⟨Z1822,(R Z6284 u122 122),Z1822,Z1822⟩,⟨Z2856,(R Z7319 u125 125),Z2856,Z2856⟩⟩,⟨⟨Z289,Z4750,Z289,Z289⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5677,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u48 Z2041 48),(R Z6636 u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7498 u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z518,Z4965,Z518,Z518⟩,⟨Z1403,Z5852,Z1403,Z1403⟩,⟨(R u112 Z2285 112),Z6946,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3498,(R Z7836 u125 125),Z3498,Z3498⟩⟩,⟨⟨Z706,Z5144,Z706,Z706⟩,⟨(R u32 Z1582 32),Z6064,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2474 112),(R (R Z7172 u123 123) u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4185,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,Z5387,Z1025,Z1025⟩,⟨Z1866,(R Z6342 u123 123),Z1866,Z1866⟩,⟨Z3006,(R Z7386 u123 123),Z3006,Z3006⟩⟩,⟨⟨Z310,Z4789,Z310,Z310⟩,⟨(R u32 Z1212 32),Z5723,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2084,(R (R Z6712 u123 123) u125 125),Z2084,Z2084⟩,⟨Z3328,(R Z7556 u125 125),Z3328,Z3328⟩⟩,⟨⟨Z563,Z5028,Z563,Z563⟩,⟨(R u96 Z1446 96),Z5874,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2350 48),(R (R Z7036 u123 123) u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3536⟩,⟨⟨Z747,Z5185,Z747,Z747⟩,⟨(R u32 Z1636 32),Z6110,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2645,(R Z7196 u74 74),Z2645,Z2645⟩,Z3765⟩⟩,⟨⟨⟨Z180,Z4493,Z180,Z180⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5439,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z6412,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R (R Z3100 u122 122) u123 123),(R Z7420 u122 122),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨(R Z349 u69 69),Z4873,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u89 Z1283 89),Z5758,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R (R Z2183 u105 105) u122 122),Z6784,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3394,(R Z7613 u105 105),Z3394,Z3394⟩⟩,⟨⟨Z620,Z5064,Z620,Z620⟩,⟨(R u85 Z1506 85),(R Z5964 u74 74),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2389 112),Z7068,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3614⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5237,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),(R Z6168 u125 125),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R Z7222 u74 74),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4669,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1130 85),Z5537,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1976,(R Z6542 u105 105),Z1976,Z1976⟩,⟨Z3182,(R Z7469 u105 105),Z3182,Z3182⟩⟩,⟨⟨Z400,Z4923,Z400,Z400⟩,⟨(R u89 Z1335 89),Z5788,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2240 u123 123),(R Z6877 u125 125),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3446,(R Z7758 u125 125),Z3446,Z3446⟩⟩,⟨⟨Z656,Z5100,Z656,Z656⟩,⟨(R u96 Z1556 96),(R Z6018 u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2431 112),(R Z7106 u125 125),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3649⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5276,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1770,(R Z6212 u74 74),Z1770,Z1770⟩,⟨Z2780,(R (R Z7286 u74 74) u125 125),Z2780,Z2780⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4021,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1010,Z5359,Z1010,Z1010⟩,⟨Z1837,Z6294,Z1837,Z1837⟩,⟨Z2866,(R Z7329 u122 122),Z2866,Z2866⟩⟩,⟨⟨Z293,Z4757,Z293,Z293⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5693,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u48 Z2048 48),(R (R Z6648 u105 105) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7528 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4992,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1418 32),Z5860,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u37 Z2306 37),Z6962,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3505,(R (R Z7848 u123 123) u125 125),Z3505,Z3505⟩⟩,⟨⟨(R Z723 u74 74),Z5150,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1602 96),Z6078,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2478 112),(R Z7178 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3703⟩⟩,⟨⟨⟨Z160,Z4229,Z160,Z160⟩,⟨Z1030,Z5394,Z1030,Z1030⟩,⟨(R u37 Z1874 37),Z6349,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7398,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z323 u3 3),Z4804,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1219 32),Z5738,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6734,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3337,(R (R Z7565 u122 122) u125 125),Z3337,Z3337⟩⟩,⟨⟨Z573,Z5050,Z573,Z573⟩,⟨(R u96 Z1456 96),(R Z5887 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2361 48),(R (R Z7046 u74 74) u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3542⟩,⟨⟨Z768,Z5192,Z768,Z768⟩,⟨(R u96 Z1645 96),Z6120,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7201 u74 74) u125 125),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3773⟩⟩,⟨⟨⟨Z184,Z4553,Z184,Z184⟩,⟨Z1114,Z5464,Z1114,Z1114⟩,⟨(R u37 Z1931 37),Z6426,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z3107,(R Z7446 u105 105),Z3107,Z3107⟩⟩,⟨⟨Z354,Z4889,Z354,Z354⟩,⟨(R u121 (R u89 Z1290 89) 121),Z5765,(R u121 (R u89 Z1290 89) 121),(R u121 (R u89 Z1290 89) 121)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),(R Z6790 u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,⟨Z3412,(R Z7620 u122 122),Z3412,Z3412⟩⟩,⟨⟨Z628,Z5068,Z628,Z628⟩,⟨(R u32 Z1522 32),Z5978,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2402 48),Z7077,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5253,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6174 u74 74),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2743,(R (R Z7250 u74 74) u105 105),Z2743,Z2743⟩,Z3847⟩⟩,⟨⟨⟨Z247,Z4693,Z247,Z247⟩,⟨Z1140,Z5597,Z1140,Z1140⟩,⟨(R u37 Z1988 37),(R Z6560 u122 122),(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R Z3208 u125 125),(R Z7476 u122 122),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z405,Z4930,Z405,Z405⟩,⟨Z1369,Z5809,Z1369,Z1369⟩,⟨(R u48 Z2254 48),Z6888,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3455,(R Z7777 u105 105),Z3455,Z3455⟩⟩,⟨⟨(R Z668 u69 69),Z5110,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1560 96),(R Z6026 u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2435 112),(R Z7138 u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3658⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5293,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6228 u74 74) u123 123),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2784 u117 117),Z7294,(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4093,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1016,Z5368,Z1016,Z1016⟩,⟨Z1847,(R Z6322 u105 105),Z1847,Z1847⟩,⟨Z2958,(R Z7359 u122 122),Z2958,Z2958⟩⟩,⟨⟨(R Z297 u69 69),Z4767,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u119 Z1192 119),Z5704,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2064 112),(R Z6664 u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3319,(R Z7536 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z545,Z5012,Z545,Z545⟩,⟨(R u32 Z1425 32),Z5865,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2314,(R Z6970 u125 125),Z2314,Z2314⟩,Z3512⟩,⟨⟨Z737,Z5163,Z737,Z737⟩,⟨(R u96 Z1606 96),(R Z6092 u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2482 112),(R (R Z7185 u74 74) u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4293,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1037,Z5409,Z1037,Z1037⟩,⟨(R u37 Z1881 37),Z6362,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z3054,Z7406,Z3054,Z3054⟩⟩,⟨⟨Z334,Z4839,Z334,Z334⟩,⟨(R u96 Z1235 96),Z5746,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2143,(R Z6749 u74 74),Z2143,Z2143⟩,⟨Z3352,(R Z7594 u122 122),Z3352,Z3352⟩⟩,⟨⟨Z599,Z5054,Z599,Z599⟩,⟨Z1466,(R Z5943 u122 122),Z1466,Z1466⟩,⟨(R u112 Z2375 112),Z7053,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3572⟩,⟨⟨Z774,Z5202,Z774,Z774⟩,⟨(R u96 Z1649 96),(R Z6142 u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2674,(R (R Z7208 u74 74) u105 105),Z2674,Z2674⟩,Z3800⟩⟩,⟨⟨⟨Z188,Z4601,Z188,Z188⟩,⟨Z1121,Z5478,Z1121,Z1121⟩,⟨Z1967,(R Z6440 u122 122),Z1967,Z1967⟩,⟨Z3121,(R Z7451 u123 123),Z3121,Z3121⟩⟩,⟨⟨Z365,Z4904,Z365,Z365⟩,⟨(R u121 (R u89 Z1299 89) 121),Z5780,(R u121 (R u89 Z1299 89) 121),(R u121 (R u89 Z1299 89) 121)⟩,⟨Z2204,(R Z6805 u125 125),Z2204,Z2204⟩,⟨Z3427,(R (R Z7630 u122 122) u123 123),Z3427,Z3427⟩⟩,⟨⟨Z638,Z5072,Z638,Z638⟩,⟨(R u32 Z1532 32),Z5994,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2406 48),Z7082,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3633⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5260,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1749,(R Z6182 u74 74),Z1749,Z1749⟩,⟨Z2750,(R (R Z7264 u74 74) u125 125),Z2750,Z2750⟩,Z3854⟩⟩,⟨⟨⟨Z267,Z4713,Z267,Z267⟩,⟨Z1165,Z5624,Z1165,Z1165⟩,⟨(R Z2002 u55 55),(R Z6568 u125 125),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z3232 u55 55),(R (R Z7486 u122 122) u123 123),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z471,Z4940,Z471,Z471⟩,⟨(R Z1381 u25 25),Z5814,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2261 48),(R Z6904 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3463,(R Z7790 u125 125),Z3463,Z3463⟩⟩,⟨⟨Z676,Z5128,Z676,Z676⟩,⟨(R u32 Z1574 32),(R Z6036 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2457 48),(R (R Z7155 u105 105) u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3665⟩,⟨⟨(R Z983 u81 81),Z5304,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1800,Z6240,Z1800,Z1800⟩,⟨(R u119 Z2823 119),Z7301,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z5312,Z989,Z989⟩,⟨(R (R Z1817 u97 97) u115 115),Z6272,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7311,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z285,Z4741,Z285,Z285⟩,⟨(R (R Z1174 u21 21) u55 55),Z5668,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z2030,(R Z6594 u123 123),Z2030,Z2030⟩,⟨Z3264,(R Z7494 u105 105),Z3264,Z3264⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4950,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1397 89),Z5837,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2279 112),Z6932,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3493,(R (R (R Z7830 u105 105) u122 122) u123 123),Z3493,Z3493⟩⟩,⟨⟨Z694,Z5139,Z694,Z694⟩,⟨(R u32 Z1579 32),Z6048,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2471 48),(R Z7166 u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4161,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1022,Z5377,Z1022,Z1022⟩,⟨Z1856,Z6332,Z1856,Z1856⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7378 u105 105),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z303,Z4778,Z303,Z303⟩,⟨(R u32 Z1206 32),Z5715,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2073 112),(R Z6688 u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3325,(R (R Z7549 u105 105) u122 122),Z3325,Z3325⟩⟩,⟨⟨Z560,Z5024,Z560,Z560⟩,⟨(R u96 Z1440 96),Z5870,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z7017 u105 105),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,Z3531⟩,⟨⟨Z742,Z5178,Z742,Z742⟩,⟨(R u32 Z1629 32),(R Z6104 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2501 49),(R Z7192 u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3762⟩⟩,⟨⟨⟨Z175,Z4401,Z175,Z175⟩,⟨(R u85 Z1070 85),Z5416,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R Z1892 u33 33) 37),(R Z6398 u125 125),(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨Z3077,Z7414,Z3077,Z3077⟩⟩,⟨⟨Z345,Z4863,Z345,Z345⟩,⟨(R u96 Z1245 96),Z5751,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2154,(R Z6777 u123 123),Z2154,Z2154⟩,⟨Z3385,(R Z7602 u122 122),Z3385,Z3385⟩⟩,⟨⟨Z616,Z5060,Z616,Z616⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5958,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2386 112),(R Z7065 u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3589⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5221,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),(R Z6160 u122 122),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2680 u114 114),(R Z7217 u74 74),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3827⟩⟩,⟨⟨⟨Z193,Z4629,Z193,Z193⟩,⟨(R u85 Z1127 85),Z5506,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1973 u101 101),(R Z6448 u125 125),(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z3175,(R Z7459 u123 123),Z3175,Z3175⟩⟩,⟨⟨Z379,Z4916,Z379,Z379⟩,⟨(R Z1329 u25 25),Z5785,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2237 u105 105),(R (R Z6866 u105 105) u122 122),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3437,(R (R Z7751 u105 105) u122 122),Z3437,Z3437⟩⟩,⟨⟨Z647,Z5084,Z647,Z647⟩,⟨(R u96 Z1547 96),Z6008,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2411 48),(R Z7100 u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3644⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5267,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6200 u74 74),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2774,(R (R Z7282 u74 74) u125 125),Z2774,Z2774⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3973,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,Z5342,Z999,Z999⟩,⟨Z1827,(R Z6288 u123 123),Z1827,Z1827⟩,⟨(R Z2862 u55 55),Z7322,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z290,Z4751,Z290,Z290⟩,⟨(R u119 Z1181 119),Z5679,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2044 48),(R (R Z6642 u105 105) u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7499 u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z519,Z4969,Z519,Z519⟩,⟨(R Z1411 u123 123),Z5857,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u112 Z2286 112),Z6950,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3500,(R (R Z7841 u122 122) u125 125),Z3500,Z3500⟩⟩,⟨⟨(R Z718 u74 74),Z5145,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1599 96),Z6066,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2475 112),(R Z7173 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3697⟩⟩,⟨⟨⟨Z141,Z4197,Z141,Z141⟩,⟨Z1027,Z5388,Z1027,Z1027⟩,⟨Z1869,(R Z6344 u123 123),Z1869,Z1869⟩,⟨Z3009,(R Z7391 u125 125),Z3009,Z3009⟩⟩,⟨⟨Z314,Z4794,Z314,Z314⟩,⟨(R u32 Z1215 32),Z5724,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6716,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3331,(R Z7559 u123 123),Z3331,Z3331⟩⟩,⟨⟨Z564,Z5037,Z564,Z564⟩,⟨(R u96 Z1450 96),Z5875,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2351 48),(R Z7039 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3538⟩,⟨⟨Z748,Z5186,Z748,Z748⟩,⟨(R u32 Z1642 32),Z6114,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2646,(R Z7197 u74 74),Z2646,Z2646⟩,Z3767⟩⟩,⟨⟨⟨Z181,Z4525,Z181,Z181⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5451,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z6414,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z7421 u123 123),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R Z350 u69 69),Z4875,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u121 (R u89 Z1284 89) 121),Z5759,(R u121 (R u89 Z1284 89) 121),(R u121 (R u89 Z1284 89) 121)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z6786 u105 105),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3395,(R (R Z7615 u105 105) u122 122),Z3395,Z3395⟩⟩,⟨⟨Z621,Z5065,Z621,Z621⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5966,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2390 112),Z7069,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3615⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5242,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),(R Z6170 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2734,(R (R Z7224 u74 74) u122 122),Z2734,Z2734⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4673,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1131 85),Z5540,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1977,(R Z6544 u105 105),Z1977,Z1977⟩,⟨Z3184,(R (R Z7471 u105 105) u122 122),Z3184,Z3184⟩⟩,⟨⟨Z401,Z4926,Z401,Z401⟩,⟨(R u89 Z1338 89),Z5800,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R Z6882 u122 122) u125 125),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3451,(R Z7762 u125 125),Z3451,Z3451⟩⟩,⟨⟨Z657,Z5101,Z657,Z657⟩,⟨(R u96 Z1557 96),(R Z6020 u122 122),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2432 112),(R Z7130 u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3651⟩,⟨⟨Z936,Z5280,Z936,Z936⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6214 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R (R Z7291 u74 74) u122 122) u125 125),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4029,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1011,Z5360,Z1011,Z1011⟩,⟨Z1843,Z6298,Z1843,Z1843⟩,⟨(R u119 Z2867 119),(R Z7330 u123 123),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R Z294 u69 69),Z4758,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1188 85),Z5697,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2050 48),(R (R Z6650 u105 105) u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7529 u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5001,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5862,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u37 Z2310 37),(R Z6964 u105 105),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3506,(R (R (R Z7852 u122 122) u123 123) u125 125),Z3506,Z3506⟩⟩,⟨⟨Z724,Z5152,Z724,Z724⟩,⟨(R u96 Z1603 96),Z6080,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2479 112),(R Z7179 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3704⟩⟩,⟨⟨⟨Z161,Z4233,Z161,Z161⟩,⟨Z1031,Z5403,Z1031,Z1031⟩,⟨(R u37 Z1875 37),Z6350,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7401,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z326 u3 3),Z4808,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1221 32),Z5743,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2136,(R Z6745 u122 122),Z2136,Z2136⟩,⟨Z3339,(R (R Z7566 u123 123) u125 125),Z3339,Z3339⟩⟩,⟨⟨Z588,Z5051,Z588,Z588⟩,⟨(R u96 Z1457 96),Z5930,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2362 48),(R Z7048 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3543⟩,⟨⟨Z771,Z5196,Z771,Z771⟩,⟨(R u96 Z1646 96),Z6130,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2671,(R Z7202 u74 74),Z2671,Z2671⟩,Z3774⟩⟩,⟨⟨⟨Z185,Z4569,Z185,Z185⟩,⟨(R Z1116 u21 21),Z5470,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 Z1934 37),Z6428,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z3108,Z7447,Z3108,Z3108⟩⟩,⟨⟨Z356,Z4893,Z356,Z356⟩,⟨(R u89 Z1292 89),Z5775,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6791 u123 123),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3417,(R Z7622 u125 125),Z3417,Z3417⟩⟩,⟨⟨Z632,Z5069,Z632,Z632⟩,⟨(R u32 Z1523 32),Z5980,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2403 48),(R Z7079 u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3619⟩,⟨⟨Z883,Z5257,Z883,Z883⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6175 u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2744,(R (R Z7255 u74 74) u123 123),Z2744,Z2744⟩,Z3848⟩⟩,⟨⟨⟨Z261,Z4697,Z261,Z261⟩,⟨Z1147,Z5603,Z1147,Z1147⟩,⟨(R u37 Z1990 37),(R Z6562 u123 123),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R Z3210 u122 122),(R Z7477 u123 123),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R u65 Z443 65),Z4931,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1377,Z5811,Z1377,Z1377⟩,⟨(R u48 Z2255 48),(R Z6898 u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3456,(R (R Z7779 u105 105) u122 122),Z3456,Z3456⟩⟩,⟨⟨(R Z669 u69 69),Z5116,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1561 96),(R Z6028 u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2436 112),(R Z7142 u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3660⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5297,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6232 u74 74) u125 125),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2785 u114 114) u117 117),Z7297,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4101,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1017,Z5371,Z1017,Z1017⟩,⟨Z1848,(R Z6324 u105 105),Z1848,Z1848⟩,⟨Z2959,Z7364,Z2959,Z2959⟩⟩,⟨⟨(R Z298 u69 69),Z4768,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u119 Z1193 119),Z5705,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2065 112),(R Z6668 u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3320,(R Z7537 u123 123),Z3320,Z3320⟩⟩,⟨⟨Z548,Z5014,Z548,Z548⟩,⟨(R u32 Z1426 32),Z5866,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u37 Z2315 37),(R Z6994 u105 105),(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3514⟩,⟨⟨Z738,Z5164,Z738,Z738⟩,⟨(R u96 Z1607 96),(R Z6094 u123 123),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2483 112),(R (R Z7186 u74 74) u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4333,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1038,Z5410,Z1038,Z1038⟩,⟨(R u37 Z1885 37),Z6366,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z3055,(R Z7408 u122 122),Z3055,Z3055⟩⟩,⟨⟨Z335,Z4848,Z335,Z335⟩,⟨(R u96 Z1238 96),Z5747,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2144,(R (R Z6761 u74 74) u122 122),Z2144,Z2144⟩,⟨Z3357,(R Z7595 u123 123),Z3357,Z3357⟩⟩,⟨⟨Z600,Z5056,Z600,Z600⟩,⟨Z1476,(R Z5950 u125 125),Z1476,Z1476⟩,⟨(R u112 Z2376 112),Z7054,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3574⟩,⟨⟨Z775,Z5203,Z775,Z775⟩,⟨(R u96 Z1650 96),(R Z6144 u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7210 u74 74),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3810⟩⟩,⟨⟨⟨Z189,Z4605,Z189,Z189⟩,⟨(R u85 Z1122 85),Z5480,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1969,(R Z6442 u123 123),Z1969,Z1969⟩,⟨(R Z3130 u57 57),(R Z7452 u125 125),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z374,Z4905,Z374,Z374⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5781,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2205,(R Z6815 u122 122),Z2205,Z2205⟩,⟨Z3428,(R (R Z7631 u122 122) u125 125),Z3428,Z3428⟩⟩,⟨⟨(R Z640 u9 9),Z5077,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1533 32),Z5996,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2407 48),(R Z7088 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3635⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5263,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1751,(R Z6184 u74 74),Z1751,Z1751⟩,⟨Z2754,(R (R Z7273 u74 74) u105 105),Z2754,Z2754⟩,Z3855⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4721,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R Z1169 u21 21),Z5638,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u119 Z2009 119),(R Z6574 u105 105),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3234,(R (R Z7487 u122 122) u125 125),Z3234,Z3234⟩⟩,⟨⟨Z472,Z4942,Z472,Z472⟩,⟨(R Z1382 u25 25),Z5815,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u112 Z2269 112),(R (R Z6910 u74 74) u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3465,(R (R Z7794 u122 122) u123 123),Z3465,Z3465⟩⟩,⟨⟨Z677,Z5132,Z677,Z677⟩,⟨(R u32 Z1575 32),Z6038,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2458 48),(R (R Z7156 u105 105) u123 123),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3666⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5305,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1809,Z6242,Z1809,Z1809⟩,⟨(R u119 Z2833 119),(R Z7304 u122 122),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z5318,Z992,Z992⟩,⟨Z1818,Z6276,Z1818,Z1818⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7313 u105 105),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z287,Z4744,Z287,Z287⟩,⟨(R u85 Z1175 85),Z5669,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2038 48),(R Z6598 u125 125),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7495,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4956,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1398 89),Z5846,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2280 112),(R Z6939 u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3495,(R (R (R Z7831 u105 105) u122 122) u125 125),Z3495,Z3495⟩⟩,⟨⟨Z695,Z5140,Z695,Z695⟩,⟨(R u32 Z1580 32),Z6050,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2472 112),(R (R Z7170 u122 122) u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4165,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,Z5381,Z1023,Z1023⟩,⟨Z1860,(R Z6338 u122 122),Z1860,Z1860⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7380 u105 105) u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z308,Z4779,Z308,Z308⟩,⟨(R u32 Z1209 32),Z5716,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2074 112),(R (R Z6706 u122 122) u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3326,(R (R Z7550 u105 105) u123 123),Z3326,Z3326⟩⟩,⟨⟨Z561,Z5026,Z561,Z561⟩,⟨(R u96 Z1444 96),Z5871,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R (R Z2346 u101 101) u105 105) u125 125),(R (R Z7021 u105 105) u125 125),(R (R (R Z2346 u101 101) u105 105) u125 125),(R (R (R Z2346 u101 101) u105 105) u125 125)⟩,Z3533⟩,⟨⟨Z743,Z5183,Z743,Z743⟩,⟨(R u32 Z1632 32),Z6106,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z7193 u74 74),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3763⟩⟩,⟨⟨⟨Z177,Z4441,Z177,Z177⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5417,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 (R Z1893 u33 33) 37),(R Z6400 u125 125),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z3078,(R Z7416 u105 105),Z3078,Z3078⟩⟩,⟨⟨(R Z347 u69 69),Z4865,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1247 96),Z5752,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2156,(R Z6778 u125 125),Z2156,Z2156⟩,⟨Z3392,(R Z7603 u123 123),Z3392,Z3392⟩⟩,⟨⟨(R Z617 u74 74),Z5062,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u85 Z1500 85),Z5960,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2387 112),(R Z7066 u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3591⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5224,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),(R Z6162 u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2686 49),(R Z7218 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4653,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1128 85),Z5508,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z1974 u101 101),Z6534,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z3176,(R Z7460 u125 125),Z3176,Z3176⟩⟩,⟨⟨Z380,Z4920,Z380,Z380⟩,⟨(R Z1331 u25 25),Z5786,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R (R Z2238 u105 105) u123 123),(R (R Z6868 u105 105) u125 125),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨Z3439,(R (R Z7752 u105 105) u123 123),Z3439,Z3439⟩⟩,⟨⟨Z650,Z5091,Z650,Z650⟩,⟨(R u96 Z1548 96),Z6010,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2428 112),(R Z7104 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3645⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5272,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z6206 u74 74) u105 105),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2775,(R (R Z7284 u74 74) u122 122),Z2775,Z2775⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3977,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,Z5353,Z1001,Z1001⟩,⟨Z1828,(R Z6290 u125 125),Z1828,Z1828⟩,⟨(R Z2864 u55 55),Z7323,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z291,Z4752,Z291,Z291⟩,⟨(R u85 Z1185 85),Z5686,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2045 48),(R (R Z6644 u105 105) u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7500 u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z522,Z4971,Z522,Z522⟩,⟨Z1413,Z5858,Z1413,Z1413⟩,⟨(R u112 Z2287 112),(R Z6952 u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3501,(R (R Z7842 u123 123) u125 125),Z3501,Z3501⟩⟩,⟨⟨(R Z720 u74 74),Z5146,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1600 96),(R Z6074 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2476 112),(R Z7174 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3699⟩⟩,⟨⟨⟨Z158,Z4217,Z158,Z158⟩,⟨Z1028,Z5389,Z1028,Z1028⟩,⟨Z1870,(R Z6346 u125 125),Z1870,Z1870⟩,⟨Z3018,(R (R Z7396 u122 122) u125 125),Z3018,Z3018⟩⟩,⟨⟨Z320,Z4795,Z320,Z320⟩,⟨(R u32 Z1216 32),Z5727,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6724 u105 105),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3333,(R Z7560 u125 125),Z3333,Z3333⟩⟩,⟨⟨Z565,Z5042,Z565,Z565⟩,⟨(R u96 Z1451 96),Z5879,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2352 48),(R Z7040 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3539⟩,⟨⟨Z749,Z5188,Z749,Z749⟩,⟨(R u96 Z1643 96),Z6118,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2647,(R (R Z7199 u74 74) u122 122),Z2647,Z2647⟩,Z3769⟩⟩,⟨⟨⟨Z182,Z4529,Z182,Z182⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5453,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1924,(R Z6422 u105 105),Z1924,Z1924⟩,⟨(R Z3103 u123 123),(R Z7422 u125 125),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R Z352 u69 69),Z4878,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u89 Z1286 89),Z5760,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),Z6787,(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,⟨Z3397,(R (R Z7616 u105 105) u123 123),Z3397,Z3397⟩⟩,⟨⟨Z622,Z5066,Z622,Z622⟩,⟨(R u32 Z1520 32),Z5970,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2399,Z7073,Z2399,Z2399⟩,Z3616⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5247,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1712,(R Z6172 u74 74),Z1712,Z1712⟩,⟨Z2736,(R (R Z7225 u74 74) u123 123),Z2736,Z2736⟩,Z3832⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4685,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1134,Z5541,Z1134,Z1134⟩,⟨(R u37 Z1978 37),Z6548,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R (R Z3206 u122 122) u125 125),(R (R Z7472 u105 105) u123 123),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z403,Z4927,Z403,Z403⟩,⟨(R (R Z1359 u74 74) u122 122),Z5801,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u48 Z2248 48),(R (R Z6883 u123 123) u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3452,(R (R Z7767 u122 122) u125 125),Z3452,Z3452⟩⟩,⟨⟨(R Z665 u69 69),Z5104,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1558 96),(R Z6022 u123 123),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2433 112),(R Z7134 u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3654⟩,⟨⟨(R Z958 u51 51),Z5284,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6216 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z7292 u74 74) u123 123) u125 125),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4049,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1014,Z5362,Z1014,Z1014⟩,⟨Z1844,Z6310,Z1844,Z1844⟩,⟨(R u119 Z2870 119),(R Z7331 u125 125),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R Z295 u69 69),Z4760,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5702,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u112 Z2058 112),(R (R Z6652 u105 105) u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3317,(R Z7530 u125 125),Z3317,Z3317⟩⟩,⟨⟨Z541,Z5002,Z541,Z541⟩,⟨(R u32 Z1420 32),Z5863,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u37 Z2312 37),(R Z6968 u122 122),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3508⟩,⟨⟨Z735,Z5156,Z735,Z735⟩,⟨(R u96 Z1604 96),Z6084,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2480 112),(R (R Z7181 u74 74) u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3706⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4277,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1035,Z5404,Z1035,Z1035⟩,⟨(R u37 Z1879 37),Z6351,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7402,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z332,Z4816,Z332,Z332⟩,⟨(R u96 Z1229 96),Z5744,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2140,(R Z6747 u125 125),Z2140,Z2140⟩,⟨Z3341,Z7588,Z3341,Z3341⟩⟩,⟨⟨Z590,Z5052,Z590,Z590⟩,⟨(R u96 Z1458 96),Z5934,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2363 48),(R (R Z7050 u74 74) u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3564⟩,⟨⟨Z772,Z5197,Z772,Z772⟩,⟨(R u96 Z1647 96),Z6132,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2672,(R Z7205 u74 74),Z2672,Z2672⟩,Z3794⟩⟩,⟨⟨⟨Z186,Z4573,Z186,Z186⟩,⟨(R Z1117 u21 21),Z5476,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1943,Z6432,Z1943,Z1943⟩,⟨Z3109,Z7448,Z3109,Z3109⟩⟩,⟨⟨Z357,Z4900,Z357,Z357⟩,⟨(R u121 (R u89 Z1293 89) 121),Z5776,(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,⟨Z2189,(R Z6792 u125 125),Z2189,Z2189⟩,⟨Z3420,(R Z7624 u122 122),Z3420,Z3420⟩⟩,⟨⟨Z633,Z5070,Z633,Z633⟩,⟨(R u32 Z1530 32),Z5990,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2404 48),(R Z7080 u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3620⟩,⟨⟨Z894,Z5258,Z894,Z894⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6178 u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2748,(R (R Z7256 u74 74) u125 125),Z2748,Z2748⟩,Z3849⟩⟩,⟨⟨⟨Z262,Z4701,Z262,Z262⟩,⟨Z1148,Z5610,Z1148,Z1148⟩,⟨(R u37 Z1992 37),(R Z6564 u123 123),(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z3211,(R Z7478 u125 125),Z3211,Z3211⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4932,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1378,Z5812,Z1378,Z1378⟩,⟨(R u48 Z2259 48),(R Z6901 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3460,(R (R Z7781 u105 105) u125 125),Z3460,Z3460⟩⟩,⟨⟨(R Z670 u69 69),Z5117,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1572,Z6030,Z1572,Z1572⟩,⟨(R u112 Z2437 112),(R Z7143 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3661⟩,⟨⟨Z967,Z5298,Z967,Z967⟩,⟨Z1796,Z6234,Z1796,Z1796⟩,⟨(R u119 Z2821 119),Z7298,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4113,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z5374,Z1018,Z1018⟩,⟨Z1850,Z6326,Z1850,Z1850⟩,⟨Z2962,(R Z7368 u123 123),Z2962,Z2962⟩⟩,⟨⟨Z299,Z4773,Z299,Z299⟩,⟨(R u119 Z1194 119),Z5706,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2067 112),(R Z6672 u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3321,(R Z7538 u125 125),Z3321,Z3321⟩⟩,⟨⟨Z551,Z5015,Z551,Z551⟩,⟨(R u32 Z1430 32),Z5867,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R (R Z2342 u101 101) u105 105) u125 125),(R Z7000 u125 125),(R (R (R Z2342 u101 101) u105 105) u125 125),(R (R (R Z2342 u101 101) u105 105) u125 125)⟩,Z3515⟩,⟨⟨Z739,Z5167,Z739,Z739⟩,⟨(R u96 Z1608 96),(R Z6098 u125 125),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2484 112),(R (R Z7187 u74 74) u125 125),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3759⟩⟩,⟨⟨⟨Z172,Z4349,Z172,Z172⟩,⟨Z1039,Z5413,Z1039,Z1039⟩,⟨(R u37 Z1886 37),Z6378,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z3056,(R Z7409 u123 123),Z3056,Z3056⟩⟩,⟨⟨Z336,Z4849,Z336,Z336⟩,⟨(R u96 Z1241 96),Z5748,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2145,(R (R Z6763 u74 74) u125 125),Z2145,Z2145⟩,⟨Z3372,(R Z7596 u125 125),Z3372,Z3372⟩⟩,⟨⟨Z601,Z5057,Z601,Z601⟩,⟨Z1482,(R Z5951 u125 125),Z1482,Z1482⟩,⟨(R u112 Z2377 112),Z7058,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3575⟩,⟨⟨Z777,Z5204,Z777,Z777⟩,⟨(R u96 Z1651 96),Z6148,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7212 u74 74) u122 122),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3813⟩⟩,⟨⟨⟨Z190,Z4609,Z190,Z190⟩,⟨(R u85 Z1124 85),Z5493,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1970,(R Z6443 u123 123),Z1970,Z1970⟩,⟨(R Z3131 u57 57),(R Z7454 u105 105),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z375,Z4910,Z375,Z375⟩,⟨Z1307,Z5782,Z1307,Z1307⟩,⟨Z2209,(R Z6816 u123 123),Z2209,Z2209⟩,⟨Z3433,(R (R Z7632 u123 123) u125 125),Z3433,Z3433⟩⟩,⟨⟨(R Z643 u9 9),Z5078,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1534 32),(R Z6002 u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2408 48),(R Z7092 u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3637⟩,⟨⟨Z920,Z5264,Z920,Z920⟩,⟨Z1753,(R Z6194 u74 74),Z1753,Z1753⟩,⟨(R Z2755 u50 50),(R (R (R Z7276 u74 74) u105 105) u123 123),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3858⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4729,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5649,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u119 Z2013 119),Z6580,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z3235 u55 55),(R (R Z7488 u123 123) u125 125),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z475,Z4946,Z475,Z475⟩,⟨(R u89 Z1388 89),Z5816,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2273 112),(R (R Z6914 u74 74) u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3467,(R (R Z7822 u105 105) u125 125),Z3467,Z3467⟩⟩,⟨⟨Z678,Z5133,Z678,Z678⟩,⟨(R u32 Z1576 32),Z6040,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2462 48),(R (R Z7157 u105 105) u125 125),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3668⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5306,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6254,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7305 u123 123),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28689 ok28689)
