import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s32918 : Store4 := (node (node (node (node (node (node (lf 319503) (lf 7822230222052832739358) (lf 319503) (lf 319503)) (node (lf 16711622809) (lf 9298276023513268551766) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 1044912086343434252) (lf 1794139) (lf 1794139)) (node (lf 139105067245757) (lf 9224263839749136498724) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429905049) (lf 9298239969427482083368) (lf 14429905049) (lf 14429905049)) (node (lf 1450145) (lf 108862456250388) (lf 1450145) (lf 1450145)) (node (lf 761937) (lf 7231871352502177021966) (lf 761937) (lf 761937)) (node (lf 3359031) (lf 1098989367538040882) (lf 3359031) (lf 3359031))) (node (node (lf 3154452519) (lf 9150539919346505515054) (lf 3154452519) (lf 3154452519)) (node (lf 1679437) (lf 1157536165915082788) (lf 1679437) (lf 1679437)) (node (lf 8322121772) (lf 107756703334420) (lf 8322121772) (lf 8322121772)) (lf 6346364587667236257808)) (node (node (lf 8781505959783715618958) (lf 9298239979323086733370) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432137) (lf 1157555959272161348) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511255) (lf 909834881834975258) (lf 69827109511255) (lf 69827109511255)) (lf 9150296715071022415900))) (node (node (node (lf 24191134990349) (lf 8855274911780210950174) (lf 24191134990349) (lf 24191134990349)) (node (lf 137451705696443) (lf 141302814277665) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003542139083) (lf 76971317280780) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578824383) (lf 9076897052742051069988) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 49481915793435) (lf 7527109346167288709164) (lf 49481915793435) (lf 49481915793435)) (node (lf 125358017413317) (lf 90170758299674) (lf 125358017413317) (lf 125358017413317)) (node (lf 1777825) (lf 7453367389375915655182) (lf 1777825) (lf 1777825)) (node (lf 3457353) (lf 9076689904751377694788) (lf 3457353) (lf 3457353))) (node (node (lf 11342766245) (lf 9298059832039456702516) (lf 11342766245) (lf 11342766245)) (node (lf 990906280989769868) (lf 141298384650278) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131407411798191) (lf 108857154650132) (lf 131407411798191) (lf 131407411798191)) (lf 9297870661063897497616)) (node (node (lf 16174686353) (lf 8855401035659521736776) (lf 16174686353) (lf 16174686353)) (node (lf 64327135158293) (lf 1126008769299300422) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117028513516011702) (lf 1098989367538040858) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 8043591149838238384156))) (node (node (node (lf 5301854223) (lf 9298140884738121613342) (lf 5301854223) (lf 5301854223)) (node (lf 16980091061) (lf 1157552656979132428) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 747675606019375118) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 9002893904764476096550) (lf 3449251) (lf 3449251))) (node (node (lf 52231030431771) (lf 9298086849239174463532) (lf 52231030431771) (lf 52231030431771)) (node (lf 57729796874311) (lf 111061479538714) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 90162369609748) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440993) (lf 8781560015069509140550) (lf 3440993) (lf 3440993))) (node (node (lf 368677) (lf 9150512902146787754038) (lf 368677) (lf 368677)) (node (lf 131405666967755) (lf 1157560355305472038) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731804336) (lf 1126034055449444372) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 9371927853336512643088)) (node (node (lf 134702591025317) (lf 9150566957436944203852) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 141303619682386) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554777) (lf 7231871364596804927524) (lf 136905775554777) (lf 136905775554777)) (lf 9371864809538799108124))) (node (node (node (lf 9731956877) (lf 7822320299542938452008) (lf 9731956877) (lf 9731956877)) (node (lf 17114325151) (lf 141296774299662) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 1071934784021938190) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 909834881834975282) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 7896026214343152943150) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 137449758998554) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621449384) (lf 909817289648668692) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3506553) (lf 1099009158747635794) (lf 3506553) (lf 3506553))) (node (node (lf 7449485359) (lf 9298077849736501100602) (lf 7449485359) (lf 7449485359)) (node (lf 8191291231262545068174) (lf 141303753916466) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664576181) (lf 91264968343578) (lf 139104664576181) (lf 139104664576181)) (lf 9371864807339775852568)) (node (node (lf 16577388711) (lf 9372026966613175435342) (lf 16577388711) (lf 16577388711)) (node (lf 8120901719) (lf 1126035157578367094) (lf 8120901719) (lf 8120901719)) (node (lf 138005018534075) (lf 1107975676205875236) (lf 138005018534075) (lf 138005018534075)) (lf 7527046288075924013086)))) (node (node (node (node (lf 13490135185) (lf 9297969747952281223198) (lf 13490135185) (lf 13490135185)) (node (lf 67624059232283) (lf 9372026973210245202010) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978075) (lf 7305649320498383061004) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243729007) (lf 9002920925262728740900) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 14429905055) (lf 9372080988917983051816) (lf 14429905055) (lf 14429905055)) (node (lf 1613893) (lf 5503197204) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 8560036925811680657422) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391803) (lf 130849266352178) (lf 3391803) (lf 3391803))) (node (node (lf 100067236446375) (lf 8855419035764380090414) (lf 100067236446375) (lf 100067236446375)) (node (lf 5167996941) (lf 141298250694692) (lf 5167996941) (lf 5167996941)) (node (lf 62129856700463) (lf 127550328553492) (lf 62129856700463) (lf 62129856700463)) (lf 6862891436130552741904)) (node (node (lf 3288703017) (lf 9372080998813587701818) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 1157560357318737988) (lf 14027399313) (lf 14027399313)) (node (lf 69277286588502) (lf 1098986069003108378) (lf 69277286588502) (lf 69277286588502)) (lf 8043537106642709839900))) (node (node (node (lf 112710479126669) (lf 8043681222930297585694) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094124085) (lf 137449759055994) (lf 4094124085) (lf 4094124085)) (node (lf 137453853442267) (lf 882782498282045452) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445881521099197104318) (lf 891803990382493734) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 33537051025429) (lf 9371783753541599313964) (lf 33537051025429) (lf 33537051025429)) (node (lf 47834058006599) (lf 91270269943834) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 9076680867865308987406) (lf 1925349) (lf 1925349)) (node (lf 3457359) (lf 9002920942854914785348) (lf 3457359) (lf 3457359))) (node (node (lf 12416524453) (lf 9150666023434607001652) (lf 12416524453) (lf 12416524453)) (node (lf 61028331806795) (lf 1157532867514368038) (lf 61028331806795) (lf 61028331806795)) (node (lf 1080995317913600174) (lf 1126008766681628692) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 7527046280379342618640)) (node (node (lf 3892740147) (lf 9372026963314640552008) (lf 3892740147) (lf 3892740147)) (node (lf 102762089264516544363790356) (lf 141300800831562) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528440393833) (lf 134148203888666) (lf 66528440393833) (lf 66528440393833)) (lf 7379535384781250838556))) (node (node (node (lf 113811198828687) (lf 9372026940224896368670) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228341791) (lf 1157562552583929868) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 78070828662798) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 8560181054193896308774) (lf 3383707) (lf 3383707))) (node (node (lf 10551960982613844549646) (lf 9150548925446248644652) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12101460473106039095364) (lf 17247649818) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 65978214719560) (lf 108856348983316) (lf 65978214719560) (lf 65978214719560)) (node (lf 3539297) (lf 1044943972181098566) (lf 3539297) (lf 3539297))) (node (node (lf 3020201997) (lf 9371927874227233570870) (lf 3020201997) (lf 3020201997)) (node (lf 131405666967695) (lf 107762944606258) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846332147) (lf 891802890870751258) (lf 16846332147) (lf 16846332147)) (lf 5829873772398985314328)) (node (node (lf 134153036562613) (lf 9372026965513663807564) (lf 134153036562613) (lf 134153036562613)) (node (lf 12617996333166656897094) (lf 1157559260223012968) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9445854497302006923448) (lf 8560036937906308562980) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 8855419025868775440412))) (node (node (node (lf 7674638256168252850316) (lf 8855355982071061905448) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 466993) (lf 1157559254183215118) (lf 466993) (lf 466993)) (node (lf 14967070927) (lf 6125057700878335901710) (lf 14967070927) (lf 14967070927)) (node (lf 3359007) (lf 1098986069003108402) (lf 3359007) (lf 3359007))) (node (node (lf 3489988645) (lf 7600896323561772761134) (lf 3489988645) (lf 3489988645)) (node (lf 50033081294923) (lf 1157516374705487908) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052578913616040) (lf 1098968476816801812) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3416479)) (node (node (lf 7449600047) (lf 9298086856935755857978) (lf 7449600047) (lf 7449600047)) (node (lf 5436465225) (lf 891820487016497220) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028021) (lf 1107976775717404698) (lf 139104933028021) (lf 139104933028021)) (lf 6346391615862070296604)) (node (node (lf 8120639543) (lf 9298140914424935563348) (lf 8120639543) (lf 8120639543)) (node (lf 5973385241) (lf 639588116256112652) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034554964132026) (lf 882795692421578788) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 9371720695450234617886)))) (node (node (node (node (lf 13423018128) (lf 9297978755151535980574) (lf 13423018128) (lf 13423018128)) (node (lf 67624193450011) (lf 9372063014101892137072) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232909840411) (lf 9076536751577721241612) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826975227967) (lf 1071946878650302500) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1261056277933719577) (lf 9150368781461153497132) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 5637734469) (lf 130852689133588) (lf 5637734469) (lf 5637734469)) (node (lf 2105567) (lf 9224119712466432475150) (lf 2105567) (lf 2105567)) (node (lf 3408193) (lf 1099005860212703282) (lf 3408193) (lf 3408193))) (node (node (lf 1384489) (lf 9298276001523035996206) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 1098968476816801825) (lf 114912724082885) (lf 114912724082885)) (node (lf 61580100878382) (lf 137447141163028) (lf 61580100878382) (lf 61580100878382)) (lf 8855139796094808195088)) (node (node (lf 7583703057) (lf 9298077857433082495048) (lf 7583703057) (lf 7583703057)) (node (lf 6040485971) (lf 108862456348742) (lf 6040485971) (lf 6040485971)) (node (lf 136905775538391) (lf 108857154650138) (lf 136905775538391) (lf 136905775538391)) (lf 9297933718055750565916))) (node (node (node (lf 112160656195725) (lf 8855364983772758523934) (lf 112160656195725) (lf 112160656195725)) (node (lf 4094074909) (lf 738678858970333196) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 7453376395475658784780) (lf 1810525) (lf 1810525)) (node (lf 1056893) (lf 1071947978161668134) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736280076) (lf 7600977387255553949740) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 107756703195162) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443580645) (lf 9076689875064563744782) (lf 16443580645) (lf 16443580645)) (node (lf 3391829) (lf 1071964470836346948) (lf 3391829) (lf 3391829))) (node (node (lf 3959808045) (lf 8043618185729653817398) (lf 3959808045) (lf 3959808045)) (node (lf 43435743043599) (lf 91264968343585) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211049) (lf 1126010965704917012) (lf 7584211049) (lf 7584211049)) (lf 7822230214356251344912)) (node (node (lf 31339638579221) (lf 8855365009061525962828) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 1157559258209747018) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440295481) (lf 1099005860212703258) (lf 66528440295481) (lf 66528440295481)) (lf 7896044218846057807900))) (node (node (node (lf 927837191354318991) (lf 8855256902879259574312) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8523341879) (lf 747686058359308302) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 738668406630465550) (lf 14832803997) (lf 14832803997)) (node (lf 3522833) (lf 909818389697478694) (lf 3522833) (lf 3522833))) (node (node (lf 270367) (lf 9371927868729675431980) (lf 270367) (lf 270367)) (node (lf 119310502125765) (lf 130849265950746) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835899593) (lf 130849265893396) (lf 136904835899593) (lf 136904835899593)) (node (lf 3482023) (lf 1126008766681727046) (lf 3482023) (lf 3482023))) (node (node (lf 103365905588388) (lf 9298276005921082507318) (lf 103365905588388) (lf 103365905588388)) (node (lf 131406606491851) (lf 141300800766002) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727597867061) (lf 1071946878649925658) (lf 68727597867061) (lf 68727597867061)) (lf 7822131139562495524888)) (node (node (lf 1499191) (lf 8855392031758801862734) (lf 1499191) (lf 1499191)) (node (lf 16577667287) (lf 1099009158747635745) (lf 16577667287) (lf 16577667287)) (node (lf 69827377979451) (lf 9224119724561060380708) (lf 69827377979451) (lf 69827377979451)) (lf 9372026939125384740892))) (node (node (node (lf 46732801187861) (lf 9150512894450206359592) (lf 46732801187861) (lf 46732801187861)) (node (lf 2105535) (lf 10804740116) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 7453223274187839537166) (lf 17114587351) (lf 17114587351)) (node (lf 3424553) (lf 108857154650162) (lf 3424553) (lf 3424553))) (node (node (lf 125906229469349) (lf 9371783754641110941742) (lf 125906229469349) (lf 125906229469349)) (node (lf 6040436811) (lf 141298250432548) (lf 6040436811) (lf 6040436811)) (node (lf 137454927306954) (lf 882796790993436692) (lf 137454927306954) (lf 137454927306954)) (lf 3359103)) (node (node (lf 131403519221927) (lf 8043744288718243676218) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965261) (lf 107762944720964) (lf 7583965261) (lf 7583965261)) (node (lf 139104664330421) (lf 111055640870938) (lf 139104664330421) (lf 139104664330421)) (lf 6862900449926877265948)) (node (node (lf 3825541145) (lf 9298276022413756923988) (lf 3825541145) (lf 3825541145)) (node (lf 14564384981) (lf 76969169551372) (lf 14564384981) (lf 14564384981)) (node (lf 8389615733) (lf 9076680879959936892964) (lf 8389615733) (lf 8389615733)) (lf 8043564129339985739806)))) (node (node (node (node (lf 1155085) (lf 7600896314765679738910) (lf 1155085) (lf 1155085)) (node (lf 8254873627) (lf 10805583892) (lf 8254873627) (lf 8254873627)) (node (lf 67626072694811) (lf 747674509460684812) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186097745982) (lf 9003056033251550101540) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 50029859676187) (lf 8855247897879028072492) (lf 50029859676187) (lf 50029859676187)) (node (lf 125908377215173) (lf 135250735710228) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105565) (lf 78070828908558) (lf 2105565) (lf 2105565)) (node (lf 3522881) (lf 891820483862380612) (lf 3522881) (lf 3522881))) (node (node (lf 10920940896786848227366) (lf 8043618184630142189620) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 121509793849485) (lf 1157560355171254308) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735727) (lf 1044942872669356052) (lf 140203907735727) (lf 140203907735727)) (lf 6862900443329807499280)) (node (node (lf 11879686313) (lf 7896161336625625464904) (lf 11879686313) (lf 11879686313)) (node (lf 64327403610195) (lf 1157555959406379078) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204310421719) (lf 1107994367903711258) (lf 140204310421719) (lf 140204310421719)) (lf 8855220867485170778140))) (node (node (node (lf 2080514063) (lf 8043735266125826129950) (lf 2080514063) (lf 2080514063)) (node (lf 8389107741) (lf 1157532865769537548) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 1098955282677645324) (lf 6241869853) (lf 6241869853)) (node (lf 2105597) (lf 7453367402570055188518) (lf 2105597) (lf 2105597))) (node (node (lf 990895282853224588) (lf 9150503889449974857772) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14362984647) (lf 108856349040666) (lf 14362984647) (lf 14362984647)) (node (lf 16443547813) (lf 1071934784022396942) (lf 16443547813) (lf 16443547813)) (node (lf 3391835) (lf 9003056050843736145988) (lf 3391835) (lf 3391835))) (node (node (lf 475182) (lf 9298059833138968330294) (lf 475182) (lf 475182)) (node (lf 61028197523471) (lf 1071947978161569825) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584161841) (lf 1099005860212703252) (lf 7584161841) (lf 7584161841)) (lf 9371783738148436525072)) (node (node (lf 64324987412517) (lf 9371900864724097204300) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269854716100) (lf 141302814277714) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 113643749955258445950812216) (lf 1108019656671526938) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9297996768450533867548))) (node (node (node (lf 10035389081661512728588) (lf 9297996775047603634216) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12819325111) (lf 1157532865903755278) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 891790796242763790) (lf 8523604059) (lf 8523604059)) (node (lf 3473689) (lf 1071947978161930278) (lf 3473689) (lf 3473689))) (node (node (lf 1319071) (lf 9298276000423524368428) (lf 1319071) (lf 1319071)) (node (lf 15638012103) (lf 134151224066074) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803241) (lf 747687700647411732) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408249) (lf 1098989367538106442) (lf 3408249) (lf 3408249))) (node (node (lf 846773498580074636) (lf 9298059835337991585850) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439662223) (lf 141302814277682) (lf 122609439662223) (lf 122609439662223)) (node (lf 68177774944308) (lf 91262820859930) (lf 68177774944308) (lf 68177774944308)) (lf 9297870665461944008728)) (node (node (lf 65424633258023) (lf 9298140911126400680014) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577650887) (lf 1157562559160598638) (lf 16577650887) (lf 16577650887)) (node (lf 69277487677498) (lf 90165456814116) (lf 69277487677498) (lf 69277487677498)) (lf 8043537107742221467678))) (node (node (node (lf 1499289) (lf 9150548923247225389096) (lf 1499289) (lf 1499289)) (node (lf 2105533) (lf 10804936724) (lf 2105533) (lf 2105533)) (node (lf 778329) (lf 9002749776382260445198) (lf 778329) (lf 778329)) (node (lf 3359023) (lf 1107994367903711282) (lf 3359023) (lf 3359023))) (node (node (lf 125356406538405) (lf 8855364992568851546158) (lf 125356406538405) (lf 125356406538405)) (node (lf 119860593524939) (lf 1157532867380150308) (lf 119860593524939) (lf 119860593524939)) (node (lf 8389238829) (lf 1044926379994693652) (lf 8389238829) (lf 8389238829)) (lf 3473791)) (node (node (lf 131404458745999) (lf 9150566947541339553850) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448525) (lf 1157552660737228868) (lf 14027448525) (lf 14027448525)) (node (lf 9150688575524852891828) (lf 134148203626522) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 7822131141761518780444)) (node (node (lf 16711622839) (lf 9371927891819419615318) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 747674506507796492) (lf 16711885013) (lf 16711885013)) (node (lf 8389566557) (lf 8560181053094384680996) (lf 8389566557) (lf 8389566557)) (lf 9371729702649489375262))))) (node (node (node (node (node (lf 581647) (lf 8043591150937750011934) (lf 581647) (lf 581647)) (node (lf 1531963) (lf 9372081014206750490710) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 6125057699778824273932) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606779068) (lf 909817290185850916) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1499295) (lf 9372026945722454507560) (lf 1499295) (lf 1499295)) (node (lf 2105521) (lf 141300532297748) (lf 2105521) (lf 2105521)) (node (lf 729169) (lf 7305658328797149446158) (lf 729169) (lf 729169)) (node (lf 3506487) (lf 1107996566926999602) (lf 3506487) (lf 3506487))) (node (node (lf 3691372583) (lf 9371900848231422787630) (lf 3691372583) (lf 3691372583)) (node (lf 5436448843) (lf 90165456699425) (lf 5436448843) (lf 5436448843)) (node (lf 1957999) (lf 108856349179924) (lf 1957999) (lf 1957999)) (lf 5829873768000938803216)) (node (node (lf 3288719401) (lf 9372026955618059157562) (lf 3288719401) (lf 3288719401)) (node (lf 16174948557) (lf 1098986072023400516) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511223) (lf 107757643005978) (lf 69827109511223) (lf 69827109511223)) (lf 9297870667660967264284))) (node (node (node (lf 41784394776589) (lf 9150422816960100646942) (lf 41784394776589) (lf 41784394776589)) (node (lf 137451705696443) (lf 141303216980001) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003676356811) (lf 1044912086343630860) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204310388927) (lf 9224471005331995918372) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 49481915809819) (lf 7600896322462261133356) (lf 49481915809819) (lf 49481915809819)) (node (lf 125358554284229) (lf 90168610816026) (lf 125358554284229) (lf 125358554284229)) (node (lf 2105553) (lf 882783597793673230) (lf 2105553) (lf 2105553)) (node (lf 3490121) (lf 9224263857341322543172) (lf 3490121) (lf 3490121))) (node (node (lf 128104447402149) (lf 8855355988668131672116) (lf 128104447402149) (lf 128104447402149)) (node (lf 990906280989720716) (lf 882796790993436705) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203773255855) (lf 1071965570347876372) (lf 140203773255855) (lf 140203773255855)) (lf 9371657637358869921808)) (node (node (lf 32439284441139) (lf 9150548940839411433544) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972254741) (lf 1126008767151816774) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144050661371592886) (lf 1107996566926999578) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9371756723147742019612))) (node (node (node (lf 5301985295) (lf 9371927861033094037534) (lf 5301985295) (lf 5301985295)) (node (lf 12684992669) (lf 1157555955514064908) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 78068681179150) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 9224254833649393369126) (lf 3482023) (lf 3482023))) (node (node (lf 10551816850933027127310) (lf 9371873825534146887724) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 57729796874309) (lf 141300800765978) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 91262015455252) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473761) (lf 9002920943954426413126) (lf 3473761) (lf 3473761))) (node (node (lf 499757) (lf 9371900852629469298742) (lf 499757) (lf 499757)) (node (lf 114912858300559) (lf 1125991177113255974) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731607728) (lf 747687700647411738) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 9298239956233342550032)) (node (node (lf 134702859460773) (lf 9298140910026889052236) (lf 134702859460773) (lf 134702859460773)) (node (lf 65427317907539) (lf 141303753916498) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775456473) (lf 7305658340891777351716) (lf 136905775456473) (lf 136905775456473)) (lf 8043708243428550230044))) (node (node (node (lf 97316511015053) (lf 7896107275837910876200) (lf 97316511015053) (lf 97316511015053)) (node (lf 516153) (lf 1157552657113350158) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 1098956382188814350) (lf 6375989279) (lf 6375989279)) (node (lf 3473693) (lf 107757643006002) (lf 3473693) (lf 3473693))) (node (node (lf 29140078370853) (lf 9150404811357684154414) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638077641) (lf 141304022384666) (lf 15638077641) (lf 15638077641)) (node (lf 1080992018976014504) (lf 90165456699412) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3539321) (lf 1108019656671526994) (lf 3539321) (lf 3539321))) (node (node (lf 4228243495) (lf 9371864826031473524794) (lf 4228243495) (lf 4228243495)) (node (lf 8781650092566125297806) (lf 141304022384690) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 134706483601589) (lf 1044926379994693658) (lf 134706483601589) (lf 134706483601589)) (lf 9372026936926361485336)) (node (node (lf 1107989974287311014) (lf 9298276019115222040654) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401625) (lf 1157562559697469558) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034555501134042) (lf 1125990074983792676) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 8043555122140730982430)))) (node (node (node (node (lf 13490266257) (lf 6863008537417445982238) (lf 13490266257) (lf 13490266257)) (node (lf 4228341811) (lf 9298276025712291807322) (lf 4228341811) (lf 4228341811)) (node (lf 52232909905995) (lf 738667310205927436) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827243663455) (lf 9076707901557701165092) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 117659959279768) (lf 7527055302971760164908) (lf 117659959279768) (lf 117659959279768)) (node (lf 46734412161093) (lf 17247649812) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 8781397854696597929998) (lf 1827037) (lf 1827037)) (node (lf 3506491) (lf 134148203888690) (lf 3506491) (lf 3506491))) (node (node (lf 11678318759) (lf 9371927869829187059758) (lf 11678318759) (lf 11678318759)) (node (lf 5436448837) (lf 1044925280483049505) (lf 5436448837) (lf 5436448837)) (node (lf 69826438094895) (lf 130849266090004) (lf 69826438094895) (lf 69826438094895)) (lf 7822122127965194256400)) (node (node (lf 3288702993) (lf 7822338331533634011208) (lf 3288702993) (lf 3288702993)) (node (lf 50033618231379) (lf 1157562556342026308) (lf 50033618231379) (lf 50033618231379)) (node (lf 69277286588470) (lf 1107993268392067098) (lf 69277286588470) (lf 69277286588470)) (lf 6641602571436743295004))) (node (node (node (lf 112711552868493) (lf 8043699237328807100446) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094124077) (lf 88520081489932) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967399051466) (lf 8781532961585907662860) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9445881518900173848766) (lf 909818389160411174) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 51129237069845) (lf 7527172396562072010796) (lf 51129237069845) (lf 51129237069845)) (node (lf 5839069255) (lf 91268122460186) (lf 5839069255) (lf 5839069255)) (node (lf 1990885) (lf 9224254820455253835790) (lf 1990885) (lf 1990885)) (node (lf 3490127) (lf 9076707919149887209540) (lf 3490127) (lf 3490127))) (node (node (lf 128105521160357) (lf 9298239976024551850036) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523139599) (lf 891803994342080550) (lf 44535523139599) (lf 44535523139599)) (node (lf 1144046262788145326) (lf 111056177938452) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 7822194185559232315408)) (node (node (lf 3892756531) (lf 9298276015816687157320) (lf 3892756531) (lf 3892756531)) (node (lf 102762974726248130400632852) (lf 1044946175029739594) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440393817) (lf 135247849734170) (lf 66528440393817) (lf 66528440393817)) (lf 7527109337371195686940))) (node (node (node (lf 95668115996815) (lf 9298275992726942973982) (lf 95668115996815) (lf 95668115996815)) (node (lf 8523341883) (lf 88520215707662) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 1044913185855012878) (lf 14832853149) (lf 14832853149)) (node (lf 3440913) (lf 8781541983078813581350) (lf 3440913) (lf 3440913))) (node (node (lf 14966579343) (lf 9298122878036193493036) (lf 14966579343) (lf 14966579343)) (node (lf 12101532535098593321030) (lf 127550328414234) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 65978214719528) (lf 111055640674324) (lf 65978214719528) (lf 65978214719528)) (node (lf 3375473) (lf 1071965570347974726) (lf 3375473) (lf 3375473))) (node (node (lf 97318390243469) (lf 9150666024534118629430) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439695047) (lf 107760797122610) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846348531) (lf 909817289648668698) (lf 16846348531) (lf 16846348531)) (lf 6862891440528599253016)) (node (node (lf 134152768102564) (lf 9298276018015710412876) (lf 134152768102564) (lf 134152768102564)) (node (lf 12618104422856315822150) (lf 1157560359734657128) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9445854496202495295672) (lf 8781397866791225835556) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 9150566931048665137180))) (node (node (node (lf 29139004497941) (lf 9298077839840896450600) (lf 29139004497941) (lf 29139004497941)) (node (lf 96718788214909369626001440) (lf 1107974028549603342) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 738668407570071566) (lf 17114587355) (lf 17114587355)) (node (lf 3408159) (lf 1107993268392067122) (lf 3408159) (lf 3408159))) (node (node (lf 3490021413) (lf 8043618181331607306286) (lf 3490021413) (lf 3490021413)) (node (lf 49483258363979) (lf 90163309215777) (lf 49483258363979) (lf 49483258363979)) (node (lf 16846282987) (lf 1107975676205760532) (lf 16846282987) (lf 16846282987)) (lf 3473789)) (node (node (lf 7449468943) (lf 9371873833230728282170) (lf 7449468943) (lf 7449468943)) (node (lf 7583965263) (lf 1157533969039278148) (lf 7583965263) (lf 7583965263)) (node (lf 136905641074869) (lf 1125991174495322138) (lf 136905641074869) (lf 136905641074869)) (lf 6420178592157042720796)) (node (node (lf 3825639465) (lf 9150666041026793046100) (lf 3825639465) (lf 3825639465)) (node (lf 8120901705) (lf 7231763265011608305676) (lf 8120901705) (lf 8120901705)) (node (lf 9298289549712696230074) (lf 8560172045895129923620) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 6641611579735509680158)))) (node (node (node (node (lf 13423149200) (lf 9371765731446508404766) (lf 13423149200) (lf 13423149200)) (node (lf 3959840795) (lf 9372081028500401651824) (lf 3959840795) (lf 3959840795)) (node (lf 67626341195803) (lf 9224110704167666089996) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634747998) (lf 1098968476817178660) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10330573028833030774804) (lf 9297942734051098345516) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 5637767237) (lf 141303216979988) (lf 5637767237) (lf 5637767237)) (node (lf 1826977) (lf 882783596854001678) (lf 1826977) (lf 1826977)) (node (lf 3440961) (lf 1108013059601662002) (lf 3440961) (lf 3440961))) (node (node (lf 31338833174565) (lf 9372062977818008420398) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724082829) (lf 1098968479837356068) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735787) (lf 891820483057057812) (lf 140203907735787) (lf 140203907735787)) (lf 9371648630159615164432)) (node (node (lf 11879702701) (lf 9371864833728054919240) (lf 11879702701) (lf 11879702701)) (node (lf 6040502355) (lf 108860308865094) (lf 6040502355) (lf 6040502355)) (node (lf 140204444672215) (lf 1044943972181000218) (lf 140204444672215) (lf 140204444672215)) (lf 6715398554930970476572))) (node (node (node (lf 112161729937549) (lf 9150512888952648220702) (lf 112161729937549) (lf 112161729937549)) (node (lf 8389107765) (lf 1157515273583230988) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 891789697536802828) (lf 6241869909) (lf 6241869909)) (node (lf 1056889) (lf 1098969576328544294) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736230924) (lf 7896125292435443646508) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117661570236615) (lf 107762944606234) (lf 117661570236615) (lf 117661570236615)) (node (lf 15638241477) (lf 9224263827654508593166) (lf 15638241477) (lf 15638241477)) (node (lf 3359063) (lf 1098986069003223108) (lf 3359063) (lf 3359063))) (node (node (lf 3892690988) (lf 9297996782744185028662) (lf 3892690988) (lf 3892690988)) (node (lf 61029271330891) (lf 91270270304294) (lf 61029271330891) (lf 61029271330891)) (node (lf 7584211025) (lf 127550328815636) (lf 7584211025) (lf 7584211025)) (lf 9371765723749927010320)) (node (node (lf 64325255864371) (lf 9298086866831360507980) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269854716100) (lf 1157560357721391178) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528306077785) (lf 1108013059601661978) (lf 66528306077785) (lf 66528306077785)) (lf 8043618171436002656284))) (node (node (node (lf 113261375897743) (lf 9150404808059149271080) (lf 113261375897743) (lf 113261375897743)) (node (lf 4228243487) (lf 1157516373229092878) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 747675606019424270) (lf 14832738461) (lf 14832738461)) (node (lf 3375385) (lf 9002920926362240368678) (lf 3375385) (lf 3375385))) (node (node (lf 270365) (lf 9150666019036560490540) (lf 270365) (lf 270365)) (node (lf 128106595147973) (lf 130852689133594) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899561) (lf 134148203429908) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506545) (lf 8781695123058330501190) (lf 3506545) (lf 3506545))) (node (node (lf 96768634421388) (lf 9372062982216054931510) (lf 96768634421388) (lf 96768634421388)) (node (lf 122609439694991) (lf 5503336481) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528305913909) (lf 1098968476816801818) (lf 66528305913909) (lf 66528305913909)) (lf 8043492068447412797464)) (node (node (lf 65424767508531) (lf 9150548944137946316878) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804653068487) (lf 1157559260625666158) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727731871803) (lf 882795691481907236) (lf 68727731871803) (lf 68727731871803)) (lf 9372062967922403770396))) (node (node (node (lf 46182978224149) (lf 9298086847040151207976) (lf 46182978224149) (lf 46182978224149)) (node (lf 1548473) (lf 90170758299668) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 738668409717555214) (lf 17114587343) (lf 17114587343)) (node (lf 3457321) (lf 1044943972181000242) (lf 3457321) (lf 3457321))) (node (node (lf 125906229502117) (lf 8855355985369596788782) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416455883) (lf 882795691481792545) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389533773) (lf 891803990382395412) (lf 8389533773) (lf 8389533773)) (lf 3383707)) (node (node (lf 131403519221903) (lf 9298122885732774887482) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965257) (lf 107760797237316) (lf 7583965257) (lf 7583965257)) (node (lf 9298276040563618513108) (lf 5503336474) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 7379409283991684235292)) (node (node (lf 8120639529) (lf 9372081013107238862932) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 1044912086343385100) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084797) (lf 9224254832549881741348) (lf 68727732084797) (lf 68727732084797)) (lf 8855220868584682405918)))) (node (node (node (node (lf 24740957921293) (lf 7822257243650597011486) (lf 24740957921293) (lf 24740957921293)) (node (lf 94905178124558541550665754) (lf 10805583898) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072629275) (lf 882782497342373900) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711701987074490430) (lf 9224416962136467374116) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 50031738724379) (lf 9150395803058917769260) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377247941) (lf 141303753916436) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810593) (lf 1098956382189010958) (lf 1810593) (lf 1810593)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567))) (node (node (lf 10920940896786848227364) (lf 9297996781644673400884) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 114912724033677) (lf 1125990077601628196) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191861423) (lf 1071964470836232212) (lf 132507191861423) (lf 132507191861423)) (lf 8043492064049366286352)) (node (node (lf 11879686289) (lf 8855392028460266979400) (lf 11879686289) (lf 11879686289)) (node (lf 64327672045651) (lf 1098987171535028294) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204310192311) (lf 1126008766681628698) (lf 140204310192311) (lf 140204310192311)) (lf 9371729701549977747484))) (node (node (node (lf 25840603766799) (lf 8043744273325080887326) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091067) (lf 1157533965281181708) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 9003056020057410568204) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 882796791933206566) (lf 2105593) (lf 2105593))) (node (node (lf 1302559) (lf 9298077842039919706156) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 108862456250394) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1098956382189273102) (lf 15369543845) (lf 15369543845)) (node (lf 3539291) (lf 9003083072441500418116) (lf 3539291) (lf 3539291))) (node (node (lf 1417261) (lf 9371846809433940754486) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 1071947979437228070) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111225898279995991730552880) (lf 1099009158747635732) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 9371864802941729341456)) (node (node (lf 64324987412501) (lf 8855401037858544992332) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 130849266352161) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 1126034055449444378) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9371783744745506291740))) (node (node (node (lf 82209907429036952849072140) (lf 9371783751342576058408) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292335) (lf 1157533965415399438) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 909805195020681230) (lf 6376087583) (lf 6376087583)) (node (lf 3490073) (lf 1098969576328806438) (lf 3490073) (lf 3490073))) (node (node (lf 1319069) (lf 9372062976718496792620) (lf 1319069) (lf 1319069)) (node (lf 128107132035269) (lf 141303619682330) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 90163309215764) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424633) (lf 9003056054142271029322) (lf 3424633) (lf 3424633))) (node (node (lf 1433647) (lf 9371846811632964010042) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 141303216980018) (lf 131405532684431) (lf 131405532684431)) (node (lf 65978550091828) (lf 882796790993436698) (lf 65978550091828) (lf 65978550091828)) (lf 9371765728147973521432)) (node (node (lf 65425170161703) (lf 9371927887421373104206) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568621101254) (lf 1108019659557224564) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204713140467) (lf 1044925280483164196) (lf 140204713140467) (lf 140204713140467)) (lf 6641602572536254922782))) (node (node (node (lf 1761433) (lf 8855419032465845207080) (lf 1761433) (lf 1761433)) (node (lf 1515697) (lf 17247387668) (lf 1515697) (lf 1515697)) (node (lf 778321) (lf 9076536752677232869390) (lf 778321) (lf 778321)) (node (lf 3522863) (lf 1126008766681628722) (lf 3522863) (lf 3522863))) (node (node (lf 125356406571173) (lf 9150512897748741242926) (lf 125356406571173) (lf 125356406571173)) (node (lf 128656686547147) (lf 891802890870751265) (lf 128656686547147) (lf 128656686547147)) (node (lf 8322416716) (lf 1071947978161569812) (lf 8322416716) (lf 8322416716)) (lf 3506559)) (node (node (lf 855780697969049742) (lf 9298140900131284402234) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448521) (lf 1071964470836232225) (lf 14027448521) (lf 14027448521)) (node (lf 9298262528114529304756) (lf 135247849472026) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 7895918118056491204636)) (node (node (lf 12416622761) (lf 9150666042126304673878) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 76969169600524) (lf 14564368537) (lf 14564368537)) (node (lf 8389566525) (lf 8781541981979301953572) (lf 8389566525) (lf 8389566525)) (lf 6862999530218191224862))))) (node (node (node (node (node (lf 581671) (lf 8855247890182446678046) (lf 581671) (lf 581671)) (node (lf 4094124083) (lf 9150666044325327929434) (lf 4094124083) (lf 4094124083)) (node (lf 67626206978123) (lf 738667308058443788) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609204125884) (lf 8560199067492894195748) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1761439) (lf 9298275998224501112872) (lf 1761439) (lf 1761439)) (node (lf 2105505) (lf 111061479538708) (lf 2105505) (lf 2105505)) (node (lf 1056857) (lf 7453232281387094294542) (lf 1056857) (lf 1056857)) (node (lf 3522871) (lf 1126010965704917042) (lf 3522871) (lf 3522871))) (node (node (lf 29689901285415) (lf 9150548926545760272430) (lf 29689901285415) (lf 29689901285415)) (node (lf 5167996997) (lf 90170758676516) (lf 5167996997) (lf 5167996997)) (node (lf 69826572574799) (lf 111055640870932) (lf 69826572574799) (lf 69826572574799)) (lf 6346382602065745772560)) (node (node (lf 3288719377) (lf 9298276008120105762874) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 1157559257807093828) (lf 14027432081) (lf 14027432081)) (node (lf 66528440148023) (lf 1044942872669356058) (lf 66528440148023) (lf 66528440148023)) (lf 9371657643955939688476))) (node (node (node (lf 41784394874893) (lf 9297996769550045495326) (lf 41784394874893) (lf 41784394874893)) (node (lf 16778756283) (lf 141303619682337) (lf 16778756283) (lf 16778756283)) (node (lf 1126021967399051466) (lf 1071933684510507020) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9445881521099734106334) (lf 9224480012531250675748) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1286173) (lf 8043618180232095678508) (lf 1286173) (lf 1286173)) (node (lf 125358554316997) (lf 141298250317850) (lf 125358554316997) (lf 125358554316997)) (node (lf 1712289) (lf 8781532962685419290638) (lf 1712289) (lf 1712289)) (node (lf 3539273) (lf 909834882371895364) (lf 3539273) (lf 3539273))) (node (node (lf 15637749927) (lf 9371864822732938641460) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 882796797234806822) (lf 1695823) (lf 1695823)) (node (lf 1144046262788374734) (lf 1098987168514752532) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 6641602564839673528336)) (node (node (lf 31889461510195) (lf 8855419050058031251528) (lf 31889461510195) (lf 31889461510195)) (node (lf 64327672045637) (lf 1157562556476244038) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144050111280234678) (lf 127550328815642) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 6863008536317934354460))) (node (node (node (lf 43433863667727) (lf 9150666011339979096094) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228341815) (lf 1157559254048997388) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 882783596853755918) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 7453376409769309945894) (lf 3514795) (lf 3514795))) (node (node (lf 10551960966121102983182) (lf 9150539918246993887276) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 57730333745221) (lf 5503197210) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129453998121) (lf 3355656212) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490145) (lf 9076707920249398837318) (lf 3490145) (lf 3490145))) (node (node (lf 368653) (lf 8855401025763917086774) (lf 368653) (lf 368653)) (node (lf 131405666967751) (lf 1157562554328760358) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011328954544) (lf 90163309215770) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 9372026932528314974224)) (node (node (lf 103366442524836) (lf 9150666036628746534988) (lf 103366442524836) (lf 103366442524836)) (node (lf 65426781003847) (lf 141304022384722) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812360888) (lf 7453232293481722200100) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 8043735265026314502172))) (node (node (node (lf 11879456911) (lf 9298059825442386935848) (lf 11879456911) (lf 11879456911)) (node (lf 516145) (lf 1157555955648282638) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 1107963581577773070) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 1044942872669356082) (lf 3490077) (lf 3490077))) (node (node (lf 28590255439909) (lf 9297978763947629002798) (lf 28590255439909) (lf 28590255439909)) (node (lf 8560262142083443769540) (lf 747687700647411745) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020815994978472) (lf 1044925280483049492) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3375485)) (node (node (lf 3154436111) (lf 8043708259921224646714) (lf 3154436111) (lf 3154436111)) (node (lf 8781650092566125265038) (lf 891820483057057825) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028069) (lf 1071947978161569818) (lf 139104933028069) (lf 139104933028069)) (lf 9372080980121890029592)) (node (node (lf 3825655861) (lf 9372062995410194464846) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 6051171644292049518604) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501134010) (lf 7305793448880598712356) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 9150359766565317345310)))) (node (node (node (node (lf 13490266265) (lf 8043600158137004769310) (lf 13490266265) (lf 13490266265)) (node (lf 4228341787) (lf 9372063002007264231514) (lf 4228341787) (lf 4228341787)) (node (lf 67626341195859) (lf 8560027917512914272268) (lf 67626341195859) (lf 67626341195859)) (node (lf 69827243663423) (lf 9224281854147646013476) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1253401) (lf 7600842279266732589100) (lf 1253401) (lf 1253401)) (node (lf 46184589230149) (lf 127554154201108) (lf 46184589230149) (lf 46184589230149)) (node (lf 1827033) (lf 9002758783581515202574) (lf 1827033) (lf 1827033)) (node (lf 3522875) (lf 135247849734194) (lf 3522875) (lf 3522875))) (node (node (lf 12215189671) (lf 9150666020136072118318) (lf 12215189671) (lf 12215189671)) (node (lf 6241755205) (lf 1157552658589745188) (lf 6241755205) (lf 6241755205)) (node (lf 69276749652046) (lf 134148203626516) (lf 69276749652046) (lf 69276749652046)) (lf 7895909104260166680592)) (node (node (lf 3288670225) (lf 8855355999663247949896) (lf 3288670225) (lf 3288670225)) (node (lf 49483795300435) (lf 1157536168196784198) (lf 49483795300435) (lf 49483795300435)) (node (lf 65978684325942) (lf 1126007667169984538) (lf 65978684325942) (lf 65978684325942)) (lf 6862963500321660567580))) (node (node (node (lf 112711552966797) (lf 9298077834343338311710) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124061) (lf 141296639623180) (lf 4094124061) (lf 4094124061)) (node (lf 137453719216330) (lf 9002893890470824935436) (lf 137453719216330) (lf 137453719216330)) (node (lf 2105473) (lf 91264968441894) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025421) (lf 7896107278036934131756) (lf 33537051025421) (lf 33537051025421)) (node (lf 5839118407) (lf 10804936730) (lf 5839118407) (lf 5839118407)) (node (lf 1990891) (lf 891790797048430606) (lf 1990891) (lf 1990891)) (node (lf 3539279) (lf 9224281871739832057924) (lf 3539279) (lf 3539279))) (node (node (lf 15637749925) (lf 9372026952319524274228) (lf 15637749925) (lf 15637749925)) (node (lf 52232104534087) (lf 1157533967026012198) (lf 52232104534087) (lf 52232104534087)) (node (lf 1144045712696787118) (lf 1044946171204288532) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 8043555114444149587984)) (node (node (lf 1482805) (lf 9372062992111659581512) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 1157552661139882058) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440393785) (lf 137447141425178) (lf 66528440393785) (lf 66528440393785)) (lf 7600896313666168111132))) (node (node (node (lf 113260302041231) (lf 9372080983420424912926) (lf 113260302041231) (lf 113260302041231)) (node (lf 4228309039) (lf 738668406630522894) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 1098956382188765198) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 9002902911963730853926) (lf 3457297) (lf 3457297))) (node (node (lf 999903581619609742) (lf 9371909854331165917228) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12101532535098593321028) (lf 127554154201114) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 61579698176040) (lf 5503139860) (lf 61579698176040) (lf 61579698176040)) (node (lf 3408241) (lf 1098987168514850886) (lf 3408241) (lf 3408241))) (node (node (lf 103915460010125) (lf 9298239977124063477814) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717255) (lf 141300398063666) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 90165456699418) (lf 2007157) (lf 2007157)) (lf 8043483061248158040088)) (node (node (lf 134153036538020) (lf 9372062994310682837068) (lf 134153036538020) (lf 134153036538020)) (node (lf 135804250415303) (lf 1126027460996972648) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 9002758795676143108132) (lf 2056315) (lf 2056315)) (lf 9298140883638609985564))) (node (node (node (lf 46731190542357) (lf 9371864816135868874792) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564861) (lf 1125988427059118094) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 7231862345302922264590) (lf 14967070879) (lf 14967070879)) (node (lf 3490079) (lf 1126007667169984562) (lf 3490079) (lf 3490079))) (node (node (lf 99517413531813) (lf 8855274920576303972398) (lf 99517413531813) (lf 99517413531813)) (node (lf 5235114059) (lf 90170758414372) (lf 5235114059) (lf 5235114059)) (node (lf 16040943819) (lf 1125990074983677972) (lf 16040943819) (lf 16040943819)) (lf 3506557)) (node (node (lf 61026049777679) (lf 8043735281518988918842) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465169) (lf 1157536168062566468) (lf 5436465169) (lf 5436465169)) (node (lf 139104664461525) (lf 107756703334426) (lf 139104664461525) (lf 139104664461525)) (lf 6641539521041959993372)) (node (node (lf 3825639449) (lf 9298239993616737894484) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 76967558938636) (lf 5973286937) (lf 5973286937)) (node (lf 9372076526007534436538) (lf 8781532974780047196196) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 6862972508620426952734)))) (node (node (node (node (lf 13423149208) (lf 7379535385880762466334) (lf 13423149208) (lf 13423149208)) (node (lf 8254873651) (lf 9372081032898448162936) (lf 8254873651) (lf 8254873651)) (node (lf 67626072694859) (lf 747674507313201164) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186634747966) (lf 1107975676206137380) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1777817) (lf 9371729710346070769708) (lf 1777817) (lf 1777817)) (node (lf 117111747322053) (lf 134151224066068) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 891790796242960398) (lf 1810649) (lf 1810649)) (node (lf 3473729) (lf 1108016358136594482) (lf 3473729) (lf 3473729))) (node (node (lf 57727112241189) (lf 9372080992216517935150) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793849541) (lf 1098968477689872420) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192090799) (lf 909834881834975252) (lf 132507192090799) (lf 132507192090799)) (lf 6346391609265000529936)) (node (node (lf 11879702673) (lf 8855365006862502707272) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 141300532396102) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 1071965570347876378) (lf 140204444672183) (lf 140204444672183)) (lf 6862972507520915324956))) (node (node (node (lf 112161730035853) (lf 9298086841542593069086) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094009373) (lf 88520081686540) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 1044912086343893004) (lf 6241869901) (lf 6241869901)) (node (lf 1056881) (lf 1125991174495420454) (lf 1056881) (lf 1056881))) (node (node (lf 120958896832669) (lf 8043699245025388494892) (lf 120958896832669) (lf 120958896832669)) (node (lf 13826064583) (lf 107760797122586) (lf 13826064583) (lf 13826064583)) (node (lf 15638241445) (lf 9002920913168100835342) (lf 15638241445) (lf 15638241445)) (node (lf 3408215) (lf 1107993268392181828) (lf 3408215) (lf 3408215))) (node (node (lf 376876) (lf 8855337975369133785142) (lf 376876) (lf 376876)) (node (lf 52232104534031) (lf 141298384912422) (lf 52232104534031) (lf 52232104534031)) (node (lf 7584210993) (lf 130849266352148) (lf 7584210993) (lf 7584210993)) (lf 8043618164838932889616)) (node (node (lf 64325524299827) (lf 8855392030659290234956) (lf 64325524299827) (lf 64325524299827)) (node (lf 120960776315076) (lf 1157562556744679498) (lf 120960776315076) (lf 120960776315076)) (node (lf 113643749955258445950943320) (lf 1126027458379579418) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 8855274910680699322396))) (node (node (node (lf 1187857) (lf 9371765736944066543656) (lf 1187857) (lf 1187857)) (node (lf 8523341871) (lf 141296774037518) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 78068681228302) (lf 6376087639) (lf 6376087639)) (node (lf 3408153) (lf 9224281855247157641254) (lf 3408153) (lf 3408153))) (node (node (lf 270361) (lf 9298239971626505338924) (lf 270361) (lf 270361)) (node (lf 13490512069) (lf 141303216979994) (lf 13490512069) (lf 13490512069)) (node (lf 128108474212521) (lf 135247849275412) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539313) (lf 9003083073541012045894) (lf 3539313) (lf 3539313))) (node (node (lf 103365905588364) (lf 9372080996614564446262) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405532717199) (lf 10805198898) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329169461) (lf 1107975676205760538) (lf 68727329169461) (lf 68727329169461)) (lf 8855148807692109463576)) (node (node (lf 65424767508519) (lf 9371909873022863589454) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967038151) (lf 1157560360137310318) (lf 14967038151) (lf 14967038151)) (node (lf 69827243499579) (lf 891802890870865956) (lf 69827243499579) (lf 69827243499579)) (lf 9372080982320913285148))) (node (node (node (lf 46182978256917) (lf 9298113868637915480104) (lf 46182978256917) (lf 46182978256917)) (node (lf 1548465) (lf 141298250317844) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 8560027918612425900046) (lf 14966972575) (lf 14966972575)) (node (lf 3506473) (lf 1071965570347876402) (lf 3506473) (lf 3506473))) (node (node (lf 98967590600869) (lf 9298077843139431333934) (lf 98967590600869) (lf 98967590600869)) (node (lf 129206509478091) (lf 882795697723179044) (lf 129206509478091) (lf 129206509478091)) (node (lf 8389533741) (lf 909818389160312852) (lf 8389533741) (lf 8389533741)) (lf 3408255)) (node (node (lf 131404458746023) (lf 9371909862027747311674) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436416017) (lf 141300398178372) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040563618513076) (lf 127550328553498) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 7526983236581629083676)) (node (node (lf 8120639513) (lf 8855419057754612645974) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 1098955282677137420) (lf 16711885015) (lf 16711885015)) (node (lf 8389615709) (lf 7453376408669798318116) (lf 8389615709) (lf 8389615709)) (lf 9150368773764572102686)))) (node (node (node (node (lf 42333143965709) (lf 7896044219945569435678) (lf 42333143965709) (lf 42333143965709)) (node (lf 12752224443) (lf 141300398063649) (lf 12752224443) (lf 12752224443)) (node (lf 104576584825608357357961242) (lf 891789696731332620) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578889967) (lf 9003083054849314373668) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 50031738740763) (lf 9297969755648862617644) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026937276964864197) (lf 141304022384660) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1777873) (lf 1125977980355887118) (lf 1777873) (lf 1777873)) (node (lf 3375433) (lf 8781541999571487998020) (lf 3375433) (lf 3375433))) (node (node (lf 97318121824421) (lf 7527172400960118521908) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793800333) (lf 1157562554194542628) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773485263) (lf 1107993268392067092) (lf 140203773485263) (lf 140203773485263)) (lf 8855148803294062952464)) (node (node (lf 16174686381) (lf 9150539933640156676168) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158341) (lf 1157559257941311558) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371822294) (lf 111056177938458) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 6862999529118679597084))) (node (node (node (lf 43432789811215) (lf 8855419026968287068190) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058221) (lf 1157536164304470028) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 78067070566414) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 8560172046994641551398) (lf 2105585) (lf 2105585))) (node (node (lf 34636696870927) (lf 9371864818334892130348) (lf 34636696870927) (lf 34636696870927)) (node (lf 44535120453701) (lf 108860308766746) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099005867796758692) (lf 1107963581578231822) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3375457) (lf 9224444001326417690692) (lf 3375457) (lf 3375457))) (node (node (lf 401453) (lf 9371864823832450269238) (lf 401453) (lf 401453)) (node (lf 100949364644900102929432590) (lf 1157555957258895398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192074449) (lf 1126030756914511892) (lf 132507192074449) (lf 132507192074449)) (lf 8043744265628499492880)) (node (node (lf 64324987297813) (lf 9298122895628379537484) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587207) (lf 130852689133650) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955257345633878072) (lf 1126035154961088538) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 8043681221830785957916))) (node (node (node (lf 10035389090458612408334) (lf 7527172394363048755240) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 17114325175) (lf 1157536164438687758) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 78070828711950) (lf 8523604055) (lf 8523604055)) (node (lf 3522841) (lf 1125991174495682598) (lf 3522841) (lf 3522841))) (node (node (lf 1319065) (lf 9372080991117006307372) (lf 1319065) (lf 1319065)) (node (lf 14027399365) (lf 135250735710234) (lf 14027399365) (lf 14027399365)) (node (lf 136904835670185) (lf 882795691481792532) (lf 136904835670185) (lf 136904835670185)) (node (lf 3449251) (lf 1071984262045827154) (lf 3449251) (lf 3449251))) (node (node (lf 3288719399) (lf 8043699252721969889338) (lf 3288719399) (lf 3288719399)) (node (lf 131406606491791) (lf 134151224066098) (lf 131406606491791) (lf 131406606491791)) (node (lf 68177573347380) (lf 891803990382395418) (lf 68177573347380) (lf 68177573347380)) (lf 7822257240352062128152)) (node (node (lf 11437512784544570728498) (lf 9150666037728258162766) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 5973401685) (lf 1157560360539963508) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140459) (lf 1071946878650040356) (lf 140204713140459) (lf 140204713140459)) (lf 6862963501421172195358))) (node (node (node (lf 12282224793) (lf 9298140890235679752232) (lf 12282224793) (lf 12282224793)) (node (lf 1515681) (lf 107762944606228) (lf 1515681) (lf 1515681)) (node (lf 778273) (lf 9224110705267177717774) (lf 778273) (lf 778273)) (node (lf 3391797) (lf 111056177938482) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 9298086850338686091310) (lf 1368103) (lf 1368103)) (node (lf 128657491853515) (lf 891802894830452772) (lf 128657491853515) (lf 128657491853515)) (node (lf 8322416684) (lf 1098969576328445972) (lf 8322416684) (lf 8322416684)) (lf 3539327)) (node (node (lf 1071961176731410598) (lf 9371927876426256826426) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948559) (lf 1071964474259128388) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040562678857908) (lf 137447141163034) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 8043492070646436053020)) (node (node (lf 16711622837) (lf 9298239994716249522262) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 882782497342177292) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658288700) (lf 9002902910864219226148) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7527082316872943042590))))) (node (node (node (node (node (lf 11342651537) (lf 9150395795362336374814) (lf 11342651537) (lf 11342651537)) (node (lf 4094124059) (lf 9298239996915272777818) (lf 4094124059) (lf 4094124059)) (node (lf 51133398212635) (lf 7231862344203410636812) (lf 51133398212635) (lf 51133398212635)) (node (lf 2089087) (lf 8781559996377811468324) (lf 2089087) (lf 2089087))) (node (node (lf 1761463) (lf 9372062974519473537064) (lf 1761463) (lf 1761463)) (node (lf 9445588753034933305504) (lf 141300800765972) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729121) (lf 747675608972312590) (lf 729121) (lf 729121)) (node (lf 3359035) (lf 127550328815666) (lf 3359035) (lf 3359035))) (node (node (lf 100617059377319) (lf 9371909855430677545006) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241755211) (lf 90168611192868) (lf 6241755211) (lf 6241755211)) (node (lf 69826572574767) (lf 5503336468) (lf 69826572574767) (lf 69826572574767)) (lf 6715317483540607893520)) (node (node (lf 7583703087) (lf 9372062984415078187066) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 1107993271278157892) (lf 16174948553) (lf 16174948553)) (node (lf 69826975031351) (lf 1071964470836232218) (lf 69826975031351) (lf 69826975031351)) (lf 6862945485923151052828))) (node (node (node (lf 95118293082253) (lf 9371783745845017919518) (lf 95118293082253) (lf 95118293082253)) (node (lf 16778772667) (lf 141303753916449) (lf 16778772667) (lf 16778772667)) (node (lf 122060556427466) (lf 1098955282677383180) (lf 122060556427466) (lf 122060556427466)) (node (lf 9445881521099733975230) (lf 882796790993535014) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15944730714125) (lf 9297996777246626889772) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 91262015512602) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 9002893891570336563214) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359055) (lf 8781560013969997512772) (lf 3359055) (lf 3359055))) (node (node (lf 11879653541) (lf 8855364995867386429492) (lf 11879653541) (lf 11879653541)) (node (lf 44535523139655) (lf 882796795087323174) (lf 44535523139655) (lf 44535523139655)) (node (lf 1144046262788374702) (lf 1107994367903711252) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 6862963493724590800912)) (node (node (lf 3624304691) (lf 9298239987019668127816) (lf 3624304691) (lf 3624304691)) (node (lf 64327135043605) (lf 111061479604298) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 130849266352154) (lf 2039929) (lf 2039929)) (lf 9371765730346996776988))) (node (node (node (lf 113811198713999) (lf 9298239963929923944478) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228341807) (lf 1157560353560641548) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 891790796242714638) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 891803991187963942) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613844549658) (lf 8855401020266358947884) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 99135754527527676485877828) (lf 10805198874) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 107756703137812) (lf 66527500509225) (lf 66527500509225)) (node (lf 3514795) (lf 9224281872839343685702) (lf 3514795) (lf 3514795))) (node (node (lf 4094009381) (lf 9150566945342316298294) (lf 4094009381) (lf 4094009381)) (node (lf 114912858267791) (lf 107756703334433) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 882795691481792538) (lf 16577896691) (lf 16577896691)) (lf 9372080975723843518480)) (node (node (lf 1098981675520925860) (lf 9298239989218691383372) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65427317907527) (lf 1157555961688080488) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854497302812229816) (lf 747687703600218148) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 8043744272225569259548))) (node (node (node (lf 14026940557) (lf 9371846801737359360040) (lf 14026940557) (lf 14026940557)) (node (lf 1056831) (lf 1098966829294845966) (lf 1056831) (lf 1056831)) (node (lf 14967070935) (lf 1125977980355690510) (lf 14967070935) (lf 14967070935)) (node (lf 3522845) (lf 1071964470836232242) (lf 3522845) (lf 3522845))) (node (node (lf 2953117733) (lf 9371765740242601426990) (lf 2953117733) (lf 2953117733)) (node (lf 1663051) (lf 747687706754334756) (lf 1663051) (lf 1663051)) (node (lf 1117024664621220008) (lf 1071946878649925652) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3391869)) (node (node (lf 7449468967) (lf 8855364999165921312826) (lf 7449468967) (lf 7449468967)) (node (lf 5436465229) (lf 891820489163980868) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028053) (lf 1098969576328445978) (lf 139104933028053) (lf 139104933028053)) (lf 6198817663272125448220)) (node (node (lf 3825655833) (lf 9372081009808703979598) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 6124958620587021942796) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501002938) (lf 7453367401470543560740) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 9297933719155262193694)))) (node (node (node (node (lf 11275534480) (lf 8855256897381701435422) (lf 11275534480) (lf 11275534480)) (node (lf 8254906427) (lf 9298276037806919712880) (lf 8254906427) (lf 8254906427)) (node (lf 52232909905947) (lf 9002749775282748817420) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826975227999) (lf 1044925280483426340) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10330573028833030774804) (lf 8855220876281263800364) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 5100863557) (lf 141302814277652) (lf 5100863557) (lf 5100863557)) (node (lf 1827025) (lf 9076545759876487626766) (lf 1827025) (lf 1827025)) (node (lf 3375425) (lf 137447141425202) (lf 3375425) (lf 3375425))) (node (node (lf 12215238823) (lf 9298239972726016966702) (lf 12215238823) (lf 12215238823)) (node (lf 5167947789) (lf 1157555957124677668) (lf 5167947789) (lf 5167947789)) (node (lf 69276749652014) (lf 135247849472020) (lf 69276749652014) (lf 69276749652014)) (lf 8043483056850111528976)) (node (node (lf 7583703081) (lf 9150503904843137646664) (lf 7583703081) (lf 7583703081)) (node (lf 5772050515) (lf 108857154650145) (lf 5772050515) (lf 5772050515)) (node (lf 69277219209270) (lf 909835981346619418) (lf 69277219209270) (lf 69277219209270)) (lf 8043555121041219354652))) (node (node (node (lf 94568470151309) (lf 8043708244528061857822) (lf 94568470151309) (lf 94568470151309)) (node (lf 8389107771) (lf 738667307118895116) (lf 8389107771) (lf 8389107771)) (node (lf 137453853434058) (lf 9076680866765797359628) (lf 137453853434058) (lf 137453853434058)) (node (lf 1056895) (lf 1044926379994791974) (lf 1056895) (lf 1056895))) (node (node (lf 85837127663781805736280084) (lf 8855337969871575646252) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47284235075655) (lf 17247387674) (lf 47284235075655) (lf 47284235075655)) (node (lf 16242262244) (lf 9002902898769591320590) (lf 16242262244) (lf 16242262244)) (node (lf 3375445) (lf 1044942872669470788) (lf 3375445) (lf 3375445))) (node (node (lf 8560118009301034123428) (lf 9372080995515052818484) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028197556295) (lf 1157536166049300518) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 1098989367538040852) (lf 1974385) (lf 1974385)) (lf 9297933711458680799248)) (node (node (lf 31339638579237) (lf 9372081006510169096264) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771141) (lf 1157555959674814538) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440295513) (lf 1071984262045827098) (lf 66528440295513) (lf 66528440295513)) (lf 7822257242551085383708))) (node (node (node (lf 113261375783055) (lf 7379517376979811090472) (lf 113261375783055) (lf 113261375783055)) (node (lf 4228309023) (lf 738678859104550926) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 1107963581577723918) (lf 16980353237) (lf 16980353237)) (node (lf 3490065) (lf 9224263840848648126502) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 9298140892434703007788) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 141302814277658) (lf 114912455614661) (lf 114912455614661)) (node (lf 65977744687144) (lf 127550328356884) (lf 65977744687144) (lf 65977744687144)) (node (lf 3457393) (lf 1107994367903809606) (lf 3457393) (lf 3457393))) (node (node (lf 846773498580074636) (lf 9372026953419035902006) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 113813078204559) (lf 141300532297778) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 1044925280483049498) (lf 68727597867093) (lf 68727597867093)) (lf 6862900447727854010392)) (node (node (lf 1098981675520925860) (lf 9372081008709192351820) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384967) (lf 1157562558757945448) (lf 14564384967) (lf 14564384967)) (node (lf 69827377979483) (lf 9076545771971115532324) (lf 69827377979483) (lf 69827377979483)) (lf 9371927859933582409756))) (node (node (node (lf 46732801155093) (lf 8855364989270316662824) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564833) (lf 1157562552718147598) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 7305649321597894688782) (lf 14967038159) (lf 14967038159)) (node (lf 3522847) (lf 909835981346619442) (lf 3522847) (lf 3522847))) (node (node (lf 125905692598437) (lf 9297996778346138517550) (lf 125905692598437) (lf 125905692598437)) (node (lf 6040420427) (lf 90168610930724) (lf 6040420427) (lf 6040420427)) (node (lf 16846250187) (lf 91262820859924) (lf 16846250187) (lf 16846250187)) (lf 3539325)) (node (node (lf 91277957943850287122137102) (lf 9150539925943575281722) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448841) (lf 107757643005985) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461493) (lf 108856349179930) (lf 139104664461493) (lf 139104664461493)) (lf 6715326497336932417564)) (node (node (lf 8120639541) (lf 9372026969911710318676) (lf 8120639541) (lf 8120639541)) (node (lf 8120901657) (lf 738667307118788620) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 9002893903664964468772) (lf 2072701) (lf 2072701)) (lf 7600842271570151194654)))) (node (node (node (node (lf 109962438312080) (lf 7527109338470707314718) (lf 109962438312080) (lf 109962438312080)) (node (lf 67623924949019) (lf 88520216551438) (lf 67623924949019) (lf 67623924949019)) (node (lf 50033349713947) (lf 7305658327697637818380) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186634616894) (lf 1125990074984054820) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32437673631771) (lf 7822230229749414133804) (lf 32437673631771) (lf 32437673631771)) (node (lf 125907840344261) (lf 141303619682324) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810641) (lf 909805195020877838) (lf 1810641) (lf 1810641)) (node (lf 3506497) (lf 7453376426261984362564) (lf 3506497) (lf 3506497))) (node (node (lf 57727649128485) (lf 9371765743541136310324) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 1157559255659610148) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735759) (lf 107757643005972) (lf 140203907735759) (lf 140203907735759)) (lf 6641539514444890226704)) (node (node (lf 16174686383) (lf 9150512912042392404040) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369477) (lf 1157552660871446598) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775308983) (lf 1098987168514752538) (lf 136905775308983) (lf 136905775308983)) (lf 8043564128240474112028))) (node (node (node (lf 1171471) (lf 9371873817837565493278) (lf 1171471) (lf 1171471)) (node (lf 8389107757) (lf 882794047046451212) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 1071933684510769164) (lf 8389369947) (lf 8389369947)) (node (lf 2105599) (lf 7305793449980110340134) (lf 2105599) (lf 2105599))) (node (node (lf 990895282853224588) (lf 8855355984270085161004) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14362935495) (lf 141300398063642) (lf 14362935495) (lf 14362935495)) (node (lf 16443547845) (lf 1044913185855520782) (lf 16443547845) (lf 16443547845)) (node (lf 3490135) (lf 1126007667170099268) (lf 3490135) (lf 3490135))) (node (node (lf 475180) (lf 9150485880549023481910) (lf 475180) (lf 475180)) (node (lf 61028197556239) (lf 1157552658723962918) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584161873) (lf 134148203888660) (lf 7584161873) (lf 7584161873)) (lf 9297996761853464100880)) (node (node (lf 29140480991253) (lf 9298113888429124780108) (lf 29140480991253) (lf 29140480991253)) (node (lf 134155184308437) (lf 127554154201170) (lf 134155184308437) (lf 134155184308437)) (node (lf 113643749955258445950943288) (lf 1108016358136594458) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 9150422815860589019164))) (node (node (node (lf 44531361898509) (lf 8043618178033072422952) (lf 44531361898509) (lf 44531361898509)) (node (lf 8523341855) (lf 882794047180668942) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 882783596853805070) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 1044926379995054118) (lf 3424537) (lf 3424537))) (node (node (lf 270353) (lf 9372026947921477763116) (lf 270353) (lf 270353)) (node (lf 14564270279) (lf 134148203487258) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803273) (lf 137447140966420) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375481) (lf 9224444002425929318470) (lf 3375481) (lf 3375481))) (node (node (lf 103365704188044) (lf 8043681238323460374586) (lf 103365704188044) (lf 103365704188044)) (node (lf 131406606491847) (lf 17247649842) (lf 131406606491847) (lf 131406606491847)) (node (lf 68177774944340) (lf 1125990074983677978) (lf 68177774944340) (lf 68177774944340)) (lf 9150296712871999160344)) (node (node (lf 65425170161715) (lf 8855419053356566134862) (lf 65425170161715) (lf 65425170161715)) (node (lf 16577716439) (lf 1126030759531855982) (lf 16577716439) (lf 16577716439)) (node (lf 68177976049722) (lf 909817289648783396) (lf 68177976049722) (lf 68177976049722)) (lf 6862945487022662680606))) (node (node (node (lf 1302681) (lf 8855401018067335692328) (lf 1302681) (lf 1302681)) (node (lf 1548449) (lf 91262015512596) (lf 1548449) (lf 1548449)) (node (lf 17114587295) (lf 8781388847497343172622) (lf 17114587295) (lf 17114587295)) (node (lf 3522857) (lf 1098987168514752562) (lf 3522857) (lf 3522857))) (node (node (lf 125355869667493) (lf 8043708253324154880046) (lf 125355869667493) (lf 125355869667493)) (node (lf 129207314784459) (lf 882795695575695396) (lf 129207314784459) (lf 129207314784459)) (node (lf 7583932461) (lf 91264968343572) (lf 7583932461) (lf 7583932461)) (lf 3441023)) (node (node (lf 131403384938639) (lf 8855419042361449857082) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965201) (lf 1044942876494856260) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040563618382004) (lf 130849266090010) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 7600770212876601507868)) (node (node (lf 12416639157) (lf 9298140915524447191126) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 738667307118837772) (lf 14564368585) (lf 14564368585)) (node (lf 8389615677) (lf 891802891676336164) (lf 8389615677) (lf 8389615677)) (lf 9297942726354516951070)))) (node (node (node (node (lf 42334217707533) (lf 8043618172535514284062) (lf 42334217707533) (lf 42334217707533)) (node (lf 137451705696443) (lf 141300800765985) (lf 137451705696443) (lf 137451705696443)) (node (lf 104576584825608357357895706) (lf 909804095509250060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578824415) (lf 9224443983734231646244) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 31887850700827) (lf 9371765739143089799212) (lf 31887850700827) (lf 31887850700827)) (node (lf 116561924391109) (lf 90162369667098) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105561) (lf 7305793436785970806798) (lf 2105561) (lf 2105561)) (node (lf 3424585) (lf 9002902928456405270596) (lf 3424585) (lf 3424585))) (node (node (lf 101716168335525) (lf 7822320306140008218676) (lf 101716168335525) (lf 101716168335525)) (node (lf 990906280989769924) (lf 91262820859937) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773485231) (lf 909835981346619412) (lf 140203773485231) (lf 140203773485231)) (lf 9150296708473952649232)) (node (node (lf 16174686377) (lf 9298113886230101524552) (lf 16174686377) (lf 16174686377)) (node (lf 46734814781461) (lf 1157560357452955718) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144050661371822262) (lf 1044946171204288538) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 7822230220953321111580))) (node (node (node (lf 43433863553039) (lf 9150566932148176764958) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058205) (lf 141296640081932) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 738668406630416398) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 8781532975879558823974) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915343) (lf 8855364991469339918380) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259987013) (lf 141300532297754) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1125977980356149262) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 9224480030123436720196) (lf 3408225) (lf 3408225))) (node (node (lf 3020201997) (lf 7896134305132256542774) (lf 3020201997) (lf 3020201997)) (node (lf 114912858300615) (lf 1157559255793827878) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011731804368) (lf 1108019656671526932) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 8855419019271705673744)) (node (node (lf 93091568025198314593222676) (lf 8855419052257054507084) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254355) (lf 141303216980050) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554793) (lf 747687701452734500) (lf 136905775554793) (lf 136905775554793)) (lf 8043699236229295472668))) (node (node (node (lf 10035389090458612408332) (lf 7600959370658021179432) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12819226783) (lf 88520216166414) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 1044913185855062030) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 891820483057057842) (lf 3375389) (lf 3375389))) (node (node (lf 1319057) (lf 6863008546213539004462) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 141303753916442) (lf 14564270277) (lf 14564270277)) (node (lf 1117024664621449416) (lf 891802890870751252) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3473785) (lf 1099005860212703314) (lf 3473785) (lf 3473785))) (node (node (lf 3288719375) (lf 8855355991966666555450) (lf 3288719375) (lf 3288719375)) (node (lf 8781650092566125297862) (lf 141303619682354) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664576213) (lf 909818389160312858) (lf 139104664576213) (lf 139104664576213)) (lf 8043618169236979400728)) (node (node (lf 11437512784544570728486) (lf 9298239990318203011150) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973401673) (lf 1157562559563251828) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140443) (lf 1098968476816916516) (lf 140204713140443) (lf 140204713140443)) (lf 7379472335485979164702))) (node (node (node (lf 14429708441) (lf 9371927866530652176424) (lf 14429708441) (lf 14429708441)) (node (lf 2105529) (lf 141300398063636) (lf 2105529) (lf 2105529)) (node (lf 761945) (lf 747675606824828942) (lf 761945) (lf 761945)) (node (lf 3506485) (lf 1044946171204288562) (lf 3506485) (lf 3506485))) (node (node (lf 30239724216359) (lf 9371873826633658515502) (lf 30239724216359) (lf 30239724216359)) (node (lf 128657491869899) (lf 1157533966891794468) (lf 128657491869899) (lf 128657491869899)) (node (lf 7516815404) (lf 1107976775717404692) (lf 7516815404) (lf 7516815404)) (lf 5756068777307456864272)) (node (node (lf 1071961176731410574) (lf 9150666026733141884986) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448465) (lf 1071964472111644740) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 891820483057057818) (lf 2023543) (lf 2023543)) (lf 8855148809891132719132)) (node (node (lf 16711622825) (lf 9372026971011221946454) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 891789696731136012) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245789) (lf 9076689887159191650340) (lf 139105067245789) (lf 139105067245789)) (lf 7600869293167915466782))))))
set_option maxRecDepth 524288 in
private def p32918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ec07980ed09d11d6e32386768c8319044098733893e12641db46418c7a18ec3ad8fb10a9a18dc31e894f0c76254c3ad893b09820fac31c89550946126427a84f3113e24f44a18323003200ac01687330f4e19040f981ef10aa245c0768f9e928718dc31e894f0c72255431d89530eb624ec26084f3127a13d444f854d07d609fc13c84b71f1a006418b802b005a252439987a70a9219042ba81f31f662152409c6370c7a253c31d89530eb624ec260863912aa250c2a788131f6b0a8c7ac84b71791204e31b89430932128c31b863912aa18f44a7875b127613cc49e8323003218ec4a984c104fe09e427a889f005600b439987a7102607cc0f78855122e3ece07681c49f6312c426f4fab896e0a92320c6390c6e255411c84430c7a253c1bb819101ae18ec4a9862d050a1902409c6390c6e255411c84430c7a253c1bb819101ae18ec4a9862d050a153c1f386418b7a1b6436d863f0c82198432586c10162016c24480bf006e3e14409475b8c6e18f44a7863b12a63eac261885500161ccc006875b1f663ec47c686370c7a253c1bb863b12a60fbc06a80191f5f017c32586410cae02427d5c49f09323ed47d58faf07693ed631b863b1f66254a7d5c6370c76254c4a183e70c7225542a7862d0b7a1b7c32186730db61904325863d129e13cc49e84f5113e128c24c828304f23ec47d5832302b20a5c17080e11792046c2be80ed10a93eae00c802b0e66035c7d54fb383e607d442a800d0eb53ec60c7819110aa002c3994faf8c6e18f44a7863912aa0a54279893c9f5b06447d5c37700bd3ea620d8ba89f4f03540494fa58dd21b9a7d1c3ab0d8a1b627d0c63b0c7a13827cfc0e516193e7626f8bc89f37191c32e4949975a2f3c31b8499092210945dc841512913e665ac8215179d3e5e04d8f958ba62b8a7c9c6610c7e19540494f9197be08545af4f8f89320a1413c80b89f1b18dc31e894f0c722554141827909ea055444f4f8b84f209c42f082209f132e941978bd8938318f431d89c109e628127b8c63d0c7618dc7b885249f0f06f40754791827604d23c6c78d045e08ac3c8478d8f1a08dc3dc4f8584e212440664f838912185c7af86bc847f08fc7c0c0db01693df606d844b1ef93dfe2a484ae9efb11a42534f7b87ee0eda51cc37b08d23ddc7b684a705e60fdc15245458c7a0e1c2a24a37946e28e41434f798c7a15127bbc445088e0a927bac69104d53dce29885109ee312b42ce4f6d86f63db42534f619ec209aa7b7c5470b3d3db616883609ed713b42934f698a9616727b3c6470d913d9632086da9ec7122433086e90d7d0ea6219845507ba0e2c24483a90d7e1b1637486b08c8b191436284889ec31a3c7afc6f30de13d7670b84171c193d6e374867c95f32be457a82869eb312cc1514f5789ba172a518ca3314620a1a7aac199047a03b40a74f53852a0eca58dcb1b163a0a1a7a8c54b095d3d3e076823d038d3d3625d831e84b3096410e4f4b8c3a16927a4c6f30d0d186e317861a9e8f18c4221826b01661a447a2c6e90cc13d0e31a853b04d61b3c36886949e8318c431a84fc9e7f12e425746b38de61aca79ec6f30d4d3cee31e86390c6e279c28389de9e7318e444988f49e6f0a0c13884ed02f93c462518285050600ac0344f07864a0bc2481c63d0c763c1a2f0c5e109d618f431b89030a493bde19882f0920709c42f084eb0c7218dc13c89030bc23bdc1aa834d1e213cd615d82bf05422e22799c5490ae5252e31e863b098a131c4a54f07898a131c4fd4f0389d63bc631e86370a49178631c863704f209c478185e1120708742f448e7837203aa2f0cf030c7218dc2008f070bc212ac2f2820311ce2efc5c08f2f17a612e477848e784063bb22f0cf070bc212642008f0301fa18ec31b849f050609fc138817d095e15242a583b316c2078c5ab8b5b16be2d340b3839d11ce240c2c189009e0f17842008f0301fa0a0c1388b571e6605f42578b5b01fa18ec31b827f04e2152c5b081e302ce239c78383929e673c0c31c86370956179410184bb1de13cc618b82a49e5f0e741c84f2d814e0282791c3bb0725254629b84c891bf15440d445e1893212442138f230a92152c2f0895115922f0446f80051729237e5e181d9177e03f4138827f03c60a0c796834f030229840b6821311bd3cb65e181d901fa09c413f81e3056a3cb42d482d917713cb631e863b0c6e254c4a58505128125464a88adb17ba3c961098f0e92a33c9407e827104fe078c4a84f2b82ce04d24a8c40112a13ca61ce829292a318ec31c81a712a20e42473c63b0c6e059c47388e31e4f16041c94f2583b22f74200839107422a6a791cf031e4318e431b827904e23c7e10e85e49e3b06e408a80e89e372f741ce8b889e3300145c64f1797aa0cbc5cf49518aa615544a84f1586120bba789c0a700e93c46000800514b53c3e0ec81aa9e1b06e40d44f0b837606a2784c30105dd3c1e2c28f058b0e244a77cc58513c9224e31e86391df2224a781c6390c6e12b42778ef51dee179a780c30505dd3bfe10981aa9dfb01840274efb852a0c7a77cc63d0c7213dc27c890e9def126424884269127224c279888e9deb09e4138821c9de7029c0124ef19dda04dc777c141161d3bb60b381389dd7059c5e34ee9977e059c59a4ee786e6063c262853a9dcb128c24f82b105c9) (ReplayFast.packedGroup 6 0x284c11c84430c5a22f42a685fd0b9a18e431b863d14261264248827904e2087c4c185d31fb5030e31b863d0c72284c02b863f0c76284411c867d01c2030c496865509d203b44338a8e8cab18e431b863d1426015c31f844301a6198405980c5828a235a061c55103de06fa02bc6370c7a034c31d8a110caa015c3b1808f87de07d404840578db2148431b863b0c7a284431680c313fe0f840478745018a001c004888309ce07cc5208a8f0b76029c02b408f8c6e18ec31e8a11018627fc04781f30cd6220a047c6370c7a023c49680c313fe1b6413f86370c7618f450883e10c5a09e44f081c90a9a16e2335c6370c7618f450883e10d7e18e4509844301a618b400689a906ea122422f80771091030e31b863d0d2218e4509823901a618ec508862d00fe0204424864103d2093c13586370c7a023c496866b01a6148431d8a1109460a141418a091e221d140038069018a139c01b8a8f1482029c0614f118a4218f431b818d0316220c7aa88d6941318f431b8009001a1d140c68882811f19ac32a86370c7a034c290863b1422128c1428283011e1d8c504847907c227fc03f80811092190412780c9006e01a43a286370c7a18ec5088a0907d626a41f089ff0caa023c3b181ef0d2218e4509823901a618b403f808110921904127826b031a003444140c5800e002443340578d7e19ac31c86370c7a284c22180d30a4218ec508862d09460a1414185850c8201f4424845f0912031401b805700d21d124f0c6370c7618f44f08a10941318dc31d863d142207bc31c8a130aa218b436c85b90caa023c3b189e180f601e44ff85850c81023e0f780d307de01ac04745218c7218dc31e8a130c76284400c88df0ec603541f781f50a4224b47e48f928d030354221806b016519ce04c8f948ac71b4433945219fbe3f7446f827f04f2003c45e8061038a12dc7ee86370c7a03dc0138f110fa203cc7d585630c7218dc31e8a130472110c34088491f1618ec50888df0ec60fbc00c862d093212441418271021612bc0bf84ed09d6148421289e11f8e28227efcfdd0c6e18f431d8a1111be1d8c0fa83ef003218e4509849f093209fc13c800f117a071425c80f7004e1f4422182391f3e01b41da89ee9f3f03547cf4fdd9f1609fc13c812103893dbe31d86371edd1a4e13580910d26195e36e86568d03020c34086409f271f44221806b1f2602ca3d1c69304d51a0631b863b0c7a28443408585010a27fa340cf8b01fa18dc31d863d1422237c3b181f507de18e4509862d09320a1413c82710f4602d42a687d10b72110c11c86d70db2192431f86810dce077c2fe82450b9a08844c14f8b8c7a18dc31d8a111fba212404180850c8227fc2d1858515be2d045b085e11f162f8c10b89829fbb18dc31e88df0ec618ec50881f507de03547ee863f0caa02427eec6390c6e18f4509827909320a1405a87d10472110c46f87630f46153406a80190c5a124433086e7016217f404c85cd1fb710a45044fd9924a03ca3d1c6390c6e18f4509863b1422127c24c828504fe09e40e483b7016a24b44f787a30aa22a5a7ebc27f04f2071a7eac4b309bd3f4e1ad852a9fa30354049805f1f9f195c36e864a91bf18f431b8639142618ec508862d00ee3f2403d807910921f444ff86410b460f842c281e9049e2b7c5b0809711be260c2dc8f8b0d0b1b8c0ef86470d093f360b58b3c9f971bcc3404fc989320a1413c80b49f8f034c04c845b1ec73d8c0584fc58d8e196a7e1c2bf17120f145ba4fc19f7a3efc15f8eeb9dd62cda7dfcb2d02ce2e627decb8102ce2ca27ddc63d0c6e05dc2934fb9972e2eb41978bc69f6f07842cf40b3847202ca4f0c63d0c6e0dc41b389e092c707bc2de48678c7a18dc43384c112c5219e31e863710ce26a27d9cfb10d79190e321864c9f631bcc3344f9f8126245c0594f9d83a2163a7c6c2170355273631d86370a8e16744e4c3bb071d26e631d863707b2167249dc2ab0521249631e86390c6e249449d8a12932710541c94963898e220a4a9c4b901f1253e5c483051765219e2618866927713dc46e49258c7a18dc27984f911ad21b617082a08ec318f431d812509c11cee323865081e703cc42a89b881e718dc31c89cf0c7a27244a787610e7618ec31e80f309c218ec31b89cd0c7a272439d886d098624945ac863704f209c45e7821f042a258a492c63b0c6e273431e89c90e7621b426189250ec224ec07984af09d62f1c3c8815b02ce042c59b49258ec222f613f827903911f0610181368ec318ec31b89cd0c7a272439d886d098618e44e7892501f2154425c84b517911cee31b863b139a18e44e7863d13921cec4c984c109ea22f407680ef124a0a842a88f9d0c7618e424f8499076a15da39dc6370c72273c31e89c912a618dc006876100161cec31d89cd0c72273c2a8863709320a1413c8f8d00d602d43e04f8d8c7618dc4e683ef03de18e44e7823301ae038404981bf1eb619524dcc6370c7a272431c894f139d254e49280ed129f13d445e49498dbe16f24a1c4b50c7a18ec09184e0927b04b4270493b977218dc54785631f5626e41cf8b78922f19843748654913f190c3674855850609e40a848138c7a18ec270800d09bd1e9e31e863b17922c5c09684e68d4316f416686df0afb1b4435045778afa12ac2bb47a380de01b43d144e98c7a)) (q (ReplayFast.packedGroup 6 0x240158029003222243b288dd0faa07cc11a8f9f00da204a047c3a5031e015c31c86370c5a0a14251849f09220a0c53182e5172e2554047853b06ee0dac1b8874713ce273c034831706c1023e1d2807d1792063c31c86370c76285413f82790d9e1b54368869b0cee023c3b2800d111207cc08d80e10cbb2a3c0e781bd125d023e32c8a210c7218dc31d808f1429063e02b86390c6e063c0c8888900161d1a1d2c07d0c7218dc31d8a1500ae18b44d7837307d60e943b2865d1792298c5cb8a8f12920b3435186c70da6255429d8ee703222224003874692ab18e431b84a30922140c19c836513cd252603e86390c6e127c24c8289074e204a32ec6370c720e943b2863b142a26bc1f5805706e601f431e862d04fe09e42738125025a001c0e78747125e06440f781810a0614ec26f86cf09661b4448a89488303128c248828304e206021d2c6390c6e18ec50a89af07d6015c1b9863d0c5a03540fa80910cb61974363869b0dc21a942de82cd05120e94273812d122b01f431c86370c76285424f849904fe09e40e783b9125e154c4f943a58c7218dc31d8a150c5a07d44d783eb01aa024432d86c70dc216ec02b83730cba1a6c35282cb0d920e942448915078e21340428a02922b298c05f8ace874b015c31c8637135e0dcc31d8a1507d603540fa80910cba1a6c35282cd051218b432d86c70dc216f403e849f09320e94409c3b913e506061b281810c7218dc4f38057122a142431c863713ce18f448a852b007e299236dc6d30d431b1c32745b783220ddc02d407d80fa12fc4c1854d0c7218dc31d8a150c7a18b4142849904f216dc4aa80b90faa204c3b281f507de16f436d86dd0c9624b406980570c7218dc14182790e8e003c0c88377025a1a82409c07d1306204a4aac07d130618e431b895510261d924aac01900fa12fc2a686390c6e18ec50a80570c5a03540fa83ef0b7a1b6c36e864b12aa3eb43a349558c7601f42db89830c7a24b600584e0810318ec04046a180be006c0ac88dc8cd318dc31c8765050a127c24c8279016a1f5403683b513e516de31d807d1306020631e84de80fb09e424c8285016a01f431b86390faa034c31d8a1500ae128c24f808103ea0fbc2db84c1098626bc44482e500160cec3a3801903220ddc7d745b78c7218dc31d8a1501020fbc0fa89e10fa916d61878323139d020603e86390c6e18ec50a80570eca16d40068889098602022dac6370c7201f431d8a1500ae26bc26080818c7218dc24f8499076a24b44f9407d8c6e18e43ea80d30a9a18ec50a80570c5a0a242db89af06e613041f58a8f17721a84166826304d207a40f981f50d3a1a8c34f895511121d9437986c70dba001c33486e10c961d1c040807d0b6a017c501884d014e0f0c06345b78c6e18e43ea86390c6e18ec50a85b7135307cc0fa8889001a1d922dbc2d50a9a18e431b863b142a015c31685b70eca0fbc4ff84c31112002c3a3819106ee28242dc8a2d139e0a544f9806d151626a45414a2d81a600747d74a0980ae0ddc0c886390c6e18ec50a83ef01a61b6c37086dd0d8e192c32d805f0126007403689cf052a27ca4ffc6390c6e18ec50a85b70eca0fbc4f0c0d30a9a18b42de86e10d8e196c04845b785aa034c4c1854d0c7218dc31d8a1500ae18b4004800d0e8e22240c8837709862ee45cb89a9179616dc2a386db0ae61b7414a864b139e007402f49a98c7218dc24f84910afe0f141ed8a028d430dcc26083eb0d41262631c863700ae13dc4e74983897212dc31c863b093e126413f8279076a07142bb492d951e2de41cf8bb89217151c46fc4b1095d235e0a08b0c9107015c31c863709ea006c3ea485b8a8e27341ca85728ccb1b1c33247d18a8e12ba3e7c2d500290cee77a833a8f3712dc25746b18d621f3c3dd809d0f091ac63588827013225f2372c2d5054119ce5208acf014e2a3a19dc49909220cec214849904f218e431b84a3050615242f284ef09d10cee19d86390c6e15242f3433b893209e414280b70c6e128c14187d10ec625f419d80691f0a1ce44138099145a006c0aa8672867718dc3b1897d093209e414280b70fa20cec57186e51586105456446e58c7618e42518499069e0be417f84a9095a0ad42b98649852a0c8a19dc0370c6e18e44c48239088625f42a682a700ae18b43cd8bc50bfa105c20786e5176a19241a786a712d60dac19d479b883228fc0538a8a8ec71d8c10c879a8fa318e431b87d50f9e1eec2e987630f37084c5b1466f813a2b8a323c6470cdd1d8e5718215155d19ce31c863711ba1fa4468867311511d1616a80128dcf015c31d8637130e130c42d46b18136025c421467d8c6e19f43cd4691843204da33ec6390c6e24544858f9711e119ae04d8ae28c7f2cdc5e581d916b1148616a82a2818b0b54008405784f2148424c82850c6e18f402b80b90fa1030e13c827109de088a02bc0570a4218f431b828304fe09e4138815911ae030c0a08a30818718dc31e852104f20a0c02b81590189015e06180570c7e1ac431c86370c7a284c22185210c7628442518499050609e4335832305120a5425d89ef0a9e0f9c1d6806d0ec600340aa80f68cd703cc290828304f205544924661860a28da32ac4bb054513a60aa83211fb1030e31b863d018613a4496806b11be1d8a274c0570c7e1b9c31c86370c7a) (ReplayFast.packedGroup 6 0x25d42e78972929318242ec494589e603ca367cbb30c123f6232ec499092210ac31e8639175e1b3c3ea865c927f0aec08884e6926f2b3c5d6893588360bc2467c6390c6e233c4b8492f88320e4a43dc63d0c76269450284c710f5245642885a291f7279447d850713b9242649f858313a5241e31e863b13f6160c4a248778c7a21da482c15b027123fe5d68fb905e123de19288b582b614aa443c63d0c7618e445a487790ee240c4d048678c7618dc02b8867110e13144d648e18a0e04e2429c7330c7a18dc4b3850712d521460e881aa909f18f431d884f129624d42618936909f18f431d885110a61304427487191da1744487486f8b9e0bc242fc86f10e2130442f48878c7618dc43388868c9b18ec31b864d11ee160c2c088e091ef18dc31d864d0c82161448348dd97aa059c5a04879898221e2467c9f70ba227e245ec5870bb122d65078881098e269a458c5d50ba60022450c88d13b617444ec488f843204e2446c6390c6e25944b585cf12d122261828ab6910700145a2466f911e141444646698a0a2422142c16502690116141803704e205fc1738499092209e4111842b0cd20114474896502d61b3a022c2e7093212442158285006e3e1419b86cf103e0114475466985ce1264248842b050a00dc7c286390c6e1a940b583370cd223fc47e88f70ba219ba436c4f512c120de18082ec90633c645974813857e0a3a3f7c14514851f561848a428f4f22842ea88b48f3322942e888ce8ecb0c24524466b8cd61cce285850900ad19ae31e867d0a0a23b43cc85d50cd51b3e56a841b17b11a9656a821917b11a8e0908b3c8cef00045974673807a00fc3f846698c7a18dc41b88310a0e1fba32ec9c3137e13d445a465b81e618f431c86519362193e28288b109ea26ca049c0d300da07c4049455f8abe15b4257464d91c63c1448245b58702111c253453b8c6a14ea274c63903fa15a42e3419b83360552241c4b310d912060688367008a0e962448fb30191063e31983e7091102d6069822d013602ba040c1b9037a340a032c065024e004a004c6390c6e0a1424c8279001202d43ea407d8a961792004c00900fa18e431b849f093209fc13c83b913e6020403883a48303128c24c828304f213a2047c2e109bd020603e86390c6e18ec50a827f04f22a5c04789f30aa60e92004c00905c2002425980808013002401b807d0c7218dc31d8a1500ae09fc13c808f13e60f9c0c084c1098626bc444800b001a063c3a3876501ae0ddc02e81f50c9a1b4432c809300de0e960e4892e830318dc31c808f13e618ec50a807d1792154c45e892e811f01f439940698c7a18ec1698fd4801300240c082d90302023c004807d0c7218dc31d8a1500ae127c24c827f04f2073c1d2892f0986222416a800d00d20ee43b2806f13e5060604786390c6e18ec50a8057135e13040c083a580fa2f2458686390c6e09fc13c865c8303015c31c8637135e0dcc31d8a1507d6002415384c105961a8c36386e1011e01f431e862d04fe09e426f84b3039e24544b1892e817307cc08d408f81c2002403e86390c6e18ec50a8057093e12640478747017226bc26087a703020edc32a40b980fa18e431b863b142a015c16a82d90016060444484c31791023e004807d0c7218dc31d8a1500ae0a1424f849904f2023c05c87d5074a0b5416c83b9030227cc5e48a97148a01c4261801b125e222407688dc874b18e431b827909320a1404780b90faa015c02a863b142a26bc00984c1025a19ca047c05706ee064406b8009054e18e431b863b142a006402f86510d361a9404789af09820fac165408f801201f431c86370c76285402b849f09320b5416c83b913e6023c0c08bc9098622240068668830318e431b807d093e12641dc89f3011e0e844a48b74811f2a5c53f839d151500a618b8030801318e431b863b142a015c00484c1098626bc444818f001a002c3b2874701aa07d41f783771f5e18dc31c80570c76285400484c1135e130c444800b0e8e00343b284a3093e12fc1728285093209e400c8029011e02e43ea801b00d62374076892e811f006431c86370c76285403e8f8f0faa220c00e88dd139e03b414a892f13e6154c54b40298032015c31b86390c76285400484c1135e130c444800d0eca00a4034c07d0c7218dc13f8279152e073c53a892f037229ea014c07d0c7218dc142849904fe09e405c81cf0faa01ac49740098c7218dc31d8a15074a26a41d2818f011e0b8424086370c7200243a380d700521b1c327805d00be060436a869b0cee1b3c36886df0c762854316806911120034096876507de24542de41818032015c31c86370c5a128c24c853b12aa16d45b54069803218e431b84a309320a0c13c811b01c20c8c0ac89cf003e2372014c6370c7200243a383a5011e0b84240818f0c76285402b862d0cea1b4c29d8503030203f40928889004f07cc08c4009874a023c170818f00fa18e431b863b142a0a14251828300d2002c004801911121d940f980d507de00a440989f31312237401387d500da120c04982310cb624bc3638fd70cea038408d481380fa08d624f8499077100a631c86370c7628541f7801900fa127c24c802b005223743ea82351026120e036843f1f3d120603e86390c6e18ec50a8057050a128c24f84990506120c240837706e21d1c4e780690016))) (q (q (ReplayFast.packedGroup 6 0x1b747178b1f01d609340f286f2920f181c2c446f38452086c7a48a9b022e039a346c3c5077e0f0c71483bb0d191ba60a08043026a04dc0ad82030dd21a7471846f189d62adc29684011e0d1ba61e28e2907860efc1dd8141026a04dc1238f410d1b03ac2e68229163e0ae419282f105da105c201830304361a3424446dd882e0e4a368c58f0726181c20085ec8087010c0a08137034603aa021c14105ce010c09a46c98802057a335c4010cd51b1e0698f4681270fa404946c3920e015a059c0d301651a6e31d8f568b7b18cc2de45bb8c6616ea058c0d3016102be06980ae8c2f18bc30b46198c5e1862309c62f0c251856317861480b3035c02c45b98c6616e202fc0d700bd016e06b805a8123035404845fd8c6217f2346c69b0d1919ee34d867a8ccf1a6c33346b78d8e1ada355c6c70d5519b6363866c8d531b44354469f8dba1a7a35cc6e90d711a26374868889131b2424446c18d86122235fc6c109111af635f84888d2f1af4244426b8d2e09aa34ac69504d5031e06880c680bb035c02e40c981a203222dbc0d70b6d02d621c80b48d3307ec7a746798e663cea05bc0db016d150e31e85428a8318f42a0453f8c7a14fa338c6351dcd181631c86048b9718ec2e5462b8c6e18aa2e4c63b0b91171e31d85c68b8b18ec2e240cd81b20332314c6370c51189e31b86268c4b18dc31246038c72180a11fc44b047d0eb629482b30a5e0aec26441af8dba19c20afc5ef0bd5010e0d582050416084c0d381af037206dc02181ab04263592021c20302b60504275869d07760f0c1e283bf0cf2010c2008403156e18dc303861f0b1618cc1d6815f0d321abe27f82ed0d4f14bc19285288d330c0c53b868f84d612247b38698875b13ac6468a511906152415b85eb057217bc2ff8f6d0a020c14640404385e2010c1d6467994fe35720c7cdc91b8e36fc0c7843b0271063e5728ae70d4e075c0e98a4d027a050c135868f0d321bcc34d86f10cf21b240b786af071e0e4c219840b0c3216240c7832b06060bb2526c43b026d1abe5728ae707760f0c1e283bf0b0a370c15c82b7064a0aec178895108061222353c1ab0877084c6a14101820210ec73f8a3f1bad10ee0ec86af149a07647038e031c0a3c3c1018213000a00043538c7108760e4a357c6af02ca056c0ec8e071c0631c47878203026210ec34ec58f0726181c2008ab688770eec1e28a7f1be90406080843b1d0e28fc6ec443b94f610ec343c141026910ee6ed8ddd15d62bbc09a8139027a050c34e81db03aa09ac34786990de61a6c34386c90436105c1c9839105de0f0c1df843b0606122234ec139040604d400280010d3a105c3534a7b8d5e29ea782c0ff01cd1abe0a086ae94f705946ee8c6b14f60e4c20b8d449df3181c200840b0bda186410186f1026e1bcc0a18a9b8d1e09aa53dc3bb078a29fc6ea4a4d820a04d407181a6945f09ac34d8698820329d453d81011e1e084c6a6410183b229d478782030426040400280010d3a3544353c40109d62a6c2c7858d0c0e16a42f685491aa51a760a2813b07260e4417782f107860efc1808303060e0c1427b833d0d521a9c36886f30d861a7416484c9031e28bc5268ad580c200ca080cf0f0426080c0ec8a751aa204d40b2815b09d604042008ab70c0e163c1e28a9a956f13ac2f485ef09fa2abe297852695370eec1c58a9b18de0adc15d82d5052231b254dca7f1a9104060b2839305de0bc41e183c5077e0d9c1828325067a1a9c379869d02b6040416484cd151f14bc2944a83800a04140008df9022231d43a2c0610e8929fe1ad82b894f729d478782131a9d29d60a081350d5f040407343ad85de0e4c17883ad06ce0f0c1e2833d1e7a1aba1d6c2ef07260e441838305077e0eb251fc115145b050407348bd835622f41c94a0980c2012a502c41505e1242648487330c9927864f08b3c8d971b2c501c6f30cf128061828b6a925b24b426f49e78c7618dc2cf81d113cd27fe0018a5c93f3105c17849f788020bc2484c6410c7618dc48449f38c1214c402b49e783562286458839280fb18e431b807c911b223445888a092cf015c31e863912cd27962f88bc8914318e431b88a092cf259c2e889de93c32d6c0ec8bd493b72e645cf8b97174a2754304805693b3155450048678372039214cc4a3093e0a64172484f909e219a4a0c4a3093e0a5c17246418c7618dc4a08ef90c8125062c08587128127562988b9893a716a42c649978be2155a42fc63d10be265c26384c31329265e31e863b13ba13144cb484f90c6161c42749cf80f600424e1c587035526be03c800e921324244ea49ad90f22f5242fc63d0c76217a481cba512062f8a43bc8771681268e5cb8bcb078a2ee24c4c9a313122e624d4c1651f9921de59683c51669218e31d887710c526960a0813693470cdc19c8b8c92070f145e2487997320f145df48778c7621dc481887893130cc45d74983836e03aa431c8771346130c431497592ea3ea4564497588321054561487f8c7618dc02b8a0d098621fa4b9c499092210aa4a3c27104fe078c5ec8b3d17aa2d6c5d781d9177e190431d84151e4e251a4b5c63d0c72015c50385d112ed258e4b1849f09320edc31e86390a62015c30485cf15362f0c5ee83a113d9258e5718bc5082e2ed24aac4010725252e2f885d6919f18e431b88cf1162) (ReplayFast.packedGroup 6 0xbb420b8fef860a361a5e8caa71e8204d409b84ff0a02056c1238537045e042c08884cf0b5216bc2d88bd10d1d2b465688fef1ffb0bb4192847d85aa0ad219acaa7026a04dc0ad810f03a216342d383350a0208bc23e4fef86023fc47244ad187760efc15b82b905760c94176838b1e8204d409b815b048e042c08884cf099a16c429c82f1082e2b447f382051aed0e2e25d813b1fde044407b432b823e0b0c275838b0dba284c0ad8177026a0cac7fd85a90d1a365c0018c629ff716347ec8ad783a20444086432b89d6284c0ad8139026a050c09e81770dba12047ce86330b5216bc2d88ad718c63fec6c4830505de0bb4205840306561a3c1058d789ff72b5c0a1813d027612ec07b81111af23fbc10582ef05da09ac2058403065619127f7c30109ee0a8415d84cc87170f147f784810dd23fec177841707160a4c6bf4ffb860a3a7c6bf841707220e8468946e9878a13ac25d8ff70b523fe417782ed07160c942ad86e9151d3fe625d83011c920a841ca82bb031d3fde6cb8ef91ced3fd62d4855a9fdf0eec24082b705720aec19282f105da105c1c58305031e0b546c4411f823e3fbc76983c51fe93fbe08f8fef1feb1b746d74fef87760ae419282f1082e36ba7f4c1210219047e16184eb023e3fa47fa8a130dba05dc7f78d929feb0f147394ff3860a3ca27f8c395071d3fa6161811f09d63fa41e286dd142605dc7f7c00318bd3fa66c98a1109763be27f1c12101ed284674d8d930c030c1420b82ee8b8b152427585ed0bd618843008286823f047c7f1832505720eec7f2411f9fd2120408e83bb056e0ae42a2832505da3fc42bf84f71fde07442c28587021e0434291811f0b8a28427f8cf951fdf0c944fc8fed9b62333c7f5c1bb034d3fa636e84811b623e5c6674fe785da0bc4183830308161a3a7f2c6dd1ae93f8e17886d9882e35d20b8c6d91f4a17f208ec171023a042a7f0c4bb063a0a927efc1ad01e93f760ad8fdb8242042a357c305073a0a32161c2c31f8e1abc6fd83c50da11abe7e386af0da31b746a846af87760ae419282f1089f105c6a84335871e069c1ca81ad0af10b0e7ed8fc709d6113c36e83350d5e04f40a18a1302b605dc09c86d103a2091408681111fb216a42d785b11aa631446a4879b1dee18cc20584031fba0c147ef84cd057e0b0c57d868e9fbf13041474fdd9bca2bcc636868f06620b041574fd98b12132c303852f09ee2a8e53b85248da3080c2c7858d049616a41c9840b0da1284e087810b03a2163c303852d0a4e0df44f746af889e3f6219acfdb089e1b747e384eb0d5e04f40a18a1302b605dc09c820318a22a7c5518f9d0b5216bc2d88d530a921e6c6a3830505da0bbc19a832b0802100c2f6868f0c0e09142c74f9d8b1a07440868111099e132c15d84f71eb729dc15a447d8b1e1634317824b0b62086c7a4868915361bd423e86188da317342c7858d0da218bc30c85b10a921bf45888a2e9427043c08581d10b1e181c2968527068a27be0cf8f788d5f04dc09a820302b63e72227cfc7078a113c357815b027235241098dd48d5f3f1c1e2844f0d5e050c09e8afb15fa13ac087810b03a204446ea8aaf034e06ac2d485b1041637f47ba879b1eb637940df8925860a0e7c14946af89d604d40ad810f021607440888aaf0b5237f43cd8de5060a1aba227c3bb1f8e13ac15b82b905760c941a2835705e20bb420b838b060a3f7409d84f709f2132426685a90b020444492810b0a46146c4f78a1307ee113c2af8b13094d3f762758137026a080c0ad810f0de20744303858b0b52354c3cd8d469f3b1bc408786071f392abe2c584cb0c0e2aba7edcfc71a9e105c36e82f107760f1419282b91bf13f6609b81350406056c34e8fcd83a2043a084c30505260e2c17740e583a2068c084811101c93f1e0a08f3e9f6704440734faf8dba38c617883bb1c613eb620085ea9f5705dc0854fa985760a3a353c13505da13fc0ad86a69f3f06dc0d34f9787420e3a7cac1d11f27043c7c7c15b02693e2e0e88f8582723db60ad810e9ecf0aec7abc32505692a3e09a84ff02b62a3a7aac39f071d3d3e0dc81a69e8f0c141764f3f81ce04d479dc1111e4f056c085479b8a921e6a77cc213167706a409b86e9835a155e09d80fa890313ac34640438dd2010c24085571aca105c177839106020c141ca8e491c7d155e2ab86dd1ab125461ce838e8aaf0f142ab82ef082e3c9c6ae4557878a0c147938d5d1c6e105c25d85568903254459d8d65082e084c36e82ef05e2028c09c83bf078612024a8cf3b0dba0e3c1c9840b08062542555c5cd0b1a16240eb81d31df12a9e29c813d09fd25461ca8aab154e13ac2e6868d1ace16a41cc839d0b1a16246ad81d70caa186415d86fb12a2191279dc3c5077e0f0c7938b2b9aba2cac20b821305de0bc4051813909030c1c12984809e4f0eec275868d056e0ae415d832505e20bb420b838b031e359a788c6450df53c1e15d82b49dcf080c3684e4989760a92718c32505712bbe182829295d7051418485008aaf0bbc1c88301060a0e541528e36831f16a42ab84f30991010e02185cd031d29ee15c8a77864a0bb2374c6e90dba358a528c2af05da0aec379c30105411ba61dd83c51c920ae419289f91ac51a362a48f3e849b0c141474043808617340a086e9026a04dc7a0824d0d1a)) (q (ReplayFast.packedGroup 6 0x2a7c178502d87760ae419282ed02120eec15b82bb05720c94811861f205a13dc178850d082e16042648d4ea05b0eec15b82bb05720c9409a82f102b6105c0858d4f162b04445474b119c322c4458a8e4aa047408c084900d058532961708ca4a047042430f82c315ce12cc1e28d49053b105c177841706020a72782c8e705d932961ca8f58985704940854b3989d61e6a54fc4010bce17bc27e4a8f8a62133246fc54911bd187e7e38108889f187c1b042c9882e0e4214ec2a503d70e541c84109951e0b240f581090b9a0a74227816716721b7417782ed026a04e4200813d0286080c2f486350a0a163c0ec81db03aa086c7a48a9f15352ce61dd8a7b206d2a3e0f5829d059204242278dc9060a2bcc57b83bb078a0efc1e18de51c9640d46f5444f9bda0c1422782ee8da30aec146410983d6050409a813704061b441778501080217bc2f386071e0a07ac36882ed02820c9409a816705920a741dd83c502120ae474e46d1828207ac09a816702ca056c164829d06120c146158ca500c2013c19282f1082e361a0f5c2c903d63704182903e83d70b2414e814103d604d428483050da238dc19783c50dba2a3a368c3050da22b9636e8d5a8da3412c1dd83bf20460ae20f5c14100862ce471f84bf060a269409a824701d6039c14784ff045207ac0c183731e851b2e1dd8a7a85930a741648ae50d961b448168dc9206f0bb4197903aa05b1b441e2902d207540be298850f05de04e427d86070802080c2f785e6a05b0f1457e8afb07860efc14483011c96120c6fc4ed3859e0ad2368c6d102ce1b7409c82031b920bb41778325080217a42988d4f1c9b0b4c15a45e989f6143c2f786070bcf17a425685e69b93059c09a84f7205e1442541c5870a1d1b461dd8167026a04f40a281430d120f0c1df86d10c6a14c429984f7181a2c2c1778a83080640da368c3bb0a220c9416a82b28d972b9436580051bf51b2e36586d115cb37248068ae49b9305046e4813502ce0f14726848306020bbc20b8d949c9b050409a8167147e3b4a6e4cae515cf12cc16982b5064a2cac1764ae5828204d40b3901e8d970b9c2e683bb0d1204021f2c16b02690b2614e86cb0592370c1e2902c85930a743658dcb20820a9c14482c91c9a3722164c29d1b96412c5738ae50a623cf41f284411c9604f40a182ed05de0ca420182c8a097102c19982f087cb16bc26483e5071d41061538ae715ca0a241dd83bf07861a246e4903f1c9714c42208f3d027a050c725503f85de105c6a14e4b860e392a79ec1690c22143a220c531026e04d427e84ff048e0584220822f1c970c0c164c68f0d8216c42be82c909910d161e283bf07860d12595c3010dc91b2e59581411e7a04dc09a8247207e12fc25986cb0a122c7e18086f3963e0e3a365ce4b07261bcc17684ff00060c9c0c3853b0d9605ba379c6f305d20aec157503f828204d4021850900861b74180838f072a0a7c15d8d5d20430cbc1574f3d96563cf4726c4b305a60ad41928e4c9e7b050409a80431e7a1426176850909fd3cf618082d51fe20a7a595c3c3077e0f1480e8345965638a214ed021053a0d148208f3d0dba000481f9049800a352281fd03f208f0b6415a50419e7a0f141dd800120823794182903aa08b19b413550439e8e0c9477e5041857240fe192835b1e8e31b21a2d021053a0d1479e80051baa07646ea81ab149f084c6a443459e7a0b4c0348689056a11bc1a2835b0002293c814503d878a40ee17784171a9140e60008c6ea06f076c0ea868e9e7b050409b813504063cf40ad86f10c0e3c16782858e9e7b13ac0a086a706060c1c09a81651e82140c1dd83c5077e0f0c08490311e7a40d616c82b69e7b2d9434b8f3d067a40ce17884171afd40c627581410d4e239e18084828d530cf435486c08d130b4c15b429da042239c344829d205b1b746a1500d85c23fc47ac429d89d6050414e86dd20622a3e7a38d5a853b40b40a084eb096639341928a8f06020ba4806829ca05b050427582bb05c240b4818c325151e40be1748392a05b0abc7a38e36a0570c0458fc39505491a2647390210d122c7c15a83251e8e370458f82b5064a12cc7264b1f85760b4c1268dc08d13050436e8137026a3d04101815b0de2181c2c7858903d2091c2e680eb01ce08a40d1818304362c7c344502989663d6415083f1089a129a726c2ed0d9b0c047f8829c8d131a247ba46718ce217f47d286cc91cf408427583c5077e0f0c8148dc30282042471b90270a9238a44738e4ca0530eec15b82b905a6408e192902302820bc41768109026e04d47a080eb01ce100c1818b230452091c0c181eb0d1d409e25984aea04b105c6ad50239e8e3702810c5030086140c80fc2e70b9a040280ec3bb20370b5415b5019828203aa76aced510263aea80bc5ef09f540562c685890c5e09447888618a0270c241828c2b1d3a0e4c17482af0576000c6528121202301840094bd1878a042474e43358586047c1958ad1097640246ca83c514a20cb480782ef08062f446ca83c50669403e18082e91c9240361ca838c97a312ec80784ff17a21304262900c866b17342a484bb066a403e09d8fe2a01b133c15d900b9fe21952804c41705de0e4418083951c912b4656890079ffe1b746c39005860a400e176832520030ad415d824c9fff0eec15c832505e2) (q (ReplayFast.packedGroup 6 0x12ec7ac830105423d6c294835b196e3fe465d43c980c6120427583c90ce20c147a38325056a0ae4294852d05760eec2978607051a162450984fb0a9e396a1e4c063090213ac15385cd09763d64180830706060a847ad85290a4e0c9430382f1203e043c50981d108aa162c31983e107921ad435986b90d2e107477c8b52a03f396c7fc8e568ce338ec75786711d65317e80f8c5f15a3018c568811ea03f0cac62fcc5f00853fee176838f064a3f561dd82b298bf05940ad8c5f18c6401a717cd871ffe1b72631c0631c5e3ff262fc0630902317c03f8fd5060a3d1c19282b505de0aec20b828d073a318a03fc4eb06b60ad415c85290a8a067c0d0800f00fe01427eacc571f5f105c7d74f9d87760ae262fc063090213ac7ac84bb06020a847ad852906b6402462f4f5b897615140cf819d01ed317e62f8ff918c53d6625d82ed0d4e0c9409d82b50a5203dc0cf85449e0b13ac0b2818f0d4e2fa40988f0e9c5f12ec5954953a0123572095c12b038307044a94df988020e4261bc3a715dd008e0a28022966312d409682d909c52c7e6ad8d67073a0a34583c38f05760eec15b4b0385da13dc28846f3860a0a9c2988a8f09960aec1f582b51c960c94307850c8cf70c94285858785720eec2c741098b5e3c1c2644063963e018c084867b1bee0cbc7a38de91e0a383c298850d1a9a376467182131e1606ac7098587096e294233dcb1f02122cc40318b1f02120a9c5818b07051219ec5738e0f0a6240bc288832506660ad472582bb0b5e132233dc28900c62c7c084867b1b8e0a9c5818b0702b6042c087811103a230dc1dd858d0b1e142c30782ed15ce1bcc7074c378d120adc7078bbb85762a3a33dcb1f021219ec598d0051bd119ee58f810900c6059c09a814518160004639813b05aa018433d8032956f2adc6b14b1f80c6050409a8167026e04247e383a896230e545774aeb85c23d6211dc5ed0bc608ec3024aaf84821812473c1f90b8d018e03181091f8e38444738de91e8e0c940c78c0b200237dc1988c7302ee3bf253dc2bf0499239e27581090f36384c4738e0f15ce37dc7828325066231cc0bb810f147f020c02948e78b52187c0ad8177026a31cc7fd83bb0de2000c6fb46f185720adc19282bb05da13dc26446cd8dca0b5433dc3011eb519c62d4861f8216043c08881d1155d0f1e0e881a6822700c40c9824302a104061098f0a80c7044c080806302120f060028df6831f13ac0a283090d4d0406802811300c604246f482e70b9a063c1768325056a0b4c080418f8602407c25982d30541044e03181091b8d018e2e6814100c60c14177850109fe0a3c14980eb01ce10cc11985550ce1018e084818f0226018a161c06b1f4d044e0898e3b0307001474c4113828204dc09a824702b640c472c816502ba32e40898c3711ce29dc77e411382820c24012802315d6039c17684ff01a608e41b6811502263d0a031c18f0212018c7578a3f1c75018e084861f05ce17340808e47028204dc09a82471e8213ac353830106120c1c1818c1900c60a8425b8e5b1f0e33da031cb3102b60aec03182af078e0f040c1867b0911018e19283310a52321c2a28063009d060e00180e7030605ba0c7c18f02120b0c3668ae714ea38fa366c141026e04d4101815b0de2181c2c485a705b20ad41ad85171faa1b2a161c61f0586063c3668a7b05692ade1098e2e94f7042417385cd02020b5471d46cd86b60ac41928141026a056c09b820302121b2c17686f10602181c2c486cd1cae16a472d84b705410b0e15b82d9056e0ae40c7861f064a0bc42008141026a056c09b8203156e181c2c4835b02120b0c2d48cb702ca395a0c7c3bb206a063a365ce3b02ca328a0c7c3bb14f60eec15c818f056d0ea66b082131c59063e19282f105760c0c0a08f4102121b2c7c383a91dba2eec0c743a985760d6c0a08f87060604d408483a90d9b059451f8cb68753395c598818f8752063a365c141026a0424161861f8212396451f8edc858713ac1ad82c302ca187c16a8ca68c3f1e6c65142c39cb61e6c71d41098d9a1b2c36e861f02123d1c192832f20023522084c6cd0d961b7430f810905860e3c1ce8d511aa62bde27588de8d9b187c36686cb0dba351a579c2a7060a2a7c8258f9d0de716bc72546cb8de60f1430f903b0d961bce1e183bf078a0eec366861f060a2bdc5798de5056e1bcc72582d91bd51bce084861f0d9a0f141828de507760adc16c82c28d9b1bcc81186cd15f70cbc17646cd96221b7430f8afb0d9a3522588c6f30c3e2bec366903c8de72c4457d830109661bca588c3010c3e2bec36684b3078a0a946a4839505911b361698689056a0c9436682ec96170df42a146cd89660eec3664afb8c3e0a248118b0b15f62c4436e81091a9e0bb4817850b02b63f342c74b118c3e0a248118b0b15f6042454f84f70dba353c180838f07260e54174851102b6042c0888a8f15fb0aec14f4afb878a0efc1e18df915f62bf4725903a961740b458586dd0212408c30f82ed064a0ad415d8d4f0a6240bc79d84cc961740b408490230512187c54f813d028613dc8258f3d16162c4425b8b1e9617412c27b8303060e0e3c1c9839905d21434288862f02b6043c0e8858d0b5a16a4585868e96230a9c5888e190b5e3e7254fc135026e056c101810f03a2163c303850b0a0e) (ReplayFast.packedGroup 6 0x3abc75985a90de20eec2c4416382ea044408e804300fe058c002810503b239c40318ffd07163a1a0bac063097603dc09d8162823b01fc03186b50436010c03f8063023a044409a812102e915668028eae82eb395c71d83051e8e0c940ba88131c8d05d627584810572396c1dd8952823b086c021807f00c604d409c813b040613ac07b80f5095612e40d68559023a042c086817702ea07440fb868b0d66181c2c3858b0b523acc65d8ecd06623d1a359c5ed0bca112455745878c0e148c2c3468b9d5e2edc5dc8305050e0bbc1208fac8ab3395c72d8e3b0b520c142ac86c905dd086e03184bb00fe113c021807f02c604e410d868b00c612ec09d80f709d61e6c09084bb027603dc0888e571cb6407c2d482ed1fb20aa4267468b9b22084c738421b80c612ec09d80f70902048410d433595922b1c143421ba03e3ff20b1c07f0269010e03f81630436010c0318335026a04ec07b8111020a076473389251a150cd610d8043026a001409c8907028612a42558fff0dba1acc17782ed0802102c000868a8437018c25d8043201204d409d80f702221e446bb404380c61ad4021411f896a0f22021c043066a047c5688135027204ec09e890704363f8c031421b80c62f4425484ab0972086c0e8810d02222aac18282bf1daa2d2e2d484ce9557018c5bd8b7f1d76399c80985a915560bba10dc4ab09523b9a0b1c21b000a058a5a3c5490ae217aa0b1c07f13de058a509c12d096a03da10dc07f043627be03186b5896a113e09a8303827604b407b421b889e0c0c275807f00c6173450986b5026a04e409d813d0286080c57382ef0802105c5a38111020a076c0ec81d504363d244f74b479afe03dc07a84ab035a17ac2f78d97073a1572573c13b060a13e427b8e9b1d3e16a4265855902223f7a35ac07f0606113c50985cd026a04e409e814300022b9c088810503b607640ea86b505da0bbc1928417056a086c15d8f49051e2d2c5a38a9a8d6b0c1427b86b5056a0aec2668e6495cf050c09d84eb00c62b9c17682ef064a1004205841705720eec34584ab01ed1a2e10185cd0bda17ac30385ef0b1e13ec0ed81d906d6086c19e86ab0d152b9e09d8063060a13e47ef8ae7183307640d34ae79cd2399455ec5a90ab1284e275868d00c527be55c8abd15351e460ec8104889f0c0c03f8c63089e0bbc20b80630f22044408281d91add254e2d48fd8889f018c1808e49072a4024227479189760f263c880f6860713ac0318163096a254c1818123021a237c1e4441d828a04d2181c30300c612d4802841d00c5254e03184b509d61e6c4a98123079204324a9c06315ce254a1e4c0f901ee07dc11e81c8878703e4195c1ad034d058e195804280ff058c03f83c307911ba60028eca8d4f06742a143c382b60f0c00286a68d533bf460c46a780c619c425a89ee8787018c0ad86710786391a30fcefd18650f0e7388f251b21058e031815b079201fc0b183c3000a0f1433886dd1ac90f0e4838063201236520b1c06302b60f24338807f02c60f0c00283c50dba356c4928cc28a5b0e746b343c380fe0f240b1818f02b6187c34486a7064a14b420b86dd05de0efc1e186a88d4f3d1c819469d85de105c6ae461f82c6018c0ad867102ca0c0e71b892519e5058e2758063096a056c0b183c514a20c9480785290d4e04ec07b84db2015058e031900909d61e6c0ad8671096a35740b1815d157a2ae46b78ff703b206ac0d38203026208140d9869d0d4e09ac1df83c3060e0c0c32243c980fe056c03183c90c3e32e40c786e9000a3f6c50946e982b630cc74c8f47064a3f6c3744cb99dba3b2c53d8eb0942738ec53d8e568dd3391c0b28efd1959187e03f83c90c3e369c03184bb1df23a2230fc063097601fc1e4815b0dd2187c0028a1298bf12ec58f461f89d61a3458f861f0b5236a477c8e8a963f369477c8e86942712ec4f7cd611df238b2374c06302b63b246c886e91c8e3c9473846e989d6187c34685a91d990f261e486e9120e0f1436e8daf14f6361a483cd950c023a72374c3c900c60cd402190090d7300146ca43c987920cac021816502b6063c35c86e90dba001436546e9878a0efc1e186cb082e0bbc17886a9860e0c141818b6516d21aa2365cbff208635fa35cc3c90656010c0b280050d1331643008c9e87930cac1e480428a5b3bf45ff43c980c612ec275815b079214b419285291eb60a841c18f790342013a296c06320120bb41808e49072a113e1c784eb00c61a341e286e91b250f2603184bb09d6056c17383c905420c041768f050d4e0c9418d813b0a5227bc07b43c989d63d6c294852706f6113a03fc15b00c601fc338852d0d722ef45df8e5902ca32e41e48e4d0d120b4c1a3835920511ae60318ae709d6056c35c90051cc63c946c146b98ce212d471d83051e8e1a9c192813b0a520ad426d80f68a5b01fc29686b880cb0b6459880650a860df415a46b995ce401a359c6dd1fdd14b6031815b0ce212d457386b302ca018c25a867115ce1acc80284eb0d6a0ae429683bb0c0e1b742c781d91ad91ad6192835b05e2105c62b46b380c6120420e830505de105c58f46718246042a20ece271df2356a03fcc5f00fe318c1e4d0051d610eb67b0861880ff056c03184eb09020f2407e8165083a01fc3658cb719763d1c2d48325075a14b41dd8906883b))))) (q (q (q (ReplayFast.packedGroup 6 0x18245e246698c7a1ccc33586690cf91a7628288ec8d172f3c3048bca8d130854787467b87b2168a30fc337065e296a2f4c16b02ce294a1dfc63d0c6e0efa2c7c005165d156609f8f3e8a5b100410185e68a1b16a45cf45098e6618f431d8637121a1414489444f975a2e3415f8b6c88832e945c582bf179d0efe199866f11290ea6141827f04f209c45868af9057e2bfa1a2c28304fe09e41388a4114760afc51b43338e6618f431b88bf0a0e230a181c13f01cd09a600286a283a708540d5418380c23f2401841698a4618aa06bc0d70d821afc321865700ba09a47d3414384be033208fc53109fd042652b8a59094d0416303850c813f16a4265406580c6041403281230ce2056c08f406580c6041425a8043021201947a38325065e027c0b3844e813f400472340658212010c2ab8063020a027c2818e3b194601940c14109808604241828f47124a0bbc1978417200a3322084c063020a12d42278043013e059c1a28325065e38dc15c83bb15c9041604f8043020a05a408483051e8e0cbc0a1902f03a5050e7a3832f064a0c142ab815b0a1205140a1861f1959074e2ac8ec8821305a4021809f020a018c7578b7316de14c47ee8511205e0c9419783331c96042474c41698086027c082855703a60c147a3832502d240bc09c8da504263a1a0e9c5571d5e38ec6518167205e04d4180830902762b546144169860a056c0b38509190e051435441438cf6056c7e64105813e041402185570286074c0a283a902d20bb4177832f082e1a2450886cb02b640ba0b4c30506060c14825832f05d228445b28b6902d10ea60a181d300860ea4581832505720eec36e83bf205e35d21dfc3051b0a2ac455a8af28753056c085810f0222074433d82ed09ee0c14178850d082e18bc6c28ab10de5074e021904b026a3d04284830503a60c0c19782e914222d94220839286070bc420b8d6c83a7010c09a8509060a2a7c1dd82b9056e0c9415d82f10d16105c6c241438086050c0e981db02722c0c109832f142235fc182902e83a7050c09b82130605050e021904b075204f40a181db02722c0c101820b04260c9419482b907760e3c1c9843308020ba42f4902f0c6a14146c28acb0b1e0e5c0e9868e8753010c09a8137153e056c28482130776042c18282b702222eec6c24303808604d454f8509078a0c146bf41db82b604c40ed41058086027c0318303075204140218167026a2c0c197806309720efc573902f142104160b381350276018c07b8111020a14b4177902f0db114b60b3813509ee2a0c6e443bf82ce04d4581832505720eec7f2839305d240ba1d4c303068a0cbc6ac904b082e1b7417783bf060a2c8c5938e4b1c790c0e1818167183204d43c881ad0276044407a4303868a0c9419783030a5a12e41d48ae70d3914b609d80f701f63be408881ad1ac6069c0d48531099604c42c1850e875312e415c83bb0dba0e3c2968d5a868b3d1c81282f08607412c09a8f410a120c141748b231c7a05a61c983bf1c95058e239835e82c30aec15b40d384be013204fc0630976010c04f8303097604dc09a815b02ce142433883011c920a841ca82d307520d141c7409f8086018c25d816302c204ec09e814301ee04440b48c5f0a620e2c265902f1e7a13ec17682ef0c6616c42d78131086e0ccc194868f01a2034c04f8ac482d3402482586ab05da0bbc1978329080635d42988a8f09963cf415d86330b6216bc32a868f072a3fec55c416182c6010c03184bb0b9a3d0409b813502d205842848301060e3924150839505761aac7438531151e3fe426484fd022216c411785fd01f21bbc0d68a2f01a601d454446ab89760c0415082bb1c920e54804838f07220ba43458d7482c7010c03184bb1df2058c09d81450b0e03ec0d681a902622c0c192832f18022c7c5668acf1b260ae415a83bb079e0f54167838f094e0e547f0416380c6010c2e684bb026a142418082a1057639241ca830702c2059c0ad8137041608147a08ef902c6369456285311ff2132427e85b1036317f47d28f7482c7082c102838f07220efc174868b156e058c565810f1fce07440d881a68d1714c426485810a1911061df84408b0f12ec09d838b01f640bc0d681310351155e19b816b08632c0c09a436b896a04b416c8b3101ee0ad40ce8b0a86d32144086421b828a04da0edc851021d07566b382131c65058e66782131a1104760028e5e80ff155c09b404380c601fc021811d02c61ad476e4175847a064c1434163823a010c03f8063026a04e409d820302c639640ed8eb1060a0bbc20081d502e9076e09a813b097603dc0eac111020a0764744416380c60474021807f026a04e4101813b02c63ac418282ef080204840bac0f701ea12a425584b9035a17ac77085ef1579058e09d84bb1fc5047603f89ef023a010c03f8163026a04f40a1817502220414000800503b607640ea8e63060a3d1c177828f064a115c15d8369056a0cf45c78b930d5609aa0bac0630086058c08e807f0272080c09a813b09d603dc07a8175095612e40d68183060a0bbc20085eb0bde086c55e80051d99086e0028ec882eb018c2408143027a04ec27580f701ea12ac359860702ea0c147a382ef064a100422b82b9056a17ac1dd82bb0bde090430285890b1e0a3427d84310c6607a40ed81d907ce0dac5a9868e82eb) (ReplayFast.packedGroup 6 0x56c0b38aca941b1604157450d895e1e6c28649ff975e2ed427886090be212bc5d985471761163e5c689ff0b1e2ed40028b2f02ee1bc608781d10de1163e2758fbb0b1d0b0631e8637094612441b982c1141a13ac293852502b60c941b08fbb153e20c2506c373034a128c248835f141a0b0415d84bf0c7a18ec50e844f171a14c415189dd072a0aa41c78ba8943b14240ad863d0c7618e42988a0f205e13e409a4a0d89460dcc248835f05820aec25f8499173229645d78b8105420c84506804317a9283631d8637050609c42a5859f0006299477e806102fa041c00942c186e60b02366c45920290dce15d83730d9a28322c6c2b707760f642c68be28d9b0aec366863d0c6e13ac29382b707763bc4192815b153e28cc5d446cd943a2b4415d82b5064a3d1c3668b80943b069415d8a1c95b705044694a1d8a623d5c07f8f730996056c088810b02ce28745a04ad1857606945d78f570a623dcc265815b02ce0444565c10b165d03fe2988f57056e3dcc26583bb02b604442c6810b01fe01945974ac589d612ba55ec9a914c92a9e0ad8a9f8c7218dc09c852d05e128ce31c86370272289e2968392938310042f343078c7a18dc27589c10a4906960d2830706e60aec50684010c7218dc77a85e6943b152c4dc4a0d976a0ad419282ed14170c043728a8a938318f431b828304e20d6c275817b0a4d2166141827f04f209c40a08b1a8a1b152c42c42598282051451941a5858218dc0d2854b0c7609642cf434582d623e2160c4bf06e60aec5da844105460e541508301174a2f1417682a9071d0696260805706e60aec25f81a508822f8c1518581072a0e3c5e241a5860e100426080570c7a18e431b85e704060694256854905820d145d989c11e6a14941808a76868b16a42c181ab16bd0b062868b9c834b18e418384010c6e179c10184c100ae18ec2f184eb138216a42c182c1173a15d40d681a5169d0b0627589c105820afc26085b1094612441af8639060e100431b85e704060fac15d84bf093e12645058003026e04e4150814502b6042477e83449417015c22c862d0946126418083211416287c5d784fb154e13fc3088437046e1a3a505c00305da04e4197815b1dfa29924e0c4a309220d7c2608057060e11641f583730c7a18e43168a2717662e7c5ea8f170582277c21b85110c8a095437d861684b318e431b8499092209e412c4743850609c40be863d170a2cfc5e9830502ce23ca12cc42704b2179a183c4c100ae0fac1b982bb0c7a18e431684a3093e1264248828304fe09e413889c109f613f4180836f0542282c545813d028a28341828307146e0bc4192846109121cec15a8b6b1dee017c08480610e85283625f82bb060228324e0c373057612fc50e830109f20a845458a9f13822ae6182813505e21f4c3998b80953f113c1828b6b05e21f4c1978b8095172ed41828b8a943b0bbc15d84a30932287455c831e943b0dcc5da82bb097e2836150844f13832db415b83bb13822ea242cc8591765270631d8639071a244c1ca8f3317610dce4e0837300ae173c2e68499092209e4138842b044625aa505ca1d060a287a444c889158527061b989758c7a18e424c85cd092210944ba8a0686e70dcc26089c10b9e173413c8271043e173424c8491084a2a7a4e0c5cd0932124413c8271043e109454548db8d962f4a1b9c3730982173415d863b0c72126424888db0a6213dc2128a0b082a2efc47bc63d0c6e0bb417783251162241429548db8a621404180830505422e04365c6cb0fa718f431b813511ee0bc21efc0ed02a10dce26085cd0c7618e4251849904f209c41b9831f07be25cc50588b1043e26121efc5cd09e603cc2e7897313810dce50f84c106e6173415d863b0c6e18b4251849909222b1427a85f50bee13cc55e88db01e60a8c1908ba9084a0e5400c802d141a1f4c20c840d01620e3c7a283df0d792b1626085cd057618ec31c84990922109450588b105420c04280813b158a03ec0d681a916a12b160a08b00957b173c55ccba903d60a8a55bc21502712ad631c863713ef27dc2f14885857618ec31c8887098a13044424ab1837a03a2557c13f1f0d2aae15c8061010a01324cec0e71601218631e863b133a2184261899a90ff041c2cf487d939a2f1242cc5a917611b9e42c86e7116221fa42cc63d0c7618e443e88b10b9e26044c284c310b121f631c896b153e130c43e85d110ad2a7e31d8639141617444bc4a8b8c7618dc50688b1130d2a2613c8271043d256e1418271021a05f24acc8b10c7218dc4ad85cf12b12a0e1aa800314c129665e382bf1731295e31e8637050609c40be817b06aa1492529c13b01d501f613c8271043a01f22c4c5a90b11285631d86390c6e0a4c075839d0aa615543358a14942318f431b834d0a4927be180828e92a715540754913873a0e32483c12d1f4123ee09c873305e10226044805291db22c409c48718b9a126424888ed10e21414212888c90e318f431c887091db1ccc283896691d33e9435e4895913e198a379c39505211bc60e98b508a13142431e863b0c6e23ea36cc505121d1b2e45881368d932d145f181d916c51ad65dc839d17911ace3598bc1073e2a5a359c39d074e2a2a34ec69d11d11aae5af821315b51aa61ec82b88d3b18f431b869d11e11a8e1ec82b68cfb0b6426f466b9786)) (q (ReplayFast.packedGroup 6 0xc0417e85cd09321244214493f80ae13cc00449278c7a18ec4418609001217c448e84b3096212d45c28b1701ce24fc147491d80ae14c431d863911b612dc25c8b79161a03ac14988f7835a0e542bb48db80ae002429889e49107047c5e58501096217c45ee4873895612a431c863710da178c17e88db06022f8c4398b1d10b2220a46dc4ab0c6e18ec2ce83bb0c7212a443685e305fa0c0446d885911ee12cc48e48f78c6e18e425584a910da178c31d859d07760bf418088db10b223dc258891d823e2f3a47bcb8b178a3ca45ef48db8c6e18e425584a90bc62f1425d84b9171625445ef4883823e2f3c25984b1171628545ef4873978a18f431d849f093212ec25c84b517160ecc5ef8bcf073a14c42d489ea90db12ac25486390c6e1264248827904e23c7c214483782d604e23eac5cf104d1a76429869c8d5f0c5c17d461389ee21b22c7c00f09aa0042278c151005d09a628184a309321244173835f04d213c419787330a1a3d3425d8a0111b514363438afe89e3140c1738269094612441af8531097e153431e863b0c720a0c13c89df13ba153c2a889d1124e0a6442f8f7301e2056c0a884bd077e0a6c27c89b0868b17ec347432d8a1a13c42c78269068a184c19683010a590cb631b863d0a4a13ac295815b0d5e000c1968a6e8d5f18dc31e852509d614ac0ad8177065a220a309c58f0a1a13c419288370a5b12641c5c2a51ef60a821a2c58f068a09a428684a30922184c180838b064a0d842968061174a00cc09d86ca871718f431b852509d62e94365814107162bfa309c2690a1a18f431b86130a4a13ac47b8ba48c2729dc286452d8c7a18dc309434584d2163c2868345064a0bb431e8637061214b4524861389d62a9c29343458c7a18dc295852502b613ac1a287650a5b1b2c1c58258868b1074524832d91da0bba134c52d0a1a128c24c849106be09a41908327864e236c1848a3a864f0a0c13c8155064e0cbc3e9865a864f0a0c13c81550c7618e43168a430faa288c176814501e60c9c19688bb068a22e2134c4a309220d7c296858f04d214321a2c5f10bf216a42d98f110c2509a631e828304e21abc180826913aa2e640c18a5b02fe0cdc1a2426986021f4c134833103062992134c63b0c720a0c13c891d09ee13cc46089e302a2130c1348872923b18f431d86390c6e27744ef85a90be22f545ec854b0b3a0eec52847d38c7a18e43e948db8c7a18e44ea8b99138e26c42f88733205e3e22357c28304e21abc5cc82ed066e296c77e817d153e04ec0a08fe315fd1abe141827115f60bb41988a651dfa056c0be8135027605047f18b0e8a5b143427886af094614342788b9d0c7a18e4248830106122914296835f17a61f4e298832f13be13e442e8f728a5b2e7431c86370a06000c5348061006604ec46d81370fa614b45ef46af973a18f431b82ed064a0cbc5e988f70a4a13ac5ef458f8a1a13c416084bf0c7a18ec251849f09320c7c17286af0776163c5c28305131a03cc4c785310b022f4c5ee8a771ee1163e2518499063e127c25f82e50b1e1acc467c6390c6e2ae42008137040622c42f38a8a8d5f0b042518499063e13c4357850c8d6718f431c88ce8b1f18f431d8639050609e44c68991131e161c2a884c31156163c48e46af893e128c25f82e509320ecc3578b85060a1acc4c546af893e128c25f82e5132a2e543578b6a932b0abc4ca824d16e9265631d863907260e3c17489910a9e263a467c4f709f2269a2c3c63d0c72263427a899089e318ec31c82c10a1a13c44678573072a161c7b781e1139a2e540028b348b0f0b0428684f1119e18ec31c85870ae521f61e2838e8b0f233c1ca84bf0c7a18e4251849f092227041af887d12ce14c42c389df132a13e417282951361259e5df89ad071d161e0a0849f09320cbc5a78aff0b0e0ed243ec499092209e41388425043e259c4ed832f10f9270631e86370932124413c827113820c942958ef102b613ac212821f02722b2c45888f715a313dc4b54acb978a240c1c749c192ce13ac55a49678922127c1ed863d0c7209e4138821f05da13dc27c82f113fa26044588902919f18f431c8637093e124413c8271095a151c2a483db043e233c2928527064a056c17682f1027213dc27c88b1120627f2467c4990922109425f84a306be276c43e8531065e40844b3890290fb124424f83db10f913c631e86370946127c24c849104f209c427884ad0a8e15241ed8425043e04d40ad852706be2a7c43ec9ad119e2f62278c63b0c7215cc1ca850d058218f431b84f10d9604d409b87d302b6080c200852b0bce0c945d282af10fa240a278c4a309220d7c54f8bbf026e080c31d86390ae60e5431b84af09e227041c84a9f826a2176141827902b60ccc0a881551fb63bf42f4458f87be2172286c2c1171a163c5d9850d064a2a7c5658baf0c7a18dc2958005165e000c0bb8a5c95970b0431d86390a62015c26485830b522ec42ba81ad034e2d4254fc63d0c6e12b42928baf0a62132402b85a90c122ec42a48bb48b1f14341928b8d058218f431b8499092209e4138858f095a152c2928bb5043e10945d78b150dcd163e31d86370b3e00140f08b2e8a1b2e3416084bf0c7a18ec31c86370946127c248858f06be2ebc2988057132a27744ef82e513fe14342568a0d176616741dd82ae943b) (ReplayFast.packedGroup 6 0x12442e6842905310af6251849f17b22e2c5ef8bcf14220e74172844110c10a6624c802704f20a0c0a884bb093e12e41d980ef096a247443984a90c7a18dc2518299057a284429382e516d62e745cb8a57073a17c443f8860857b18f431d863917022f4c5e3839d0be227b44f884c310e90a6624c802704f20a0c0a884bb093e12e41d980ef096a247443984a90c7a18dc25182a705ca0a642938b8117a62f1c52c839d10c10a6624f84a3004e09e41418151097612d415382e5123a12a417e830101de12e4255849114ae0ea41ed82990be22f745e483c510c50a66013813b0a01038e26280e6804f009c07182bd10e612a4508863d0c7618e414c88d911a613cc45c86b3097612dc14d8b0f17a6254c46246b390e612a40138a11123a038c5c08f5515250a6648e84a9004e284443980e30d662f1c25984b105311ace48e84a9004e284443980e3057a1acc25d84b717a60e3c31c827f04f2153c2a981c711391ace48e84a9004e28444398b810d660e7c54946b38952009c5088873123a038c15e829909722c3c35984c701cd1ace2548027142221cc1488b80857b21cc2548a11123a050458784bb09720a665c0895117a5038e43984a9004e284448e84ab0c7618dc24f8499050609c41dd859d17aa0ae41a78a6502fe038c0a08b0f097612e425a8b8107662f4c5e3839d0b523f6c4d4890081c712a40138a1110e60eec25586370c7616745ea82b90c72038c2c0893f01e60bcc2f188d1026e22c45ec40e38952009c508828304e20eec439863b05720d3c0bf8a65056e0aec44889a90216044426a84cf178d009e43984a90c7a18dc0138b990a4e056c09a84a90c7a18dc4398b990a4e12ac52b83a9173e247431d849f093209e4138814115fe12ec25c84b516d60ecc5ce8b97157e0e742d4821d169e084c4b74027923a21cc25584a90c7a18ec31b80e30a4e009c2ce807d07762d6c4f38bd8804f21cc254863d0c6e038c2938027123a127c24883db135a0a6446384f311660af425984b117023ca45e942bd8c76232431e88c7178e250426088ac853318f4251849f028213d458784bb096a0b945c08a591341038e013891d095612a431e84a3093e126452b83a91f1e038c1e2814109ea2c6425d84b9096a0b941d98f1b13463f0c4cd40e39f1e124424f84ab0952295c1d483db004e247431e84a3093205140a084f509f226ec0718a4716320c5c25c84b505ca2e241d98f1b17960afc4cc40e3804e3e3c27a863d0922127c25584a914ae0ea41ed84f91376015c0a086390c6e1b0c08380e30a4a0d5417985e313ea000c2e78a6e81c721cc13f8279161e12e40e480f4804f21cc254863d0c6e009c14c80e30a4d0a6631c827904e20a6403e8b5b043e2f6410a88a6853318e424f849107b626b446540e39f1e009e43984a90c7a18ec31c86370946127c24c80e3053212ec25c84b516f20b941d98bc70d6a267c293813d13e227b415e8a570a76048407e86d510ea1d6c013429990e612a431e863711ae12cc25882990a4e3bba1d4c63b0c6e3eda14cc4a902b6126424f83b3123a21cc255863d0c7218dc141827f04f209c40a08b0f162e2be4292839d13da13dc4db82f30bc627a4476885881c712ac254863d0c6e126413c84bf01c60a642928527064a295c359825907520c5c7c08034875312fc251849f05ca21940a083a890cb002431d86390c6e26ac2618865020e167c4aa89388d6712a452b84bf123a128c24f8499097612e41d982e50d6621fe09088848d670024255863b0c7218dc4d5899f141a130c78d887f10c90a6648e88730c72128c24f849902822c3c25d84b917020ecc1728bd314b20e744cf40e3897e21cc254863d0c7218dc251849f01c6149c4878141161e12ec49384fb05ca3f0435940e38c7218ec31e8a0f097e12ac25484a3093e295c493894d020e221c44082e5053212dc4f68fd71256038c2a98b16929b18e431d863d141e002431b859f129a25562c189c0924f12fc251849f09760b940908886923b12a44398bbf14222e5431b863d15061492439c873123a249c4aa85f1139a2f024aac927123a26542988bb9096a25524cac8730b9a12a424c8491132a13ea4e6c4b912ab0504584492789522554493853109f60c044e682fd0802262a4e6c95510e6249c29880570c1218f431c849f093227344e884bb07663c6c4f649d1924e14c443980570c12270448e49cd924e14c443980570c12273448e495590e6249c29880570c1224742f8895517ba273625c89c182822c624aac53100ae173c4c5492790e6247449384b1096a25542f88141162d255643980090c12126449384b1093e12cc1d9891d0c7a18e44aa8bdd17120e744f684f70525255649384b510e62474255863b0c6e16741dd89e702822bc236cc0090c7a18e436c88fc924f21cc255863b0c6e249c2a688db0c122f2c2ce83bb13ce2d62493c91d179212e446b491d90e6255449f891d10e6255402b8531001217c44e084ab0c6e18ec493859d077612cc2588b851eaa2a5a4e0cbb909622f024aac87312aa17342548499092227045dc8531132a13fa4e0c87312aa17342548499092212c45e085f10a022656180842905f92556493895510e6262c2e78500931712ac31b863b1e4616724aac4ab0c6e18ec493859d077612a4180895505f9249e43984a9124e))) (q (q (ReplayFast.packedGroup 6 0x3f5c2a98920858f08d408b8531144203fc004853302120ccc153862d07d60b2c2be8587179e0bac30584050d81045e07f810906660a9c0c48027095618f431d86390c6e128c24c8a0f13be22040f9830d0afe167415884e7134e221c1f58bad0b761b7c2be82c7138e0c7c25b8116858f0dbc18282c6861b128c01386390c7a03fc08489df0c76283c0048333031208d424c830d096e12c418f89c7129e16044fe86b51dca0c144438b78861b18f431c8117138e0c3431c863b0c7a283c0048027097a253c2738581056227f2186c2d50966002425584a90c7218dc443868b10da178a08bc0270c7a18e42518499063e0a5c14d84b3110e045c4f640ff8666062431e863b01fe11f418684bc898f161c345447d898e042423e84f305d9131e263847d02121842263c057096211f42518027093203fc18f8109066608d431e863b0de61a2c26380270c12173c4a782ea8de7015c25884a3004e126418f863d092210943798b79179e0c142e789be8de712640138491084a12ac31b863b0b3a015c251831f0c7a1bcc2e784c797162a2c26346f38c7a275c158887a88fb11f435ac4b1046a009c5d68109143a3dca23ec02703122c0407f8b6d0c7a18ec35a40ff8666009c11a84b3096e11f45d68bb10be22ed43798bb30b520b5407f46f38c6e18e425484ab0bc61004013863b0b3a0eec1c98ba888fb11f402b84b7021208d437987450c222f7a3a2c6090b9e2f744c58bc08de7042423e85f10c2206240848333004e18f42518491050609e40a8885909fe22fc3b2874506c5184631b8639095612a44fb450d8c6e18e425484ab0bca080c2f1840111f511f625b84b30212009c11a84ab095218e431b853109e62eb45e485f1179e178c20082ea82130424192847d0665045e31c863b0c7a283c5e485531fae24aa084c235004e18f431c84a309320c7c08480f30a1a14144e341098946126411a8117066e0c94199849f09220a0c13f827904e20c141848109155628da286c2350946009c24c831f0eb606241928333050609fc13c8271056a0aec286828f15f11436251802709320c7c31e828304f205441f3c141116d0c3616c84e686173d9435f4117846a0c941998189004e18f431c8a1f16021434004850508c2220415a82bb05aa2db408b82d91759045e31e86390946009c24c831f138e0c2c186863b141e07cc25f8117097a1bcc2a686390c7618f450780090c5a27b42bb83e7035a191424486e10b7218440758147145d1436192833308fa08d401384a309320c7c286875b8a0a2512286c02703122c045b6863d0c76143435acbb1097a139c15d828f09f203ac2aa82908a1b009c5b684a309320c7c192863d0c7612c45d6850d09f2131e43489c5098e0a3a286c02716da062458083330c7618e407581ad0aee0e547838290866706240138235095612a431c863706661794101850d0e661acc0a081328d672c041978afe8a1b062413c828302a2009c251849106be08d431e86390932143446089df0a6213dc4d9831f0966235a286c18904f20a0c0a88027094612441af82350932143427c865b063e0a5c259885f11ad143631b8639095212ac19985e30802062413c828302a2009c251849106be08d431e8499117e14c4279865b063e12cc47f4333831209e41418151004e128c248835f0c7218dc138833316022ed40a0850d1182230c2e8821f11451436013833303122c040a08bb504f20a0c0a882350c7a128c24f850d0be22ec425b84b105ca3ee42278531115d143631e86390d650cce0c4823506661ccc197850c8d67002428288d48667062413c828302a2009c251849106be08d424c86b3066619e442c84f90be2196c18f82970536217c7da46b3886208d214cc39d0521062601384b5097212ec11a8189175a14c414c84c597622db431e8639093e12645d483b3073a27b214cc02709762db425184991e9a12e45d884b5175a14c414c84ab095218e431b84f90be22ed42f28203143a04ca14cc63d0c7613144e288690a9e131c14641898946009c24c8f4d096a12e425d82350c7a18e40c48bc916f20c140798237179618245e785870532271a2c3c6370c7212ac25485e3080214141754237895618dc31d859d077612ec25a8b7909722ee435a838e831312e425d80270c7a18ec31c8499092214c40c48305170a0ea450785a9129e08dc5ba8b8b084a105450343a9860a12ec25c8b85004e12ac25486390c6e13e42f88a8b0bc6100455c42378c6e18e425484ab0bc6100431d859d07760e4c5ba41898a62015c251802709323d3425a84b9097612ac31e863b0c6e18b426289c510d207cc263898d053228941d489b507ce10f40c48bdd0b7216743708ee5136211841948644831307cc3048611023e08dc0c481b087532e141ca828c8533127c24c83b30b0d08d601384ab095218e431b84a309322ebc14c8bc7075212ec25c8f4d17022f4c18284c50be22f642f282350406161c27a81368b0f18f431d89c50a9e26d2262c63d0c7618e44e3886b0986272a1d4cb0f02820a6458783a917b22f1c013849909221f0421286e6875318dc25584a90c72179410189a4857b161c455429989662e0431e863b09ce0aec013824d175d009e013891d10e612ac25486390c6e127c24c828304f209c40a884bb097212d407783b305323c7c15e42998932) (ReplayFast.packedGroup 6 0x1d820f9c63d0c72062647e82ed09e623e208bc5e9157903fe00580ff022e0cb45d6863d0c76250c580818189c2044451641178016128c24c8491030206245b682d50dca0adc15a8117064106260c481f3176106260c08baf03122eb4298805700160b0431d863905220e542b982230a9227fa111c6390c76002c1ca85730a9225d45da41f3851206045d78189175a14c400582c10a9a0a44264854f098906260348b6d01fe250c580800b0c7a18ec26f82bb09c2044431c80e701d20a3c14881ad09ee13e41ca8577141e154c5d841818c7a18dc0c0852709d62ed437880fe8303056c5a8813904262b0a0a3c54b158904260a08f9281ff03fc141827102fa20c408480ff02b60d6c18382b9176a0eec09c88a1175103fe5978f19021203fc597814702ce2eba0a3c63d0c6e3f4a07fcb2f1e3203fc5d781470db22cbc0058181175a14c402b85e113fd0606823814781fe2ebc005863d0c76128c248835f028e19f45d64147864a3dca07fc109165e18f431b852b06b63c62023c63b0c6e19ea013c97b012e1f32005c027008e002c31b84a90c7a18e425580ff0bca2ed4293815b156e2d42084c67714b903fe31b84a9040618f400580b7920a149a023c047095218dc31e800b0a4a0c94255852702b62ad405b8859026902de31b84a90c7a002c2928325126a011c55281410d95011e25d8047004e12a431b863d0016149419284ab156a2a2c05b8639127e21bc07f8a0709ee1b2a07fc02708362222078c235138902de0138972808f18dc254863d1546002a022c28304fe09e413883090cc1002e02280ff0242009c00585e1165e143459e400b804e011c16580ff008a03bc25586370c76127c25184d509760b9405b82b10b3a04840058973128e03c40c0868b09721d8c4b188fa816f011c07f804500160484141827102fa03bc1658027095612a431c8637093209e405b818110da178c111865d0cd221c40848bb48017011407f8047001603bc1658032808b011c07f82cb050609e40058151008a00cc12c4045808e03fc13c828302a2002c1658033093e128c02380ff09aa011417284b7004e12441af82790506054413f812f059612ac31d8637028e0efc083859f028e128c248835f04f20a0c0a8863d0c760b1c0c48bad17622ecc29885a911a506261848a410fa628ea0a3c4a309220d7c5d78bc7064e2f4a022c02701fe044402382bb09aa0b540a38045151e2eb2022c047004e18dc31c84ab095201142f185e50406100415d82d511f6051e5d7824d1701011625589b90922009c1388279044603fc02384d505060b5425e815105960aec251814715aa0d8c0bf87630d3a2ebc0228a64828f1264248842b04e209e4111828302a2096419d865d01e2051c5c58765051d051e304894f0f4d042631e86390eca1942078c6cf1769011e07f8111004e011c078813b01de2672078c027008e2ebc07f8111094612642488109097612e425a8f4d01e22db45d88bad0a6206241878a3d099a113c15a8ad506c50426013804702122c02023c027094612640a384b3096212d418f804704f20a0c0a8863b0c722f4c5878b81060a050445d82371171011e0a384b504f20a0c0a884a3004e1264259831f096203fc08882bd060a0b1c15a8047145a2c5a023c305096a09e414181510946009c24c84b3063e07cc251802709220d8c24c84b3063e03cc25a82790506054412c82690a0e13d479c804700650b1e079863d0c72128c248835f0cb6193c1f386b2857b051c25a8279050605442518027093212cc18f827f04e22be40a081f304fe09e4141827115f2050401388ce84d3128c013849909660c7c25a84b104fe09e40e78188846f153c14941f381e618f445b81838a0a0bb20a3c147097212dc0c18b0f03e62e020c1c2370a62060a11bc147097212dc58681f316f1060e141827f028e12e42518027093212dc18f88550c7a124413c827100ae060c182830915f228dc0a08ad506c605fc42e866e83e7051c31d8639162215dc0d680ff022203a20c1c283004e18f4251849104e222dc12c8ad506c605fc32d873311e5051e07f8027094612640a384bb1e9a03c40c18bc717922de418280f3031208dc263418381fe051c07884a3004e12647a680ef0976060c0f98b81060a062411a84c1057908d631d8639139613d445c41f3830603fc0a380f10946009c24c8f4d097618f431d8639093e14c40c483a91256283c2a983b913d9062631e863b0c72271c4e285511245060e25180270932051c7a684bb01fe2f4c29881210e85051e01384a3092204245878b17161a09a415a832506c60a0c13f827904e20bb41808309030628c208bc36300c2273a084c1411f6603fe08b823501fe002428381090862045c0a384f7046a14c40c4802716022eb42588bb11f0e2a1a0a3c235022e14c4013863d0c76051c5d684b309ce3ea45b64147846a03fc00481170a0e14c429a81090666062401384ab0c7618e431b862d0946124416382cb136623d443589cb06c60ac402481f30b3a26f4416858107c211740688257163216ec36b86e31ebe28bc30b814711050b2e01384a309320a5c18f42c781fe002411a81170a0e0424013863b0c72128c24882c713c624441b1804700250b1e31e863b09ce03fc11a81170a6206240138639094612641638991063e0a6c25b8fb5133e)) (q (ReplayFast.packedGroup 6 0x11a0aec0c3008a13b40238b5b042a09e4138821f033618e414188a702a2175c31c8047042a229c31d89850c7a2604004804509da288c005862d080211640d28961086a0dc40ae86e70a7203b42ba891b02662f4c0d981b504aa16cc347415d8c7218f44c08009008a13b4511800b0c762f1c270894301da3cdc59e8575123623bc0ae8bd3036606d412a8f42834b0c04280419b808a002c31e863902760694276819b16b608543f781f31302184c17a8fe30c7201142768f3711de3bf408b41f3808a18f427a84f900ae257c2e782f712d5069600584ae8187002c2578047034a22c4022827904e2030c2e7805701e613d417a821f10a604ca061c047034a22c42818045050609c416080c302fa07cc17a8f39027604ca061c2c1008e0694458863b0c6e030c7db83a88187011431e8639018626021d4c04700121824298868b1286270409942c1808e00240d288b10c7a18e413c82710a0e087c4c041f38cf21b620d2c047034a1d8c4a541a584f209c410f8047001618ec31c8637034a16740f98575035a0b045b0833b842a06a2160c6370c761674281804500160a0c13f827113e6182402b800901e613d416081e302fa2424186c2f5095d0b06022800b0c6e0a0c13c84af05ee25f4468821502a2250c5ac41a5801618ec31c81a503e615cc2ba8395035a011c19d830d042a0b02186c49f09222d845a689f3061a2d6219dc047001618f431d82c1042a2d844f9860916b224fc36884de861b01a41ed42c1808e25240d48b6083e7011c5ee8f911291069631d8637010e167a0cdc04509da3bba047c04509da2842023c00b0c7a18ec023819b011e2f3a0cdc19b008e0694005852c834b011c022863d0c6e0c0418b8a49028a04d408f815b1ed62f62023c04703362f7c31e86390946127c24c8b8b034a0b942208bc507660e74146899f09e6266a0cdc27905060b040a88859008e2d8c5e2863b0c6e127c24881f303360c341ed8be31192160c46642c1808e2d8c5e281f303360c340e88fe90d9107ce5e2819b1205069631d863d0016138408881f3163a21640734187862e120a023c04705822f3a023c187008a011c2768bd90a62015c256800b0c7618e45b181a517c616a42c18bdf065615d20c3c045008e13b45ec8531030d069602384ad1371011e5b181a5178a066c5ef804703762a72023cb63034e074402342bd869e0bfa0d2cb63008a28445ec853100ae2f8c0d282bd0b02160c5e2830d8c7618e41c788f7034d0af60228a1117b214c4141827109920aec15a858d069e0744364817f021d06965f1827904e2087c0228a1117b214c431e863b17be16a43b1897e830f132415d82b51eae0d3c7b9816b14dd03fe17f82b908023c8a022c30d030e01142518499034a0c7c0348bcf060203fc31e8637057a2164176811f064a2f6445a8134857b03fc1868187094612640d283a9063d0696022830d030e06940058a0a834b0c340c3833b034a0af41df433b861a0cec15e8187061a0aec1dfc28f17150ea65719009178906961868187001618f431d82bb034a137c5e740f18c7a18ec078438d80c200ba1b9c3a107210c3631c86370932124413c827106190dbe23282571f050d8612b86188677061c022800b0c7a18ec26f898f06e62f3a199c3bb1f2d0cb63df882b012e2572193c7690fc6026c3ee430d843a109c2f3430780c20042175c0b10b6e190c33142cb8a622efa163c41504690b06005863d0c7619f2079c93f01e5061e31d863d0016061c26f82d9008908de0dd8a92846b08dc175419b801618ec31c885a830f061c0cd800b05821734022823515120b544ac42bd808a002c37242358946126418f8187033622c400582c10b9a18e409b8235022213345448612846b061c0cd84010b9a2a24373419b8b9a1264248842501fe0bbc0cd823501fd09a61788237864a3c8c15c423583122ae41018ad08337066c022800b1655062609b84f90bad061e022800b126e0c9415c83bb030e062411a8301054a0e541c68bb8846b061c0cdc2ef01fd06260c380ff1e022de20c3c0ff082a2ee2022c63d030e056c31b819b01fa002c19680451dd614ac1928269126e2f3a0c3c00b065a01141348bcf046e04e2022c18703e601120c3c19b01fa03fc31e863709461244141827106c205ec2958188808b09e4141815100160cb407f863d0c76128c24c8037057a0b1c26f823505c20c7c56a804504b2222c39480f3116e061c28383770a761b6c02e42c7857a09e4141815100160cb431e863711ae0b1c192852b1f710b1e0cd800b065a09a45e780fd01fe0b1c3658eea858f224c17642bd84d2066c07e800b065a03fc141827102fa0af4005863d0c7613840028111145a2bfa15ec8d70d962f3a134c5e1033508d6005863d0c7624b20c4c23501fa0a0c138817b0c7a18e408b8188846b03fc30f898914c907ce0058906833708d40cd800b065a2cdc005832d094612441af83611f7613ac5e7817703e508de10a8b5883e7043c0e881d316b1066e005832d01fe08d459b823704d20af47818bc703e63e3c13c804f077e01840cd41f3978e0a0c1388a6302fe05ac0f942bd80160cb45e7897315122232134c00b065a2e5c07f863d0c6e3ee4198852b02ee298a11bc00b065a04ec7f188d6846b088c07f800b0c7a18ec26f82bb05c2093459442238016) (q (ReplayFast.packedGroup 6 0x89a022c1cd04e6072a015c095060d002e1e282ae801318ec31e800b001200ac2a4804700ae2c5c0a0804501ca2f2202bc00900561524023800b0c7a18ec0348045127a2f22022c00900561524061804717a60114277811f06020bf40478045001213bc03e802b0a92030c0238bd30a62015c5af8bdd08020e4c35589c280d309fc13c80090056152409d800b039203ea023c0c3001200ac2a480450c7a18ec31c849f09320a0c13f8279008e05440e38069013e16a40798b0f0a62234c4948a0f04b213e42aa80f113d60c5c1d940f381e601a404f85a904fe0024015854904f2011c0e3828302a218ec0a081b9113503ce034809f0b5209e4141804702a2030c31e863b16b62bc42988ada813f011c005863d0c76027c578818116b103967d984e0813f011c005863d0c76027c2708111016e03940d582131549039631d863d0016138408880b700d2011c0ec876115d1027e0238045001213bc03e80c3161a027c46b8f0d016e074431f811112b60392034c27f001200ac2a48279008e071c1418151008a13bc03e80c3001618f431d8bd516c2270458c88670372044444c84e10a622f2a023c045001213bc03e827f04e2011c0e881e31286027c0348b610356084c56f409f96b206ac1098ace80d3011c0e880c300d214c45ad8237034d01a6047804703a2274c1e283bb0b52132415d82b7169e06ac1098abe808f030c31e863b008e03cc08b85a900d214c404f890d0222256a034c0f3022e16a4034808f008a0024277807d0186173424f8491144603fc1ed896710f20e641cd86c30b120e4c29b86cc80d3030c022800909de01f431e863b14ae243403488e2822f011400484ef00fa030c5ea8f73022e17845a04117864a023c022800909de01f40618bd501fe2e7c17f810d080204441c982a9151d03ce0ad80f3021e0572079c15b021e16a40ad80c3008a002408b80f3069e14242f08b3c81e7023c022800909de01f4061849f09220f6c7df83c50d86274c034c53113c1011e022800909de01f4061800b0c7a18ec02380f31dd6137c15d81b3167a1ccc0348b2d10ee0aba034c0c3011e011400484ef022e05740d98b3d0e6601a41a78fbd05fe1904200891283671784004415d8186011400484ef00fa2372079c047008a0024277807d001618f431d80f3127a2f2a023c08f008a0024277807d0c7218dc24f849112862d6407f83db1346289c02340ff8186023c022800909de0a0c138810f02fe0d3c07f40f3808a0024277807d011e18e424f849114ae19341dd83db01e62d6459b863f071e30642aa88e481e7023c005863d0c761384034811112a22d343c88b2881870024781804506aa03cc0618a5481e7011400484ef1422030c0018b4e81870114004863709de18f4293815b011e01f409c8a11042628cc56f83c5157d023e004804509de18f431b8b57011e149c0ad813904262b22047c045001213bc0478b950922127c03e83db005615245e08bc301862ee42d4863d0c7609fc1388bbf0596132c26489fb02220aec154884f1ee63c9c0f1408f808a0024277802b0a922f0403e8bc301862ee42d4808f177e0b2c26482bb056a3d5c1a78f7302d62982061c63b0c7a002c2708111001200ac2a48bc116ae02dc0968b08816f050443340478c7618e40d4838f0aa62762015c045001213bc79040098ec6030c256863d0c6e02dc06180470c7618dc316828304f209c40f9822300ae00241608547043e05745118bd516b603cc27a85f70bea0854787898711522cf40a881550056250c39c8bc703220ddc0d581b30b5e16c40eb840d0d1d0576111800900ae011c0228637050609e41f080f30a6213d41df83e707d6054446182f302b90fae7cc80471286059c10a8b2087cf011c0f982230012015c1df85f50bee13d4079827904e2087c31b8283115217640aa802b005a10640b580190e720bac3dd43e18e660efe111800900ae13d409a42f588020c9417f42c1808e088c00482f500ae002c31e863b058213d446d84e1022204d40b38b3f1286039c58b42c1844600242f88046844707cc06182230a8e011c16085f116be173c2e8863b0c6e0e4c1dd891486e30c0419282fa85831d8c02382c10c1a182c13c82710446087c31e863905062604283850511de25a40be817f01fa00dc024882503c218e431d89850afe24cc0f481df019219b434142c184f209c40618223043e151c0f980470c7618e45e98b5b0be208544c2863b0c6e06ac0e885a303520eec2a9838e84470b045ea83710b060efc02381ab04450dc61df863b0c7209e4138821f06e226121dfc2c10d490dc616081f3008e173c0d942c18932124402382c10b9e09e4138821f044608541b8842912d50ea610a813286e313d428381328583011c111821504f209c410f863d0c720a0c4c08507075205f4477422385822d6a0f9c371008e030c31e8639050609e41388bbf03e6151c5e0821f16ae17c410a89810a0e0b2c4778bb9044605f21b8c00900ae011c31b828304f209c41b884f5043e2d5c10a88a902a2250c774813286e32ee4165805685eb17c45e942c18c122d820f9c66b177d06d6013884083672f5445e8b5a8293052407541a581321ee20cdc8ef11e2173c475415d8c6e22c42e888d08187002c25780c3008a13b4023815d0be22f4c5ad863b001618e42ba81ad0676) (ReplayFast.packedGroup 6 0x1f240c884c309ea28bc3c4878f0dc616e40e6854d0d321e8206bc22f0c6217bc06c80db0efa092406f870f03360164250827d019e129414080d70bce1ac41338f790b92172c5e687c90afe153429881910c2a1bd437e8fa5145e17f40f6843d0f4215ac3e2426781be037426384dd001d07762f084d7002d035e2f784a1092609f413780d70c56189c2e384eb0a9217aa06bc0d901ba077202cc49301b209bc06e85cd00b2189c06b81dd8b2a164c04540d780b2126c13b85cd0c06036406d80d703ba027404d85d30f0507762e6849304de189c2bf862901be036c2f481dd0812099c04c870906ee0db43da85170f59102610483ef03ea126c13b85cd0c06069431884130812037c06780db094a0a040838645097e1b847bc85b90be61a3c26c80990e1206443da44d981be036438c81911041077624d82770b9a180c0d28209092609bc31486270afe13640ee45e981b2036c41180990f6d069606c80db0349136606f80db04ce026412987090f2a0ddc28c87b484cf037c06c871906ee0db441085171031082606c80db01ba1d2c04c874e83bb098c13384130812033c1f786450dc2077206bc5cd092609bc02c86270afe126c13b860301be036406784a50502037406b8f790bea082440f873512f61d7c4bc89770c6208e40fa83ef0322136439d8f9b145e02f4108c5b7014e3e9a104c0df01b2033c10482110336025c41f88410e3617a441e45f581be033c06d80dd0f661f343e5870f0e9a1f2410482110bd318c40fa83ef032228bc26cc6e303bb17c42dc40d78b9a124c13780590c4e15fc314849b04ee180c06c80db097e035c10b8209042213640ee87cb012e20fa0eec19b0afe037c06780db0c6607d41f785bb0dae1b7c3718fcb113e28bc2f481070bea025c231845f0e1e1f0c3e381dd030a148c2cd87928beb140c06f80d90e3611dc0c2883d0a321fc22f4c50301be03642d980970e3611dc1b6883d0a2e20ba2d9c50301be036c387847706da1f2428b87c289b3126c13b85cd0c06036406d81b50bea1f320dac097088621020cdc0d901b603743a980970e99041e31981f507de0c2c2dd40d78a06037c06c80cf01b6037440f873512f61ecc3af89790c62110c0fa83ef0b761b7c370889f08ee25dc28b896508c60db43224059893609dc2e6860301be036406780db094a0a0406e86b10c5e06d42d9881f0e6a25ec3d9875f08ca110c08385e9031606440c681850f3225dc42b819b0d4e3de426c84db0a3625e44ab896507de0dd401e86c101ae190c05380588bd3036c3d9849b04ee1734301897b088608e406c881f08ca095c06e875f01be1cd431780cf094a0a042f48a2f0dfa1b8c30d857f0c1a25dc7bc84bf0c2225e426b895706ea0fb43474611893609dc2e6860312f603743af83ef0be216f2306c0cf145e1b5406e875f01be1cd4250827d06ee11dc34784bf07de17244bc45e981b2207c232825701ba1d7c06f87350c5e128413e80cf03e2079c0fa81ed10ae24c44bc89190bc225dc1bb85e90b9207f42bf859712da186c4b883dd1e2117a625f84dd0a76255c36983ed0c891786252828109b23de2083c49b04ee173430180d901b61ac40da85b30f6625ec11c881f08ca095c06f87350c5e129414085030a8625dc283819106ee066c06e875f01be1cd406c881f019e0a04137817d02fe00dc0648931020e215c0f885c580ba190c34a40c983ce411406445b587b2078404541b581b2036c2ea85d1036916ce06c80db0b9e06960d288248b6309dc14081508b5f2b041848a2a8b1b0f147cb44f1850209dc06d80df09e1161e4e482b88b07160c674839f1bdd160e1ce83a119b916060b585108afb189c57b862a83fb07f42b585ca8aeb0ebc1d8807c8ac30784157453f85fa0de417f452d862e0be211dc4ef047514ae16882a28a4f0e7c1c8451589da0bfa286c2d30966138a284c4a509360c7c26544d582fa012a265c0df01b600c2263c0df01ba0042262c0df01b20132253c0df01b2128e1a7804c893f06dc0d444998be21402248c0c71f62197a243cfa70cae1e8a23ec2390bf907de25885bf09c9055e0fd81f70219054e0a9827502ad0e2600a800f07e60e2403e447783220ddc29d444f83ea0fbc0488fcf00b9110601d8253019110ae0fa85b8884b10641c8414d82960534034440d869e0bea202c4ed06aa0bea1ffc0f91fc6043412d81f700110fae130847701990f9e224860287c3179c2f685490c090efe0cb8f78876712ec72482fd05420fdc234844506f601f21cdc2b5057209e62338278873317c42ae42f391d217f2165c41507210b060908286855f05dc08742a9889a01f2143c0f7047a03e2141c4730c5105a6239816884ff0afc148427987e6030a138c31505a201f212cc3a70521090606f80dd0242003a11bc3870a7d089e25482d50dca0a8c15b82b5063a0de41f8822588de01f2111c61d0b39087e0308ad50062090c7c041f389de0bf20f7c59711cd06c623f8485090e174412581b083af07fc34d41cd83de15442dc41cb88e209742cd86268367135425741818a2a150a0bacf790a860576301811789d603fe46f860481e70ffc2e540f18ac2090425784eb0c050026004817481cb00242e240c3801216d204fc0091471023e0048f7c80fb0024253406980120a1a02bc21504323312023c22504da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c0f881e703da215c49889190bc208344bb86b106ee11940b486050b8e075c013857f12ae110c1f6836e82d303743af80db0f66036440f80cf0a9a15ac2b4896d004e10fc1f482f281ff035c06c881f00b2036c13b84a509360a0431a862f0c6228a44bb86b1004e177407f8f788127035c131823102d203743af80db0f66037c39a80d9103e0164250827d019e09dc24d828104d63dd43d186a11f8a066c7d281af12ae06d442b809312da060430285cb004e12fc26b811b12ee03841bb84f500be229400c8158836b035c131823102d201640da426381b2207c06d8257049e1ac410689308463036c06b87b301b2207c13b849b046208e448c8461004d06d606e875f01b61ecc06f873501b2207c25080cf04d63dd47e28fa50336255c0eb818112da0fa4243419b9f8a1a841f68408830315342b38027088617f20b4c0df0e6a06340c888570bc225da06bc05901be036406780db0336035c04b822d0e3605a423c848508fe0fa41f183ed07de20e441d8829107e06040c586b1036a098c517818d03221f64209883c84c7128406c81f103da1f64401856b03ad06d6250827d01b21bf437786170afe171c2a6856709b5062e250849304fa09bc2c985c90afa171a0c0c0d901b60914125880d041a1ac20b4c0d901ae025c06f871b045a066c02c827d019e036c13b81690fb206340f881810d6206d441e863506ee062c122880d041a20fc26182631fa2017c035864b10063d940d785bd017215340e7c0e1039d098e0f8818d01b2036c13b82810032006c05383271f4e056432c80e10ac602e20c5c1f1031a09ac0c586a1065906d606f80d90e36033c25282810a86145c161882f00a21fc41b68673048e285c2e24181833607c406f80d9012e1c6c0c6822d019e1294140862f0496062c517826b014e1bf4350805f08f60ddc30c883d0a06150a0b4c0d901ae025c06f871b0336016406780db04ee126c0b4818104c6079c0fa81ed101a20fc40185e1107a0ddc10686b1087a15fc2cb883b08ba185c37d8645036a11862b48604887b036406d8097041a1ac406f871b06ee08b4250827d019e13a42e488e7036a21042f384bf0a9a2f842fe86eb0dda227c322860f08ed0836250849304fa09bc2ca85c90afa239a0c0c20d0301078e13e826f03c50b0e25282810a32150a0c0c0d7012e05a406f80d90e36016406780db04ee129424d8281058606140c887f1107a06042a184130a06146c28c8829105e1ac41f0837508c2180c30c81b51e210b0e06b809702d2037c06c871b045a066c02c84a1019e28bc3d1826b0dde195c350840910520b0c401843d107e075c2a68569036a136e2fe8840887b035c04b80d90586200c0cd80df0e36033c0b4822d0f46195c13586a1081220a4209883d145e1bbc13b849b087a18142b8848710710b0e06780d7012e05a411687a30cae0b0c0cd448780da3e9a21ec0d7045a025c02c80d901b609dc14081b5108217f42a884f510060f7c1934413894a0a0426d8f7888130dd419ecfa7065b029c02f416981b218d4319883d0bc220fa06bc19b01be036406780db04ee126c3be870f0492035c3e6860502d215a42b387a10f8a08a40f6806f07d228640c587890bc21f240c88486831706342434169893609dc06d80d70f9a180c302854901b21df4124819b094a0a043e581f507de062c7bc87c9065a17740b482290f4215bc257416981b6037c387837703220fbc0fa86330a9a033c5178a9b04d61b8c7d886a1085605a406d80df0e1e03643be80bf00b905a6137857f01b6037c38780d90efa11043cb813502d205143e1803d0b6d0cb606d80df0e1e0a0425280d70f9a066c3e581f507de062c7bc87c9032218cc24d82770c0a153406c877d0492016406786b108ca081c51786fd0dc6186429885bc8317036c3e58633093609dc30186050a9a03643be824901be1c3c06784a5050212fc57b84b10b7a150c37187c9032228bc11582290f1e1e841ef84e082df124c13785dd121615f206bc0d901b61df412480df0e1e066c25285ef045e035c3e581f507de10242f3832d097e05bc0c5818503221e3c3cb87c90a321a9a0b7c5ef0bce0fbc0fa863101b6037c38780d90efa124c067826f145e2a6c37186ad0daa280c2dd857f0c56140c2d98f430f92145c28c87c30f2e118c01e833d000a05ba196c5ef03ea0fbc20485e70c62036c06f870f0926033c252828104de3de43e4819106ee28bc13586e30d423f1419685bb1e8615fc281862a865b17bc2f380db050212947bc87c909821ef437786e301be1c3c1bb83ef03ea18c406c877d00b2033c279832d082617f4244854f0aa202fc2db8f131f4d104e1f784a10926036c252849b04de17e421e842b0f8a15fc14a862b063e0b941a68514881318c406d80df0e1e03643be80590926033c252828104de102431386b108ca104c25f8f790f92064429883ac8827036406d877d08ca18c406f870f019e104c3e4819106ee28bc34786e30bf216f2209c0d901b61df4232863101be1c3c06784a50502150c28186190dee1bec37e8f65145e16f40c285f90f2e191428d836d0f85102631880db01be1c3c02c80d9019e12942bf8409097e16ec36b86e31ebe28bc0c5818503221e3c3cb87c90d4e146428186150d6110262bf80590c62036c06f870f019e12941408f79179a) (ReplayFast.packedGroup 6 0x10e40678093091207d406f8719016603be26c80bf9f361cec19e4093804e00f42f480d901b600ec3b8843904120164249827709360a0413784550822103c22b881d103202cc4108093017e147407f80d70c06189c5e681a509ea16642618327095e1f5c077815081af187406b40ff81b20ac41a6881509822eaa06bc4a109260f6a05fc3ef01b2036c3b8849304ee126c137862b0c5215fc2cc8ba709de17ac25786050ade15342b687fb0856206c0358fa2812700ec06c802708ae206405984d908aa2074104803d0bd20fbc0fa80df0e32036c3b8849304ee129424d826f097e024c31586290afe16642dd86e103362054158816309de02b648586050bd5024e25f803b09b203644108027041200f42f483ef03ea036c3b8843901be1c6402c8503015611dc0d286d304721a84056854f0aa213cc27a881b0ff6205c04983268167129414085170a8500f606080d90076009c06d80b3017e00f422a8459103a062c35840c181b200ec02c80db04ee129424d82810c6a18bc3188a2910421ac44128f7902de181205fc0d90076036c3b880270412128413e83e907c60fb440d881d102a062c358805d09b202f405f85c90b9607f42cb85670ff6202c0d2823300d607b412886c6817f017426c80d9104202cc06f8719050209bc25f84dd0fae07c402f864b0d4206bc36981190a7603f4281850702fa1fb205ec0d901be1c6406d8771094a126c00c801d0c92205a02ec4a505020172059c0d901be1c64252828106ee0dd4410881500bb135c7bc403d804e036406d803b0ee210e406f87190412033c25282810c8a1af424486ed0cea3d1439d8f9b007a20847bc85e109ae1f5c40a818d03e2102201ec02701b2036c01d87710872037c38c820900b2128413e8277094a126c2978191007a153430285cb034a12fc27984f5102e0c9c02e881b01261fec0f686810812006432488148127036406f87190126026600c805e812709dc252849b0502056419184b501da0a54271405d81b2036c3b88277050201b42aa80b30ff600640ac80e101da1f5c0f8811a807b036406d877104ee126c23e88250c0a159c2b4881b0ff607b4243403b804e082406f80d9019e036c13b849b0132116c384803b0d6218bc01e87b506ee0174301860507c2153427780930bd2159c2b487af0f3a10cc1f4806f0d7a2a1436284170755024e24d827700ba180c01d83e109de12a4302854d01be036c01380990e1200f43da837701b21ac4317845b041212940fa83ef017a030426087a90126036c0138099007a1ed422d80d900761ac431780df0e120ddc10483ef00b2033c32286fb11c202fa060c0cf175616f4203830a817b169c06f80db0e121ed41bb80cf094a126c25f84df0b7a1b843228093886a10cc3d58efb0f5d017602e80df01b6009c04c8709007a1ed41bb819101b200ec358862f0126116c1048059019e06942f3843717ae14c45e682670bd207d41f7868f0c8a17ec37085bc80bb037c06d802701321c2401e87b506ee064406c803b0d6218bc049845b04120164250827d019e09dc24d85030c321be437d889f0a7612fc0548603034a10dc32283ef0bd201742e540a984ee126c27583e080bb153437a8fa50df6033c06d84370bfa191411983e90f3a15ac3d7403d81b2036c01d86b10c5e024c06f80270132116c1048059094a0a0406e85431ef2140c25f80ab0c32069437b86fb0dfa10dc7b2803d03ba17a201ec0df01b61c2406781f507de16f432285fb06da28bc3d681850a361e5201dc09301be036c01380990e12116c02c84a104fa036406784a5050200f43da85431ef20b0c28b851301561e543d68051015206940c2803b06da29b4318861d15ee29ac2e38a670bd216ac2d68344807b009c06c80dd007a02f402e85e8817b037c06d80990e121e541bb863508b6082406783ef017a1a5c7d88440817b036c13b849b086e1ee406b8602807b024c01380990926036c137803d0c5618a42bf80bd0bd2030421b87b901af177405440c1804e08241f781f501be036c04c870906ee064431a809308b6033c13b849b0502041c347864509861b843c385b90a9a18140d2878d04660f7c3ce40bd81b2037402ec20d0316022a01ec0df01b6026438483770c6a116c10480cf0a3e148c3d6803d015201742f4818b0f620f8c1d2405d87de0172054c0db04ee126c21b84330f721ebc2af860480bb037c06d870906ee064431a80cf09121cec02e409381be036c01380990e12082406c826504ae02f4129824f0d621e543d282c3041a1ed42f48377089d009e06c80db01ae207c0548977004e095c12986b1058623aa013c0db01ae1ecc06c881f094a0a0405489770a863de405580270472110c28180dd0ebe024c4bc83ef03ea03fc06f873500b2033c06086b108ca186437d86fd0c8a28bc1b6818512ca146c47540c1894a0a042a180df0e6a036440f80cf0586145c4758965030a118c1b6868e817f11941b040ad82e216f2055c27709360572054c0dd01ae1d7c049897907de07d407f80db0f66037c39a80d9103e033c0c88377017e02ac05480ad1fa102fe06e875f01be1cd406c881f017a113a055c0bf06ee0644347826b01563f147d340bf8322030405f826b0d423f14108409381fe035c06e875f01b61ecc06f873501b2207c02c84a104fa033c13b849b0462)) (q (ReplayFast.packedGroup 6 0x13ac56e85eb0a922ab42e3803b1496014416181771552078c0ec880e8077005c56c827d01b209dc01d805905861fd42a881c90fd5016613e80d904ee21142a881c9100900ee13e80df01b209dc01f871f0aa2072438b4027802e036406d80df094a0a043b8877d0e06009c3bf85431ef202ac3c185d315c2179c161851700b1009e06c80db0efa1dc400b849304de009c569803b0f06174c2798ae10bce18ac2a585eb09de2b04037c2ed064a017e19b84c5149501760ad804a8077036406d8017004e2b4c2988acd04ee126c301860502de1e141f085070a0a13bc2188ac0804f036c06c8017004e00ec3c140598ed601443bb803d807e292a01dc49b04ee180c275860501b6036406e874900b6157c3b6877900de29c2013c52f01b2036c3be8771002e128413e85ef0ba613d457087690bce187427585eb15ba12ac2a485c715b21e042a885a90eda007e566869909c1005e250827d01be036406780db04ee126c06e8059004e00ec04e809b0e921c0c00b877f0c6a06441bb803d003e140c02e86b10152092c30186190f061bd437c8f5f086e08bc7d2889f0d2e17f429d83ef0a9a12fc2e5878080bb007c281803d01b6009c01d809d01be036404d8703002e1dfc1bb8635019e09dc24d805d00be11dc3698645086e10cc3c187790c0618142ee855e80bf009c01d809d0136017400f803d01b6037c06c8703002e1dfc1bb863500b2128413e80cf04ee126c25f805f0afe18743018783086e08bc27a86bd0d7e0c9c7d28f650bfa15342e58781098607343b386990ed9017e25f805d01b6037c06c870306ee064431a80dd0e92128413e85c90f0207d4260877301b6037c06c870301ba1d2406784a50936024432c86570c861afc02f8435086600643ba86490ef1007e01e80db004e00ec04e80df01b2026c38180170efe0ddc0c8863501ba1d2402c84a104fa09dc252849b003e18143c18437045e024c35885e704962f5c27985050a621dd43bb8bcd01320fa41f183ed07de1de43bd87730f020a542e384d10b220c3418f409981b2037406d87490942033c34b868f1ebe079c0fa86170ede1e042bf88e68127036c013803b013a036404d849b04ee18143c18437007a037c38180170efe0ddc0c886350926033c252826f0c5618a402e854b0bd61b04277864309e61dd404c832080bb036c06c80dd0e920f8c1f7877b03161e0200fc03d01b6009c01d809d01be036404d8703002e1dfc1bb81910c6a03743a48059019e153400f8783086e08bc2fe86ed0c8a0fa41f183ef0ef21dec3c0856b03161db435881ed0361007e01e80db004e00ec04e80df01b2026c38180170efe0ddc0c8863501ba1d2406782770936180c2a4801f0ad215c42b787810ef212bc0fa83ef0866177432286b10496081c135401f893609dc301803d01b6009c01d809d01be036404d8703002e1dfc0c8863501ba1d2402c80cf094a0a04137876d045207b402e86b107c2092c277826b145e1a8437e86190a0e1dac0bf80370b6e006419081550eea007c193405d81b603643b6849b04ee180c2a480df0e060ddc06e87490926033c137862b0bba15fc257855f0aca1de43c0843300de041c2988a90807b009c01d809d01b6036404d80dd0e92124c13b849b04de115422c8411081e1dec358803d0c5618a42cd8599174e1dbc27784af0bd618142b6856f0ef21db403781a314f100f606d80270076026c04e80d904ee126c01e822f04521e0c3b6860500b715bc078403d8076009c04e809b01b2036c22c86b108ae1ddc291876b048e140c06e874908aa1dec0c5878103ea037c38180170efe0ddc0c88059019e3d0c26087730562035c0e58ba1021e00145a14017804e00ec04d809d01b2036c25282810a86005c22c84570d62145c3bb4017804e00ec04e809b00b600f406c80db094a0a042a18f7901561e0c11784370c6212fc06f80dd00b2033c32286bf0dda19d434f85fd00ba1dcc166828901261e042f080168127153406c80db0942126c2a783b90ef101762a680d901b6129414085431ef202ac3c184bf01be1c0c13e827700ba104c3c087670aa2063405c81cf0ed9016e06c80dd01b61d241f683ef0ee601743c0403d80760364013809d0136036c25282810a863de40558783045e18c428180df0e0603743a48059019e11ec1b683750eee1dcc059851b00ba1ac43b58781049606140fa83ac8077009c02c80df01b2033c06d8277094a126c140820900761dc438c80c1007a17a40fa805b08f60ddc1b688211032150c059851b02ea140c35887ed034a09540c282390759016e0138209007a17a41f781f50182036406d803b0ee210e406f871900b2033c252828100b61ac422c864509121bec04985430a06186413280be8127009c104803d0bd20fbc06780d901b600ec3b884390182016c35884590231016e0138209007a17a41f781f50182036406d803b0ee210e406f8719019e129414080930912016c2a180ee80b703040138209007a17a41f780d901b600ec3b88439019e024c2448f9b0e76191437081f501be1c64252828101fe206408d8f79058612fc05587ed0b7a06940c2803f0a9e102402d881b017a205208dc0d9007603040138209007a17a41f780db0ee210e40678093023312240fa80df01de1c6207fc0c1004e082401e85e907de036406d803b0ee2) (ReplayFast.packedGroup 6 0x31c00d406d8036092422d80590032005c02d405f80b2006401e801701b6006c06f87270e5a1c14124845b00b710e411684910161016601e801701be09dc252849b050228ac0aa814500b20c842d7872880b3036c00b803d050209dc0aa8a2b028a037c393872d00b21734382822d0872006c22d80dd0e0209f417384ef083e1aec33380af00d601b4392872b168e072202cc0df04ee126c3018ae10ba61cba01ec0db002e037c02d80170036014401e813480a300e4525403d81be036402e403b81be03740074027896216fc26f401f896216fc270401d882a0bba00dc017004e00ec01e801b003e014402c85dd093609dc30280df01b602ac00e805b827605140178a2a803b128430e827d0b921a3456680df01b209dc14081510e2a1f9426087df00be28ac00e879b051e2aca02cc49b04ee1814569853102de2b32028c017007600f400d801f1582014428180438c3a010c56e40518bb6177424d82770c0a14bc249826f15a618ac2988acd096216fc26f805900a205043468aa080b32b041829027156501465698ac1094a024c04c8a4b098a14241698162803f009c00f822d003600f401d8017092609bc0288ad30c56152c2f584ef1582016402d84f300dd026606c8277094a126c140832102aa1f82049c33705d9016e24980df01b209dc252828110821c843f3843902aa00641758037066e0d8c41a4059845a037c06c828104de13d4098814510821c843fb843905d600dc0bf4051804e007c116801b0c0e00f401d80d9002e286c250827d019e0374281861d09d62b742f584ab0a92171c56c8051159a16a429c8537107e1d5c21c858b0b1209140f3845507c61a3a028cad9045a14bc06f80d901ba12fc27084df00b2014441f8757100e1c7c21c806b08ee22540574059955a09f413b81ad038e048c60c8aa880a3037c06c80dd00a221043908759101211dc03586d30cca02d2028c4a101b2126c27985510a9e1ff47a98800803f006c01e803b0a5e036400b84a104fa014430e84eb15ba016441285eb09ea12ac2a487dd0b8e2b6441185510b52007c3fd405980b200f402884eb0036187406c80df0e3200ec0138017094209f413b849b0c0a02ac56685c91046130440a805f1456007402d881680bf128406f80db094a00a417f834d05c9016e252849b00321e6c1914059807a014406c801704ee126c56080590c0a017c02d881680bf13ac182879b1565016e27584a509361e6c18f4059802e0364560803d00a213ac00d861d0076037c38c8377004e207c21c80dd0e9e286c250827d019e09dc252849b050209bc41285eb047213cc2a48817066a171c190840b104600641f78f6280a3009c06c881f0872037c38c801b007a00ec00b8493094a126c1378ad30c5614c4566803f09de17745608825047213cc40b82ed06420cdc00c82ea807f152c13b849b0159006e01e803b002e036413b849b01520f842f38ad309de006c413850700b21fb200dc0d9002e00ec01e80a915a614c4566827709360f84277802701be0a04137822d00a210e401f872300b605fc01b82eb0032006c0aa87e880b7036413b82810ff2059c0988aa90fd219c40a8403f958200fc5694059850209bc0bf84c5050209bc0be8ad30a622b3424d82770c0a12a4297849301b212941af805905a6143426f81230ad229c45508151155a06dc0a087da80b32b045598305030501465698ac101b2210c01fc5070a0a10c201ec01701b2124c1378ae1007e00f431480510ba6174442140518faa207a01ec0d9002e2b8401f85f115b200ec27a849304ee0a04137803d00b2207c3ee87ed0b9e014441340598926036413b828104de174c2e887e30fe2210c028c6270a3e014201ec0d9002e2b8401f85f115b200ec27a849301be09dc140826f00b6174c2e8871b0fc6210c01e862700b220ba02dc0d9002e2b8401f85f115b200ec27a849301be09dc140826f103e1c643ee85cf007a209c40c862700b31474028c547095e12e40a8403f81b2005c570849b04ee180c01d80271436210441284390baa08b4426803f041e036406f87210322033c13586650162006c00e8500807f037406c875903ce07d4408820d109500f60ad80df01b20c9401e403b802e036406f8277094a126c140803b0c062b8401f854300a2210441287210baa2134161851700be00f43fb40518502129406c849b04ee00ec301801715c200fc7bc8543092609bc2f88ad900b2207c2e78051104d016624980d904de174c2e8884300a3189c289890a807f208441e85d3108d00ee01f803b004e005c06c827709360374028805900be1d54423805b0c09017e06c84a505023de428b80ab10690166275861d01b2128413e82770bde17ac2a485c715b2016428b88330aa207243ff4051807e00ec00b810515a500fe01d801704ee126c1f084ef1582037c06d82ed060200c42d7403b804e005c06c84a5050209bc192803b007e02a42a18ad31092142c3f984c502fd00fe19280df01b21294140805f0a863de416180511496024c390803f0fed024e13b849b022d017e19280df01b21c7402f87f3007b014401e405f893609dc06c88470c0a03743aa860702b6143c569805b80b620140358a7080770c9400b849304de17bc2f3803b15a618ac2a585eb09de017c560403b8bde179c192801701b2128413e80df0c3a))) (q (q (ReplayFast.packedGroup 6 0x2a3c0ad81110216001467e4233800605cc25c84b5095234e45468c4b073a0d4c1c8840105fa0c04072828d057600aa0b9c2a7000605ca111c213026d07ee0f0810882330e7408c417383ae038c18084a900c205cc17f84c5009a11b40728fa9005505ce180828f06a60aec263802b01c9014e03084b106260c64254835505fe131477e8053077e05dc0b980e50852149401580950bbe0fdc1fe800f0aee07ec09740bf873a02fa104c1151561075e07181978952088a071c007195a001c03784b7193e023c62340b581c60a3a047c4a900cf0e7c05a852680670784086400780de001c01984b7194601bc00380330602204c2588cb680670c0425b8067006631b2033c4b11026065c14940158282047a003c00718e6050464c89831891001e03784b70962075c0038095002a00ce6498c45005b05044c1401589520bec17e8469005a0dfc1b280df064a050424a80e7022200541c482bb07fa0a441cf84290152002c627400780de12c425b84a905fa0bec0eb802d06fe019c04780350276001c104402d806600c4121802c800f12a417d82fd080201bc258837f000e023c01a813b01ce01e40868391073e312c08a8c4080cf075c033808f05ca00d400a813b1f65082664989831889075e61f8c6d18ea06961cf827e80cf019c1bd8010817b06ec039406f895208cc0378caf188e02f464f8317041232b2037c06f095231cc0d282450d5e0c5c17e846900be0d9411d8cbb09521abc02f84b3196e0c5c17e846903ae05c41db83f908520fc40548ff5197909160378239817a328a037c4a9046601bc0d280bd047209146224239846602f403781a5095208e4122c6af062e017c17e8401072208ee1ca81d7853e0b7c04781d6847308cc2548c93194e082410680051902049408681d11f3d08ce2548061044608342c780dd00ee0254026835301c9088e03082fd0446087a037c0bd00de31b2118c39f052108be1808afc82a30544017411380c2044c56a42298916125c1af4053895211b42358053077e1492112c1bd2031088e225803081c7038c27f421182b63bf2107c4ab09520bf42f18301202d083618b84bc84130e846fc82fc840f0e741cf8d24817f12a405f420588020dca100c3a10591065e1cf8c4a805b3e04016844b05f900be017803308a63e0204cd047024a042c0868099032d07fe072807d067e0bea0fec34b01c907c616c801483df036c06f802e83db055c03440a5814a02820f1c4170dba0ab4178418b8956062a0c0c18118d1077e109814110a23e4a0eec2131349075e529803481cb0c4c07241cf85ae0ada0e6c21303973e2c0d541c784263c320dac30515f506c617f853f0449065e1588197036106960d28c4d036e326a0d8c2b109ce0df428d8542832f065c2734119837204620d7c391192e105c62a41a5837206f462141a38372024a0cdc38f03230eec81a418d842606a20c5c61d0b3d024e04980e8830b049400a41838956078430e80ab021a167c1e884d303fe172a0bac4a9016a0dca063c61d018d02f605e817483030014637417582ea06045778cb515de04640dc8c96830331cc6388391082e31420bac175018232ec624817f837a04620bac0c118e505c6222844d05f902f60b880bd197505c61ce83a7189105a60dc8c1882c70d0418982fa8237272408d416187360bfa0aeca751919056619286a88237058414841198526157427c80ea822f10547804107842a269207fc34d208d03ce2ad80f1877607442d385a081df06e480c40c7895612a406382fc81cb0c6403e40d78852005a06ac2170351033e1a680c9856a0ae417d827905fd031e18c823a818312a405c40bf9bf20bfa05ec39d073e313205cc391016b0a4c200830105f900fe06a803e81670b3c13840af87660bea056c01701c9017e1bc805e8157152c7a540a98a96088a04ec3fd03ad026e10080f281330fd40f7406f800612ec25b8c79187e01bc635409382220f1c086406f80063c2c1098c5080db05145f2405f892e12741bd82a1053e12dc1db405b885e122c216405983c2043a021c09103be3f2c329403f87de07d4349403d85ca004200dc3550a29006610a8136802f036c02c80df002e04ec017401780b2005c18084ca802f09dc140805f02a200f400b80df093600643018ae1007e006c02185d30b9e1ce2021c7370baa1d1a00dc03f002e2b8424d82770c0600f4249826f0c52189c02180df0a8e006a021c03d002e037c021801b95b217c400d8736808709f413b828104de12e425784ed1582105419a403f802e2b8401e80df0e6a006e10a8aac8033006400d8043007a037c00b849304de13bc17f80b30e7e016c569862b0a6200fc566405b807a037c00b827d04ee0a04137861d069a2b7455d80d70e7a0f1419a40438032005c1778ac0803700f400b80df04ee129424d828101520f843a0854315a613bc00d873e8033006409b401b83062b0200cc01b08b6016400c803d002e036c06f80dd0492010c02d86fe8087006c00b80430492116c2e6806d083e1aec32380c680db10dc280404384ee0a0400b827d04de01b40218403066901b61028aac808701b400d845b0036092401e801701b6286c24980df019e1294140826f00de3ec4021854315a61c4404981830a6614d406487130d2e1c1c31583e30b361c32021c0170a06010c054406f802e) (ReplayFast.packedGroup 6 0x2bbc6ce81a504d50ab614d8025055a0afc11881d6855b0094156429b804a001c6668ccb14f60a6a156c2cf096a0ab2167c2cf1a9d07560ea84b509723b6a14dcff305350b3e2588d52855b12e46d8429b853612d42588ce88537339425c8d3884d7352c25a8d9e8233338425a8d2c804b00b401281dd19990096016800704d60464012426b94f607746654025800e009418282ef082e0592128c39d059108360028dc483ab38242588e0482cb333c2588cd2804b34bc2588d2c802b12e425b8d46800f05940128015000e376425d8e62800f00140038015004a0a6c0ea84bb04d507560ea8025002a0b320b2c025002a0ab40b28dd9096a08347434165800a0754012801502ca0afc12882cd9a9a084c7858ce282cb075400a8165049712d41254165804a00547078d4d1b8e084c0b242ad83aa009400a8007181612d461a82bf04a2308214dcc290976302a0eac015004a094c1218007041a075212ac0051b8d094e1298e1309763aca129c4b9096e37a2121c2431c2612d476f4243897212c470741d79a9a12e46d441d5987212e46054025800e005412a8c21004a2abc6834025800e00540128c2103aa0834075ce8b09623a1a02ec213093d00960128015000e017409f89831a2e12dc69b4025802a094c09f80eb036e083401241d59d1612dc731405d987212dc61440259a6e12c46994015802a090c0eb800709520ab402e84bb096e336c6a280251bbd017600381d70486005415684a91ba612e47348d011ada00960a28373014e100417e80218602009200ac0e10486075c0038021096e054c02e81d5008a0a6c0de8014853704fc0028303026a3cec67741d582823e1c5f8405d853604fc0028303026a04dc79d81d4804335b460d8d01014e04fc00180051926389c7c98021026a020c02a805c858718742f642ad980a12ec60d429b983612dc613427f9aa612ec6c442599cca12ec6ed424383ae090c25882570181090e12c81d70486095c13f825702ea3a4212cc24303ae34240378d0c84af0e7c1ce8d0c8487030425c824303ae0e7c6848cdb027e0c3c05a424383ae095c25a84b10485095e00381d717e206946114243800e09645f88c0502fe309a0ebc1d7097212ec12b824309760014135c145083a04dc0ad82131fb6356a121c007185a090c0808bfc84af075c12b84b504ce051418781371026084c667425783ae12d412b41d784d6075c12a82ad0536011416684b305850b366f7858303763c4c6a342c3800e054c25e82b1037600561d084a900290ac61388d52802b051400a8372855b12dc0a282231a8d0a6e66082718426086a135c1d704aa09c425f826b05330c3c149427184aa075c138827f19ca353c0538145061e0092138c20d04d70a241cf8583096233920ebc255000e09ac60384b7181e2fbc02283a10376075a135c00717de099e1cf826592760e3a03cc0790219098e20c82171295095e12a8257057e001c13184b904622fba131c25504ae0afc003829104b30e7c1ce8bf484af001c12b8c3b073a05d45f9417382e6386212bc4b90962303212ac253000a04fc0758303026e04d40db81110426056c0858cc284a7001c0ee802d17d90836187881283af12a41c8838f08020bf414d82970556247a037c39d04fd005644b840105360bf2003c007096e12ec259806e800f075c00380151cc5076e1fb83fb060d01be001806e83af001c00a8d830426001409b813903b638ea037c2a7041a075a003c003000e00540378005193238b4090810d00c226ba003c06f000e12d400a824b057e09461288213000a3c2c1228cf684a30964666424b9b4a084c7858d32800f001c00a8da9042606ac00281d102723db472d424582420da20b2c12506d101be003806e817f00146e54007897202fc00a8de9096212e400a80071c1d02fe05f801502ca083e7318197805a345a0b2c4b9000f001c0cb83011025031e0db80e8817f12c400a8da503ba3a1a003c2a7000d014e0ee8cc6802b005425d84b9096a02fc25480c702ca34047338e691ada399429883a106e610942008e6d05fe014c1074165895612a41218165074206ec1b9858d1e160e3c0d3855d0ab6100410183bb03a217bc2f885a7047717ac2d08ebe82cb3aec6c482131dda04e409b81db1c81031e00a84bb097202fc0b28d011cd235b41d084251cda0dcc1c78401078a031c7354165802a12ec25c80bf0486059408083a11e160dcc1c7821508020f1411d8d8c82cb36241098139026e056c0ed8e4102ca329c1aa8efc8487331c1098139026e076c121423b818e362a00ac2a704760054037415f84060416200815f0ab9014e1928104802b12c402980bf054e00546a38ded1ba637ac00181d70602047c109813903b63bb46e040158962014c05f82a7048a399c732800303ae0c0400a4245805a0912029c05300df0a9c001806e81c7084c09b813903b600146e04053854e000c071805303ad09260a08690848f07646c54245854e08ec05f8cdd198e077468040078006001a121c00519e108fe6c682131cd908ee18b800303ad08ce211836482e712ec75c40bf811e12a411982fb06020bfc0018173097212d411d80bf057e12e462682431a762a3c08f8111027603d411f838c848712e40028cfd02423eaa11dc0bf1a7108ce001817304660afc14c8325097231341aa8d3b1ee6)) (q (ReplayFast.packedGroup 6 0x129c5828a5f0342000418f408f828607fc11b8e890a62023c15a82b90576021c0b04237828607fc116ce2d00022d547448c99069e059c15a82b9111e10741f98e8f184207f627781fc83ff07340ff421186261aa20ffc0731df207d61918dc682f7371c0008c72828707d40bd400d801a016402486a908ea050a0fac073200a3be470140cf89da033a0ebd0051b3906be07c81af021905d62f781ad0af5030610b8948811f0c941a78581193101ce047800700e6030466f8d0303ba3322060c007011e01cc6648d21097234941288d1f040e0302047c00700e6023c0ba802d1add05d60038073011e36441cf8d490972365c49281751b1d05960008c58811f001c04780731ce20e7c30080c11cdd02c60008c94812306ec6fe408f8122077404780b0823707346e140b1800e01cc6fb84b904263c2c766409183ba01cc00380b1097202440038073016212e40808ec2816337dc4928df4812330dc4928ecc80e701cc0488cc500e6024468380b11a1212c4686825704a2030468240b180e6024468384a914f2180416c8d05019e342c05880c8812301cc048816480931aa4006804900b102460bf809081d70f6453f4091812203840398289023603ac743854d074e06f47898c21059e00041868238823701cc5aa84a903ae046c06441d780e605ea048c0730122331403980911a0e336c25c8d0d04a207fc16c416582fe35ca048c17f00e63764048816502f7401473e416580e6097464c80011c5a0bac08dc32504ba0d3464c82f31d1102466ec84b51d0d02360b5888e80e701cc08d8091198202340778164811b01cc08d8091198212a4144808d06020c14665825d02260bec61e8cd101630c941794091823601cc66684b919a60e7411b8aef199500fe319803e80e700b40bf807280eb12ac1ec85a080e7046c6a684b51b4a075c0dd83a71e1601d403982ad0526156c2ae822d088607d41878091122e02c208dd005048609741908297065a12e40bd8211073a046a108c2131a760734108432d84ba12a4144811303ba339c10981cd02723bb40b58c68852f0c84121829704260cb40bd88371a690cb60ee8ce2864305fc191832b0972084c78581cd06410cae0ee8327839a371a189c31300b10c8e10981ab020604e2121c243042604e40d5815b03a2040c0878cf484870c8c070817f04850916109824484870404121432382fe0774701400d83c20f6400686a2864305fc72d431f9666033c72c431383c20f64351834b02860036086800d01150c36030903500f6163a0b6c16d1ee50c2e15c83251e8d0bd60a28c1085e705ac7b942eb8952090406442e59ece2a3a16ccc4304ba3412167c0991c590b361ac834700f90b1619b8eca855b0b141d182908537046466442979a560974624428d8892109a135c3d306ae0ae212ec4a9034900962548a95004a3132129c3bb08020adc17e82bb06020a3211bc4a90972334c1ce84b5199e05ec66885310722100417f8325069e160461e41ff897234341ce84b51a1212a47f98d0502f6342c0b5839105ea3dca0fec1fd084610840ff4099813240d2118c2131dd907f617f81fd05f9073e1e681ce82f712d4254834d019e068415a826f0502129c2a2817b0a51084609c8eed02d632320d7c1d106550696253802483430904067417f873e2c1c1184161962a0432044ca7f02ee0abc1ad808882270d3406782fb093612942788322816b168412e8282811b050405a4053879a0ada012c40d069e0582003c02500a612ec0468e63000e009402984bb011a39846b684171a0212e41b98e68811b014c25a8025000e023473e8a7b1d0d023602984b9004a001c046892500a6001c01284b5097239fc0378e80811b34147f98d0c80a7014c01280071bae351466d8dd9082e0dcc6ef84b7124a374a009c541046e06840cf801280a7014c0468025096e341c1128e8a811b014c25b817f03c6014c25b8007004a05fc0d28e81037a0e840018f1300e616340d78c1f011a3a0c0028e2b00b20c1c14b8112834b014c25b8007004a05fc0f18d0482ff00946bc8225198903c6192821118a9014e012800700a639846b681e31cc5014e02980f102fe09440128c371a0d05fe0128ff31ae503c60038053004a39f4682839d02fd014e0298305004a03c4300881301d503c618280251af212c44098d7480a700940038e81096239f468281a51cfd00960788053004a09ac25d82cd04a509ae0788053004a093668b8d830202094a0eac30115a903c6029800701e212ec25b81d503c63384125c1011c1107560788053004a001c12581d481e303c40298025000e07546f38d15042612e47858ea8849712ec029824d19820dcc12584151aad093625b84bb1aa503c60f18053004a12ac663824d074206ec1b9824b0b1a0e3c2ad81a7082a03c475f424d9a8e12e46c4424b83760e840afc4ab09520dcc0af8f0a83ab360425d8d4a80a703bc01680528233050407acf951f3d014e02984b703ba334a029c053004b0a241358213023212fc15f80250a9a12f411181a9027606b407a8111099a133c27b85530519009608c82bf004a001c0ea8231049a090e70184b91db1075608c8025000e29ec69784b919c10466135821302323c2c0ea4119804a09ac0ea8007023209441258ce283ab09ac012800703aa1804121426b804a001c14d82ad074e) (q (ReplayFast.packedGroup 6 0x35ea03cc185024a01e205cc0b9016a01cc09980c1044104ce03f84ef016a01cc0608cc3034612bc2a48cd2818302d40048005199102d606080b5001204cc1cf860104ca39ba099c1f5018301fc2778067035a081c03980c1016a04cc0b08d08835b01fc2778067018202d47e38cda818302d411680c10c0206b20fac0b503e9030603f84ef00ce0304116c0b5001218041038e6e826701cc03f84ef1ea202d40998d0e840f002405a80b91a0506b60028e2a82af00146df40c1850e02d60ab80b5073e099406081dd016a0e7c00482c91be9030605a80b9873e01fc27780b8816b01fc05a80c109de06b405a807f018213bc0f181dd19c106b60f18242818301fc0d6868d018104ce15f81328183030405a8207078a07744a88073045906b605a820703ba01fc03981ad1efe33a2103c1dd00fe055c0398f5119d506b61e289508267204c1b8800a8183001405ac00906460734679408f80e63d4203fc0c100fe335c00482671b3501fe00480c100fe35bc103839f00e6045c6b88067095a13b41c7839107760f142008293052235ec18082bb057e0be46ba80b5011e169c4cb8d7880ff01fc133820680ff01fc10380c1001204cc11b8d8e8267085403984ed1b2a041c6a481d303a206a40d680fb027604cc0ad8167021e357203fc2d9042a081c0608073022e06a40d681b700fe352a16cc067040f081c0608cc5042a074c0e880051f0a330a160c383033f067c2a1420780123324060c20701820b041338d10858307340ee8207018201cc0028ef91ba1081e06080091cf607740ab8e008183030410384190a4e0b6416080730242336a16ccfc705810b3e27687d0858310642938286840f07341608207042e106414b8073117a0b3c67f42c1800a0302103c0c108323cbc20c80050a4e33f2060c009052e340c0e680c10012086414b820719e60b0400480730a8e12bc27686011a3d081e004820708490b3e2a382ad855a0e42163c5470b7e15ca160cf0f1a4d030614b80091a06002414b841900e6085c69180c11e5e0e446938d25072a151c0ba42ad872a05d60d481750bad0a5e1cf8424851f106420b8ec6850f00146774257865e27e2129c4710c490946277868c83e340d4096807b03e1090e0398ef9199508e62138016846f1054293422d99fa048467442219982048466141bf882a38c44c940d784de126c13b822101ad05fe20b8e5481ab06ec06a4143842a072a024c34f0d5100260248237037e05fc11c8009028608b211cc0cf069a07b45aa417fa00a06fc024817f1cf900267e38008846f050c6b981bf801200b4024414382fe01260a180491a0d044e1a78f9d125d01260df86010092050c6778d050012050c11c80e10512044c11b423989da08de685823582823caa0fac6011a0901260398049095e06fc0a1800901c20a2480281f50226341c05c8d0b04ae151c2a48d0f1a22106410c89488093050c68381bf0c0207d427784ed0286342c6888419043225240248d0e83eb050c68241e5869e0ae20a1c143037f00240f29005037e332a0f2c0091f8e330a0dfc1411e5607d20a1c1dd001102d605a859c811f16fc01384e5033e2c2a004c00902fe023c0df814319b1030620c80c0837f00240bf814319b607346608143801205fc0398009011e06fc0a181e4842313bc17f41e59df233ba0dfc17f1986050e03981218482048207fc4eb1efd023e004808f01fe06fc0f2814303eb334453880ce828706fc0f281f503da0d340a141f5869e129c0678cd103db0e7c2c341bf80e607940df81ed095e13bc0bf8cc502ce07d20f6c07302fe33140b381ed0a9607d60008139042a319a0f6c001026a04ec07d81ad183231920f2c1bf00e605fc77c8001188506fe1a782b505720aec1dd8393080227bc17c414380023182091c4ef1ea103fe00480ff02fe332c1828123058e335a091c30500ca0bb40ac8cd48217000462d40ff811e0024300817f00e63be4682408f811e03fc08581231981042e173810a8247023c66d800901fe0a9c0918ced0832098c10b842501aa3e3449788bd0bb2175c1cb81e50c1617dc0df83cb0d6e19fa091c07309de12bc2a48ce9073a0e3c129839081ff023c0048ce1060a08d420b8cc0811f05fc004c00900e607b407f81f50286023c1218251069a048c15c80870219050e039800901fe050c6d282391a9907d676e8e11177a084472c40ff83da00240fa808f048603fc1b541f583da00240a18da71b4a000411b8c5c83db07d4004825b0a0601cc1b581ec84b735341938dd883eb03f40fa850300120dac74383231b4907d66a681f51bb1094618f84ed1cb1090e76e8bb7019d08e656382111ac107b65db8e5702430b047ed81211fc6043407c819304b607b211bc35b208d0846338812307fd06be0dd839882c319c4091815b0791042e5398ce1019e339a004c00902163334683815780e63be2085c00919c5023e58280cf1c2100260b0808f1a9a01cc09080f901ee043408581af02ae096c00441d79c2e2a3c56b81d282c305840eb8503019e13b418f84a703ff000452f41d782c2023c6a68d6103ae000462e41d780e60d3c15a82bb051e0a441808395074e103417c84ad09de369c6d48531151e132408885a7050e0f9c2b941a1838603ea0b0c08f03ad00265aa800880930124108408f8286023c28180cf09da) (ReplayFast.packedGroup 6 0x84c62b410980e6398c0398d6d00e6081c17c8c93000e397c084830d818a399c184c14107c9042603981091cc1081e0398dd3040e35b2069c38f07760adc15c82bb064a034c54742f9836601cc0038e5f04ba39840398faf1ad90b060a282be840f01cc7318073000e397c17c8c93058212d40708073016603141928e6702d6081a17cc073000e397c12e82c19f5e39820d9c0731cc504260038faf1cbd026611384b1096a0a4c039810903a202646f78feb1ba50266084822709620a4c0398099023239a204cc1d100e6001c7a78e5f09620262084c4ab0952089c08681b30212089c25884b500e6001c6f28de9056e160c4e4429380e6001c68982c11a3a0a4c0398cc700e6345c03980071a263ebc68a825d05f10b06039830919e20b040e68cc6861301cc1608f0f0426331a17cc00118890b060398d00852700346784287896201cc00382599d3e071c6bf422780e6089c73282131b09089e0398d191cca06a40dd81b71d7212e46f5420780e6081c7b98e66840f01cc12c40b3856a12a415c82ff01660bea0cac4e50582137a0c9c193032a00ba0f3d01b05aa09dc113404383ce010a0cfc54d0525037621180dc804f0a8414380270b7e123c0cf820680db050403642d983760b62166c04d06ba0b32149c29307420e9c73142eb828a3caa16dc25f02f902060488e770102375216cc1b71c3906c60a081b0812302440db81b91a4902460488cde859b0d2403542c9800a3642163c44708ce01aa161c2df0caa0fec008428185020ada15fc309023d0aa60b58ab6853314c427d4295897601cc7584183813e0a92066c183028d022e066808a8527341c686839d1a010a46188806a84cb13bc35781611e620dec132428b867e3b4a069cf3b1ee5013e069804e850f0a8c013838301850a062378016824b12cc81a8aeb0dca411c1f8844d08de0494035427f8976048213ec295043d09ee18b86e484f313bc3cd427780be3b4a137c3d506960aca133c1bb1831099627780c3052a108c17e407985c201e2121c4ef1efd08e66fb81b91d9908de10a818882df13bc0b7422787aa005a10ec3f300d507fe10a8ea2837b05040de41fd870201aa0f7c141028a30220efc4ed03930c5c04b41c5800a37520dec14517ed06c60a28bee82df108417e41639a5e06dc740414f84ea09ec0e4414d8a62143a099c54b09d60b0a092c37901f70b6c15040e59b5a08546b940df89de069206ec125084201aa00bc01702c5036e00b81b08193005c06440d9802e0b3206bc01703f9033e00b80e4818b005c06740c3802e15d205cc017029902ce00b8278815f005c113409f802e02ca04bc017015d01f600b80c280e3005c04f406b802e01f2034c01700d101461978934807b152c2d0403b873e0a62014cf090549005e00b80df01b608dc01d8029169207fc0f7403b802e00ec5a4807f16a900ee00b8a35028a005c01d8aed04ee0a040aa84bb04fa09dc07d8051039100ee00b8a3504ee0a04070814f01c2005c556827d01b609dc53c81c5014e1e2c0de805116b900e609f8690802f005c01c80070079005e13b826f002e00e415380dd01b2128424983db0116074401d8401035601ac1098ac680d70e4c1c883c517b60e8454c403d8486035a01dc05101ae00ec05c82368077128401c82a701be129406e803c8073128413e849b0502099401c807f01ae01ac03882390d460f6413f82bb076a00ec088809716ee04bc547848116f9025e09985bf02de3da2038c2650072014403f8071170e2acc7928b2480e3035c13f8ab300e212e40ef8af480e3035c2a48267095d01ae132807f00722d9c028c27f01ad00e613280391502037c06e807f018a29f201cc27704fa072424d84a1076e099406f80d900722aec56c81bb07421cc44008237094e014201cc49b09420edc13280d904ee09bc06e828703762e6c01c806b00e21d4404b821d0eb900e60dd81b71626126c25083b704ee09bc14580390802005e10e80168073036c06c877901be1c2c249849b0f8a109c253803914cd0a2e24d84a1076e0e7c5c182d50ca90a1e13b827d0392126c25083b701be0374143839f07422e0c0628b9a850f036406d879f1002025c0d4426584ca2e4213fc79b04cf13bc11b40d78926035a132c0dd01be00240628b708487048c11b42418612051424c423981b203742da4237892609dc24d826f043a08e20ffc237048201fc0ff8b3284830a2428480df01b209041aa804c8483037c06c828104de135211bc2410b6108b634285ba816b12d405a4221889a0eda103c4b309c907e610c82151a8907d620b84151b3506d60da81f5082e106475641f59d6e106c75241b59b1a360c20a8d80835b06b46ab8d4d082a352a0d6cf5d08361064701417f82fe39746b0841b1ca105fe0bf8419082a357a0bfc17f1ad506160548147015607e425985ca82c70a8c15083f10551058618b82a0802b005413f413389620b1a092c4ed02c503e61c386a68183074477f40b989de237a05ac12d01f1023e1e28f5480ff04cc05a80b90182023c03f8073199633541e2887d024a0e7466880ff19a504ce05a808f017203041cf892510fa368a092c32f071e408414582ec818301cc03f8147016a023c05c8267199606d466840b9801202d4664808f124a363a047c009016a02e46b78cc5073e01fc277808f10fa))))) (q (q (q (ReplayFast.packedGroup 6 0x38ec0008ca281a70a8c11082a0816705c41fb806a813318240a64091878a24ba045c1e9045901ee1c282c680633c240184075804a09ea039c0251e620584357817107ee014e1a9806a804b01cc04c84bb096612dc012807b00a605cc6a781011bb5014e0488025013212ec0458d451bb2014c059807480a7014c012809909763772059c09101660c9412e8025013212ec0458dd900f612dc6ef810f18d5022e04c809100f6009425b84bb011635340868e1301a608c46e3410d80a6009404c84bb1c21022e048805300f6009404c84b70976022c16c81bb0a62354c7d78e0904ba02cc63c83250b01022e03d8025013212ec086809100a6009404c84b7097638746a98faf011638246e6825d016605ac63c410d8352080c1d08ff501e6157408285f11c49024603d8025013212dc25d80071a9237f46fb8dd504c60e84048815f1c01014e0038053013212ec0128df71a9201ec25b8dfd1baa0354700811b04ce3fac0868dfe80a7031401280990976014c6a28dd900eb3ebc6eb405380f6009404c84b70976058c02980751aa635346a183a104ce0b2c7f58d55021a355a03ac16d02c601ec0128099096e12cc25d8e131b8e3fac0e881d900ea38520b6cfaf00a7058c062807b004a026425b84bb1a9638246e28e0304c6099c7068e0b00a60f640c24163818a01ec0128099096e12ec0b1824b1a95058e01280990976058c6a681bf1aae01940068d5482c73ebc109807b004a026425b84bb1e16384a03dc025013212ec0038ce31982337c03d8ce7018a3ebc670407b813212ec0128ce319b612dc674800719be33042598ce500f63ebc66c8ce104ba02cc192816d187d043e126816d1b7d03ce25581bb07423fac0798f96821b07440d940d38376022a03dc099011614c406985530aaa0e54264822f0531009603d8025000e340c03d8099000e00940a084b71f0e39da073c317080901ee0a080e70132406c088807b0f9d014e16880528137026c747841b1cf9026e20b84191d09022e0d381d1021e04340ad811105ca3dca03ac4ab07b209ac03a80eb0b4a026c311808a804b00940b18f1d02c6071c0b180990966001c6c98ccf1b4a40747cb4163813212dc259816303ba36c20b1c025022a058c063819682c7058c0cd809905aa06320cdc099096e001c766418d813212dc3518f251dc505ae192816c82c704540b18099096e001c063901b1a49058e04c84b7000e05ac0ec8f8d018e3504692827707aa0f3c03581a71f5e058c18a816e82d7026425b800702d6031c692416b813212dc1ec80c71a7d041625584a9020a0e42012c16b0232063404c84b7004a068c69d40258282066c0d18099096e001c69283e50049066e04c84b7000e066c01681a31a49066e08c8099096e066c0e38d2f1f5e34da0cdc1a3032f026425b8cd2831b046404c84b7000e063469281c71991063604c818d096e12ec0d18141032e003469f419780c600646a0418d818a026425b8d2f038e332a0b5c02d02d602640038cf3018a33d416a901b056a0eec19282ed06020a7c1ca838f19ed05ae04c84b7005a33f40dc84b319f2001c6798cfb05aa0ad41928f7302d6071c0a480b718822fe4088901082130f6480d409980e6042411384b50132083c6f4409982120a1c04c818d040e01cc0008d5a821306341038001021201cc6ad80730212001c71b81971c7e031471c8faf033506ce19980aa833704240c6820700e60a52084c109033606cc11d81cd00e6360c0cb8073001a361c6c5834d1b0228140328d8c84770c940d9c07304760c846b682b505720aec00680870526362c0868111018e2d2c00a419780e6065c7318197031a081c03981b3052b000471d41b3832e01cc0e68d82832f0634103819701320bcc14381b3031a081c0398325066e02cc6c04287832e08ee0e68108832f042414980730476065c72084b9005a370211dcfeb00e612ac25481d1074206ec1b9838f08020eec0d4855d0ab6080c2f785d30b4e161411d41b380e6001c084819b1c6e08c4190419b821207341904197831a0004103418d852604240cb8073000e066c6f284b91d3e06ec0c68320832f065c0cd80730526026417c81b3039a360c00a824d8742034a0d9c1970112066c18980731bda38bc14a4197832e01cc71d819700e6356c0cb80730626001c7d78e36833704240cb8073061e356c02e8292832f066c0398e630366066c0398196836706cc0cd8073049906ce0d9819b863e066c1938109050e089a193c31f022a0c9a0cdc3131f5e0c7c0cd829300e604540638d6c864f0a4c06382f88337089c193832d05260e840cd432d844e12c40398d88864f3ebc189431f863e01cc6b68d4709720c840398d89052606ec1338feb0742156c6c581d10b4e01d2190c073000e35fa18fc31300e6001c20b8faf1bca12e474f837305250c4e18f831304ba01cc6c083211d4e0c9c1188e38864f0c4c12e8073039a3602190c31304ba01cc6c0831f011238e479280eb1d550c7e039831304ba3982189c073000e0c4c6f2810900e6001c6bf82930972040474f431380e6001c6bf81dd0211081e0398c5700e6001c64f8109062632841038c6d0972329c1098f0b05250c4e0038073193e315c7d78ca2840f0424103830f82320a4a103c07304ba32040848207022a031c149420780e6089c2588ca71e1a) (ReplayFast.packedGroup 6 0xe920b4ca75078104ce02f81e8822b0094014c029072103fe01280fe81f300940f3401f83ee03e400f410b878a1b72013c4b105c2009a084c0051cdd03a60028d02805729d401584ef000231cc0d283c080af0014738402b81d2015c0158005021101c60388160821313bc18b82fd0f36100403a8d9706e63322015c00501d20424067805700fe00ac6bf410980ae000403f8c5681d3001453a80571a9203146a881bd1e55036e012828080af03a402b80db01eb033c24e81fc81d3001453a805701b6033c01580dd80fe379206dc00501d2015c06f81ef044501f616b807c815713bc0a380ab03160fd406e82fd0632036a078cc6f018a31da074c00500ae29d406f8dd480af001402b8a75000231bc639807f00ea31b2072c1450509015e0028a7520720314000805718ed033e27780e505f60bfc21180ce81cb0d4c02980cf02dd01ce7928ca880df1abc02f807280db00045f4402b85ae00aa02bc06d1e5500a61ca8028803b0b5480d82b507760c94104400b803a03a4005809d01ca01bc078805902b6015a078c0e5001a35cc6be8d6f140a08f41988d770ac23152037c00d1aae35346a48a05065e01ba072c00d00b2056c06686871a9208ec6a840cd9672033202bc11900ae042a00ec09d01e203946bd8dbd042a03d420a81890039039607881090016027408a80e50216264c1e2829b1add039608a80f11ae6039424f8ccc822b0424078809d1a92355c1308d4c8213002c04e80f101d203d4084811504ca042a08ac0f11aae06b46a981f91295042607484b70211042e66b81191af904260f380e881eb03c40058dad028635ca078c00b045e35546bd814101ea3352074c0e91a8e03c40fd800a80af015c09c40e980fe03a2078c0e901e201fc6c583c5021206d41c9410981d201fc11f40f181d202740788d7f021207d47804109845e3662078c0e9013a042c6c58063037e3632074cd4d1f8e002e0058d4301b33564063c02d198502de25b87d08017042406c809d01e2031c0748115001602dc08acdb11b6a10541b98cce818f0424078809d01d2031c00580b7822a00146b780b71b2d031e063854b01e203646a78db11aea06e40d38f0d03a2080c11a84eb0c3a02ac09985e507ae0a32078c109013a031c0b480d90a8e099c12e84b704d208dc078824d082a0b2c1ca820f02e903c608a8d7d082a0c0c000868705e203c45fd4237813a35146ab81ad046e0bba134cd4f1b6a041c6ba4267849605a2005cd490016354a12ecb3914ea35246a8816704770cbc21842359a9e08d46d74209871e0bb41808395053d042616480e982d2042406340d9841205a4063809d01d209dc06c824c81d312cc0a3823b01b203a211dcd5102ce10c400283251c9a3522104c25d02d106466c48373198d05660ac8a0482d305a453a817f80fe351a0b4cd8300120b22074c1411e561ae2063c09d018e35840748d6b02fe35a413482611ab903a6063822f1ad1031e0c8823b01d235546bd81691b6604540638cd482d336f404e82771b5503a611d8191013a099c13580e9050605a413282088507027413b81699afa05a46dd40e9813a0a1c125824d050600140748d6f036e3322143c12504ee366c1e2900c850704541308d9284cb0b54132427b803a40ac1654277994a0b2a135c26704f609da104c20903b209ac08a8fec841335d46bc8209198909ee0c884b7000a079c6c842779b5205a46b9426b800a031c6644267847602746ab8d4d037e4122125c4b703cd08f61978a048477064411e824b045e36cc08a823b1b722ac466a423b967208ea125c191045e0494125425d824a0b2211ec09d00c635520c8c09d047a09746a38d5b04ce06446c28d6d022a031c66341919b1a362c0c882611afd099e12e8d8284cb0adc1dd8992832306444c9425d80fe0972130c3c51325097604e8d61200a0b22126c0051b3508f611e823f849a027211ec23d013a08bc6d983051026400c6cc423d813a08fc11e824d80c6362a11ec09d045e355411e8ff31b71092e0028d98847f08bc6d5423d9ad22bdc11dc2351b6d08be031809c8217401404ec09d021609fc117410b9a963f1c04e401785aa005a04ec09d1abe08bc00281091b1d005e15b827707a6005a06cc2d30d450276117809d0976357c6d18d71000a363c29086e5089a0b5466582671b420ebc11d83bb05660364085423b845e027425d8d9d1abe00146c78ff10a4102766af8d711a9602746cf8115018e332a04ecd5f045e049404e422f9b0201fc6ce418585c614f4273409d800a363a005c00b1f2e3302005c2e719820dcc0d682ab001501be1988d510ac2314201ec3c513a5002e2a6806f1a8e000c0028c511a8600940058d51028e3eac6aa81111695002e197902115f6002c1dd83011aaa0a8401981e1013a00f20b9c423084205cc16f818480230fec1fb8010843b119c10e422d88e61892113c26107d60d54141420f800a065a103c4b7075e3cc20fec4ef00e5014e1a1805283d3012c23a835e8367122c24683b6833b06ec19d419b8c123aaa0cbc1970426086473d41979ade08546cd414f829e055611e8154831b0674273407b857a01ec251418585ba01aa0b9c025054505c625b826482db0c54148416b9cda18247334163997e000472e415f828a1a4208dc23f043208546b6410f856a0ae41ea81fc821b)) (q (ReplayFast.packedGroup 6 0x35b403f809b042a127c663409b80fe3632043c193010e03ac012800b051e00a4080408781ea0abc0c9800b00b6011c060809b02c2086408a81e1010e3a0c1e2897082c3026c08a8e848183030415740f581ea03ac1248193001503d60c9803701ea3b5c73d8ba31d8e366c14782131dfe028c05089f907260e4422f824f087e0ca4068c3dd01a103d60c980eb01ea002a075c053055e07440d281610326014c0058193055e07840f180ea834b378c77f8d5683273f1c029818b82ee0abc1aa8a3e82f73eac08882af03a20c0c77f8c2080a33a240288e7c82df3ab400a8e6c82c7351c4978df282c3074c6ea40eb81d637d2089c0071bed0416736823d1cc1014e003805281cb03946d641019d8e041c73740fb83160aba07ac1e31d0a046469840eb9c1a0244705400f80c2003a072c1dd1d1d03566b982491d1d014e0298dfa817f3adc0838e6280bf140c029c05f0082014c01580bf01aa00246e040d581aa038e0048de881ab035406ec07f1ba5035600481cd1a8d02fe07c805f800e017c06e8df680bf001c6ea805f18de064c6a4408d987e31e463a80eb18f5017e0038d491baa37dc029805f004a03d414e8df480bf084c10d8c0880b30e8405e405380a6378c6a28dd9017e01640468c6a80b3044c0204053817e010406a805300b20404072817b01c60a5c02f40e580ea039407d82a918e5039661f8cd901ca2fba07dc419042e3cb407d4101839a035207dc08d17c9038e0468c6c80b30354029819318f9014e05f804101f20d3c06a80070426014c0e680e30d52016470a8f0f1b8d016620c8059052e3c9467540e39b821aa40fa40538082069402984a903cd035605f8d5701aa07a462840d580820d3c15a82d50012351a05fc0071baa38046a480bf011a31ba05fcd491bee337c05f82971bc902fe6a48cdf1bee03546fe8419096e02fc0148df4817f12dc6a481af011707bc348405f99b2000461f4059917a373a029ce011c2e37cc6768033869e07b200cc31b01f5001e003803300fe376403f801902dd00ce0038dd301c6001c6a34019839a0952003c0191c22001c7038025053a354200cc019000e00cc00582571bb100ce00c80071bad006600c803304a9006602980070031014e0198007041900ce003812680330cbc4fc800a800f02fc0038ddd039a3542009c0530421001e05f8079000e12dc01980bf002605c41038f3102c20e541d882bb00320e44200852d00a6050c0fb401983ae383a009c2790026006460981450446355a00cc21504362fbc55b8bf702b61064048805902c5004e60580191c2d001e05f8079006602fc153800709de017c00981fd0406082c1098d4d198213bc07e81bb1fd63e5c1d0858d020a0ef42ad8f5101160bd40ea40138562303a003c0450066004c00381f319da04046ab41f3842a3c2c67182631981001e7118e13000e354c7988153872a1092009c15303e607f400982151c3633b460985310376051444c41fd9e1606c409b41f79c3607dc63e41f3981e388c00cc1450031055e10b806f88323cb2019c0bf00f2336c6ed806f096e055c0b08f3105760e546ec8a8f10fa04440198de082af336c03784b71bb630140a281571bc613bc3e88dd91bc221f408f8395060205cc0f94157980a05143488d4480df376c2988ddf00de30140a281571bc607546ec406f862e01bc6f184ef05fa08146ec406f862e376c2988157027601bc56a8c6a83f7000c63541578be213f205fc0bf000a36fc0ab81fb1ba205c46018145149907ee10a82a918d204dc09d814518060c5c56a41af862e3cc41d8821e82af0a9c0ab800519b2373421d8f0a832b0e840d7402789660b842418027032a170c06941f786720bca037c3390b01017e18b806f0d5e0bf402f823283ab0dcc08f81c788020c040f9416386e6388425b8391072a3cb47988c1082af055c6ea41598b520e844cb413f896e00a2079c13f01e5049e0e6800a802b0b9c00a404181f204840208d6d00fe35ca075c3a101d5048602080150139040e0b384bb024d03ce7ca8f4e802b03e400a9003060a005608180411b06005408d8d8d02b207da00ac121001603846c2801501e6051c6c381671e560b042ab902f02762ff40ea8c5681e701946c540159b0600540328d8b01e6331a081d005020504860f8800a8207040c0208d5a820701040128121001503ae0dd8ff4808303e4081804101d601fc73041038646002402081cd1c7103ae07581e7008203ac73e84bb096e380c0e38ed881d701040048ea4808303e400480411f5e398a020cfaf0081018e55b810303a501060208063021a058c8028e3b04263c3c0758eb482c740140318eb1021a08c471d410d804a0482031c1cd200a07ea020cfaf0082401473140419f5e4014086824500c60824020809b1e0101061048063039a3ebc0fe8163042e01046438f0f1979010610b841b05e20104051420984123ebc086420980c63ebc73181431d6d018e7d78063001a07ec0fec3d90615018e7d7900500c63ad20fdce3b03f329d46f441f79e1e362a0facf251be1062620d8f1482ff05fc0db818883b3094c11682b8824f07641e181110f2103de09380f683d307e441b41bd8ab22fa20d6c14318f9064e1098836831707440e94189837637320bfccd9037233f203dc07b081905d613a819282df05fc6a640d181a2) (ReplayFast.packedGroup 6 0xc7403580cb059902362b584e6810304a40e0403f802602040028e6f01d6030a01ac0931cbd006e012801b01c600fc00280e30026006c0688ef9198e0c5c0288034807f01fc046401b81c6006c0028ef90012037200dc00501a202bc071801300a2000477c80e50036034405780e3002601446c381671e563bb4115820b1b1206ec1d080bd01a600fa00dc0c50036327a057c0d101c6004c00280af019a3be407280f302ce04e410a8d8c815f0c5c01acf3103be025c1c581b301be125c228852d006a04ec05781df1df203d2057c0af06c903d61a78d9502ce0ea46cd40f39d76065475e40cd80023be4066801b19560654653401b803610040c840e59df2360a071c00501c602ee14480090175038e06880e31cd2398c0cf838f00020eec64981e50239038e06880e3062e3cc40ef80970716114401a813b000a02bc07240e381a20b9c0718c1b028a001479580791cbd038e07c80e3000a30741758e7481c7034407c80c3000a39c407180b081a704f409a40d181a2034c01280d481e312ec06acef90139034e020810901a3009406880d300823be4002802681a7010406a80d11df22cec10a8005008e01841618d9b1b22034c03282e11b32364c0a380719b2a059c03840d18082001473b80d11a050356009804101aa04240208081000a03ae0a2818f01cb3cac73a40d58082004c0028e6f01aa39da071c01b080207ac0b940df85ee3ddc1c540c982f23bf2034c069017203da061c013010200140cb821a8177397c03f8e70814709bc061407d89de0d3c15e840d0802108c03e8fd5072501ee15282a305be05b2039c12d142602d41708aeb029e05542b5818c80df1064156401f825a007c5094013804a004a013cd7f199224946c8401380de03e403d806f004e001477c800109de2ffc62c809706020c4418a801300d60b0c02a8022804f0014037807b00e6028c0818ef90146140c04e8d99004e0b046c9403f807e156a051c0a31e4a019404e40a3814602ec0a38ec520123b3a05dcec120123b2a051cd99028e365203dc00500c63be46cd407398622ffc8048c3280df038c03780e50082048c27780010192084c039834f057a1034200842300fa028c15980bb079e01ea064c0df18ad01be071804101ca000408d806f17d62ff479280c880df03ac79280f10d520d3c6558c4500de328a078ceb51d7e01bc68e40eb98ae0d3c0d586a9048d039600480e3800a038c77c8d7e81c7001459d821301bb01fc6c840db81b600140318ea281b701fc00280631da1035660e82411cf503467388e6f040235ba066ceb71d66067468b40c9809230ba05fcef918ad02ce65986891961023677c8ccc8103001460e40799cc203147334071a05e10c4174802880b700140584013891a004a028c4ef0391011e77c8164807312ec13d400d801a00e2022c04518e600e40228181008a00e4634804700560102023c2a7008a31f40238c6d00be03c408b8c70808f011463e82a700be30fc0788c71082a0dcc1258c78808b000c01c80011b86017c0448dca80230044110403980723f1c0fd80451f8e31cc03f80451f8e06b40228fc718da00e40038b3918e601e4066808c808b000c01cc03900a201146ea81431c0101160208039008a031402f8ddc808b00e4028805f008203140a18e1e807302fc0648d0300a239c473d8d6f0832065c02380391cde016c0228527027e397a022c0450102246201cc039183a325403f8e5f00e213b40a080b28193050c02880bf023234a2060ced100fe3a8a05fc0bf018201440648c9d192e06fc64c40c9837a01d404340c1817e030402080750192002473140c980fe01d418640c1808202fc06285590612309205fc143017e01440e68c66817f048402880bf028603140168d3c817f00240e5811907ca046c03a81b080a301447e380bf01ba376205fcfc700a203e46ea40b387ca39d2049c2e700810226062804080a3049c2778051011237dc03f8de500e23024527821a811313bc0128f7f00a202242778071016608e404940b380fe0962044c05103ba2ffc0798d9680a3048402880c50012026c012824300a200240e681a31b11021e64c807f192501c601286af062e01c417e4051804a13bc14580c90696036c0598182807b32b403f8c9e802b0b14656400d802a003406f8040806f0a941d8827c802b003401b80871bb200547d580ff02223a2c5588d06806f0094006807f002a062c043803d1cbe00dc737403d804a051c07f803d00a2078c7d5811101fe062c7408ab11a0900f615781d102ee377c6f0803d1856376a043c015055e074477f80518316002a01bc029082e35ba00acfc700a5004e2118012801b003401b801501c6002405f403781f200560068015001600dc028817b055e05dc0418a0880a3077474780511ce100de0068e17022603ec6ec4015801a062c08980d5020e0392006c087006e0224060807f036a016c08d8047001a01fc0ec897d02de034400a819b1d4d03460b58e6a818300dc0f283bb010e01fc08d89a500fe058a04dc05f1bd9021e07c8037832601fc01b808701d6026c7518b691cbe07fc74b841500163bfc21280a301420bbc17886dd08be093c21f836701a1026e03f809b01820abc0e880f51cc201fc0f0810b1cd503d60f18f8d1d59030603f80c1020a399a060c07f03c6041c756409b80fe))) (q (q (ReplayFast.packedGroup 6 0xbc00f8019074206ec1c781a710fa0ef40218058803f00340078d650aae019411d8c531ad2056c098801f00d6358c15f8bf8805f003400281e300fe356c01c8d6b004a051c0328d68803b009459d4013800a0034007807f1a8636fc66c8045000e37041098417035205fc59c8dd1005e029c0098c02801700d4019800b001a007400081dd1bea00040298045042600947878dff028e38040c48013181100d6019800d003a01fc00582131c8a38dc6799009035206dc6e14033801a00740058213006600046798035182e05140ab8f2d1de6071c727403580fe000471b802500a23cc40a98e4e8067003400e800b042600cc4d28dc28067002c006801d00fe00cc0ee8de48067005c0ee804500a63804073808a8017003400e8d5d0016000400b8d49020e366a005c00d00163572006c10d001900c60128ef880170004005402f84320282014cdc103ba389a013ce2d00fe389a00ec0151c51006e0f1800e803300646e6801b1c65006600c8e4100fe396a00cce3309763be46b3400f9ca2003c71c801d003238aa00ece53003a371471584b71df2357a00ece2b03ba027200cc0ef1b8a03c403f8e38801f01fc7284003800600fc643800f190a00646488415003a12dc0144019801e006400e8b391906003c6428c871916095c629401d801e00ec0174019990e0074642400f807e321c0078c91003200bc629841906e6310200ccc87001e324400c8c8f0a8e12dc629802718fd006600c8c87001e324401883950066320c0488c52806712dc1528315054614ac04f834b021d00c6643800f006a324200ccc87001e32442bf802f006631040ac8c88801f003c643801917ce014403f8c808033003c2778031190212ec04b8301028a00dc2a59027028e0062007c00f006200dc640400f801e2f9c02284ef007a00fe0188c80807b31fc0a481b9016e00ba007cc7f008a00c46408171006e00bc00781b9078e02aa01dcc41190e32141008c52806f00dc07c8c82806f323c64383c504f200bc7cb8c40806b109462940298052321a019cc8f190e31041d0812510fa320a018c07f190d00be017800d02ba0112017c02f000209fc646402f997601fc653402b88460d441084017800200aa007c01701c201040e7800f00ea035c0048c811c7e0aa4721401b83ba031a00bc0e1002e006c001802d19e5006e0168c408033322c08f8c88802f0184007801700963bf4065822906be0de410f401780c2005a007c061004a005c0258efd010a01dc041800f060e006c00c84dd0246089c2d1401b84ea06640174019825e09cc0a8401782ea05f41368150802b29d400a401380c2106c10c8012802b000400a805f0112377200aca7500020712009c0a50061000600081f10031000600d8013002a005c2778001000a32b40338c46802f005c01d801b000a0004059401b802e004c01b800500fe03747928ece8027005c00d8013003200540c380051d423c946bf401b8036004c00a84b9000a397c73881711e6239ec1ca84251add006600a801b04a200cc01f80188067005400d801300660d3c030803d1dfa097c2514033802a006c12880150032004c00d84b9035e036a00cc0330032399400480191ce634240198e65002e3a4c0478e86803300cc00c8001010d006600c8015018a00cc1738017001239ac03c8e6302ce053403e816a8033016c00a801b04a20054009801b007a011c00b8035003201fc0b38e8d01323a3a023c355019100f604084b9017206840344033802a004c019800500ea39ca019c013002a01d400a801b0972004c7988395002e05c40ef803302ce001473c80991cf500ce74a8e8910fa39d200bc015003600cc02484b9002e0024026801b097200540198123002e002417380791cda059c4478d6c806700cc00a8013008e014400080050079013600d84b9000202fa023c033007600fe00d84b900023be40318c668067004c03080150036151c25c8033019e17040ed8579038600bc04a80ed001d00ce00d84b9002a004c0d7803b0066059c0028ab7018100ce00a801b09720b3c00981af007600cc03f86e88067006c25c80328077016c01bc035000a02ea01ac01b0972005400981af023900ce77c8d86803301fc7444013802a004c06280328027004c00c80e8806700640098bf105d6342a013c21700dd00660098019004e00cc004801505ce0bac03c4033802a306c610803300d9009e00d84b9002a0a2c29082d50145006600c8005183a39c401d8e5e8033005400d8279018500560208015000a39bc00d84b901a9005600a804f000a0064509813b0446009a00cc035002a00fc00d84b9003100d600a801b006a152427584b9007e04ac0278005142604b405a813b029602e43108223026e080c05685e50bfe15a42728185043a02a40328d98802b0054002804f003612e477c8026802b00dc01f8035000a00548048d932012006c25c8070802b3b2476581670a62144407e8325002a3bf4030804d02ea0b6a01bc01b007e013c0028037003612e402340198032284c09680b515d60b84353808c809f00140278e5f1ce218046b7404f800a00fc05880fd003600dc0308e7100d635bc4fc8175064a013c0be406b80c204cc77e4035800a00d400d84b9032e2cea01ac0051cf639c420a801b097200a408b8034806f12e403082c300d600dc150406b8636) (ReplayFast.packedGroup 3 0x4dc10c82791c69000e005800500fe003400780031a8636fc02280071b82039c1388c028007002c002807f001a004c00e8d5b198600446b5801f033a359c012800d035e000a00fc215001a002c002821b17f10046006800b000a007403f8d5b004a13bc028809717f20c040a2801f1ac6047c6b28b39005601ec01180550021007e006800500fe01cc6ad401d8062004e002800d004a009c6ac80131c6a10941ca8f3102be3052009c005001a009c6ac8cef00a213bc60a8097028a029c010400f8016004c006800b000a0074007800d000a35648048026803b002c002800d001e01fc0f18d5b198600e46b5801d0416)) (q (ReplayFast.packedGroup 2 0x38b40188d60800b07747164003800603e40018005002a010403f80050006031400b811b0002026c0d481b71dda346a002c00d00fe00146e080270062356a002c00d004e01fc678805d1ab5000e005800d000a000c06c800b000a003400d800301c2002c002807f001a00a400680050282077467782250032) (q (ReplayFast.packedGroup 1 0x1c1954005801e000c005800d0006003c0028d60801f03e400180570022003c001802d199900460ee800f800203e400183c08017096c003c00d0006) (ReplayFast.packedGroup 0 0x1c0008005000607e400480070002000c0b44007800a000c00680271ac2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32918 : (runProg 6 (evenMask 217) (s32918,get4 s32918 0) p32918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h73 h75 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u4 := (R u68 Z141 68)
  have u74 := (R u75 (R u73 (R u65 Z434 65) 73) 75)
  have u77 := (R u75 (R u73 (R u65 Z443 65) 73) 75)
  have u89 := (R u75 (R u73 (R u65 Z446 65) 73) 75)
  have u105 := (R u75 (R u73 (R u65 Z447 65) 73) 75)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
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
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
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
  have good : Claims4 f s32918 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5240,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1458 96),Z5860,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,(R Z6940 u77 77),Z2295,Z2295⟩,⟨Z3191,Z7538,Z3191,Z3191⟩⟩,⟨⟨(R u75 Z548 75),Z5413,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1655 96),(R Z6198 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2462 48),Z7097,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3572,(R Z7709 u89 89),Z3572,Z3572⟩⟩,⟨⟨(R u3 Z942 3),Z5569,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1924,Z6372,Z1924,Z1924⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R Z7238 u74 74) u89 89),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4736⟩,⟨⟨Z1199,Z5748,Z1199,Z1199⟩,⟨(R u112 Z2067 112),Z6556,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3005,(R Z7445 u77 77),Z3005,Z3005⟩,Z5070⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5264,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5930,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2329,(R (R Z6985 u89 89) u105 105),Z2329,Z2329⟩,⟨Z3252,Z7564,Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5455,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6294 u77 77),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),Z7129,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3656,Z7739,Z3656,Z3656⟩⟩,⟨⟨(R u68 Z1018 68),Z5615,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1974 u118 118),(R Z6408 u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2829,(R (R Z7258 u74 74) u105 105),Z2829,Z2829⟩,Z4782⟩,⟨⟨(R u96 Z1247 96),Z5775,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2146,Z6598,Z2146,Z2146⟩,⟨(R Z3049 u115 115),(R Z7465 u77 77),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5122⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5305,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1558 96),Z6080,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),(R Z7040 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,Z7594,Z3333,Z3333⟩⟩,⟨⟨Z740,Z5486,Z740,Z740⟩,⟨Z1824,(R Z6318 u77 77),Z1824,Z1824⟩,⟨Z2645,(R (R Z7188 u74 74) u77 77),Z2645,Z2645⟩,⟨Z3760,Z7772,Z3760,Z3760⟩⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5684,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z2006,Z6444,Z2006,Z2006⟩,⟨(R Z2888 u118 118),(R Z7291 u74 74),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z4897⟩,⟨⟨Z1348,Z5808,Z1348,Z1348⟩,⟨Z2197,(R Z6644 u105 105),Z2197,Z2197⟩,⟨Z3081,Z7491,Z3081,Z3081⟩,Z5164⟩⟩,⟨⟨⟨(R u68 Z380 68),Z5375,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1608 96),(R Z6144 u105 105),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),(R Z7078 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3452,(R Z7689 u89 89),Z3452,Z3452⟩⟩,⟨⟨Z883,Z5526,Z883,Z883⟩,⟨(R u68 Z1860 68),(R Z6346 u77 77),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2676 u115 115),(R Z7207 u74 74),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3863,(R Z7827 u105 105),Z3863,Z3863⟩⟩,⟨⟨(R u21 Z1152 21),Z5723,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2025,(R Z6528 u89 89),Z2025,Z2025⟩,⟨Z2979,(R (R Z7416 u77 77) u105 105),Z2979,Z2979⟩,Z5028⟩,⟨⟨(R u75 Z1406 75),Z5834,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2248 48),Z6710,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3150,(R Z7520 u89 89),Z3150,Z3150⟩,Z5213⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5245,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1476,Z5865,Z1476,Z1476⟩,⟨Z2305,Z6950,Z2305,Z2305⟩,⟨Z3222,Z7543,Z3222,Z3222⟩⟩,⟨⟨(R u75 Z557 75),Z5417,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1712,(R (R Z6205 u74 74) u105 105),Z1712,Z1712⟩,⟨(R u48 Z2471 48),Z7101,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3591,(R (R Z7714 u89 89) u105 105),Z3591,Z3591⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5577,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u54 Z1934 54),(R Z6376 u105 105),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2797,(R (R Z7242 u74 74) u89 89),Z2797,Z2797⟩,Z4757⟩,⟨⟨(R u32 Z1212 32),Z5752,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),Z6564,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7450 u77 77),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5083⟩⟩,⟨⟨⟨Z288,Z5272,Z288,Z288⟩,⟨(R u32 Z1520 32),Z5951,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z6994 u105 105),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3261,(R Z7579 u89 89),Z3261,Z3261⟩⟩,⟨⟨Z677,Z5463,Z677,Z677⟩,⟨Z1770,(R Z6298 u77 77),Z1770,Z1770⟩,⟨(R u113 Z2507 113),Z7135,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3684,Z7745,Z3684,Z3684⟩⟩,⟨⟨(R u68 Z1029 68),Z5647,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1980,Z6412,Z1980,Z1980⟩,⟨(R Z2836 u115 115),(R Z7264 u74 74),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4804⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5785,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2158,(R Z6604 u105 105),Z2158,Z2158⟩,⟨Z3054,(R (R Z7471 u77 77) u105 105),Z3054,Z3054⟩,Z5138⟩⟩,⟨⟨⟨Z346,Z5309,Z346,Z346⟩,⟨(R u32 Z1575 32),Z6100,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),(R (R Z7046 u74 74) u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3341,Z7599,Z3341,Z3341⟩⟩,⟨⟨(R Z749 u11 11),Z5496,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R Z1840 u4 4),(R (R Z6324 u77 77) u105 105),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7193 u74 74) u77 77),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3764,(R Z7776 u105 105),Z3764,Z3764⟩⟩,⟨⟨(R u54 Z1114 54),Z5701,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2013,(R Z6494 u89 89),Z2013,Z2013⟩,⟨(R u113 Z2924 113),(R Z7402 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4904⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z5813,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2211 u11 11),Z6664,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3103,Z7495,Z3103,Z3103⟩,Z5183⟩⟩,⟨⟨⟨Z403,Z5386,Z403,Z403⟩,⟨(R u32 Z1636 32),Z6160,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2429 112),Z7082,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3460,(R Z7694 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5534,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1873,Z6352,Z1873,Z1873⟩,⟨Z2680,(R Z7212 u74 74),Z2680,Z2680⟩,Z3875⟩,⟨⟨(R u21 Z1163 21),Z5730,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2035 48),Z6535,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2985,(R Z7421 u77 77),Z2985,Z2985⟩,Z5058⟩,⟨⟨(R u32 Z1420 32),Z5845,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2255 48),(R Z6890 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3155,(R Z7524 u105 105),Z3155,Z3155⟩,Z5221⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5256,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1482,Z5870,Z1482,Z1482⟩,⟨Z2310,Z6957,Z2310,Z2310⟩,⟨Z3229,(R Z7548 u105 105),Z3229,Z3229⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5428,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6218 u74 74),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2475 112),Z7106,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3615,(R Z7720 u89 89),Z3615,Z3615⟩⟩,⟨⟨Z989,Z5584,Z989,Z989⟩,⟨Z1951,Z6389,Z1951,Z1951⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7247 u74 74) u89 89),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4764⟩,⟨⟨(R u32 Z1221 32),Z5759,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6574 u105 105),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3028,(R (R Z7454 u77 77) u105 105),Z3028,Z3028⟩,Z5100⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5288,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1531 32),Z6046,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2348,Z7001,Z2348,Z2348⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7584 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z695,Z5473,Z695,Z695⟩,⟨Z1796,(R Z6309 u77 77),Z1796,Z1796⟩,⟨(R u113 Z2550 113),Z7143,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3708,(R Z7750 u105 105),Z3708,Z3708⟩⟩,⟨⟨(R u21 Z1044 21),Z5658,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1990,(R Z6421 u105 105),Z1990,Z1990⟩,⟨(R u54 Z2841 54),(R Z7271 u74 74),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z4831⟩,⟨⟨Z1310,Z5792,Z1310,Z1310⟩,⟨Z2179,Z6620,Z2179,Z2179⟩,⟨Z3061,(R Z7476 u77 77),Z3061,Z3061⟩,Z5142⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5359,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1579 32),Z6118,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),(R Z7068 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3399,(R Z7605 u105 105),Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5502,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1846,(R Z6333 u77 77),Z1846,Z1846⟩,⟨Z2668,(R (R Z7198 u74 74) u77 77),Z2668,Z2668⟩,⟨Z3830,(R Z7781 u105 105),Z3830,Z3830⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5705,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2017,(R Z6504 u89 89),Z2017,Z2017⟩,⟨Z2959,(R Z7407 u77 77),Z2959,Z2959⟩,Z4930⟩,⟨⟨Z1360,Z5819,Z1360,Z1360⟩,⟨(R u75 Z2225 75),Z6689,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3109,Z7500,Z3109,Z3109⟩,Z5189⟩⟩,⟨⟨⟨Z478,Z5394,Z478,Z478⟩,⟨(R u96 Z1647 96),(R (R Z6174 u74 74) u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),Z7087,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3510,(R (R Z7698 u89 89) u105 105),Z3510,Z3510⟩⟩,⟨⟨Z924,Z5541,Z924,Z924⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6360 u89 89),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7217 u74 74),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3880⟩,⟨⟨Z1181,Z5738,Z1181,Z1181⟩,⟨(R u48 Z2044 48),(R Z6542 u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2991,(R (R Z7436 u77 77) u89 89),Z2991,Z2991⟩,Z5062⟩,⟨⟨(R u32 Z1430 32),Z5850,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2269 112),(R (R Z6906 u74 74) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u54 Z3163 54),Z7529,(R u54 Z3163 54),(R u54 Z3163 54)⟩,Z5230⟩⟩⟩,⟨⟨⟨⟨Z247,Z5260,Z247,Z247⟩,⟨(R u21 Z1486 21),(R Z5887 u74 74),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2314,(R Z6964 u105 105),Z2314,Z2314⟩,⟨Z3235,Z7554,Z3235,Z3235⟩⟩,⟨⟨Z622,Z5439,Z622,Z622⟩,⟨Z1752,(R Z6226 u74 74),Z1752,Z1752⟩,⟨(R u112 Z2479 112),(R (R Z7121 u89 89) u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3619,(R Z7734 u105 105),Z3619,Z3619⟩⟩,⟨⟨(R Z1014 u4 4),Z5603,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1959,Z6396,Z1959,Z1959⟩,⟨Z2822,(R Z7251 u74 74),Z2822,Z2822⟩,Z4773⟩,⟨⟨(R u96 Z1238 96),Z5768,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2139,Z6588,Z2139,Z2139⟩,⟨Z3037,(R Z7459 u77 77),Z3037,Z3037⟩,Z5111⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5293,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1535 32),Z6064,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),(R Z7019 u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7589,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z723 u74 74),Z5478,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6313 u77 77),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2557 113),(R Z7154 u105 105),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3735,Z7756,Z3735,Z3735⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5670,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1996,Z6433,Z1996,Z1996⟩,⟨(R u54 Z2853 54),(R Z7280 u74 74),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z4858⟩,⟨⟨Z1316,Z5801,Z1316,Z1316⟩,⟨(R Z2188 u74 74),(R Z6632 u105 105),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3075,(R Z7486 u77 77),Z3075,Z3075⟩,Z5146⟩⟩,⟨⟨⟨(R Z375 u4 4),Z5371,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u96 Z1599 96),Z6132,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),(R Z7073 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3436,(R Z7614 u105 105),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5506,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u68 Z1854 68),(R Z6338 u77 77),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2672,(R Z7202 u74 74),Z2672,Z2672⟩,⟨Z3859,(R Z7800 u105 105),Z3859,Z3859⟩⟩,⟨⟨(R Z1147 u118 118),Z5715,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2021,(R Z6512 u89 89),Z2021,Z2021⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7412 u77 77) u89 89),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z4935⟩,⟨⟨Z1375,Z5830,Z1375,Z1375⟩,⟨(R u75 Z2235 75),Z6700,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z7515 u89 89) u105 105),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z5203⟩⟩,⟨⟨⟨(R u75 (R u73 Z541 73) 75),Z5405,(R u75 (R u73 Z541 73) 75),(R u75 (R u73 Z541 73) 75)⟩,⟨(R u96 Z1651 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2457 48),Z7092,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3536,(R Z7703 u89 89),Z3536,Z3536⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5562,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6364,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u54 Z2754 54),(R Z7221 u74 74),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3884⟩,⟨⟨Z1194,Z5744,Z1194,Z1194⟩,⟨(R u112 Z2058 112),Z6548,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2996,(R (R Z7441 u77 77) u89 89),Z2996,Z2996⟩,Z5066⟩,⟨⟨(R u96 Z1446 96),Z5856,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),(R Z6933 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u54 Z3175 54),Z7533,(R u54 Z3175 54),(R u54 Z3175 54)⟩,Z5234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5242,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1466,Z5862,Z1466,Z1466⟩,⟨Z2300,Z6946,Z2300,Z2300⟩,⟨(R Z3208 u118 118),(R Z7539 u105 105),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u75 (R u73 Z550 73) 75),Z5414,(R u75 (R u73 Z550 73) 75),(R u75 (R u73 Z550 73) 75)⟩,⟨(R u96 Z1656 96),(R Z6200 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2465 48),Z7098,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3578,(R Z7710 u89 89),Z3578,Z3578⟩⟩,⟨⟨(R u3 Z953 3),Z5571,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u54 Z1927 54),(R Z6373 u105 105),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2787,(R (R Z7239 u74 74) u89 89),Z2787,Z2787⟩,Z4751⟩,⟨⟨(R u32 Z1206 32),Z5749,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2070 112),Z6558,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3006,(R (R Z7446 u77 77) u105 105),Z3006,Z3006⟩,Z5071⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5265,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5938,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2335,(R Z6986 u89 89),Z2335,Z2335⟩,⟨Z3255,Z7565,Z3255,Z3255⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5456,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6295 u77 77),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),(R Z7130 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3658,Z7740,Z3658,Z3658⟩⟩,⟨⟨Z1019,Z5621,Z1019,Z1019⟩,⟨(R Z1976 u118 118),Z6409,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2833,(R Z7261 u74 74),Z2833,Z2833⟩,Z4783⟩,⟨⟨Z1255,Z5776,Z1255,Z1255⟩,⟨Z2151,Z6599,Z2151,Z2151⟩,⟨(R Z3050 u115 115),(R Z7466 u77 77),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5126⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5306,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1559 96),Z6088,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3335,Z7596,Z3335,Z3335⟩⟩,⟨⟨(R Z745 u11 11),Z5487,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1830,(R Z6320 u77 77),Z1830,Z1830⟩,⟨Z2646,(R (R Z7189 u74 74) u77 77),Z2646,Z2646⟩,⟨Z3761,Z7773,Z3761,Z3761⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5692,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z2007,Z6446,Z2007,Z2007⟩,⟨(R Z2890 u118 118),(R Z7398 u77 77),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z4899⟩,⟨⟨Z1351,Z5809,Z1351,Z1351⟩,⟨Z2201,(R Z6648 u105 105),Z2201,Z2201⟩,⟨Z3086,Z7492,Z3086,Z3086⟩,Z5167⟩⟩,⟨⟨⟨Z382,Z5376,Z382,Z382⟩,⟨(R u32 Z1628 32),Z6148,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),(R Z7079 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3455,(R (R Z7690 u89 89) u105 105),Z3455,Z3455⟩⟩,⟨⟨Z894,Z5529,Z894,Z894⟩,⟨(R u68 Z1863 68),(R Z6348 u77 77),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2677 u115 115),(R (R Z7208 u74 74) u105 105),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3864,(R Z7830 u105 105),Z3864,Z3864⟩⟩,⟨⟨(R u21 Z1159 21),Z5724,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2027,(R Z6532 u89 89),Z2027,Z2027⟩,⟨Z2982,(R Z7417 u77 77),Z2982,Z2982⟩,Z5053⟩,⟨⟨(R Z1408 u89 89),Z5835,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2249 48),Z6712,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3152,(R Z7521 u89 89),Z3152,Z3152⟩,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5247,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u21 Z1477 21),Z5866,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2306,(R Z6952 u105 105),Z2306,Z2306⟩,⟨Z3225,Z7544,Z3225,Z3225⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5422,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1723,(R (R Z6208 u74 74) u105 105),Z1723,Z1723⟩,⟨(R u112 Z2472 112),Z7103,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3595,(R (R Z7715 u89 89) u105 105),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5580,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u54 Z1936 54),Z6377,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2807,(R (R Z7244 u74 74) u89 89),Z2807,Z2807⟩,Z4761⟩,⟨⟨(R u32 Z1215 32),Z5754,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2084,Z6568,Z2084,Z2084⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7451 u77 77),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5089⟩⟩,⟨⟨⟨Z289,Z5280,Z289,Z289⟩,⟨(R u32 Z1521 32),(R Z6042 u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2345 u77 77),Z6997,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3262,(R Z7580 u89 89),Z3262,Z3262⟩⟩,⟨⟨Z678,Z5464,Z678,Z678⟩,⟨(R u3 Z1774 3),(R Z6299 u77 77),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u113 Z2508 113),Z7136,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3686,Z7746,Z3686,Z3686⟩⟩,⟨⟨Z1030,Z5648,Z1030,Z1030⟩,⟨Z1981,Z6415,Z1981,Z1981⟩,⟨(R Z2838 u115 115),(R (R Z7265 u74 74) u105 105),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4806⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5786,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2159,Z6606,Z2159,Z2159⟩,⟨Z3055,(R (R Z7472 u77 77) u105 105),Z3055,Z3055⟩,Z5139⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5310,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1576 32),(R Z6110 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),(R Z7047 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3394,Z7601,Z3394,Z3394⟩⟩,⟨⟨(R u75 Z768 75),Z5497,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R Z1843 u4 4),(R Z6325 u77 77),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7194 u74 74) u77 77),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3826,(R Z7778 u105 105),Z3826,Z3826⟩⟩,⟨⟨Z1133,Z5702,Z1133,Z1133⟩,⟨Z2014,(R Z6495 u89 89),Z2014,Z2014⟩,⟨(R u113 Z2930 113),(R Z7403 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4910⟩,⟨⟨(R (R Z1357 u74 74) u89 89),Z5814,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2214 u11 11),Z6668,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3104,Z7497,Z3104,Z3104⟩,Z5184⟩⟩,⟨⟨⟨Z471,Z5388,Z471,Z471⟩,⟨(R u32 Z1642 32),Z6162,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),(R Z7084 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3462,(R Z7695 u89 89),Z3462,Z3462⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5537,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z6357 u89 89),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2718 113),(R Z7213 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3877⟩,⟨⟨(R u21 Z1164 21),Z5731,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2038 48),Z6536,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2988,(R Z7422 u77 77),Z2988,Z2988⟩,Z5059⟩,⟨⟨(R u32 Z1424 32),Z5847,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2259 48),Z6891,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3156,Z7525,Z3156,Z3156⟩,Z5222⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5257,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u21 Z1483 21),Z5871,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2311,Z6958,Z2311,Z2311⟩,⟨Z3232,(R Z7549 u105 105),Z3232,Z3232⟩⟩,⟨⟨(R Z591 u4 4),Z5429,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6220 u74 74),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2476 112),(R Z7118 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3616,(R Z7721 u89 89),Z3616,Z3616⟩⟩,⟨⟨Z991,Z5585,Z991,Z991⟩,⟨Z1954,Z6390,Z1954,Z1954⟩,⟨Z2815,(R Z7248 u74 74),Z2815,Z2815⟩,Z4767⟩,⟨⟨(R u96 Z1229 96),Z5760,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6575 u105 105),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3031,(R Z7455 u77 77),Z3031,Z3031⟩,Z5103⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5289,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1532 32),Z6048,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2349 48),(R Z7002 u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7585 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z697,Z5475,Z697,Z697⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6310 u77 77),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u113 Z2551 113),Z7144,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3716,(R Z7751 u105 105),Z3716,Z3716⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5661,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1991,(R Z6422 u105 105),Z1991,Z1991⟩,⟨(R u54 Z2843 54),(R (R Z7272 u74 74) u105 105),(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z4848⟩,⟨⟨Z1311,Z5794,Z1311,Z1311⟩,⟨(R Z2183 u105 105),Z6624,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3066,(R Z7477 u77 77),Z3066,Z3066⟩,Z5143⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5360,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1580 32),Z6120,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),(R Z7069 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3432,Z7609,Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5503,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1847,(R Z6334 u77 77),Z1847,Z1847⟩,⟨Z2669,(R (R Z7199 u74 74) u77 77),Z2669,Z2669⟩,⟨Z3831,Z7783,Z3831,Z3831⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5706,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2018,(R (R Z6505 u89 89) u105 105),Z2018,Z2018⟩,⟨Z2962,(R Z7408 u77 77),Z2962,Z2962⟩,Z4932⟩,⟨⟨Z1364,Z5825,Z1364,Z1364⟩,⟨Z2232,Z6692,Z2232,Z2232⟩,⟨Z3115,(R Z7512 u89 89),Z3115,Z3115⟩,Z5191⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5395,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1648 96),(R Z6178 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),(R Z7088 u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3512,(R Z7699 u89 89),Z3512,Z3512⟩⟩,⟨⟨Z927,Z5555,Z927,Z927⟩,⟨Z1899,Z6361,Z1899,Z1899⟩,⟨(R u54 Z2748 54),(R Z7218 u74 74),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3881⟩,⟨⟨Z1184,Z5741,Z1184,Z1184⟩,⟨(R u48 Z2047 48),(R Z6543 u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2993,(R (R (R Z7437 u77 77) u89 89) u105 105),Z2993,Z2993⟩,Z5063⟩,⟨⟨(R u32 Z1431 32),Z5852,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2273 112),(R Z6911 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3165,Z7530,Z3165,Z3165⟩,Z5231⟩⟩⟩,⟨⟨⟨⟨Z261,Z5261,Z261,Z261⟩,⟨Z1489,(R Z5895 u77 77),Z1489,Z1489⟩,⟨Z2315,(R Z6982 u89 89),Z2315,Z2315⟩,⟨Z3236,Z7556,Z3236,Z3236⟩⟩,⟨⟨Z628,Z5440,Z628,Z628⟩,⟨Z1755,(R Z6228 u74 74),Z1755,Z1755⟩,⟨(R u112 Z2480 112),(R Z7125 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3620,Z7735,Z3620,Z3620⟩⟩,⟨⟨(R Z1015 u4 4),Z5606,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1963,Z6398,Z1963,Z1963⟩,⟨Z2823,(R Z7253 u74 74),Z2823,Z2823⟩,Z4779⟩,⟨⟨(R u96 Z1241 96),Z5770,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2142,Z6590,Z2142,Z2142⟩,⟨Z3044,(R Z7460 u77 77),Z3044,Z3044⟩,Z5114⟩⟩,⟨⟨⟨Z308,Z5298,Z308,Z308⟩,⟨(R u96 Z1549 96),Z6068,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),Z7024,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7590 u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z724,Z5479,Z724,Z724⟩,⟨Z1818,(R Z6314 u77 77),Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R Z7155 u105 105),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3741,Z7763,Z3741,Z3741⟩⟩,⟨⟨Z1095,Z5671,Z1095,Z1095⟩,⟨Z1999,Z6435,Z1999,Z1999⟩,⟨Z2865,(R Z7287 u74 74),Z2865,Z2865⟩,Z4875⟩,⟨⟨Z1317,Z5803,Z1317,Z1317⟩,⟨Z2189,(R Z6637 u105 105),Z2189,Z2189⟩,⟨Z3077,(R Z7487 u77 77),Z3077,Z3077⟩,Z5147⟩⟩,⟨⟨⟨Z377,Z5372,Z377,Z377⟩,⟨(R u96 Z1603 96),Z6136,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),(R Z7074 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3437,(R Z7615 u105 105),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5507,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1856,(R Z6340 u77 77),Z1856,Z1856⟩,⟨Z2673,(R (R Z7204 u74 74) u89 89),Z2673,Z2673⟩,⟨Z3860,Z7805,Z3860,Z3860⟩⟩,⟨⟨Z1148,Z5716,Z1148,Z1148⟩,⟨Z2022,(R Z6520 u89 89),Z2022,Z2022⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7413 u77 77),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5001⟩,⟨⟨Z1378,Z5831,Z1378,Z1378⟩,⟨(R Z2236 u105 105),Z6702,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3132,(R Z7516 u89 89),Z3132,Z3132⟩,Z5209⟩⟩,⟨⟨⟨(R u75 (R u73 Z542 73) 75),Z5408,(R u75 (R u73 Z542 73) 75),(R u75 (R u73 Z542 73) 75)⟩,⟨(R u96 Z1652 96),(R (R Z6192 u74 74) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2458 48),Z7093,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3543,(R Z7704 u89 89),Z3543,Z3543⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5563,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6365,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7223 u74 74),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z3885⟩,⟨⟨(R Z1195 u85 85),Z5745,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2061 112),Z6553,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2997,(R (R Z7442 u77 77) u89 89),Z2997,Z2997⟩,Z5067⟩,⟨⟨(R u96 Z1450 96),Z5857,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),(R (R Z6935 u77 77) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u54 Z3176 54),Z7535,(R u54 Z3176 54),(R u54 Z3176 54)⟩,Z5236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5243,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u21 Z1471 21),Z5863,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2303,(R Z6948 u89 89),Z2303,Z2303⟩,⟨(R Z3210 u118 118),Z7540,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u75 (R u73 Z551 73) 75),Z5415,(R u75 (R u73 Z551 73) 75),(R u75 (R u73 Z551 73) 75)⟩,⟨(R u96 Z1657 96),(R Z6202 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2466 48),Z7099,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3579,(R Z7711 u89 89),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5574,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u54 Z1930 54),(R Z6374 u105 105),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2795,(R (R Z7240 u74 74) u89 89),Z2795,Z2795⟩,Z4753⟩,⟨⟨(R u32 Z1209 32),Z5750,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),Z6560,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3009,(R Z7447 u77 77),Z3009,Z3009⟩,Z5072⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5266,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5942,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R Z2342 u105 105),(R Z6988 u89 89),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3258,Z7566,Z3258,Z3258⟩⟩,⟨⟨Z671,Z5459,Z671,Z671⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6296 u77 77),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2485 112),Z7133,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3660,(R Z7741 u105 105),Z3660,Z3660⟩⟩,⟨⟨(R u68 Z1025 68),Z5624,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1977,Z6410,Z1977,Z1977⟩,⟨(R Z2834 u115 115),(R Z7262 u74 74),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z4800⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5779,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2153,Z6600,Z2153,Z2153⟩,⟨(R Z3051 u115 115),(R (R Z7468 u77 77) u105 105),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5127⟩⟩,⟨⟨⟨Z320,Z5307,Z320,Z320⟩,⟨(R u32 Z1573 32),Z6092,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),(R Z7043 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3337,Z7597,Z3337,Z3337⟩⟩,⟨⟨(R Z746 u11 11),Z5491,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1832,(R (R Z6321 u77 77) u105 105),Z1832,Z1832⟩,⟨Z2647,(R (R (R Z7191 u74 74) u77 77) u89 89),Z2647,Z2647⟩,⟨Z3762,Z7774,Z3762,Z3762⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5694,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z2009,Z6448,Z2009,Z2009⟩,⟨(R Z2892 u118 118),(R (R Z7400 u77 77) u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z4900⟩,⟨⟨(R (R Z1354 u74 74) u89 89),Z5811,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2203,(R Z6652 u105 105),Z2203,Z2203⟩,⟨Z3100,Z7493,Z3100,Z3100⟩,Z5173⟩⟩,⟨⟨⟨(R u68 Z385 68),Z5380,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1629 32),Z6156,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),(R Z7080 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3456,(R Z7691 u89 89),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5530,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1865,Z6349,Z1865,Z1865⟩,⟨(R Z2678 u115 115),(R Z7209 u74 74),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3873⟩,⟨⟨(R u21 Z1160 21),Z5727,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2028,Z6533,Z2028,Z2028⟩,⟨Z2983,(R Z7419 u77 77),Z2983,Z2983⟩,Z5056⟩,⟨⟨(R u32 Z1414 32),Z5836,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2253 48),Z6887,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3153,Z7522,Z3153,Z3153⟩,Z5219⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5253,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u21 Z1480 21),Z5867,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2307,Z6953,Z2307,Z2307⟩,⟨Z3226,Z7545,Z3226,Z3226⟩⟩,⟨⟨Z565,Z5423,Z565,Z565⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6210 u74 74),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2473 112),Z7104,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3596,(R (R Z7716 u89 89) u105 105),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5581,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u54 Z1941 54),Z6380,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7245 u74 74) u89 89),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4762⟩,⟨⟨(R u32 Z1218 32),Z5757,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6572,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7452 u77 77),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5091⟩⟩,⟨⟨⟨Z293,Z5283,Z293,Z293⟩,⟨(R u32 Z1522 32),(R Z6044 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2346 u77 77) u105 105),Z6998,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3264,(R (R Z7581 u89 89) u105 105),Z3264,Z3264⟩⟩,⟨⟨Z679,Z5467,Z679,Z679⟩,⟨(R u3 Z1783 3),(R (R Z6306 u77 77) u89 89),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u113 Z2515 113),(R Z7138 u105 105),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3688,Z7747,Z3688,Z3688⟩⟩,⟨⟨(R u68 Z1031 68),Z5649,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1988,Z6416,Z1988,Z1988⟩,⟨(R Z2839 u115 115),(R Z7266 u74 74),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z4808⟩,⟨⟨Z1307,Z5787,Z1307,Z1307⟩,⟨Z2162,Z6608,Z2162,Z2162⟩,⟨Z3056,(R (R Z7473 u77 77) u105 105),Z3056,Z3056⟩,Z5140⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5312,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1577 32),Z6113,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),(R Z7050 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3395,Z7602,Z3395,Z3395⟩⟩,⟨⟨(R Z774 u77 77),Z5498,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1844 u4 4),(R Z6326 u77 77),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z7195 u74 74) u77 77) u105 105),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3827,(R Z7779 u105 105),Z3827,Z3827⟩⟩,⟨⟨Z1138,Z5703,Z1138,Z1138⟩,⟨Z2015,(R Z6496 u89 89),Z2015,Z2015⟩,⟨Z2946,(R (R Z7404 u77 77) u105 105),Z2946,Z2946⟩,Z4916⟩,⟨⟨(R (R Z1358 u74 74) u89 89),Z5815,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2223,Z6670,Z2223,Z2223⟩,⟨Z3105,Z7498,Z3105,Z3105⟩,Z5185⟩⟩,⟨⟨⟨Z472,Z5389,Z472,Z472⟩,⟨(R u96 Z1643 96),Z6166,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),Z7085,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3465,(R Z7696 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z920,Z5538,Z920,Z920⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6358 u89 89),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2719 113),(R Z7214 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3878⟩,⟨⟨Z1167,Z5733,Z1167,Z1167⟩,⟨(R u48 Z2039 48),Z6540,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2989,(R (R Z7434 u77 77) u89 89),Z2989,Z2989⟩,Z5060⟩,⟨⟨(R u32 Z1425 32),Z5848,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2260 48),(R (R Z6902 u74 74) u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3157,Z7527,Z3157,Z3157⟩,Z5224⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5258,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u21 Z1484 21),Z5872,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2312,(R Z6960 u89 89),Z2312,Z2312⟩,⟨Z3233,(R Z7550 u105 105),Z3233,Z3233⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5430,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨Z1749,(R Z6222 u74 74),Z1749,Z1749⟩,⟨(R u112 Z2477 112),(R Z7119 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3617,(R Z7728 u89 89),Z3617,Z3617⟩⟩,⟨⟨Z993,Z5586,Z993,Z993⟩,⟨Z1955,Z6391,Z1955,Z1955⟩,⟨Z2817,(R Z7249 u74 74),Z2817,Z2817⟩,Z4769⟩,⟨⟨(R u96 Z1235 96),Z5764,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,(R Z6576 u105 105),Z2136,Z2136⟩,⟨Z3032,(R Z7457 u77 77),Z3032,Z3032⟩,Z5104⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5290,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1533 32),(R Z6058 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),(R Z7016 u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7587 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5476,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6311 u77 77),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2552 113),Z7149,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3718,(R Z7752 u105 105),Z3718,Z3718⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5668,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1992,(R Z6424 u105 105),Z1992,Z1992⟩,⟨(R u54 Z2844 54),(R (R Z7274 u74 74) u105 105),(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z4854⟩,⟨⟨Z1314,Z5798,Z1314,Z1314⟩,⟨(R (R Z2184 u74 74) u105 105),Z6628,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3073,(R Z7478 u77 77),Z3073,Z3073⟩,Z5144⟩⟩,⟨⟨⟨Z353,Z5362,Z353,Z353⟩,⟨(R u32 Z1581 32),(R Z6128 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2402 48),(R (R Z7071 u77 77) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3433,Z7611,Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5504,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u68 Z1848 68),(R Z6336 u77 77),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2670,(R (R Z7200 u74 74) u77 77),Z2670,Z2670⟩,⟨Z3832,Z7791,Z3832,Z3832⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5707,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2019,(R (R Z6506 u89 89) u105 105),Z2019,Z2019⟩,⟨Z2965,(R Z7409 u77 77),Z2965,Z2965⟩,Z4933⟩,⟨⟨Z1369,Z5827,Z1369,Z1369⟩,⟨(R u75 Z2233 75),Z6696,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3121,(R Z7513 u89 89),Z3121,Z3121⟩,Z5192⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5401,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1649 96),(R Z6180 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),Z7089,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3514,(R Z7701 u89 89),Z3514,Z3514⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5557,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1900,Z6362,Z1900,Z1900⟩,⟨(R u54 Z2749 54),(R Z7219 u74 74),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3882⟩,⟨⟨Z1192,Z5742,Z1192,Z1192⟩,⟨(R u48 Z2048 48),(R Z6544 u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2994,(R (R Z7438 u77 77) u89 89),Z2994,Z2994⟩,Z5064⟩,⟨⟨(R u32 Z1432 32),Z5853,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),(R Z6914 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u54 Z3166 54),Z7531,(R u54 Z3166 54),(R u54 Z3166 54)⟩,Z5232⟩⟩⟩,⟨⟨⟨⟨Z262,Z5262,Z262,Z262⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5914,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2318,(R Z6983 u89 89),Z2318,Z2318⟩,⟨Z3248,Z7561,Z3248,Z3248⟩⟩,⟨⟨Z634,Z5441,Z634,Z634⟩,⟨(R Z1759 u97 97),(R Z6232 u74 74),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2481 112),(R Z7127 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3652,Z7737,Z3652,Z3652⟩⟩,⟨⟨Z1016,Z5608,Z1016,Z1016⟩,⟨Z1968,Z6400,Z1968,Z1968⟩,⟨Z2827,(R Z7255 u74 74),Z2827,Z2827⟩,Z4780⟩,⟨⟨(R u96 Z1242 96),Z5771,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2144,Z6592,Z2144,Z2144⟩,⟨(R Z3046 u115 115),(R (R Z7461 u77 77) u105 105),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5116⟩⟩,⟨⟨⟨Z309,Z5303,Z309,Z309⟩,⟨(R u96 Z1556 96),Z6072,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R (R Z7038 u74 74) u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7591,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z738,Z5480,Z738,Z738⟩,⟨Z1819,(R Z6315 u77 77),Z1819,Z1819⟩,⟨(R Z2574 u118 118),(R Z7156 u105 105),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3758,Z7765,Z3758,Z3758⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5679,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z2002,Z6436,Z2002,Z2002⟩,⟨Z2872,(R Z7289 u74 74),Z2872,Z2872⟩,Z4889⟩,⟨⟨Z1327,Z5805,Z1327,Z1327⟩,⟨Z2191,(R Z6638 u105 105),Z2191,Z2191⟩,⟨Z3078,(R Z7488 u77 77),Z3078,Z3078⟩,Z5152⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5373,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1605 96),Z6140,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),(R (R Z7075 u77 77) u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3439,(R Z7617 u105 105),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5508,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u68 Z1857 68),(R Z6342 u77 77),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2674,(R Z7205 u74 74),Z2674,Z2674⟩,⟨Z3861,(R Z7819 u105 105),Z3861,Z3861⟩⟩,⟨⟨(R u21 Z1149 21),Z5720,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2023,(R Z6522 u89 89),Z2023,Z2023⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7414 u77 77),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5005⟩,⟨⟨(R Z1383 u11 11),Z5832,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u48 Z2243 48),Z6704,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3133,(R Z7518 u89 89),Z3133,Z3133⟩,Z5211⟩⟩,⟨⟨⟨(R u75 Z544 75),Z5410,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1653 96),(R Z6194 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2460 48),Z7094,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3564,(R (R Z7705 u89 89) u105 105),Z3564,Z3564⟩⟩,⟨⟨Z936,Z5564,Z936,Z936⟩,⟨(R (R Z1922 u69 69) u97 97),Z6367,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7224 u74 74),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z3886⟩,⟨⟨(R Z1196 u85 85),Z5746,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2064 112),Z6554,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2998,(R (R Z7443 u77 77) u89 89),Z2998,Z2998⟩,Z5068⟩,⟨⟨(R u96 Z1452 96),Z5858,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),(R Z6936 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3181,Z7536,Z3181,Z3181⟩,Z5238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z184 68),Z5244,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u21 Z1474 21),Z5864,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2304,Z6949,Z2304,Z2304⟩,⟨Z3211,Z7542,Z3211,Z3211⟩⟩,⟨⟨(R u75 (R u73 Z554 73) 75),Z5416,(R u75 (R u73 Z554 73) 75),(R u75 (R u73 Z554 73) 75)⟩,⟨(R u96 Z1658 96),(R Z6204 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2467 48),(R Z7100 u105 105),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3589,(R (R Z7712 u89 89) u105 105),Z3589,Z3589⟩⟩,⟨⟨Z967,Z5576,Z967,Z967⟩,⟨(R u54 Z1932 54),(R Z6375 u105 105),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2796,(R (R (R Z7241 u74 74) u89 89) u105 105),Z2796,Z2796⟩,Z4756⟩,⟨⟨(R u32 Z1210 32),Z5751,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2073 112),Z6562,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3018,(R Z7449 u77 77),Z3018,Z3018⟩,Z5077⟩⟩,⟨⟨⟨Z287,Z5267,Z287,Z287⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5946,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z6989 u89 89),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3260,(R Z7578 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z676,Z5462,Z676,Z676⟩,⟨Z1765,(R Z6297 u77 77),Z1765,Z1765⟩,⟨(R u112 Z2487 112),Z7134,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3680,Z7744,Z3680,Z3680⟩⟩,⟨⟨(R u68 Z1027 68),Z5628,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1978,Z6411,Z1978,Z1978⟩,⟨(R Z2835 u115 115),(R Z7263 u74 74),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z4802⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5784,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2156,(R Z6602 u105 105),Z2156,Z2156⟩,⟨Z3052,(R (R Z7470 u77 77) u105 105),Z3052,Z3052⟩,Z5137⟩⟩,⟨⟨⟨Z336,Z5308,Z336,Z336⟩,⟨(R u32 Z1574 32),Z6096,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),(R Z7044 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3339,(R Z7598 u105 105),Z3339,Z3339⟩⟩,⟨⟨(R Z747 u11 11),Z5495,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1839,(R (R Z6322 u77 77) u105 105),Z1839,Z1839⟩,⟨Z2648,(R (R Z7192 u74 74) u77 77),Z2648,Z2648⟩,⟨Z3763,Z7775,Z3763,Z3763⟩⟩,⟨⟨(R u54 Z1113 54),Z5699,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2010,(R Z6493 u89 89),Z2010,Z2010⟩,⟨(R u113 Z2921 113),(R Z7401 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4903⟩,⟨⟨(R Z1355 u89 89),Z5812,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2206,Z6660,Z2206,Z2206⟩,⟨Z3101,(R Z7494 u105 105),Z3101,Z3101⟩,Z5178⟩⟩,⟨⟨⟨(R u68 Z392 68),Z5381,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1631 32),Z6158,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2428 112),(R Z7081 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3458,(R Z7693 u89 89),Z3458,Z3458⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5531,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1871,Z6351,Z1871,Z1871⟩,⟨(R Z2679 u115 115),(R Z7211 u74 74),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3874⟩,⟨⟨(R u21 Z1161 21),Z5728,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2032 48),Z6534,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2984,(R Z7420 u77 77),Z2984,Z2984⟩,Z5057⟩,⟨⟨(R u32 Z1419 32),Z5837,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2254 48),Z6888,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3154,Z7523,Z3154,Z3154⟩,Z5220⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5254,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u21 Z1481 21),Z5869,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2308,Z6956,Z2308,Z2308⟩,⟨Z3228,(R Z7546 u105 105),Z3228,Z3228⟩⟩,⟨⟨(R Z588 u11 11),Z5427,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6212 u74 74),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2474 112),Z7105,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3614,(R (R Z7717 u89 89) u105 105),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5582,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u54 Z1943 54),Z6388,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z7246 u74 74) u89 89),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4763⟩,⟨⟨(R u32 Z1219 32),Z5758,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6573 u105 105),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7453 u77 77),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5097⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5287,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1523 32),Z6045,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2347 u77 77) u105 105),Z6999,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7582 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z694,Z5469,Z694,Z694⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R Z6308 u77 77) u89 89),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7142,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3707,(R Z7748 u105 105),Z3707,Z3707⟩⟩,⟨⟨Z1037,Z5652,Z1037,Z1037⟩,⟨Z1989,Z6420,Z1989,Z1989⟩,⟨Z2840,(R Z7269 u74 74),Z2840,Z2840⟩,Z4811⟩,⟨⟨Z1309,Z5788,Z1309,Z1309⟩,⟨Z2176,Z6616,Z2176,Z2176⟩,⟨Z3060,(R Z7475 u77 77),Z3060,Z3060⟩,Z5141⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5353,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1578 32),Z6114,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),(R Z7051 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3397,Z7604,Z3397,Z3397⟩⟩,⟨⟨Z777,Z5501,Z777,Z777⟩,⟨Z1845,(R Z6328 u77 77),Z1845,Z1845⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7196 u74 74) u77 77),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3829,(R Z7780 u105 105),Z3829,Z3829⟩⟩,⟨⟨(R Z1142 u85 85),Z5704,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2016,(R Z6500 u89 89),Z2016,Z2016⟩,⟨Z2958,(R Z7405 u77 77),Z2958,Z2958⟩,Z4926⟩,⟨⟨(R Z1359 u74 74),Z5816,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u75 Z2224 75),Z6672,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3108,Z7499,Z3108,Z3108⟩,Z5186⟩⟩,⟨⟨⟨Z475,Z5393,Z475,Z475⟩,⟨(R u96 Z1646 96),Z6168,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),Z7086,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3467,(R Z7697 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z922,Z5540,Z922,Z922⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6359 u89 89),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2724 113),(R (R Z7216 u74 74) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3879⟩,⟨⟨Z1173,Z5735,Z1173,Z1173⟩,⟨(R u48 Z2041 48),(R Z6541 u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2990,(R (R Z7435 u77 77) u89 89),Z2990,Z2990⟩,Z5061⟩,⟨⟨(R u32 Z1426 32),Z5849,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2261 48),(R Z6903 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,Z7528,Z3158,Z3158⟩,Z5227⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5259,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1485,Z5883,Z1485,Z1485⟩,⟨Z2313,Z6962,Z2313,Z2313⟩,⟨Z3234,(R Z7551 u105 105),Z3234,Z3234⟩⟩,⟨⟨Z621,Z5436,Z621,Z621⟩,⟨Z1750,(R Z6224 u74 74),Z1750,Z1750⟩,⟨(R u112 Z2478 112),(R Z7120 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3618,Z7733,Z3618,Z3618⟩⟩,⟨⟨Z1002,Z5597,Z1002,Z1002⟩,⟨Z1957,Z6392,Z1957,Z1957⟩,⟨Z2821,(R (R Z7250 u74 74) u105 105),Z2821,Z2821⟩,Z4771⟩,⟨⟨(R u96 Z1236 96),Z5765,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2138,Z6580,Z2138,Z2138⟩,⟨Z3035,(R Z7458 u77 77),Z3035,Z3035⟩,Z5110⟩⟩,⟨⟨⟨Z300,Z5291,Z300,Z300⟩,⟨(R u32 Z1534 32),Z6062,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),(R Z7018 u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7588,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z721 u77 77),Z5477,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6312 u77 77),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2556 113),(R Z7152 u105 105),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3722,(R Z7753 u105 105),Z3722,Z3722⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5669,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1993,Z6428,Z1993,Z1993⟩,⟨(R u54 Z2852 54),(R (R Z7275 u74 74) u105 105),(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z4857⟩,⟨⟨Z1315,Z5800,Z1315,Z1315⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z6630 u105 105),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3074,(R Z7484 u77 77),Z3074,Z3074⟩,Z5145⟩⟩,⟨⟨⟨Z357,Z5368,Z357,Z357⟩,⟨(R u32 Z1582 32),Z6130,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),(R Z7072 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3434,(R Z7612 u105 105),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5505,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u68 Z1853 68),(R Z6337 u77 77),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2671,(R (R Z7201 u74 74) u77 77),Z2671,Z2671⟩,⟨Z3858,Z7793,Z3858,Z3858⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5712,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2020,(R (R Z6508 u89 89) u105 105),Z2020,Z2020⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7410 u77 77),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z4934⟩,⟨⟨Z1373,Z5828,Z1373,Z1373⟩,⟨(R u75 Z2234 75),Z6698,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7514 u89 89),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z5197⟩⟩,⟨⟨⟨(R u75 (R u73 Z539 73) 75),Z5404,(R u75 (R u73 Z539 73) 75),(R u75 (R u73 Z539 73) 75)⟩,⟨(R u96 Z1650 96),(R Z6181 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2437 112),Z7091,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3515,(R Z7702 u89 89),Z3515,Z3515⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5561,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1905,Z6363,Z1905,Z1905⟩,⟨(R u54 Z2750 54),(R (R Z7220 u74 74) u105 105),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3883⟩,⟨⟨Z1193,Z5743,Z1193,Z1193⟩,⟨(R u48 Z2050 48),Z6546,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2995,(R (R Z7440 u77 77) u89 89),Z2995,Z2995⟩,Z5065⟩,⟨⟨(R u96 Z1440 96),Z5855,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),(R Z6932 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u54 Z3167 54),(R Z7532 u105 105),(R u54 Z3167 54),(R u54 Z3167 54)⟩,Z5233⟩⟩⟩,⟨⟨⟨⟨Z263,Z5263,Z263,Z263⟩,⟨(R (R Z1514 u85 85) u89 89),Z5922,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2319,(R Z6984 u89 89),Z2319,Z2319⟩,⟨Z3251,Z7563,Z3251,Z3251⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5453,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6293 u77 77),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2482 112),Z7128,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3654,Z7738,Z3654,Z3654⟩⟩,⟨⟨Z1017,Z5610,Z1017,Z1017⟩,⟨(R Z1971 u118 118),(R Z6405 u89 89),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2828,(R Z7257 u74 74),Z2828,Z2828⟩,Z4781⟩,⟨⟨(R u96 Z1245 96),Z5772,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2145,Z6596,Z2145,Z2145⟩,⟨(R Z3047 u115 115),(R Z7462 u77 77),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5120⟩⟩,⟨⟨⟨Z310,Z5304,Z310,Z310⟩,⟨(R u96 Z1557 96),(R Z6076 u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R Z7039 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,Z7593,Z3331,Z3331⟩⟩,⟨⟨Z739,Z5484,Z739,Z739⟩,⟨Z1821,(R Z6316 u77 77),Z1821,Z1821⟩,⟨Z2628,(R Z7157 u105 105),Z2628,Z2628⟩,⟨Z3759,Z7768,Z3759,Z3759⟩⟩,⟨⟨(R u21 Z1101 21),Z5681,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2004,Z6440,Z2004,Z2004⟩,⟨(R Z2887 u118 118),(R Z7290 u74 74),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z4894⟩,⟨⟨Z1333,Z5807,Z1333,Z1333⟩,⟨Z2192,(R Z6640 u105 105),Z2192,Z2192⟩,⟨Z3080,(R Z7490 u89 89),Z3080,Z3080⟩,Z5160⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5374,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1606 96),(R Z6142 u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),(R Z7076 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3451,(R Z7688 u89 89),Z3451,Z3451⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5521,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u68 Z1859 68),(R Z6344 u77 77),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2675 u115 115),(R Z7206 u74 74),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3862,(R Z7820 u105 105),Z3862,Z3862⟩⟩,⟨⟨(R u21 Z1151 21),Z5721,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2024,(R Z6524 u89 89),Z2024,Z2024⟩,⟨Z2978,(R Z7415 u77 77),Z2978,Z2978⟩,Z5007⟩,⟨⟨(R Z1385 u11 11),Z5833,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2247 48),Z6708,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3134,(R Z7519 u89 89),Z3134,Z3134⟩,Z5212⟩⟩,⟨⟨⟨(R u75 Z545 75),Z5411,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1654 96),(R Z6196 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2461 48),(R Z7096 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3569,(R Z7706 u89 89),Z3569,Z3569⟩⟩,⟨⟨Z941,Z5565,Z941,Z941⟩,⟨(R (R Z1923 u69 69) u97 97),Z6368,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7225 u74 74),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4733⟩,⟨⟨(R Z1198 u85 85),Z5747,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2065 112),Z6555,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,(R Z7444 u77 77),Z2999,Z2999⟩,Z5069⟩,⟨⟨(R u96 Z1457 96),Z5859,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),(R Z6937 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3190,Z7537,Z3190,Z3190⟩,Z5239⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32918 ok32918)
