import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s15244 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 909817293809729544) (lf 2113540) (lf 2113540)) (lf 96218744414351) (lf 2105567) (lf 9371927861033094037534)) (node (node (lf 42334217805837) (lf 9530425358) (lf 42334217805837) (lf 42334217805837)) (lf 855787295844155546) (lf 1056889) (lf 9372063014101892137072)) (node (node (lf 1252047979033116695) (lf 93469495214122) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 181425459003467) (lf 3244363) (lf 111061479538708)) (node (lf 99517413531813) (lf 14765719765) (lf 7822203192758487072784) (lf 91270270631974))) (node (node (node (lf 9597689991) (lf 9127804936) (lf 9597689991) (lf 9597689991)) (lf 11879702701) (lf 136355549610152) (lf 7822347324439237607470)) (node (node (lf 7527046286980976582788) (lf 11408850964) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 12819292335) (lf 3449251) (lf 909815644542287880)) (node (node (lf 972878685320454294) (lf 15973253230) (lf 972878685320454294) (lf 972878685320454294)) (lf 13758980237) (lf 3244399) (lf 141297311170582)) (node (lf 100066833784966) (lf 8120901719) (lf 7822176175558769311768) (lf 13288128545))) (node (node (node (lf 9740205152083657170948) (lf 90169349685260) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 103366442524836) (lf 139654084813006) (lf 9372062982216054931510)) (node (node (lf 7600842263877932630150) (lf 91269531746326) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 2105529) (lf 3408153) (lf 141296640081932)) (node (node (lf 981886983952621706) (lf 11409178666) (lf 981886983952621706) (lf 981886983952621706)) (lf 122609439694991) (lf 3424633) (lf 10805788698)) (node (lf 32438747504683) (lf 121510733373595) (lf 7895918118056491204636) (lf 141303216980050))) (node (node (node (lf 7379454317793767399558) (lf 82472901722126) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 12416639145) (lf 1693423836756377656) (lf 8855401038958056620110)) (node (node (lf 7674638256168252850312) (lf 111061009776666) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 118211393167559) (lf 3309867) (lf 1157533965415399438)) (node (node (lf 87421577519247) (lf 999506) (lf 87421577519247) (lf 87421577519247)) (lf 14027448521) (lf 5829873768000938803216) (lf 765703206922960934)) (node (lf 95119232770189) (lf 14967070935) (lf 9371927859933582409756) (lf 1056890)))) (node (node (node (node (lf 9262121092) (lf 90169081249800) (lf 9262121092) (lf 9262121092)) (lf 7010555477762724118670) (lf 1810593) (lf 9371765736944066543656)) (node (node (lf 86321394720901) (lf 10334978068) (lf 86321394720901) (lf 86321394720901)) (lf 12685107381) (lf 2105593) (lf 725156514947497992)) (node (node (lf 118209782145159) (lf 13288898630) (lf 118209782145159) (lf 118209782145159)) (lf 120410282221707) (lf 3227987) (lf 2105364)) (node (lf 94569275629700) (lf 65426781003799) (lf 8043618164838932889616) (lf 93469293559850))) (node (node (node (lf 10134610055) (lf 765688905285664780) (lf 10134610055) (lf 10134610055)) (lf 11879686313) (lf 16107798700) (lf 9371900848231422787630)) (node (node (lf 43433863553039) (lf 15972810772) (lf 43433863553039) (lf 43433863553039)) (lf 516145) (lf 3244301) (lf 725157614727577612)) (node (node (lf 50029859676187) (lf 1343610) (lf 50029859676187) (lf 50029859676187)) (lf 61028331806735) (lf 3408241) (lf 88520753332246)) (node (lf 31338833174537) (lf 14564384969) (lf 7379517368183718068248) (lf 141300532691014))) (node (node (node (lf 110512261111943) (lf 93467883945996) (lf 110512261111943) (lf 110512261111943)) (lf 12416639143) (lf 139654017433774) (lf 9298086856935755857978)) (node (node (lf 1187857) (lf 111060741341206) (lf 1187857) (lf 1187857)) (lf 9445588753034933305504) (lf 3244315) (lf 88520082276364)) (node (node (lf 121506572230797) (lf 111063962566726) (lf 121506572230797) (lf 121506572230797)) (lf 131405532684431) (lf 3219847) (lf 88521021800474)) (node (lf 163831125229611) (lf 999920078253801626) (lf 7527055294175667142684) (lf 2105426))) (node (node (node (lf 11476770955) (lf 90169483608078) (lf 11476770955) (lf 11476770955)) (lf 12416622745) (lf 68727731871803) (lf 9150566958536455831630)) (node (node (lf 46731190542357) (lf 765703207124287526) (lf 46731190542357) (lf 46731190542357)) (lf 117661570236615) (lf 3408193) (lf 141296774299662)) (node (lf 122606218043535) (lf 14027399313) (lf 7895909104260166680592) (lf 909818394999078950)) (node (lf 11879686309) (lf 14967038159) (lf 7600842271570151194654) (lf 738667313829609480)))) (node (node (node (node (lf 73733) (lf 93467615510536) (lf 73733) (lf 73733)) (lf 8781505959783715618958) (lf 2105553) (lf 9372080988917983051816)) (node (node (lf 112711552868493) (lf 111061680865300) (lf 112711552868493) (lf 112711552868493)) (lf 12685058221) (lf 3219847) (lf 88519813005320)) (node (node (lf 963870386017198214) (lf 1071967772995338314) (lf 963870386017198214) (lf 963870386017198214)) (lf 113263389532298) (lf 3359063) (lf 1157516373765963798)) (node (lf 161631296618535) (lf 122609976533143) (lf 7896134284241535614992) (lf 93469293854762))) (node (node (node (lf 13355901063) (lf 9395404812) (lf 13355901063) (lf 13355901063)) (lf 16174686353) (lf 69826572574799) (lf 9372080992216517935150)) (node (node (lf 113809185431691) (lf 765702106673135638) (lf 113809185431691) (lf 113809185431691)) (lf 1564857) (lf 3408145) (lf 725164211797442572)) (node (node (lf 1270064574955225115) (lf 108862791794726) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 61028197523471) (lf 3506545) (lf 1157516374034399258)) (node (lf 11342766245) (lf 14564270233) (lf 7822320290746845429784) (lf 1071967772794011722))) (node (node (node (lf 110512261111941) (lf 111060070252556) (lf 110512261111941) (lf 110512261111941)) (lf 12282290327) (lf 1974511) (lf 9371909862027747311674)) (node (node (lf 82209907429036952849072140) (lf 909817295017689114) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 696397) (lf 3408159) (lf 1157507577135939598)) (node (node (lf 1302559) (lf 13288521798) (lf 1302559) (lf 1302559)) (lf 8781650092566125265038) (lf 3391869) (lf 93469495533610)) (node (lf 102266125508746) (lf 14832853197) (lf 9371729701549977747484) (lf 15973228654))) (node (node (node (lf 13624270987) (lf 90169483935758) (lf 13624270987) (lf 13624270987)) (lf 1531963) (lf 140754468700348) (lf 9372081009808703979598)) (node (node (lf 10182981046451145187332) (lf 11141414950) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1646665) (lf 3178821) (lf 88520216461326)) (node (lf 1318945) (lf 185823505596499) (lf 7895918111459421437968) (lf 1071947981584711718)) (node (lf 6936768500368374268044) (lf 14966972575) (lf 7896026205547059920926) (lf 78074452492296)))) (node (node (node (node (lf 9463472261) (lf 9127477256) (lf 9463472261) (lf 9463472261)) (lf 3288702993) (lf 16644964552) (lf 9372080991117006307372)) (node (node (lf 6346382602072256233604) (lf 11006820372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 4228309023) (lf 3318163) (lf 90170759118856)) (node (node (lf 84628054252200188107210772) (lf 130852890460242) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 5436448843) (lf 3440993) (lf 1157533965952270358)) (node (lf 96218610196615) (lf 118761685827734) (lf 7379400274593406222360) (lf 108862456348742))) (node (node (node (lf 22541666230281) (lf 765702106002046988) (lf 22541666230281) (lf 22541666230281)) (lf 12483739828) (lf 1648386740367253550) (lf 9371900852629469298742)) (node (node (lf 96217938911367) (lf 1071946881334886422) (lf 96217938911367) (lf 96217938911367)) (lf 1548465) (lf 3277077) (lf 765700456734605324)) (node (node (lf 837756402579759242) (lf 11141038118) (lf 837756402579759242) (lf 837756402579759242)) (lf 122609439695047) (lf 3277175) (lf 1157536165243994138)) (node (lf 12416524453) (lf 67626072694859) (lf 9372080980121890029592) (lf 13557047370))) (node (node (node (lf 110512261243017) (lf 9396240396) (lf 110512261243017) (lf 110512261243017)) (lf 8120639541) (lf 1684415537923154006) (lf 9371927876426256826426)) (node (node (lf 114908697043081) (lf 90170289209370) (lf 114908697043081) (lf 114908697043081)) (lf 47834058006599) (lf 3309863) (lf 1157516373229092878)) (node (node (lf 34636696870927) (lf 13556957258) (lf 34636696870927) (lf 34636696870927)) (lf 7583965257) (lf 7379382255796850196496) (lf 130852890878062)) (node (lf 33538124898317) (lf 14832738461) (lf 8043618171436002656284) (lf 1319030))) (node (node (node (lf 1155085) (lf 111060204470286) (lf 1155085) (lf 1155085)) (lf 103916399583387) (lf 140754602934462) (lf 9371927891819419615318)) (node (node (lf 47830836387863) (lf 93469494886442) (lf 47830836387863) (lf 47830836387863)) (lf 13490512009) (lf 3260743) (lf 11007172628)) (node (lf 1319071) (lf 14765719765) (lf 7600833256674315042832) (lf 11141128230)) (node (lf 61026049810447) (lf 106390194915959185433296928) (lf 8043699237328807100446) (lf 675614718815289352))))) (node (node (node (node (node (lf 1106053) (lf 90169080954888) (lf 1106053) (lf 1106053)) (lf 131403384971431) (lf 1826977) (lf 9372026940224896368670)) (node (node (lf 9887797121270329483268) (lf 9530458126) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094124077) (lf 1056881) (lf 9372081028500401651824)) (node (node (lf 118208171548823) (lf 909835987386449990) (lf 118208171548823) (lf 118208171548823)) (lf 181425459019851) (lf 3293515) (lf 130852689133588)) (node (lf 95119098552453) (lf 1761367) (lf 7895990169053459496976) (lf 141298385240102))) (node (node (node (lf 10134560903) (lf 639588114242846732) (lf 10134560903) (lf 10134560903)) (lf 11879702697) (lf 16174915757) (lf 7896134300734210031662)) (node (node (lf 1171471) (lf 13288128532) (lf 1171471) (lf 1171471)) (lf 17114325175) (lf 3547567) (lf 88519813513224)) (node (node (lf 7969822190145161576584) (lf 130852890525806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 14832738445) (lf 3285391) (lf 1157555956185153558)) (node (lf 100067236438150) (lf 8120901717) (lf 7895981166252251250712) (lf 13288611910))) (node (node (node (lf 92918464454791) (lf 90169349718028) (lf 92918464454791) (lf 92918464454791)) (lf 1499191) (lf 139654084812974) (lf 9372080996614564446262)) (node (node (lf 7600842271574581174410) (lf 93468555034646) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1450145) (lf 3424537) (lf 1071945231396356108)) (node (node (lf 1286173) (lf 130853293113386) (lf 1286173) (lf 1286173)) (lf 131405532717199) (lf 3449251) (lf 17248239642)) (node (lf 1342104577880981547) (lf 122060556427466) (lf 9371657643955939688476) (lf 671777))) (node (node (node (lf 7379454317793767399556) (lf 747687707626749966) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 12416639129) (lf 140754200232120) (lf 9298122896727891165262)) (node (node (lf 7674638256168252833928) (lf 10335436826) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 113812943986823) (lf 3326251) (lf 909815644944941070)) (node (node (lf 105014032031895) (lf 15972876398) (lf 105014032031895) (lf 105014032031895)) (lf 14027448465) (lf 6420169578360718196752) (lf 1157518573862993958)) (node (lf 11611234469) (lf 14967070927) (lf 9372026939125384740892) (lf 2105466)))) (node (node (node (node (lf 1089541) (lf 90169081282568) (lf 1089541) (lf 1089541)) (lf 8781505959783715651750) (lf 1777873) (lf 7379535391378320605224)) (node (node (lf 95117487743109) (lf 91270471270420) (lf 95117487743109) (lf 95117487743109)) (lf 12685107373) (lf 2105585) (lf 1157502079175065608)) (node (node (lf 819742003801809030) (lf 108862657970246) (lf 819742003801809030) (lf 819742003801809030)) (lf 120410416439435) (lf 3277139) (lf 725164212468531222)) (node (lf 98967322140804) (lf 65426780905495) (lf 7822320286348798918672) (lf 1071950180607967274))) (node (node (node (lf 11208351879) (lf 891789696731086860) (lf 11208351879) (lf 11208351879)) (lf 11879686289) (lf 16913105068) (lf 8855419035764380090414)) (node (node (lf 43433863667727) (lf 966676) (lf 43433863667727) (lf 43433863667727)) (lf 466993) (lf 3211535) (lf 88520081440780)) (node (node (lf 50031738724379) (lf 11006853238) (lf 50031738724379) (lf 50031738724379)) (lf 61028197556295) (lf 3441009) (lf 141297311465494)) (node (lf 97318121824421) (lf 16711885015) (lf 9371765728147973521432) (lf 141300532723782))) (node (node (node (lf 84122371432581) (lf 891789697536802828) (lf 84122371432581) (lf 84122371432581)) (lf 101717107859607) (lf 1974385) (lf 9371873833230728282170)) (node (node (lf 9346855575561) (lf 10067001366) (lf 9346855575561) (lf 9346855575561)) (lf 630857) (lf 3277083) (lf 88520215658510)) (node (node (lf 990895282853224602) (lf 909835984299442246) (lf 990895282853224602) (lf 990895282853224602)) (lf 8781650092566125297862) (lf 3244411) (lf 141297579933722)) (node (lf 96218878664843) (lf 120960977551514) (lf 7600842270470639566876) (lf 10805493842))) (node (node (node (lf 13624254603) (lf 1071946880798015502) (lf 13624254603) (lf 13624254603)) (lf 16711622837) (lf 69827243499579) (lf 9298140911126400680014)) (node (node (lf 46732801155093) (lf 891803996690890790) (lf 46732801155093) (lf 46732801155093)) (lf 113263121064070) (lf 3506497) (lf 1071945231530573838)) (node (lf 8191210140627843104918) (lf 16174948497) (lf 6346391609265000529936) (lf 1157536166049300518)) (node (lf 103915460010125) (lf 17114587351) (lf 7895990176750040891422) (lf 7305541231908302716936)))) (node (node (node (node (lf 1409392645) (lf 7453376393276635529224) (lf 1409392645) (lf 1409392645)) (lf 8781505959233624260750) (lf 1712289) (lf 7527055302971760164908)) (node (node (lf 95118293049477) (lf 11006525460) (lf 95118293049477) (lf 95118293049477)) (lf 12685058205) (lf 3227907) (lf 141296371138568)) (node (node (lf 963870386419851398) (lf 13557334090) (lf 963870386419851398) (lf 963870386419851398)) (lf 119860459298954) (lf 3318163) (lf 765700457405693974)) (node (lf 161631833489447) (lf 122060287959238) (lf 8043708236831480463376) (lf 93469293887530))) (node (node (node (lf 13356032135) (lf 7305586270103599759372) (lf 13356032135) (lf 13356032135)) (lf 12550856885) (lf 69826572574767) (lf 9372026952319524274228)) (node (node (lf 96216999387271) (lf 891802896239738902) (lf 96216999387271) (lf 96216999387271)) (lf 1564849) (lf 3490065) (lf 90170759151628)) (node (node (lf 1270064576834273307) (lf 111061815083046) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 61029271330831) (lf 3539313) (lf 891801247240732698)) (node (lf 12416524455) (lf 16711884953) (lf 8043699234030272217112) (lf 1157555959674814538))) (node (node (node (lf 92919001391241) (lf 9395912716) (lf 92919001391241) (lf 92919001391241)) (lf 105015642742935) (lf 1974449) (lf 8855419042361449857082)) (node (node (lf 82209907429036952849072136) (lf 90170288914458) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 696325) (lf 3211559) (lf 1157509776159227918)) (node (node (lf 17044242358287) (lf 13288554566) (lf 17044242358287) (lf 17044242358287)) (lf 5436465225) (lf 3416479) (lf 108862658322502)) (node (lf 102266259726474) (lf 16980353243) (lf 7896026204447548293148) (lf 17248927854))) (node (node (node (lf 11476885643) (lf 91268994875406) (lf 11476885643) (lf 11476885643)) (lf 67624193450027) (lf 2089087) (lf 9372026969911710318676)) (node (node (lf 10182981059645284720644) (lf 91270471925798) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 4899528713) (lf 3342661) (lf 141296774594574)) (node (lf 270365) (lf 5973385299) (lf 8043492064049366286352) (lf 1157555957258895398)) (node (lf 1433647) (lf 778329) (lf 8043618172535514284062) (lf 90169080446984)))) (node (node (node (node (lf 11074084997) (lf 130851011411976) (lf 11074084997) (lf 11074084997)) (lf 3288670225) (lf 16644964520) (lf 7379508373079091216430)) (node (node (lf 7526974222789667537028) (lf 11006853140) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12819325111) (lf 3326211) (lf 747686057956655112)) (node (node (lf 84628054252200188107210760) (lf 1343570) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 5167996941) (lf 3514795) (lf 909815645481811990)) (node (lf 100617059360903) (lf 999917878962077846) (lf 7895909108658213191704) (lf 141300532396102))) (node (node (node (lf 40133852274697) (lf 909817294078165004) (lf 40133852274697) (lf 40133852274697)) (lf 1482805) (lf 1648379043718479918) (lf 8043744286519220420662)) (node (node (lf 113811198828687) (lf 11007082518) (lf 113811198828687) (lf 113811198828687)) (lf 1548449) (lf 3211543) (lf 891801246301208588)) (node (node (lf 981871590655615114) (lf 11141070886) (lf 981871590655615114) (lf 981871590655615114)) (lf 131405532717255) (lf 3309943) (lf 88521021472794)) (node (lf 11342749833) (lf 50033349713947) (lf 6346391615862070296604) (lf 141300801126474))) (node (node (node (lf 6198790635083801870468) (lf 90169483100174) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8120639529) (lf 1684415537923153974) (lf 9372026963314640552008)) (node (node (lf 6493974569610265067656) (lf 90170289242138) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 179225630408775) (lf 3326247) (lf 765700456868823054)) (node (node (lf 52228882915343) (lf 13556990026) (lf 52228882915343) (lf 52228882915343)) (lf 5436416017) (lf 7822104113566684741648) (lf 1343649)) (node (lf 1351112876781576204) (lf 6376087639) (lf 9371783744745506291740) (lf 2105462))) (node (node (node (lf 24740957921293) (lf 9530130446) (lf 24740957921293) (lf 24740957921293)) (lf 12819325099) (lf 1153061708313116862) (lf 9372026971011221946454)) (node (node (lf 47832447000599) (lf 1071950180809293866) (lf 47832447000599) (lf 47832447000599)) (lf 972891882211819656) (lf 3293511) (lf 17248321556)) (node (lf 1319069) (lf 14765719765) (lf 7895981161854204739600) (lf 17248337958)) (node (lf 61026049777679) (lf 1827037) (lf 8043708244528061857822) (lf 747687707224096776))))) (node (node (node (node (node (lf 1138821) (lf 1071946880395362312) (lf 1138821) (lf 1138821)) (lf 131403384971407) (lf 1810649) (lf 9372080983420424912926)) (node (node (lf 95117487743115) (lf 90170019987476) (lf 95117487743115) (lf 95117487743115)) (lf 4094009373) (lf 2105599) (lf 9372081032898448162936)) (node (node (lf 118207768879239) (lf 108862657675334) (lf 118207768879239) (lf 118207768879239)) (lf 120410416455883) (lf 3342667) (lf 270356)) (node (lf 99517145063557) (lf 65426781003847) (lf 8043564121643404345360) (lf 891806195512819754))) (node (node (node (lf 11208302727) (lf 738668413609689100) (lf 11208302727) (lf 11208302727)) (lf 11879702673) (lf 16913400012) (lf 8043708253324154880046)) (node (node (lf 25840603766799) (lf 13556596756) (lf 25840603766799) (lf 25840603766799)) (lf 12819226783) (lf 3178761) (lf 17248092168)) (node (node (lf 972878685320454280) (lf 130852890558574) (lf 972878685320454280) (lf 972878685320454280)) (lf 990906280989769868) (lf 3309935) (lf 10805755926)) (node (lf 1384489) (lf 8120901705) (lf 7600842268271616311320) (lf 17248600134))) (node (node (node (lf 110510650499207) (lf 7305658327697637818380) (lf 110510650499207) (lf 110510650499207)) (lf 65424767508503) (lf 131957436039342) (lf 7896134307331279798330)) (node (node (lf 7600842271574581174406) (lf 7453376400973216923670) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 2105521) (lf 3473689) (lf 10805673996)) (node (node (lf 15944730714125) (lf 11409473578) (lf 15944730714125) (lf 15944730714125)) (lf 131406606491847) (lf 3473785) (lf 88521021767706)) (node (lf 163830319906859) (lf 999920078253801626) (lf 7379454319987958022172) (lf 1318994))) (node (node (node (lf 9597722763) (lf 765702106136264718) (lf 9597722763) (lf 9597722763)) (lf 16711622839) (lf 69827377979483) (lf 9371909873022863589454)) (node (node (lf 15944596496389) (lf 130852219371546) (lf 15944596496389) (lf 15944596496389)) (lf 118210990497927) (lf 3391789) (lf 1157536164438687758)) (node (node (lf 105014032031887) (lf 15972909166) (lf 105014032031887) (lf 105014032031887)) (lf 14027432137) (lf 7379400270195359711248) (lf 891803996489564198)) (node (lf 11611234445) (lf 17114587355) (lf 9372080982320913285148) (lf 17247977590)))) (node (node (node (node (lf 872488965) (lf 91268592222216) (lf 872488965) (lf 872488965)) (lf 8781442908838841073806) (lf 2105561) (lf 7822320299542938452008)) (node (node (lf 112709673787525) (lf 93469494558740) (lf 112709673787525) (lf 112709673787525)) (lf 12685107357) (lf 3162371) (lf 725157614459142152)) (node (node (lf 963857191877664902) (lf 108862658003014) (lf 963857191877664902) (lf 963857191877664902)) (lf 119860593524939) (lf 3293523) (lf 1157509776696098838)) (node (lf 98967590576260) (lf 103367511432038939215052822) (lf 7600977371862391160848) (lf 1157555957527330858))) (node (node (node (lf 13355835527) (lf 909804095509004300) (lf 13355835527) (lf 13355835527)) (lf 16174686381) (lf 138554572898476) (lf 9371927869829187059758)) (node (node (lf 1216014783430656015) (lf 999444) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 96718788214909369626001440) (lf 3244303) (lf 141296639574028)) (node (node (lf 50031738740763) (lf 7305676356389798494246) (lf 50031738740763) (lf 50031738740763)) (lf 43435743043599) (lf 3457393) (lf 141297311498262)) (node (lf 101716168335525) (lf 14564384921) (lf 7379535382582227583000) (lf 111061479604298))) (node (node (node (lf 110510650499205) (lf 108861046964236) (lf 110510650499205) (lf 110510650499205)) (lf 12819292327) (lf 13577380161132323012656) (lf 8043744288718243676218)) (node (node (lf 26939175854093) (lf 130851950936086) (lf 26939175854093) (lf 26939175854093)) (lf 696393) (lf 3326235) (lf 141296773791758)) (node (node (lf 8117414157133615939724) (lf 13288226886) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8191291231262545068174) (lf 3309947) (lf 91270472278054)) (node (lf 102266259734699) (lf 122060489179290) (lf 7895990175650529263644) (lf 17247944786))) (node (node (node (lf 10403045515) (lf 11007016974) (lf 10403045515) (lf 10403045515)) (lf 12416524441) (lf 1702429936633724986) (lf 9371927887421373104206)) (node (node (lf 46732801187861) (lf 909818395200405542) (lf 46732801187861) (lf 46732801187861)) (lf 117661167575174) (lf 3522881) (lf 1157555955648282638)) (node (lf 8191210140627843104910) (lf 185823237144659) (lf 6420178585559972954128) (lf 91270270304294)) (node (lf 12684992677) (lf 14967038111) (lf 8043564129339985739806) (lf 630578722809937928)))) (node (node (node (node (lf 106501) (lf 108860778528776) (lf 106501) (lf 106501)) (lf 3288719377) (lf 9445732885817342951584) (lf 7895990184446622285868)) (node (node (lf 112711552835717) (lf 130852890460180) (lf 112711552835717) (lf 112711552835717)) (lf 16980091061) (lf 3260675) (lf 725162012505718792)) (node (node (lf 1253401) (lf 111061681225802) (lf 1253401) (lf 1253401)) (lf 119860593516682) (lf 3375457) (lf 1157518572789252118)) (node (lf 161631833538599) (lf 999917878962077846) (lf 9372026932528314974224) (lf 909835987185123398))) (node (node (node (lf 7305658333200028598407) (lf 738675010679554060) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532085) (lf 62129856700463) (lf 9372080995515052818484)) (node (node (lf 113809185431687) (lf 909817294749253654) (lf 113809185431687) (lf 113809185431687)) (lf 1564833) (lf 3522833) (lf 141298251169804)) (node (node (lf 1270064576834289691) (lf 11140743206) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 114912858300615) (lf 3211639) (lf 1157533966220705818)) (node (lf 11342766217) (lf 1794139) (lf 7896134288639582126104) (lf 13556596769))) (node (node (node (lf 110511187435657) (lf 1071933685316304908) (lf 110511187435657) (lf 110511187435657)) (lf 855785096552431766) (lf 69827109511255) (lf 9150566947541339553850)) (node (node (lf 79724190736521) (lf 1071946881603321882) (lf 79724190736521) (lf 79724190736521)) (lf 1459212463857270788) (lf 3227943) (lf 90170759168014)) (node (node (lf 34636696870935) (lf 13556662346) (lf 34636696870935) (lf 34636696870935)) (lf 7583965263) (lf 3383707) (lf 141300533067846)) (node (lf 1417261) (lf 14832853149) (lf 9371765730346996776988) (lf 141303217045614))) (node (node (node (lf 13624369291) (lf 93468018163726) (lf 13624369291) (lf 13624369291)) (lf 67623924883483) (lf 69827243729007) (lf 9372081013107238862932)) (node (node (lf 1237015) (lf 91270471958566) (lf 1237015) (lf 1237015)) (lf 14027399367) (lf 3211591) (lf 141296774627342)) (node (lf 270361) (lf 6241820755) (lf 7822176171160722800656) (lf 11140382753)) (node (lf 25841409253391) (lf 761937) (lf 9371783745845017919518) (lf 9126969352)))) (node (node (node (node (lf 11074117765) (lf 1071931486293049352) (lf 11074117765) (lf 11074117765)) (lf 7583703081) (lf 16107765928) (lf 8855274920576303972398)) (node (node (lf 7527046280383705464964) (lf 11140382740) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12819325103) (lf 3350935) (lf 765700456466169864)) (node (node (lf 84628054252200188107194376) (lf 11006820434) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 14027432139) (lf 3539297) (lf 1157536164975558678)) (node (lf 100067236446375) (lf 122060220711062) (lf 7379409281792660979736) (lf 1071965573770756166))) (node (node (node (lf 40134926016521) (lf 90169349390348) (lf 40134926016521) (lf 40134926016521)) (lf 12416622757) (lf 1648386740299874350) (lf 8855401025763917086774)) (node (node (lf 6420178585566483398790) (lf 90170020773910) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 2105533) (lf 3277079) (lf 909815644810723340)) (node (node (lf 981886983952629915) (lf 108863060230186) (lf 981886983952629915) (lf 981886983952629915)) (lf 113813078204559) (lf 3342711) (lf 141297579606042)) (node (lf 6789194545579406164104) (lf 67626072694811) (lf 7379409283991684235292) (lf 111061479931978))) (node (node (node (lf 7379382255801213173892) (lf 9529622542) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8120639513) (lf 1684415537855774774) (lf 9372081008709192351820)) (node (node (lf 7674566190327676371080) (lf 91269800181786) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 179226167279687) (lf 3195179) (lf 1157518572252381198)) (node (node (lf 52231030431771) (lf 15972810834) (lf 52231030431771) (lf 52231030431771)) (lf 7583965201) (lf 7895891089861657165840) (lf 2105508)) (node (lf 97318390292645) (lf 6376054863) (lf 7896134290838605381660) (lf 999457))) (node (node (node (lf 42333143965709) (lf 130851414065166) (lf 42333143965709) (lf 42333143965709)) (lf 12819325083) (lf 2105473) (lf 9372081014206750490710)) (node (node (lf 1252047977422454807) (lf 11409850410) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 1663051) (lf 3342663) (lf 93469293232148)) (node (lf 1319065) (lf 1769685) (lf 7527055287578597376016) (lf 91270270599206)) (node (lf 97318524510375) (lf 1827033) (lf 8043744273325080887326) (lf 765702105733611528))))) (node (node (node (node (node (lf 1138823) (lf 11006967816) (lf 1138823) (lf 1138823)) (lf 131403384938639) (lf 2105565) (lf 7379508369780556333096)) (node (node (lf 112711552835723) (lf 90170288455700) (lf 112711552835723) (lf 112711552835723)) (lf 8389107741) (lf 2105597) (lf 1319041)) (node (node (lf 118209782161559) (lf 1071965573972082758) (lf 118209782161559) (lf 118209782161559)) (lf 113813212455051) (lf 3195219) (lf 1318932)) (node (lf 98967590600869) (lf 47834326425623) (lf 7896044212248988041232) (lf 909820594022334506))) (node (node (node (lf 13355786375) (lf 90169348882444) (lf 13355786375) (lf 13355786375)) (lf 16174686383) (lf 16913399980) (lf 8855392014166615818286)) (node (node (lf 43432789811215) (lf 671764) (lf 43432789811215) (lf 43432789811215)) (lf 17114325167) (lf 3211529) (lf 88519813808136)) (node (node (lf 32437673631771) (lf 1343606) (lf 32437673631771) (lf 32437673631771)) (lf 1695823) (lf 3342703) (lf 17248206870)) (node (lf 26940786663433) (lf 8120901657) (lf 7379508360984463310872) (lf 108862456643654))) (node (node (node (lf 110511187370119) (lf 91268860657676) (lf 110511187370119) (lf 110511187370119)) (lf 65424633159703) (lf 1144046262788145326) (lf 8043708259921224646714)) (node (node (lf 7600842271574514024582) (lf 108861718052886) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 2105505) (lf 3490073) (lf 88520082243596)) (node (node (lf 85837127663781805736230924) (lf 11409506346) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 122609439662223) (lf 3187075) (lf 141297579900954)) (node (lf 163831125213227) (lf 122060556427418) (lf 7379481341585722294300) (lf 1056850))) (node (node (node (lf 10403029131) (lf 909817294212382734) (lf 10403029131) (lf 10403029131)) (lf 12416622761) (lf 69827377979451) (lf 8855419053356566134862)) (node (node (lf 29139004497941) (lf 10335764506) (lf 29139004497941) (lf 29139004497941)) (lf 118211393151111) (lf 3350935) (lf 88520216166414)) (node (node (lf 122606218076303) (lf 999542) (lf 122606218076303) (lf 122606218076303)) (lf 14027432081) (lf 7600761199080276983824) (lf 1157533967026012198)) (node (lf 97318390243469) (lf 14967070879) (lf 7379454321087469649950) (lf 630578715964833800)))) (node (node (node (node (lf 1409359877) (lf 7305676339897124077576) (lf 1409359877) (lf 1409359877)) (lf 8781505959783715651726) (lf 1777825) (lf 9372026945722454507560)) (node (node (lf 112710479126669) (lf 108862657576980) (lf 112710479126669) (lf 112710479126669)) (lf 16980091067) (lf 3195139) (lf 1157503178686709768)) (node (node (lf 963870386419859607) (lf 111061680930890) (lf 963870386419859607) (lf 963870386419859607)) (lf 981897982156300426) (lf 3342675) (lf 90170759233558)) (node (lf 1368103) (lf 119311441649815) (lf 7896125277042280857616) (lf 11409825834))) (node (node (node (lf 11208417415) (lf 76971317035020) (lf 11208417415) (lf 11208417415)) (lf 11879653521) (lf 1957999) (lf 9372026949020989390894)) (node (node (lf 1216014783430770703) (lf 738675011350642710) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1564861) (lf 3293455) (lf 1157507577001721868)) (node (node (lf 1270046982769180699) (lf 93469628776486) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 61028197556239) (lf 3482023) (lf 90170759266330)) (node (lf 92919941079177) (lf 16711885001) (lf 8043618169236979400728) (lf 141300800831562))) (node (node (node (lf 92919001325701) (lf 891789699952721932) (lf 92919001325701) (lf 92919001325701)) (lf 12819292311) (lf 1657395039200477232) (lf 9298122885732774887482)) (node (node (lf 26939175854089) (lf 747687708432056346) (lf 26939175854089) (lf 26939175854089)) (lf 598021) (lf 3391773) (lf 725162012908371982)) (node (node (lf 990895282853224588) (lf 130855172161606) (lf 990895282853224588) (lf 990895282853224588)) (lf 8781650092566125297806) (lf 3342715) (lf 141298385584166)) (node (lf 95669055742090) (lf 8389369885) (lf 8855220867485170778140) (lf 17247977554))) (node (node (node (lf 11476787339) (lf 90169483902990) (lf 11476787339) (lf 11476787339)) (lf 16711622809) (lf 1711438235534327868) (lf 9372026966613175435342)) (node (node (lf 10182836931263069331460) (lf 91270471630886) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 117661570228358) (lf 3547567) (lf 10805690382)) (node (lf 8191210140627843072142) (lf 185823505580115) (lf 7526983229984559317008) (lf 141298384912422)) (node (lf 11611185293) (lf 17114587343) (lf 7379508364282998194206) (lf 738668413341253640)))) (node (node (node (node (lf 172037) (lf 111059801817096) (lf 172037) (lf 172037)) (lf 3288703017) (lf 16174882985) (lf 9372026947921477763116)) (node (node (lf 112711552966797) (lf 1343508) (lf 112711552966797) (lf 112711552966797)) (lf 12684992669) (lf 3293443) (lf 725164211529007112)) (node (node (lf 13745439023113) (lf 111061681258570) (lf 13745439023113) (lf 13745439023113)) (lf 1679437) (lf 3408225) (lf 891801246972297238)) (node (lf 100617059377319) (lf 122060287959190) (lf 9372080975723843518480) (lf 1157536168196784198))) (node (node (node (lf 1122313) (lf 747687707492532236) (lf 1122313) (lf 1122313)) (lf 1532087) (lf 69826438094895) (lf 9371846809433940754486)) (node (node (lf 113811198713999) (lf 90170020478998) (lf 113811198713999) (lf 113811198713999)) (lf 2105535) (lf 3178773) (lf 747686058225090572)) (node (node (lf 120407194820747) (lf 130853024677926) (lf 120407194820747) (lf 120407194820747)) (lf 131405666967751) (lf 3252619) (lf 909815645750247450)) (node (lf 11879653541) (lf 51133398278219) (lf 9372026936926361485336) (lf 13557309514))) (node (node (node (lf 110512261177481) (lf 9396207628) (lf 110512261177481) (lf 110512261177481)) (lf 8120639543) (lf 66528440148023) (lf 9298140900131284402234)) (node (node (lf 97316511015053) (lf 11007115290) (lf 97316511015053) (lf 97316511015053)) (lf 1630279) (lf 3260711) (lf 747686058359308302)) (node (node (lf 52228882915351) (lf 130855440597066) (lf 52228882915351) (lf 52228882915351)) (lf 7583965261) (lf 5829855753602429288464) (lf 111061681578058)) (node (lf 26941055131661) (lf 16980353229) (lf 7896044218846057807900) (lf 141303217078382))) (node (node (node (lf 13624500363) (lf 108861181181966) (lf 13624500363) (lf 13624500363)) (lf 12685107371) (lf 140754603065566) (lf 9298140915524447191126)) (node (node (lf 30238650343447) (lf 909820594223661098) (lf 30238650343447) (lf 30238650343447)) (lf 14564270279) (lf 3227975) (lf 88520752545812)) (node (lf 270353) (lf 5704933397) (lf 6420241635954756255760) (lf 11141390374)) (node (lf 61026049810471) (lf 729169) (lf 7600977379558972555294) (lf 738672811387830280)))) (node (node (node (node (lf 90169349832837) (lf 9127772168) (lf 90169349832837) (lf 90169349832837)) (lf 7583703057) (lf 16644636840) (lf 9371783754641110941742)) (node (node (lf 7527046286980976582794) (lf 891806189405683732) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 17114325179) (lf 3416479) (lf 891801246032773128)) (node (node (lf 828750302635278472) (lf 11006853202) (lf 828750302635278472) (lf 828750302635278472)) (lf 14832738507) (lf 3211631) (lf 88520753037334)) (node (lf 95668787273862) (lf 5973401673) (lf 7895918115857467949080) (lf 1157555959406379078))) (node (node (node (lf 40134926082057) (lf 1071946880663797772) (lf 40134926082057) (lf 40134926082057)) (lf 12685058213) (lf 132507191861423) (lf 9372026953419035902006)) (node (node (lf 7600770206283894702214) (lf 90170020806678) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1515681) (lf 3293463) (lf 88520081948684)) (node (node (lf 981886983818403978) (lf 111062083518506) (lf 981886983818403978) (lf 981886983818403978)) (lf 131406606491851) (lf 3408249) (lf 1157555956453589018)) (node (lf 1400875) (lf 67626072629275) (lf 7600770212876601507868) (lf 141300801159242))) (node (node (node (lf 7379454313395251101828) (lf 738672811790483470) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12416639157) (lf 2039929) (lf 8043744299713359953998)) (node (node (lf 7674638256168252850316) (lf 93468823470106) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 179226167328839) (lf 3244331) (lf 891801246435426318)) (node (node (lf 86441664369572614550765582) (lf 966738) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 14027448525) (lf 8043465042451602014224) (lf 11007172726)) (node (lf 103915460059301) (lf 6376054815) (lf 9298140883638609985564) (lf 1319034))) (node (node (node (lf 42334217707533) (lf 1071934784827932686) (lf 42334217707533) (lf 42334217707533)) (lf 12550758555) (lf 1056895) (lf 9372026973210245202010)) (node (node (lf 1252047979033067543) (lf 93469495181354) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 181424653697099) (lf 3195211) (lf 108862456250388)) (node (lf 1319057) (lf 1802453) (lf 7600842263873569800208) (lf 141298385207334)) (node (lf 105015105904807) (lf 1827025) (lf 9298140884738121613342) (lf 891802895300214792))))))
set_option maxRecDepth 524288 in
private def p15244 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14e245848500a6127c2a884870d060a1c1e7847d08dd014e242848b09121a0423e853f00a616dc1d3825d08c1014e20682c70582048402184850912122c20882c7058a02cc2ca80e300a6015421040b3890a12242458681019a19ec0598633019e041412d81030c1d0416242848b019a19ec242848b08fa14fc244868107421182081c2c705821034092803713d61214244848b0d020e8428b84b1090e1a0c1e7817308fa0164027865b06b60fe41ed80d307be19fc051860313b604dc00440cf8086122c242840d058e0b0410d8219042a183c30b862f139e072c092804f0ba90336242848b09d2121c341828702e61224340847d0206041c0828603012e095c14c82ad090a122c05986330912103416382c1024a0334067859500a61082067c0430916121410d8219042a183c30b862f009e273c0e58008819b122c242805500b2165410d860e816713a426884c1090e12142458683050e05cc02184890d0211f420882c7058a096405985b705ce0fcc1d083a50cf6196c3bd8103020e180c04b8299055a057c05180df0b2a033c2458485081a0b04154821b019a183c0af80590c06040c4e340cf890a122c244868105ce0e9432d83a10cf60fcc26080b30b6e096427484d1090e1a0c1438173008611f43578103020e180c04b8299055a057c10d80cf0c1e016434542e7890a122c244868104b218e2059c25902e60e9c0738118808702cc0218540823b05d408e42e580ce0022059c48509161d0c2db801d090a122c206840705820af41c082410ce62644319404585f21062021c4850916001c1728043005a00a401580b3016a18bc3378447008a1c6438887230e2a0cac38e81cf01220c42022c48509160b943a185b7008600b4015802905cd010e244848b08220b1c16280e1008a010c21042e5891612244f882e500921062172c2e513ef122c244841885cb121424587430b6e165417289f5881a27ce20882fa8333122c24282c5056e0664368c44104210b960038003091612142448401058e0adc018802d02de180c17284190cf6275407c866f014e1b424f8c48b0912106a173c48b090a103420082c1056e0e6c12a867b01f6025a172c48b090a104416382c505ce009c172866f01c2196c2ca803b014e1a3a3a1c9eb139a1506245848500120194033806b0a821d0c2f149ef83f21dca3a1c48509160b1c4ed8603080e10043a18129079219fa4e6c40d058e0b0400c81248a83101c16382bd0a811dee16382c1081a0482263c51b098d1466038802b0011133e3bd872705820adc12a87db048e025a0a3c4c30a86146208ec11d099e051a29ac5490a690216042800888af122424384850d0a115c33e49bf858a0b0415e82b7004a00bc4e6464189161224208840d0c7f0bec20c44b5891612240da841a8947128c25a44e5937e13922a0c06702951286250854108c118e623e853f08c1154e24584890362106a267c4cf0aa6130231bc3a704ba27ba304c043001117564f580088b570604120452980ea00221d1c40d058e0b040924097890a1224320840d080e025c1d1837b0c710d661df87ae8557087c1ae844e812f122c2438425084e121420382c7057a0aac2ea8097029d0aae24284890c82122c31f84870c8611f420682c705820f3c143846f13de1544155825b04ba127c30485ab0a520494227805906b218da4f7c287079e1184237853f0aa61542028c051001127b609584690e9527ae20682c705820484011812493d3101c16382bd029d279e3d5832b0fad27960368140935b0dc4285c0010a16148c24a454789be1422252c5470949136e26d89ad05b9278e01882ee93c301b400449df87720dba4eec48b090e1092240c229030206f21edc48107420f6c1fc49db856e10040b646fb89ea0b7237cc6fb0df20b224ecc3050699275e0d181bc93ab0b8c00449d380ce02624e8c4a30a3912ee2a484ba8d6b247c1dd8916899314dc26446b38d6a1acc16449cf84520a440c081f0939b05f44e3840d0591272e14882290591047e0be811e93931d843b182c8930f0bfc4c381c6938f05f409144ab8956152427f49c58a0214222a6c5130a99270e27b89c18a6e12b2248c2db09ea124427f82fe937f154c29445558a12152e29b854a8a23155428844d383ea134c0e244bd8a4612f236ec1f703f61b724dec3bd134926a64d482da89f7144c27d449d89b60dc424e850e937707d40e449b9804202fa4dbc013133a00044c584c8936b1274271449989c2125e0008499092d26ce1818987039126064c082da9363127426d49af89b60b7c4d6c49d09f926ae24584890832106c17881a505b606444d4c4fb0a2613624d3c48b090a11024d2c38513470b7c1b889a189ea152428345018a6e14024cfc1f1084d265e2458487132d12de2a384b6933b0514099499b8a2614324ccc5230a15265e0f18426932b07dc0e2499383f606524c8c0eb0e11263e180898d800214044c5c5370925262602280e081ab035401080650181260e0328982930f13844c2c5130a05260e0168008930325e427f44f18a8e13c2269c4dd0922134c0c8497f805200224bec06512f7008400449798a9213d226fc53709bd25de39f87b307761f024bac66d0866199a4b9c4dd12e31524269496f86560b7a38ac72303ee1c524b6c48b090a080c221496b83ee07224b4c1f70329) (q (ReplayFast.packedGroup 6 0x26f43794395850a0b0415b8255081a10041ca84c508de0e943c144c58e6a1c6423481530be111be0a7846f08c1130e1de83708927124c00044c18a4614e2259c3bd0bf9111e22387d4896302a4055857088ab100420383c7081a0e4c2458489090a07cc250846506b219a4333866d08aa10cc3ea44a1833212c43eb44658f5611943f2447d89421dfa21bc47d086e1e7a258c487090a101c20086650cc610b423383c704fe1912256c4ad03ea07ec3c644ad93de1d8a250c767070a1dba24fc97909b911f619783310f2d11be1238721137a1c32234c767048e1c62232c3850f9d11863c182470e59115e0118049009e0432226c4010822028c1a887d70f3e1ecc223832d0859111e3cf83850f8110de19687b286b310dc1ac873c886f0ef41dc873887e71f043ea8773081a100416082b704aa0e5c1f98722886b1f044bb89ac885b121c24286630cca119432f4421935206520a5c487090a052c023865108ca193a1fbc2e305bd0fd61dd865e87e7091c1c4863a87bf1f044de873e86b7122c24287d50f761f3419583b906b50f6e4c68302874b1dbc4de8730874711d423643a1860a27721c0c3bf06050d6e4ba86248297121c242814b0c990d5e0af850685cf27344f4425980520962171c4f708ea14dc290843c8557125c26c4285850a0b8c3d4428585560a120ccc48b090a066431142e38f360e2438c42ab870a0e2c39042a98002072426f849285330e1c10e42858f9a0e1c395425b88da15541b8425982c2044a12bc4e308da139c2a7421d85be086e00084f50a92123a10cc5490df50856289850d06e1066e23a843c83331994219866082e700a40b080c682bf152428f414f935e06520a5c67708ce19e2023c46b08d2011a0a3c1370cda119c3354137890e1214323864b08ca1922096c4310c55014e0298043886e10d4021405389160334218861d0b9e11ac02941238afa1634055856e824304842b980ab0b09048605380a90bd9018e0a980af0002262c256406180c6000c030411d85fe2614292411b86d608c4070410586be276207dc36507a21052075c17b029d023e0838263011d034e01480bc818309741d383f9028e0462047c3ad024101260118008808f0af41608407081a0b1c2428487008e030403780d3011e16e41c080490e1219d40a785e501da18d4120801b0ba9023e3848487090a0b1c2068407057a0e04024808e81a7121c24284890d0a0b1c208840d080e0b1415e804901c6165c0bb80eb01ea0e8c2dc825d074e034c2a184c302320e04047c14f011d03ae2428487058e1224342847d081a0b0409185b904ba0e9c25080d3890a121c20882c5058e01240718597008611f409b40c181820126024804700ca25ec2428487058e0b0420681250b72101c1c086750092011c15e86a50e1203a408b85e50e4e052c01482e48093006400e804881830304069801b0eb9034e203841113ba0c940238071090e12144f485e5090e12142068407070219d438480e90baa16e2060c4870182122c21240c188220b1416380e3008e121c2458407057a0adc19280710c8200b419e80c1134e082c2a9899e8193136c0c940918402074a047c67501d2179202ac1f10209011e023805513ee0be4024405780d20022024c487090a0b1c206840705820af41208125070218d42dc870901d619d2023c055090e1214244848b058e104416280470b2e0114070404780aa012417c80490036032402381bb00bd0126047801d0e12121c24282c70582103409285b9008e101c02b8048811f121424382c70582103409285b9080e0af40a7808f009301242f24055881a01544f989f6811f1ab434980cb0d99015e1638407057a0b940a54055890e1214244868513ee04b44fb80d300aa1214243808f0a5a14bc2a284890d0a11f402b861100b216e41d38460811f010c23e844e80af06944f84055806e121c24284890d0a010c1638411081a101c16283f707ea0d741ab85970cba037c02b80550122023c03c86110b7218642f2825b050a0474024c0e90091034e0218487090a087410f861100ae165a024c3810ce9011e4fb80d305c627d40698173085e0b8c0218485090e066c2cb835d043e05dc244868508fa0b1c2068401056e00dc0118049008e05bc30885b90c0a096c1d3844d0a5a14bc262815f0235034e24284870336165c24582c5056e19c407d80d3005e1b4424384850ce2122c318844701521bb2069c487090a19c406980fb0336165c24582c7081a100416082b7024605bc2dc8605014e1a3c3768039088e066430840d381f6010c1aa8485090e066c2cb821f02ee11f41638401056e00dc011816f0c0a029c22680d30a62072e28d84b283370b1c20882c5131103ee24384850086103420082c5056e10bc21a8631042226fc0cd802f006616e407d864282e7104420082e306a1034610f835d01a1057e07c839b0cf904de29582aa81f70e6c07d412d84b6097430880590b7104ae0de89f082530b8c20c40fb890e121422b867d01f61caa081c1030bc2176c09685c28207040c2fa81290cb10416192842c820704ac0938600819b121406685d0819f09d40e340cd890e1214318862d13da187a029c12b0e95010e2458485080e0b1c15e804300a6053c2f14053890e1214245868309121a0423e80530c6e16da029c05301ea1dea059c0770011) (ReplayFast.packedGroup 6 0x101c16282bd062a00241e3843703e211860c189f0886f09fc0e940d58916121c21384250822101c1928095010e002202ac52d0fa50146297805508c214b4297879f01721dcc02886ed0912122c20c841108020d2c06a89f480a3014421b84ac8a8b0cac24844618a5e118402a4543801a0f7a256c4ad135515060fc81f70db10156244848b083610640288411081a0bec0dd805488c31224245841b083214bc208852d08020d2c02889f5037603542a086dd08c21d522a0c48b0912106420d80b913ea06ec3a7449f893e0712230c4890916106c16282c1031e26ac0de80d508c114fe00684968a7308cc0c640558916121c2088407058a0af402a453780d60c841884531804a067a297c051091612242438411081a0b1415e8419084e109420d82fb064206ec0f8452d89161214221452b80e20022291c03303451486045820f0066088c0d0416d854a05b202cc05904da049210dc21b05b5147e178841c8a3b031c05f851b844a038a28bc32b05fd12061c484808a2b042c1d681248a2712640e3449b83aa126a098c495086a04c2148c29104420b22286c6c10d7e0b22281c73d0e760b2227ac499038913be26084d689db042c1d6839289d70e1416e44e98362067a273c389048e1202271c1bb05f2107225ac4b50a09136e00887fa89a3004424940a18022005c3f9409f8142001404f44cf84ca0d6a266c33705ea0baa0d9c1b304960682265c00f0929131618189c506dd052609d817b0292105225fc35b083512e6285836c896b26d40e244b3848e0652254c1f50329129e13889ba894307d40e2449b834a0622247c2dd091b26841b64481822e003c07f84bd092911f61ef850505fd11ee00783de88f3003c24b447780221fda238c30307060c9c177446f87760bac176832707060c0c4e28462885b07cc0e2408381960034249842d01051196018846488d301b44bf4219843205da232c01d05c91166239845888c70eec1b84175865a0b7a029c3b500a503060ba80c088c310bc23e445584ce272a227c483089d04660ba811887bf139c1ef444d89ce1332223c513097d10d629184ca8867148c25c442d8a6e12a21fcc549094d0fd628e83f887e714541fc42ad89d60ab2000c48d00010f7e24d800082ef123c00040d182ee03421d0c2670901038e0bf80e281bb05fc06e40db82fe036a070c17f01c1037e0bf80de829b05ec0a6416f82f205ba092c17d02490d6e244846282db05e40b64359890a11ea173c48508f10b1e24284768567121c238428580d2131208dc17f0235023e0be808e842701dc18a420d855a0fe44e884ec84030ab427784ec8333058405f4173869200b4177416b82c227920a5c06d02e504de18189c506e104161c283b91345025e0fd81f91259022e10682b30425014605c810501161eac3cf87a908ea025c09b80770916122402840978f520b0415b825508d2025a09bc08b020a1eac3cf87a908ea103420083930f36122c24484850822101c1a587970786136c1dc86790dc20a1403780508117022c05cc48b091210442068419096a0bea045c08b020a0adc1628211080210441a88407017201dc18a843503a502e60458105056e0b14108840108220d44206839301721f5c232847d033102e620384010786022c08282b7058a08442088351081a0e4c0a5835b089a04da045c2c708220b1403780b9040200ac2598091039e067c0b581b5001202f404580e281730d64037840d08020e4c2458489080e0b0415e82b701720c541e3827f05ce074412a841b0b5608e205cc35900de103420083930916122419383df01720fcc23280510f061f9424582c1056e0954230843308dd02e6037827f03a607441d080b887e70f7c037848b09120fcc028c9f108321044206805105f50fce26784750fb50f7e03781050ee61f5c3ea83df04fe074c0f989aa86b30414208840106960d64259809109a205ae1638401056e05aa1acc40708020f0c2088105069601bc051840d072604dc0a584650f7e0fd44f3827f094202e40e8414b880e10041e18411020a0d2c2068393085a0d641f9832b008e09fc0a543f38f760e143d7414b88220414200834b08aa26aa09bc40708020f0c2068393020a1f5c3e084470f66052c1dc827f026e0fca26dc7ab0f36121420384010f2e0f0c21b83b90cd905ae13f825102d5134603782010056031a048c06f01210fd6208840106961efc4f38401080e0f1420683930f7e1f3c23283f50e9511b6236854d0a0513160f281d088fb10dc19586e4885b101c20083c3081a0e4c23e876b065610b224ac495000112ce100802b03450d66203840107861214216814b065609fc3dd835908ea19e221ac27f078d051e100802b046e068a09bc105088e1bb421a806f0052002c0044047826e011c2438485028d0b9e0b080290272043417380088173101c15e89e5027e02e4004809301d510ce04b84330c790e5606580ac80a3008c0284105890a122c2208443040a25b4259847d081a10041c9839504fe1e0c0a5810513b912ce242848b088611040f9832713561e92257c3bd06dd115e28984ae874b0e2c16f43958822121424584410802110c102834d00ee0b1c4ed81f3064e25b4244840d07260e941ca89f108ae18fa1cac40d08020e4c20383c7050a0e543e687e50e561d1c0a984b2874b1b8436986e90dea))) (q (q (ReplayFast.packedGroup 6 0xc417b838f05d9119e16f82c106e1110e00c8048880b009c17c82ec86ff0eec4c7437d86fe10141be443781f60c5220ac3270a6d103628784ae87eb142c1b7414980ce05220dec0770a5d02e614e80b881c701ac0de40dd81c60372114c2290a450276035809c879f01cc21b43cd80de1652119c071046501462088050879701cc20a43b18756133a1d3c36b081901661d88058836700bc0d9435d80ee0c4a1acc45108350ade19881fb029d0ab61e683fb07950a3e1c582dc832f08841044171851e0aca09ec01d03de0622081c2230542065c10440c18fbe04f4201817902f60ad406083590fa2040c23a87d881831f7c34382bb08120acc09e840f08060afc0bf817902e205ec15a817d08a20b9c1ad87c502060ef415b86530caa17cc2ec85af0b12030432b41cd83c60732143c17902fa000c086425d86360c0210fc17f02f217ec2c980a50c49072e17381c788a2110a0aec343062904f60bc817b027a1d020adc47508b9056603583210625039e2078413038e0bec0734157837606220aac48d05bd04660fa80cc81a30cbc0fc80cc8183087c1d3825d050e03040ae815b02ae0ab40e584c70231030614383cf06ba087c1d3825d041a0fd40ac8155094603440a280c0823303440a28118856f05e40bd846b08ce0ada2ccc377112d165e0fc843a81c708ac0714595840a074a057c32f03f602ba2c6c31306be0c522c2c32f07b515d613f812a8ae70ddc1b74571803225f22b7c1b1034115961c4812c8ab315d401d85a089e3042c0878031072512961c283870e510dee0bf8179137108ce0bf8179005a0cf405f41c78e660bcc34b41bd82fe02743a840ed857e0aec16182b506ee1432073c17f02f605f407385650ab203b4074837b0b1503b6362801d05760afc16182b50df1039e362801d057e0aec16182b50df21b14073817d02f216740bd8599003a001407681390ade16b2076c00b0006007400c827102fa05ec2cc817f037a08cc0768001092613c426f82d5062e027c0f281d5038e1d42119c17d0b4e08cc387817d0b5200042528571034a06843a682470ebd15c60208698837b05f40bd859902f2042c1bd85b101da08cc2d340e78d8a006400e8003000a0afc0bf817902f60b0c0be8699022e00e4387810b01ce16f42e281bd032e02f42b985c681cf05f40bc8699022e1c3c0858039057e05fc16180e70ae2181c2f781bd032e02f430d8573814a1b522b8c17d02f2042c15f817b0586096c11981bd0272182c2f3856f824e1cba2a0c2bf05760b0c15a86b286f7103c204837a86c7006c359426384c60682133c3630a81097e133825f0341031600e81ef0319030e061800701891576036816102d60e7609c80eb87aa03aa1ccc2f9004e0baa135c41b083a0ebc135835a83d70e741fe839883d307b40f482c483cf079c0f582c48aab01c419e83108aa70d0c1884351870e0db20d7c36307c60d4204ec01d064207bc04e4051835e006c01284e9031601442a8c1a10542097c021454f815a270427b82da833f0ea41cb4185800606140cf454d839e00140c44549803606ec0f181888a83089405b80de82530a9c14f81288a5b0a8414d812885470fbc15144b588c2084c17582ef01f70f8407d41e187da05b205cc01d03c202e425a852d031913161dc84c48a6301cc0e8452d851214b2297c12b039e0a74296c22305890f661ec80ea896b078400e80b904ce0632256c03305d512ae01582070345122e0d881890913000c0d0448780660bba242c1df05720abc0e681d1000a01bc0c481b10421118603b8310826f0ee409b428b83a60a2c0e74455836a14c207dc3a901f509861978302845301dc0198129033e073c14d8261045102be18184ab015d08a6114828b058910c63878695082305fc0be80250036104212dc17902fa096a20ac17902f609fc09c4411835e016a1d9c38713450a560bf817902fa16d42ae80a70b3d095e2138429052a0f5c15940dd81c60374112825685470a8c173426f876609bc092440d8462038a203c45108020a9c220440188a21112191c32305231144214404380860a420a4c043029103ee02180fa86f3010c22a42c980861052162c04305910b061da832706290ade15b85fe857b0cf418a40f78b8203dc2cd419980da066215bc657024e177a12dc2510215095e03781ce829b00cc0d0412d88ea096a095c07703a104a603b81d281ab0cb424840b983c200740c440518036014202ac1d5019901460d781888087014402181f309161224208840d058a0adc20d841900aa02e417d820b0376269c193874f13561d5202ac05100aa154c3ae40cd896a0bfa02ac0430916121416282b7041608241a4844080a7095c0e44051932e1d72026c1e500d2073a023c0270011011602680e2808701440218033004e00b402a848b090e109c244840d080e0de4029804702520112023c2c50582011c0f1812a80a71f241bb8708808b122c24286290c4e10c43104043890e122c21280d5084e0144021830700a6078c0e9823713e2122c24482c5058201144eb405381aa010c243848b084a0c1c1908427058a0af40f884610011011e16282c1057a0adc36e85411391010e20384870916109406a832100aa0af415b840100ea01dc184814d0502010c02387e28087122c0218053025a0332200c401090e122c2128321084e) (ReplayFast.packedGroup 6 0x5e40bd85cb014a16fa135c02300b904860e1812104d601b4377412182421dda0cbc40308120f0c11b80c082430ad405181970242075420181cb0f161c0c00b85aa84d7100c0bc817b08120f0c09d4121897e048403681c3856a0aec2018409078a09aa090c1d50242070c22244bf83aa04840e182c3056a10bc105817f02f202f4222c6db0dae016e36581f7038a13744b884e102fe05f423c859b0c6e1a34005805a8387009c016868d0db61b5c365800f0b3504862018413085e028c1a78121081e100c0bc817b0576102415a839707860bbc06080070305048610f8403082610bc051834f05860ad410581d502f205f4018810b048604341c1844504e2192409081c313261da43b683b90f01070e26a84d709be13040e1879102b61e4a222c40308120f0c060421f857e0aec16182b503f207ec4e4412182fe05e4090821e88470cac19786de83e30b0c15d85d103e1034606881e30eb510661c389ac830704ec14040d181a20b0c15d808703e2060c211840f057e12fa01fc03f0ab5034606884090826021c19282bb056a002429482fb861209ae14080c0846b0c1411a80c081a3021c20982bb0586108c0688003000e07c420782b504d606940d8809508320bec4ea802d032e100424b84d90f1e1ddc31b87d08833103c15f835b083109ae135818a81a3021c16182bb03e2108c068437b8686082a08cc017002a1aaa068c51f037609aa043c1ef010d033e060840f080605e415d8413056a14aa066c499019d025600880170d21021e04383210ead021e0ea83170806104c20482fd064a07bc0f28423012a021c08c837b0ea21d4c32680d10daa0d3419680cd03e61112326c40302fe05e4209802b017a02fc103834a8c970ed413880c08c93100c20483c28ba3103c20181790576104c20482b507860304295c14905010dee01980088233102420982fd064a021c21181e503de075418b82b50a560dec0cb8445064e1d343a881190da90dee204841305fa0c9404381e503de07540bf81790c920dec06181f30ea21a642e881c48c930c5c209840905fa0c940f781e5010e14ac0ea83270c9207cc06687508c930d24193831702fe05e405e80210d321d4c17984908a570bf4201817f02f2104c16182b5041614ac05e80c3005a0d2a295c1d501a31d443ac80d10da91226010852a835b06b411e8489031508ae0db822a84cf099c03044cf875e133a323c071018d088e0d08223034518d601786348c8b019c03583c88c870ac415782408c83008c08543d7864a0f5c213463f88a2107231ec06b001118ee00d818881bf0dac06f422b8456062231cc38906d918de0fb81908c6b09440d04147828e236c46983b911a1051e35a83bf077a243a048c1470121074e03b827b03fe074a0e7c077039d077e0ef82ac89ff13fc0af819a852f01cc14b81388a9b22741bb893483d707ac1cb83a905d5077e1e383d108c107760ef81d0835706ac0ee423180e6002206fc23101bd07760ee81fd0a9918ce150822705890e3e018838f024a042a1cac9c1072918c61cc87fc8c5f01ac03a88348bcb0ddc2f2433580ea0cd212dc02f04b518b6016852a89070e244d6447f890611fc21c462b8686189e10284008c4b0e0c17882e88c470ed40a0462183ee21f230fc33b05dd18764288913027a06ec40b42d18b3e0b441bf461b836204f230cc3bd1359107e1cc840505f206d41f4841f07560e5a251c1b50945185e19384008a3f06ec00d818a880f11442008407032e082412b8223030d10de038833d005a10da21dc43b0a3d112e1bb844b06d9182e287860a8c23114420c460f870a22f2305c3b50ae5181e1c288fe8a3f25e44b882db0a3e0642302c377097118061a883870c0212e2301c34308010d4616982cf06a1180616685a08bff06ec09e45fb871217ea117c3770b3d038611780e08bfb0fac16345fb848e12b22fac47500a517ce0ea85128a3f069428f45f18a1612ba2f7c01507bd112e288850e8877112c21d45d588a217522f6c2ab1325179e15584a88bcb0e2425c4511802e0f7a256c3b902b612b41b840ff822e03fa1e0c3d308490cd619a833905920c7c1e0831288e30f7c4d6850508e10e36288838c8bc70eec1ed45e18772142c2b945c184ea26ea10ac3b5042904060808494886f0bac21b82ee86eb054c2e0849486e7005424b420d86ea0dcc1064101897a04022edc1f9055115560fb849709b213842ed443784660cf421b85548bbf07dc2edc1c5093606422e7c2750b9d17661df83008aa30cf41cc425f89d206c40c585510311064e12381928087097c02145d58692081c22245d189be13422e7c49912d5171e00a883c885b075421645c58776143c282847108c5170e26c81928b57125c2d544f583f213d22e0c435026912b64cd853a81f70c541888305095a03ec24345bd802a20ea2c9c015002e209a1a8c59313420d422dcc01510710a5e14b81d08b6f0ddc45045b586ee20c2031c1f3064e018a2d7c017111516b600b88968b57138425045a989fa143c233405b834a016a2d3c2f305b516861c382188b3f0eec1fa442183ee0bcc210459d870e0b7a2cdc1f709e916561bb88a28b270e1c16e4589870a0b7a297c383090d131e18a831107c20f441e3409982f605fc04c429b85360a7429144a3804a06820b7c2a502dd123613a896a85ef)) (q (ReplayFast.packedGroup 6 0x2602054c1bf02fe05e4119802d03861af40368083017e02f41da832703e626ca04fc1bf013605fc0bd809e8137100c0bf817b0812002c00b86ab019e191404d405b87be049c0bf817b09fa016c054809f8be6027a054c0a7092e13840e481f90d8602a4193833b0d760e9436340a9814e0c3418883b500ea0dd4358405b8a0a06fc09382bf02fe05ec15d82c3056a016c04f86c90d7a1acc05386ab092e13840e489bb0d6e1044344811701520c0c1dc86be815305fc0bc817d015602a42ab412784e20302090c6b90f0e0c6c18081210a09048e0a9813081830304201817902f610241e381970785043e0bf817b0213079404f40d3872a124a064c35d05010296179821a80cb00640528064814f00ec39240a581a20262040c03b0e160e2c3a2407f86e21cea01dc03b0182103c201817902fa08dc278403b80760f2c2018409078d01ee155819080cb05fc0bd8019013500ee12d80a50e9a02943a880a500fe00ec060817902fa001c085807b00ca1b541218271052901ee03d80a50a8101ee040803b00f6070c041c17902f6020a03dc079014a0204209840905860ad4192825b041201ec36a8757063605fc3a686990ea207d4065857c80f7029436a817d02f20204011810d05860ad412d82090812104c03c832500b6100c03d834d05c205d410f40a5810200ec0bc817b088a020402d803b018205e40be8005000e14e408540878dfe051435d40818076030415a82bb00fe01d4140407f807603040bc82b502f60aec0c1403b82fe05e416182b504b6192401d802900e2034c1bd80be8077096c0bc817d00760e0c086803100fe1db43be83850ec901fe0be817900760e0c08680230062001c0878243050e096c03f8087014a02043c883850f09029637883850dbd02060be8179070604340118031021e090c05286a70d8e020425440a5870a12a435d869f010314fc26c407f85860ad410487890dce1a8c0fa84a909aa137c03f81c9010e029203fc17902f6129c09c403b84b600ec03f808100160ed44d687888103020401d40a5857e05fc0bc817b05760b0c15a86e70a1a140c0fa80cb0ac6049c2b6408182f205f4001810b0486002c04085e70dcd0206005819c80ff002c1da89ad0ed900ee0be840f080605e401d824309e100ee324803b00d6021a01dc2c3056a096c10483b5007601fc37386a9078a1b2a03fc6490806102403f80810a520f1a040c00701a20c4203fc17d081e100c0bc84f10c92096c1da8327061600240248031021201fc040814f03ea268c3c4408182fe09ac3c2407f8eda268c3b2403b82fa103c201817909e20b0c15a825b041219240bf817b00761b5c35b807f060a0c2c004804902121a6c06585690af602042c7407f84b605fc0bc807b0612002402481090d36101c06584b10b2100ee10a817d081e100c0bc84f105860ad412d82090c920ed401d800906120c2c03f86e70db60dc428389710a6a1174239819503ee1124375407f80f61afc1a586b880f705fc0bc817b00fe048c052861300f61722052c0a5015217da01dc2c3056a096c104864902fe05e40bd80310046042401d86db0d721a7420380cb096215a42bd859101020c142c7403b82fe029c36f86a90d1a101c01d857b0382161c29c86d4807705f421185a3007600e4064442382f6070403d86d50a72175a203c17f02f617342c1807b0c29029e0bf817902f607d42e685eb0b061854053807b029e1aea10ac25b0f961e443be86f10952085426c43c5802626b21a5c49d09510ade1798218852b13044dd426b8d761a7c0fa80cb0b05021e0bf817b0132021c04d421f82fe05f413541f180b6027a0cec3b51359065e03a813882eb001425f41218dfa004c1ef407f82fe05e4090807f02ea02042b580ab0aed05d60bf817902f6158c055856080ff05e40bd807f014e01f42dd4121824201f41e2412182fe05ec2bc80810acd03a634482f30d75025e28084d080b7016c201817902f610240e183c3010701b409d405b83e2016c20881d5081e100c209840904b6025c1cb8487064e0d3c32480c104e217440cb852302e210fc212831701d2261c36d869d01061ae2074c6e30d42020c35e409780b6096c04b84310d9e1c6c37b87170e3e0cb400784a50439025e0f8805b04b6103c201839b08260d34208817b024205d404b86a10d1a1a8c348832d052a17740748154812f05d40ce87010d960cb404b419d82ea045c14a86ee82eb0e1c1c587ca82431a7c36f87a70dfe1e6408b838905290396019856e812f004410e405d8362067202dc05b03e212fc09084030826070c036834d080d016e25f812103aa001c02d817902fa017408682b707061da43b087710eca05d410f849e80bb05fc0bc840308260d2c16182b50416030c003805b0846128404b805d03ea07e43b8405d800e00140bf817902fa07142d2857f0bd213744bc82db05be0bc401d80f900ba1a5204bc2c3056a082c0bd817d0f3a025c37f85cb0b4a039427a442389ae1e54211879c89af0cb419887b089430b0c15a820b0806104c1a5817902f605f43c3878b0f0a1c4c37e832d043e172c2d285e901ca03e410e42b782f205f4085810d04860e0c250878b056e1e12250c4a1098325cc254405b82fe05e4201841306960b0c15a820b01861b5c375805b0db512fe0bc817b0c92111609d81c2878b) (ReplayFast.packedGroup 6 0xd62042c01b03760e6404284e300be02c406f42978c22043c22f8458852b000c005847082830e740a04293873a2792147c3ef058d0a364e289de850f0a74105419980520662140c01d0c7909e64648817022e229213bc53b088e03fa134c1f704d109b603a80c906210116234806d029602fc112804481d70584036816b027208e414980ea84d7005400b882e812b0c7c18e809484d3091c25984ef08b905fe0088802826705fc04341218266278c1c88120800f0cec200810f08a2049c19d81f107ca187c003831484cb0ec4132815705d9031e038809b01060d0c1e8814b018e05a41e3426384ee021a082c32d0209097e1c285a884b7006431e40c78052031a12ac269024901ee0fa807a8493092404342358b1a08d4189424f870a123a11bc331043508d618f809481fb054c08b84cb097a03f2119c26d04c508a6193843c843f07fc043411380620e3c089408187fe02020eec27703b906fe1a481be82bb0f440ae417187a605c210ac02f04a20442104c2a50542042a0f8c3e907d611020cac36b0329010e484804311e1079e1ee81e683d3005c44c41e7873e0b641a9838d07e507461aa844e83870eec2c241c18032260a053c06b003a04f4304809c809b0a14053804c837f00b4175403f84fe08e201ec63712e6265201cc039007e162a01cc03d007216c20dec5b7128103de1d480f6835b0d841b480be82df0fc405d816e833b00bc06740ef868a03ba0cbc38506d906561b384288307005c00887f4823714dc19081ef013a0d0c08d842882ff06dc0c4417d802e005400887e682f709240d6417987ce05e41e382ad00e202ec1e8831082f30f9c0b6417580e20af20aec3e306be02520abc3af06b504ee0a0813b051a0f620a7c32f06360bfa0a4c24f04f608e20a2c457015904d60b68112826700c417540978472025c0e8413184a2148a097c2af0572083a093c2a705cd048e00a83f482430d9404a411985120a74043410f88a21102084c011002a1fa207dc3af06c2025207cc3ed072503de1d5861081df0cdc04a40ed8b32246a074c3e305dd039e13c829681c70cbc27f830280a711d413a81f700a50216013801900fa06ec042805f85f2009c02f4043935e0642010c021008503460108632819f008412f40c980420cd2061c02101f5030601081e6817b00840f440b9804206f2053c0210171027e01084b481330084114409780420de204ac0210591021e01082c4810701c40ae408180da059c28e407f80320b92032c3b9060100ee4c28516804305e40bd8095007601d409d83b5018209c401080d1014e0aec20482b3084e11443e287d10fbe15943ec403b80fe019404a802101a200ec20784030eb60e5c17682e9000608d40c6407f812a019411986ef05e20254010832102320c5c3a083df09e60b5404f8707028a03b2032c0a700ca025401080d1064201fc35d8015010602040c48187003608ec34f86ff010e045c265843301dd0206041809500420c8403f86bb034a06c404087a6810701fc3a94081814e1d941b982470b8501fe04a80210642029c068817f02fa04641ef817709fa25c403f807d01020bc403081a5036a1d7c0c9874c8103029c147875e80ff019403f809500420c8408c840f014e0f7c27e80950076100c15f817f02f205ec15a817d0736020417986910d4e05141c583a5013e03dc193868d0ba601c405f802b04a9020605383df09fa0a3c30087ca80ff029c04a8021064204641ef84fd00fe03a414786c680ff02540108321057e0aec16182b506c6008406882bf05760b0c15a81570d65019604a802105760ad4032807705f5019604a802106421ac400a80650e660c541da808100fd019604a8021060e019435880150105019601080d100f20194073809881070c9c0418732812b0254204841300420c940bf817b01a2274c00e80bd076a030c18b87570d32025c18040958042030c04a83170f6e033c3a040c380421024209832500ca01a42e840bd8042103c2018179082610240a4832481570694269409f814e125421a809e80ff0f7c287807e815309c4154409f82a604bc325812280fb006c0ab402182fe05ec093802100fa027c05480ab0212029c0bf81790d921af41df80c906ea1aa403783df0a0a0e0419380c3017e081401686c306561aea054c07d017a02a4064c0170d5502f6010807d021e032204fc07d004202f404f83cb0193038c35c409f813e02f603e802102fe05ec05583cb02121ac2055c17f02f607c435c407d815602f400a807d0e6e1d2418d898f07721cea03ec0ab017a049c2018409079201f40648015019f263c1df87de8193049c05580bd080610241e4807d002a1ef43d680a702f205f41de89ad0bf203e42d9407d814e00540bf817d06361ef424984c90f5a0ef44d68133026a01f407c855e817b008403c80ab07961e1c3c9878907720482055c0150153008409380a702f205ec04f83cb00ea1e2409d83b501520c4419d84190f0902a63c98789014e1e2c2b28790813f100c15d8409056a03041e380c8813701c42a940838102087202dc3b9090500860938021002a17cc15d8409056610aa010c1bf024e026c02d809f0d520084154807102fe05e40f980c3017a0d0c01586c303ee1ada010c0a90d7606fc0bf817903861af40368083076a0aa40f980c3017a0c9c010830301d2)))) (q (q (ReplayFast.packedGroup 6 0x56c0a5816903b6224445a891507120c9430241db829600cc294800b02d2066649388bb0712065e07684b882d3094409885210536190c11c415b829610dc48941558aea0f3c11082110a5a190c01f40dd81ba12ba0a5c00912110526197859703b61394227412f8142219c117885a821b00b419e817501d2077a06ec5090a960e8a05fc3270019028e45885fb11fd024e1bb888a811b0f541e1406f8a6e007a02fc2bf0295012e2d782e1058e07a2024c2cb0a2d00a618d85448013056c48d800900be244a004c0290012065c198838502aa0b4c08a40098662028c004807700960234037800b002e0044024889909b604bc405408d866200bc04680b2809715d41e782210096066410882b104820522025c3cf0aea09fc0e9802f04a2008411c402990da00240488029064e024c03b804a81270024049807712fe0236005806f822a0f7c10d82cd1256103446c40298012024403b8029009722ec493892903f623c2014c213012600a40b481de80530574014806f08c2131c05f8367021a023402580dc83f7091c174853b0445024e03b897f04fe15d40b0813901ce024c2ae419980ee0abc15c8211051505fe18b8327061d0576038897e801300240adc309123204544914009801205740cc88f902fe22dc487815b11de0c8448f415b804a096c48e838b0b8e0f7c29e84a30486056c48f419982ba18041858115032f180445e415d82ba246a0bfc32b1126005c020415d82ba017e195805f0a020c0c1dc817e80bf13dc02f896f070a07a20bfc89b002e017a0aec15d1122005c0bf415d832e057400441978012008c0bb817f0016005417282fb04020124412838506b505fe08a892682ef0944251415d91fe008c2dc811587be13f41c284eb059a12e206bc04f0c810026004830d100a24641798219070a248a004c00911f21ff417980110c0e0862004c0090142017e195804184360b2c23e400980120104401817f116e0bcc10c838b123901060c1815d032d002602f81990012035c40382f30022086c10c8331070a21ba004c1fb1006234c1798071005200240058177092608641fc84df07060104477848d123d010610a81150082069431a41fb900e01c4014800900160adc1c2892680bf017c0ccc90f0332200417982dd09f226641b68377112106661c2891480bf017c0cc81fb01af200c434817f01ad07ee0c1820b08ee07ea105c20b05321fba0fdc7f701ae217a0ccc91b033207ec1c3821d10161fec1348808843b07ec008820b85e616820fdc4770fee0576179815c8333146400f853702b20c9c1da83b3134a22f20cbc6010fed05762d0860f043104be1c281fa80bf065c0ae812f082a02943fd87ef0142017a052c01101490576084886d0662086c10e823705e605720cbc2d706ba0d540448327068206641218197100610844774197832e0b7c2d3815c832f13e427e8999136225a40cb4199805205842768258832f222c4798377032d03ae01481610c8e0664112820b04fa0a840754237900620f443482f301960cc40fc854e81af0bcc11b4089805211a40b080750c8e066404480d7050e04e20aec3851011034e1b3815d033102b64e180ac80bf017c0bb400d801a034a14cc3310531088e1c2815a825f06cc017825106ba068c111812f041e090413e823886bb00ac0d9825102c2145412c4321923a0e2c13441fb866207ec1fb41e584fe0a120b8c285064205640f2817108550d6e035862f108617042a384c285eb24ac13a88d8857f146c0cc429d877211c2022c2f5008904b61dc8475025a0a7415f429188a20f5c1484355803e11a2077c0ef05210d4e1dc825c869f0ddc44c434d865e131219dc3b90585038e1dc80e283d701b40cc82ef017e059c0f542a580f616ac0d2833a84cf0064047c40505f20e6404784a28033101417c8399054a107c25181b508aa041c00c82668403005441b40b7877e09d44db408f836a115404780b683a3080429981d086971004093810e851f17f414782ee868b0ed40ba433b83aa18ea19bc5ef0a0902de05b8060819f00cc0674335802e0054416432d8c7a164a192c5bd0022019c023880080c7000c0058063013d0c4e0ab841a80c7018c04c430d80222012185c01711090c2600b8894860f005c44642b3802e005441142a78066009c26d429389b213842ef42618b56126c03d4193848e12cc153819283831144148842503da0aca0a1c31b0bb10216013801b010a0022078c14301e10116014804481d30f84074411b814e046a0d6c1ad008903e602281ea817701b41cc81c10176039c149404582c2011207bc0f701f105460a886228207040c058415f930a098206cc02705f211ba02fc33103f6057a00cc0190732101402f83e901b20d3a023c019008d0c161bb88a48603005c44742ff848e17b217dc01510810ba64cd84fb070a119a172c00b09120422170c01710b50b660fb82ab855612ca164c02704b5008e011825a858f07ec07142c580160b0e1ed829d13590a5e19382f1052d03be0778120857f11b418142bd8a16277a0afc15f08750aee0f982a284d311d413441f1821e10044f181f1024d0ad61a4862680d301a422142ad83aa09c412b8238854f07cc0d281c706b211cc22f845a8547071c151840083c3042c0f0811084ef09dc0ad42a5836a0be431f429d864e14ba058c63f099e) (q (ReplayFast.packedGroup 6 0x944848043800e01ea012c0250032002404c89270012114448d8097136a23c447e81f5038a0ab44dd402580ae01dc004802503e6016c1938073034a249c16b801912360e140214073867e11441ac863f075e03ec04a83c1046901862d380cb0159016e109834b07ca043a02bc9271226246c0828928804b10040e3833f02520b9a010c00701520a4200cc91b10da249c00c802500420d4408a4021870a0b5c010802f04a206840da8056804b00640128061030601cc481805b121901ce0c18913067624a2030c02500c2240c48683b90602120a030c0f5083d0096012818300c222cc45a833b117d0186484802f04a2068402b8383042a016417640578306065a012c4a304a2107c45940198032015c030802500e601fc2c9811480e700940ef838500e618640bb88ae80e705dc45f40618142045202bc601003300640038908804322cc45f81051169006600c802710d5006600480570032002402b8053004200cc0138911061a0182010c0890042028c0398052814700cc12881310a420bdc0514073806614a400580271172248c1c484b906ee01ca044c0330166094404440b3804e235440288b9124624641c480fd00e502be122820c81530c8c17b80ee81470a6c10482550471027e0ea84f48047090c24040198046006204cc1030545025e27e853d070a162414b84ea81270cc42d3408f85e62062044c1a303c208cc09283fd075a04d2030c29d1249008e20281b509460be420f810700c2107401180de80f7009c4904073804e2252034c1610271015e0138906809f009c492402b8122013c2ea802b00a7009c48c402b809e1754015802711f6249444a843712220ee402988d704ea1714226899d03b620fa029c5d5124600ac06b89e11172002c02d404f809e2414027890b111e052c10384ab04860944459848108aa1ffa027c009040e0a8c255404b8626107201fc3c700e20ffc1a0851c804f246c029842f029600fc025804f004e235c0a3805700e601ec05781c302a6164c034830a80f721c4054885a80e702842f1832f025d015e4898027885e052c0398057004e077a02bc42f00ad01ce21780a100af00fc46b83df0a1e16642578928809f10bc025814b009e0bf40518267085e013c17e803f0096051c029814b00e6002c26d81090066015a039c8d70586070c4314053885e014a031c38902020544241404f809600fc029814b1226013c031807300660a9c46780930be101ce027806300e601ec04985af0be101ee20f80b302e2007a039c077110e233c457809901860ddc0f9832711b218e41ab819a80c7236c43888f5117e00cc03180b2809f23c401880b300ee0264061825103c20ce40a6804f0062026412881e102da08cc089404b807e014c0a5802d021a235c48985c501b202841ef403f80a609fc01f818f00f6055448980890772063c02580728113226c438801707be1414142814f108501ee029814b005a27840f2801f04fe02ec1e7407387b60cbc436403f80a6052c478803300e608c4005807b0042244c1dc82c4804301cc019809903a615d404f81fd004205bc01f80e7049101ee44d892b0bca22fa039c07304fe0944098814d03fe025a029c053123501be08e819a80a7014c047806f00f6240443288e907720b1c47f407b8296028c03d889b10b60ee4044407b80f60ee4054832f058e07a41ed40a987720ddc2b984c50a1e0c9c23d83990fdd01ee0fb8871065e005c23e82a9092e01ec2d5831906360a0c29282170291028e47a8093069a218a044c2c7113101be47e808f00a6022c49488f11226052c037859305920282037c06f026e249a037c1f702960f7c154850f01da0df445d836f006211ac147862880a7023c0a5808900a6235c037888d060e08ba037c2fd028e235c016806f1136005c238406f84ea01bc24689b50b8901be479809301b9014e044808f11fa052c09680a300de02a42a8805280df028c0548053067a01bc31640a9876a05d40a340a3886e245a029c8d700a62452044c14b011e0224054890111d2028c48083b9111a0bf447f85730a12152c07183a2815302240a5802d13c2002c04780a901d203ac2fd892681d70ee424188f281d323d416c892a815302a445d40e384e2038a054c14b011e00b404488f105fa278400581f70152038e0b0806d005a05ac09c80e9011902260a5808f01c6223448088e911ee022445888ff067a0e2412382770c61038e0a5808f01c603ac0968137086e245209bc38904d104b621b88ec81d7052c0758437116903ae0a5808f1226022619e808881c700b44f0800b122e23d419e81f7011222fc155892a81130224075408f8296056c047816901c6240443288ff11620cbc1c4813681c7038c437892b065e0d3c26240e382d2038c1c48199025a12b413882430472148c32185208333038c1c4844b1135038e42f88bf03f2038a047c15b033223f40a581c905fa235c0a380330b8a113404782f51132267442081db852a260a047c38908c626640ed889b0996023c40541db84ea15920e4c8d7039222fc45e82750259072601985c5136a11bc1288131029a07cc20b81c9055a07120ccc15b029600cc4f0800b053a24a206bc03313c20d74128816101ae05320adc15b03b60664433891711ee235c0a381f904ea17d448a41998296056c0b480330332077e005832c83b7) (ReplayFast.packedGroup 6 0x6a000c0170002001400581bd004200a4042893c8053002c000805f022a2512010c05f004200a449e894310ea03144a280c905fe230a014c4371279006e04b809d027a07bc4c1801a800b001400081bd0016005c003893d00432044018894480172504000c0170016000400e898300d6011c04e813d03de006e0ca80e08017005c04b80018002005c005800f0036008407a82a480430acc01d400f80361222005c001000b006c0dd81030145000600b8001000a22b400581f702fa0f7c293847f0e0a20c43fa80df1155002e00388a8800b005c0008029000a003c00383df0a1e002c001802106ee0db41c1896503ee0bbc42c8821017e220a010c3df0a1e0d142b9400b800a003c0148497002e00041be8007031e18b4045829306ee207442a887f019607d42c0822b01b50016002800302fa00a400b800107be143c00581f701c60aa2005c00706ee12bc1b6896311ca0e2406488cc800b05f400b8001092e001c1498261086e21f2000c029000a0004451800b022a22aa002c001001600a40028953022a259a002c02100520004002801680630bcc127400580160014426894f12a21e8440a87a301bd0016002800b022a215c06b881e804300a40008003000a002c00b80310042015c041809b018e0f440bc803e80630f7c2878573076a0c54193803106ee12e44a88389118d00c61ef84fd04be167410d82f30ff100060be8001006a125c1498964801f004c00787ec8003000400b818b031a06940ea803503da05f40c78103011200c401e80cd11c900d6000818d03aa05f424b851309c209c40e282bb0471000601a817d000215544544001806a05f413080010077155443e4001805200d400b817d047601c44bf8555000100c613e80308003000425b837701e6206c08b88cc806b08f422880a30302095a018c0750a5205040b28163006900a6014803b114d00a64b080170052001c135803112ba173c471403184d6001c064843712ba21ec46582ff12bd00a600b8029003609ac24482a510f500a600b803112c2229c4a688531032238c13a8029014a26dc00282c0805309ac020815d005100c64b0894d002e229c018800310a6010440c808f12be0114010887b01520182022c0d300ae0c9c4ae82db03ee0b8a018c01712c201d4020815d006221ea020c26b10a6206446580b512bd00c6081807b047e022413e81630281008602c8099022203dc0854017802e24fc00b88a10062008400b81bd128e17fc4ef850f08f62042018c017004206f44a383b913be1424280825d109100864a0801780420104018801d008a0c144c188a512b621e400b81f507be0aa42f884950a1e09c447084330ae6019c23283b5008e04fc13c80f0808b00c400e80410042260c02288ad10ba0ee40fa813d034a064405684d902be22a2022c01d13060ddc00b82bd04c2220a018c045114a01144288021066a0104042830512b61ee43da881709720e0c07480df09ce255c464803102e6016404c8110808b01040108055008a216402480851041012618d801706ee150c23e84b909e6039a020c021008201244a480210082012418280790c3a0bcc12789588093016c451801d009202b4454405b802e0ddc00e82bd092e0a4c0568964808300840208335129204544ac404180820156418833701b101061bb8017008a254c42c87dd0fc217bc18d812309e60b541db8115008212e430081e6808b005c2f04021914e008401dc017003a155401d402984c221ea010c02912aa229c4b08085103202dc429831b04d60254001895f016a232c010895d03ee01bc193832f05d6011443d40218006214c18d80eb099a016c43d8021064e07d402a40b58f8e1f0c23c80df09b214ec0c9895c812b021440c818f0206040443d80b5012a257422880a30742095a014c02912aa253400e8049007702b44ae402992aa258445380290036040c4a68853063600ec060895c80532534429808f063602dc01480d50922257443d832701f9040e11e81b9031502de42980b711c5040601689e081fb01b41a5810f07f6059c1f2813b038103ee113811881eb005400b883080bf005400b882880af0d0c04d808300ae017a077c3430106180c08783e5024d0166137861100b20d62075c003000a0d240df817301d602040cf4065851a0192075c161005a06fc1a481ac81d30f7c279895911560c6c23e83770972039e193862505a9038e1ef850f092e14941bb857309720e0c235822905dd037e24b852509c213640fb8637132a11d4154819b034e06a40ec843904e60742064c2f704da032418f812081bb0f7c27982d481a701d4069831081b322b41a988a481af0ddc2f7860b07be13cc17980a502fe0b52069c31d00bd031646f85f1128d030e1bb83b9024503060dd80a2817709ec13140b580f621ea030c06112b902ce00a80110fd502b60f780c508a2095a055c31b077200544c74097812e0a0429b80b5013900ee01d8292815307d431040a38c7e055c1ac40618662018203dc18b00f60632050c0c10311025e08d8537013a06bc0ac404986560a4c27d898500920b6a04ac0cb03ea0a4c1978144811302f4099407f88020fbc0e3407b83aa02aa039c02d03d5015e20580d2805700ac00c402590da246c01280571211016e22881f080af015c49480ed13be1314287832707be0e6405040579226))) (q (q (ReplayFast.packedGroup 5 0xe9c01c82f101b9001e02280150062006c0038813129600bc00e802311890116000893080830004002402d8002186c498401b929a25442ca800112620bf4003802f0036231a00ec4990039006e02383890c72141c284850f0976137c020801b01fe00b449e401b836205ec023801b113d01060d8817b008e203c00dc01d049a006c05983de805f00bc0224031808e24f2003c007001f0104002400780620104003800f003e23aa01dc3cd040a00ea023c01300022422022c2510add0106028802a807f07b40c3402d84860072014c0010b71007602e842d0915006600c8013000218ac01240198026000401284370295004e002804500820012005c27f001605ac00983470119005e0d88016802701b4034400d805623aa005c02d00e6020417582ef06d203e2003c01f1265001600388f1000a24dc006831b0015003649d89350026001e00289371266001c4988935005224e2005c0ad108d00164788935000a006449d800b126622742a680c3098a211c195801d130624c2005c005003224e421b80291261001649a893b000a24cc197854d0989001649d800d101a002c4978005108e005404f807c801b002c49781f90ef21dd400884f507be176c14184fd0a1e09c41398275012623744988075000a03244238939118200340eb80630c720ccc19480ae801723c40268847001624cc18d893b126a004e2a68064801724ec009800b03c623c2009c171108e237444e8013126a0ef42a683f4806700a447f4017802e012c11381848033011c01f8877003200cc02480e5036213a415082650162083c229841a808f011c4394049808a0062023c00110d900fe01f886110da000443980510fe2060c17982190716220201fc86d000221cc01781b1036615bc274804b014600fc129822701a2061c1078289090901160bd8045035602ea022c1ab008a0734242821e808b080c0e6403f849600fa01cc0390ab2183201dc1c7053e00ea020c091003100fe12980bc807b00ac474403b80fe072a018c001004900a608a82cf05a6093a00fc03100020094014833d0a6e0004012862d067a0e6400f40358002246a018c00112120004014800901de0092014c00112260004076891b0b5a0af449440218002235a002c0a70009006e00e80a0802f06dc0c4822d0095000600081e3002e01dc0e7812b03ba006c0c381b90171006e11e80fb04ad005e000854903c6002c0268183002e006c0108305092a2664257895a8043060c1dd84930b3e140412e85b48037060c470888906ee12544cc89df11cd005e47188a712aa1444282885302862582005c27f0a61000600b8001014e000400b8005803a) (ReplayFast.packedGroup 3 0x249c49081e50bf6002c45d4011801e004c00a801100420b4400980011225005601a8012801f003400380130002010a006c0130002009400482050002002430b80a48007005447e8001001e003400380031282204400282f3033a168446140158306003e0068007128200cc000800e801b000c00680cf008200360018941007a00943168101130623dc010802910720c6c1bf400391fa000c02081b10ade13a40bd804b01a208fc01f4007803e0034003802d105600b40008007108a01440c187eb109e212c018802f003a008c4194007929a228c003831b06ee011400a802d00a220541be805102f606c4017804b023e)) (q (ReplayFast.packedGroup 2 0x1440c1801c800f05ec0d8848b030e093411f8017010d00160208003803e00ac00240018006002c00c800f002600040088007001a0022008c013000200942b882b500a6244c013804f015620fa007c0130002201a006c013000200ec012400b8006004400680070026000401282b5001e005401b89131252) (ReplayFast.packedGroup 0 0x18005000209340bd80bd000d000600180050002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15244 : (runProg 6 (evenMask 217) (s15244,get4 s15244 0) p15244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h73 h74 h89 h98 h116 h118 h121 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s15244 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R Z6798 u18 18),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,Z1186,(R u112 Z2475 112),Z5306⟩,⟨⟨Z267,(R (R (R Z7170 u58 58) u122 122) u123 123),Z267,Z267⟩,(R Z1516 u125 125),(R u48 (R u32 Z3283 32) 48),Z5870⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7511 u18 18) u125 125),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3665,(R Z6202 u74 74)⟩,⟨Z920,(R (R (R Z2188 u74 74) u98 98) u122 122),Z4819,(R Z6446 u125 125)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z6882 u58 58) u122 122) u125 125),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1229 96),(R u116 (R Z2680 u114 114) 116),Z5559⟩,⟨⟨Z299,(R (R (R Z7235 u58 58) u74 74) u122 122),Z299,Z299⟩,(R u96 Z1603 96),Z3333,Z5998⟩,⟨⟨(R Z614 u74 74),(R (R (R Z7561 u18 18) u58 58) u122 122),(R Z614 u74 74),(R Z614 u74 74)⟩,(R u118 Z1960 118),Z3821,(R Z6268 u105 105)⟩,⟨(R (R Z986 u81 81) u115 115),(R u48 Z2248 48),Z4945,(R (R Z6589 u58 58) u122 122)⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R Z6957 u18 18) u123 123),(R Z165 u3 3),(R Z165 u3 3)⟩,(R (R Z1359 u74 74) u122 122),(R (R Z2834 u115 115) u117 117),Z5706⟩,⟨⟨Z349,(R (R Z7329 u58 58) u122 122),Z349,Z349⟩,(R u96 Z1654 96),Z3433,(R Z6076 u105 105)⟩,⟨⟨(R Z670 u73 73),(R (R (R Z7670 u58 58) u105 105) u122 122),(R Z670 u73 73),(R Z670 u73 73)⟩,Z2018,Z3860,(R (R Z6338 u58 58) u122 122)⟩,⟨Z1044,Z2330,Z5067,(R Z6640 u105 105)⟩⟩,⟨⟨⟨Z192,(R (R Z7065 u58 58) u122 122),Z192,Z192⟩,(R u96 Z1444 96),(R (R Z3078 u52 52) u58 58),Z5824⟩,⟨⟨Z404,(R (R Z7465 u58 58) u122 122),Z404,Z404⟩,Z1796,Z3524,Z6136⟩,⟨⟨Z761,(R (R (R (R Z7831 u58 58) u105 105) u122 122) u125 125),Z761,Z761⟩,(R u112 Z2061 112),Z4751,Z6402⟩,⟨Z1127,(R u112 Z2428 112),Z5186,(R (R (R Z6707 u58 58) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R Z6804 u18 18) u123 123),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,Z1195,(R u112 Z2480 112),Z5362⟩,⟨⟨Z284,(R (R (R Z7199 u58 58) u74 74) u122 122),Z284,Z284⟩,(R u96 Z1546 96),(R u112 (R u96 Z3309 96) 112),Z5954⟩,⟨⟨Z558,(R (R (R Z7536 u18 18) u58 58) u122 122),Z558,Z558⟩,Z1906,Z3701,(R (R (R Z6224 u58 58) u74 74) u122 122)⟩,⟨(R (R Z932 u81 81) u114 114),Z2205,Z4854,(R Z6466 u105 105)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6905 u74 74),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1238 96),(R u118 (R (R Z2783 u114 114) u117 117) 118),Z5571⟩,⟨⟨Z310,(R (R (R Z7287 u58 58) u74 74) u122 122),Z310,Z310⟩,(R u32 Z1629 32),Z3375,Z6030⟩,⟨⟨Z622,(R (R (R (R Z7565 u18 18) u58 58) u122 122) u125 125),Z622,Z622⟩,Z1987,Z3827,(R Z6286 u123 123)⟩,⟨Z997,(R u112 Z2273 112),Z4992,(R Z6596 u123 123)⟩⟩,⟨⟨⟨Z177,(R (R Z6979 u58 58) u122 122),Z177,Z177⟩,(R u89 Z1388 89),(R (R Z2839 u115 115) u117 117),Z5730⟩,⟨⟨Z353,(R (R Z7374 u58 58) u122 122),Z353,Z353⟩,(R u96 Z1658 96),Z3445,(R Z6098 u125 125)⟩,⟨⟨Z706,(R (R Z7773 u58 58) u122 122),Z706,Z706⟩,Z2022,Z3868,(R Z6346 u125 125)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z2345 u125 125),Z5106,(R (R (R Z6644 u58 58) u105 105) u122 122)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7088 u18 18) u105 105),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 Z1451 96),Z3115,Z5829⟩,⟨⟨Z472,(R Z7489 u18 18),Z472,Z472⟩,(R (R Z1812 u97 97) u115 115),Z3615,(R Z6144 u105 105)⟩,⟨Z768,(R u112 Z2074 112),Z4762,Z6418⟩,⟨(R u118 Z1134 118),(R u112 Z2432 112),Z5227,(R Z6717 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z6826 u58 58) u122 122),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,Z1199,(R u112 Z2484 112),Z5417⟩,⟨⟨Z289,(R (R Z7207 u18 18) u74 74),Z289,Z289⟩,(R u96 Z1556 96),Z3320,(R Z5962 u74 74)⟩,⟨⟨(R Z562 u73 73),(R Z7542 u18 18),(R Z562 u73 73),(R Z562 u73 73)⟩,(R (R Z1920 u97 97) u117 117),Z3716,Z6244⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2233,Z4877,(R Z6486 u123 123)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z6914 u58 58) u74 74) u122 122),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1247 96),Z2795,Z5586⟩,⟨⟨Z330,(R Z7308 u18 18),Z330,Z330⟩,(R u96 Z1644 96),Z3393,Z6042⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z7602 u58 58) u122 122),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,Z1996,Z3831,Z6300⟩,⟨(R u116 Z1019 116),(R u112 Z2286 112),Z5014,Z6614⟩⟩,⟨⟨⟨Z183,(R (R Z7013 u58 58) u122 122),Z183,Z183⟩,(R u89 Z1400 89),(R u118 (R u116 Z2867 116) 118),Z5742⟩,⟨⟨Z377,(R Z7403 u18 18),Z377,Z377⟩,(R u50 (R u34 Z1729 34) 50),Z3462,Z6108⟩,⟨⟨Z724,(R (R (R Z7794 u58 58) u122 122) u123 123),Z724,Z724⟩,Z2028,Z3874,(R Z6354 u18 18)⟩,⟨(R (R Z1093 u81 81) u117 117),(R u112 Z2376 112),Z5114,(R (R Z6690 u58 58) u122 122)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7094 u18 18) u125 125),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1466,(R (R Z3207 u122 122) u125 125),Z5837⟩,⟨⟨(R Z481 u9 9),(R (R (R Z7498 u18 18) u58 58) u122 122),(R Z481 u9 9),(R Z481 u9 9)⟩,Z1818,Z3632,(R Z6162 u123 123)⟩,⟨Z777,(R (R (R Z2109 u9 9) u33 33) u57 57),Z4778,Z6434⟩,⟨Z1142,(R u112 Z2436 112),Z5252,(R (R Z6745 u58 58) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R Z6866 u58 58) u105 105) u122 122),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1215 32),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z5508⟩,⟨⟨Z294,(R (R (R Z7213 u18 18) u74 74) u123 123),Z294,Z294⟩,(R u32 Z1578 32),Z3326,(R Z5974 u18 18)⟩,⟨⟨Z588,(R (R Z7548 u18 18) u105 105),Z588,Z588⟩,(R u34 Z1925 34),Z3760,Z6260⟩,⟨Z968,(R (R Z2239 u105 105) u123 123),Z4911,(R Z6574 u105 105)⟩⟩,⟨⟨⟨Z158,(R Z6947 u18 18),Z158,Z158⟩,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R (R Z2809 u51 51) u53 53),Z5692⟩,⟨⟨Z343,(R Z7316 u18 18),Z343,Z343⟩,(R u96 Z1649 96),Z3417,Z6054⟩,⟨⟨(R Z665 u73 73),(R (R (R Z7630 u58 58) u122 122) u123 123),(R Z665 u73 73),(R Z665 u73 73)⟩,Z2014,Z3855,Z6320⟩,⟨(R u116 Z1030 116),Z2312,Z5056,(R (R Z6619 u58 58) u122 122)⟩⟩,⟨⟨⟨Z187,(R (R (R Z7035 u58 58) u122 122) u125 125),Z187,Z187⟩,(R u32 Z1426 32),(R (R Z3020 u51 51) u57 57),Z5746⟩,⟨⟨Z392,(R (R Z7409 u18 18) u123 123),Z392,Z392⟩,Z1770,Z3505,Z6120⟩,⟨⟨Z738,(R (R (R Z7815 u58 58) u122 122) u123 123),Z738,Z738⟩,(R u48 Z2047 48),Z4741,(R Z6386 u18 18)⟩,⟨Z1103,(R u112 Z2389 112),Z5143,(R (R (R Z6702 u58 58) u122 122) u123 123)⟩⟩,⟨⟨⟨Z247,(R (R Z7149 u58 58) u122 122),Z247,Z247⟩,Z1500,(R (R Z3260 u123 123) u125 125),Z5856⟩,⟨⟨Z519,(R (R Z7505 u18 18) u105 105),Z519,Z519⟩,(R u116 Z1854 116),Z3647,(R (R Z6178 u18 18) u74 74)⟩,⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z2183 u98 98) u105 105) u122 122),Z4805,(R (R Z6439 u58 58) u122 122)⟩,⟨Z1164,(R u48 Z2471 48),Z5280,(R Z6777 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6799 u18 18) u105 105),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1187,(R u112 Z2476 112),Z5309⟩,⟨⟨(R Z270 u5 5),(R (R (R Z7171 u58 58) u122 122) u125 125),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1521 32),(R u48 (R u32 Z3284 32) 48),Z5871⟩,⟨⟨Z545,(R Z7531 u18 18),Z545,Z545⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3668,(R Z6218 u74 74)⟩,⟨Z921,Z2189,Z4820,(R Z6448 u125 125)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6884 u74 74),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1232 96),(R u118 Z2776 118),Z5560⟩,⟨⟨Z300,(R (R (R Z7262 u58 58) u74 74) u122 122),Z300,Z300⟩,(R u96 Z1605 96),Z3339,(R Z6002 u105 105)⟩,⟨⟨Z616,(R (R Z7562 u18 18) u123 123),Z616,Z616⟩,(R u118 Z1970 118),Z3823,Z6280⟩,⟨(R (R Z988 u81 81) u115 115),(R u48 Z2254 48),Z4960,(R (R Z6591 u58 58) u122 122)⟩⟩,⟨⟨⟨Z173,(R (R Z6958 u18 18) u125 125),Z173,Z173⟩,Z1360,(R (R Z2835 u115 115) u117 117),Z5707⟩,⟨⟨Z350,(R (R Z7340 u58 58) u122 122),Z350,Z350⟩,(R u96 Z1655 96),Z3434,Z6086⟩,⟨⟨Z671,(R (R Z7682 u58 58) u122 122),Z671,Z671⟩,Z2019,Z3861,(R (R Z6340 u58 58) u122 122)⟩,⟨(R (R Z1063 u5 5) u17 17),(R (R Z2342 u105 105) u125 125),Z5072,(R (R (R Z6641 u58 58) u105 105) u122 122)⟩⟩,⟨⟨⟨Z193,(R Z7082 u18 18),Z193,Z193⟩,(R u96 Z1445 96),(R (R Z3101 u122 122) u123 123),Z5826⟩,⟨⟨Z405,(R (R (R Z7471 u58 58) u105 105) u122 122),Z405,Z405⟩,Z1798,Z3525,Z6138⟩,⟨⟨Z762,(R (R (R Z7849 u58 58) u122 122) u123 123),Z762,Z762⟩,(R u112 Z2065 112),Z4754,Z6404⟩,⟨(R u118 Z1128 118),(R u112 Z2429 112),Z5189,(R (R (R Z6708 u58 58) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6805 u18 18) u125 125),Z35,Z35⟩,Z1196,(R u112 Z2481 112),Z5363⟩,⟨⟨Z285,(R (R Z7202 u18 18) u74 74),Z285,Z285⟩,(R u96 Z1547 96),(R u112 (R u96 Z3310 96) 112),Z5956⟩,⟨⟨(R Z559 u73 73),(R (R Z7537 u18 18) u123 123),(R Z559 u73 73),(R Z559 u73 73)⟩,Z1912,Z3703,Z6234⟩,⟨(R (R Z933 u81 81) u114 114),Z2209,Z4861,Z6478⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6908 u74 74),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1241 96),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z5577⟩,⟨⟨Z320,(R (R (R (R Z7290 u58 58) u74 74) u122 122) u123 123),Z320,Z320⟩,(R u32 Z1636 32),Z3384,(R Z6034 u74 74)⟩,⟨⟨Z628,(R (R (R Z7566 u18 18) u123 123) u125 125),Z628,Z628⟩,Z1989,Z3828,(R Z6288 u123 123)⟩,⟨Z1016,(R u112 Z2274 112),Z5001,(R Z6600 u125 125)⟩⟩,⟨⟨⟨Z178,(R Z7002 u105 105),Z178,Z178⟩,Z1394,Z2840,Z5731⟩,⟨⟨Z354,(R (R (R Z7380 u58 58) u105 105) u122 122),Z354,Z354⟩,(R u50 (R u34 Z1724 34) 50),Z3446,(R Z6102 u74 74)⟩,⟨⟨(R Z720 u74 74),(R Z7774 u123 123),(R Z720 u74 74),(R Z720 u74 74)⟩,Z2024,Z3869,(R Z6348 u125 125)⟩,⟨Z1071,(R (R Z2346 u105 105) u125 125),Z5107,(R (R Z6646 u105 105) u123 123)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7091 u18 18),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1452 96),Z3121,Z5830⟩,⟨⟨Z475,(R Z7492 u18 18),Z475,Z475⟩,(R (R Z1814 u97 97) u115 115),Z3618,Z6154⟩,⟨Z773,(R u112 Z2076 112),Z4769,Z6420⟩,⟨Z1138,(R u112 Z2433 112),Z5229,Z6722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6848,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1200,(R u112 Z2485 112),Z5422⟩,⟨⟨Z290,(R (R (R Z7208 u18 18) u74 74) u105 105),Z290,Z290⟩,(R u96 Z1557 96),Z3321,(R Z5964 u74 74)⟩,⟨⟨(R Z564 u73 73),(R (R (R Z7543 u18 18) u58 58) u122 122),(R Z564 u73 73),(R Z564 u73 73)⟩,(R (R Z1922 u97 97) u117 117),Z3756,Z6246⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z2236 u105 105) u123 123),Z4878,(R Z6490 u125 125)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6923,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u89 Z1281 89),Z2796,Z5649⟩,⟨⟨Z332,(R Z7311 u18 18),Z332,Z332⟩,(R u96 Z1645 96),Z3397,(R Z6046 u18 18)⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7609 u58 58) u122 122),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1997,Z3832,Z6314⟩,⟨(R u116 Z1024 116),(R u112 Z2287 112),Z5024,Z6616⟩⟩,⟨⟨⟨Z184,(R (R (R Z7019 u58 58) u105 105) u122 122),Z184,Z184⟩,Z1403,(R u118 (R u116 Z2879 116) 118),Z5743⟩,⟨⟨Z378,(R (R Z7404 u18 18) u105 105),Z378,Z378⟩,(R u50 (R u34 Z1732 34) 50),Z3500,Z6112⟩,⟨⟨Z735,(R (R (R Z7795 u58 58) u122 122) u125 125),Z735,Z735⟩,(R u48 Z2035 48),Z3875,(R Z6366 u18 18)⟩,⟨(R (R Z1094 u81 81) u117 117),(R u112 Z2377 112),Z5132,(R (R Z6692 u58 58) u122 122)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z7104 u58 58) u122 122),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1481,Z3211,Z5849⟩,⟨⟨(R Z483 u9 9),(R (R Z7499 u18 18) u123 123),(R Z483 u9 9),(R Z483 u9 9)⟩,(R u34 Z1822 34),Z3641,(R Z6164 u123 123)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z2138 34),Z4779,Z6436⟩,⟨Z1148,(R u48 Z2457 48),Z5263,(R (R Z6750 u18 18) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z6878 u58 58) u122 122),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1218 32),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z5511⟩,⟨⟨Z295,(R (R (R Z7214 u18 18) u74 74) u125 125),Z295,Z295⟩,(R u96 Z1599 96),Z3327,Z5978⟩,⟨⟨Z590,(R (R (R (R Z7549 u18 18) u58 58) u105 105) u122 122),Z590,Z590⟩,(R u34 Z1931 34),Z3763,Z6262⟩,⟨Z979,(R Z2240 u123 123),Z4915,(R Z6576 u105 105)⟩⟩,⟨⟨⟨Z159,(R Z6951 u18 18),Z159,Z159⟩,Z1307,(R (R Z2810 u51 51) u53 53),Z5693⟩,⟨⟨Z346,(R (R (R Z7317 u18 18) u58 58) u122 122),Z346,Z346⟩,(R u96 Z1650 96),Z3424,Z6066⟩,⟨⟨(R Z666 u73 73),(R (R (R Z7631 u58 58) u122 122) u125 125),(R Z666 u73 73),(R Z666 u73 73)⟩,Z2015,Z3856,(R Z6322 u105 105)⟩,⟨(R u116 Z1031 116),Z2313,Z5058,(R Z6624 u123 123)⟩⟩,⟨⟨⟨Z188,(R (R Z7039 u18 18) u74 74),Z188,Z188⟩,(R u32 Z1431 32),(R (R Z3021 u51 51) u57 57),Z5785⟩,⟨⟨Z400,(R (R Z7410 u18 18) u125 125),Z400,Z400⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3506,Z6122⟩,⟨⟨Z739,(R (R (R Z7816 u58 58) u122 122) u125 125),Z739,Z739⟩,(R u48 Z2048 48),Z4744,(R (R (R Z6390 u18 18) u58 58) u122 122)⟩,⟨(R (R Z1121 u18 18) u54 54),(R u48 Z2402 48),Z5147,(R (R (R Z6704 u58 58) u122 122) u123 123)⟩⟩,⟨⟨⟨Z261,(R (R (R Z7155 u58 58) u105 105) u122 122),Z261,Z261⟩,(R u89 Z1503 89),(R Z3261 u125 125),Z5859⟩,⟨⟨Z522,(R Z7508 u18 18),Z522,Z522⟩,(R Z1866 u98 98),Z3649,(R (R Z6180 u18 18) u74 74)⟩,⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z2184 u74 74) u98 98) u105 105),Z4807,(R (R Z6440 u58 58) u122 122)⟩,⟨Z1167,(R u112 Z2472 112),Z5287,(R Z6793 u18 18)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6802 u18 18),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1190,(R u112 Z2477 112),Z5312⟩,⟨⟨Z276,(R (R Z7174 u18 18) u74 74),Z276,Z276⟩,(R u32 Z1533 32),(R u112 (R u96 Z3300 96) 112),Z5872⟩,⟨⟨Z547,(R (R Z7532 u18 18) u105 105),Z547,Z547⟩,Z1899,Z3670,(R (R (R Z6221 u58 58) u74 74) u122 122)⟩,⟨Z923,Z2203,Z4821,Z6458⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6887 u18 18),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1235 96),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z5561⟩,⟨⟨Z308,(R (R (R Z7269 u58 58) u74 74) u122 122),Z308,Z308⟩,(R u96 Z1606 96),Z3351,(R (R Z6020 u58 58) u122 122)⟩,⟨⟨(R Z617 u74 74),(R (R Z7563 u18 18) u125 125),(R Z617 u74 74),(R Z617 u74 74)⟩,(R Z1972 u98 98),Z3824,(R (R Z6282 u58 58) u122 122)⟩,⟨Z989,(R u48 Z2259 48),Z4971,(R (R Z6592 u58 58) u122 122)⟩⟩,⟨⟨⟨Z174,Z6962,Z174,Z174⟩,Z1370,(R (R Z2836 u115 115) u117 117),Z5726⟩,⟨⟨Z351,Z7362,Z351,Z351⟩,(R u96 Z1656 96),Z3436,(R (R Z6090 u58 58) u122 122)⟩,⟨⟨Z676,(R (R (R Z7685 u58 58) u122 122) u123 123),Z676,Z676⟩,Z2020,Z3862,(R Z6342 u123 123)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z2343 u105 105),Z5078,(R (R (R Z6642 u58 58) u105 105) u122 122)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7083 u18 18),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1446 96),Z3108,Z5827⟩,⟨⟨Z470,(R (R Z7483 u58 58) u122 122),Z470,Z470⟩,Z1800,Z3528,Z6140⟩,⟨⟨Z764,(R (R (R Z7850 u58 58) u122 122) u125 125),Z764,Z764⟩,(R u112 Z2067 112),Z4758,Z6414⟩,⟨(R u118 Z1131 118),(R u112 Z2430 112),Z5192,(R (R Z6712 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6815 u58 58) u122 122),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1197,(R u112 Z2482 112),Z5375⟩,⟨⟨Z286,(R (R Z7203 u18 18) u74 74),Z286,Z286⟩,(R u96 Z1548 96),Z3317,Z5958⟩,⟨⟨(R Z560 u73 73),(R (R Z7538 u18 18) u125 125),(R Z560 u73 73),(R Z560 u73 73)⟩,(R (R Z1918 u97 97) u117 117),Z3704,Z6236⟩,⟨(R (R Z934 u81 81) u114 114),Z2214,Z4868,Z6480⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6909 u74 74),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1242 96),(R u118 (R Z2786 u114 114) 118),Z5580⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R (R (R (R Z7291 u58 58) u74 74) u122 122) u125 125),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u32 Z1642 32),Z3385,(R Z6036 u74 74)⟩,⟨⟨Z634,Z7569,Z634,Z634⟩,Z1990,Z3829,(R Z6292 u125 125)⟩,⟨Z1017,(R u112 Z2275 112),Z5002,(R Z6602 u105 105)⟩⟩,⟨⟨⟨Z180,(R (R Z7006 u58 58) u122 122),Z180,Z180⟩,(R u89 Z1397 89),(R Z2865 u52 52),Z5738⟩,⟨⟨Z356,(R (R Z7392 u58 58) u122 122),Z356,Z356⟩,(R u50 (R u34 Z1726 34) 50),Z3449,(R Z6104 u74 74)⟩,⟨⟨Z721,(R (R (R Z7779 u58 58) u105 105) u122 122),Z721,Z721⟩,Z2025,Z3871,(R Z6350 u18 18)⟩,⟨(R (R Z1090 u81 81) u117 117),(R (R Z2347 u105 105) u125 125),Z5109,(R (R Z6648 u105 105) u123 123)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R Z7092 u18 18) u58 58) u122 122),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1456 96),(R (R Z3131 u53 53) u57 57),Z5831⟩,⟨⟨Z478,(R Z7493 u18 18),Z478,Z478⟩,(R (R Z1815 u97 97) u115 115),Z3619,Z6156⟩,⟨Z774,(R (R (R Z2107 u9 9) u33 33) u57 57),Z4770,(R Z6422 u105 105)⟩,⟨(R u118 Z1139 118),(R u112 Z2434 112),Z5230,(R Z6730 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z6853 u58 58) u122 122),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,(R u32 Z1209 32),(R u112 Z2487 112),Z5425⟩,⟨⟨Z292,(R (R Z7211 u18 18) u74 74),Z292,Z292⟩,(R u96 Z1558 96),Z3323,Z5966⟩,⟨⟨Z565,(R (R Z7544 u18 18) u123 123),Z565,Z565⟩,(R (R Z1923 u97 97) u117 117),Z3758,Z6248⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z2237 u105 105),Z4900,Z6570⟩⟩,⟨⟨⟨Z139,(R Z6932 u18 18),Z139,Z139⟩,(R u121 (R u89 Z1287 89) 121),Z2797,Z5652⟩,⟨⟨Z333,(R Z7312 u18 18),Z333,Z333⟩,(R u96 Z1646 96),Z3399,(R Z6048 u18 18)⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R (R Z7615 u58 58) u105 105) u122 122),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z2004,Z3852,Z6316⟩,⟨(R u116 Z1025 116),Z2295,Z5030,(R (R Z6617 u58 58) u122 122)⟩⟩,⟨⟨⟨Z185,(R Z7033 u125 125),Z185,Z185⟩,(R Z1411 u123 123),Z3005,Z5744⟩,⟨⟨Z380,(R Z7407 u18 18),Z380,Z380⟩,(R u34 (R Z1734 u33 33) 34),Z3501,(R Z6114 u18 18)⟩,⟨⟨Z736,(R (R (R Z7800 u58 58) u105 105) u122 122),Z736,Z736⟩,(R u48 Z2038 48),Z3881,(R Z6368 u18 18)⟩,⟨Z1095,(R u112 Z2378 112),Z5137,(R Z6696 u123 123)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7115 u58 58) u122 122),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1486,Z3222,Z5852⟩,⟨⟨Z512,(R (R Z7500 u18 18) u125 125),Z512,Z512⟩,(R u116 Z1850 116),Z3644,(R Z6168 u125 125)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z2141 34),Z4792,(R (R Z6437 u58 58) u122 122)⟩,⟨Z1160,(R u48 Z2462 48),Z5267,(R (R (R Z6761 u58 58) u74 74) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6880 u125 125),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1219 32),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z5538⟩,⟨⟨Z296,(R (R (R Z7224 u58 58) u74 74) u122 122),Z296,Z296⟩,(R u96 Z1600 96),Z3328,Z5982⟩,⟨⟨Z591,(R (R (R Z7550 u18 18) u105 105) u123 123),Z591,Z591⟩,(R u118 Z1953 118),Z3764,Z6264⟩,⟨(R (R Z984 u81 81) u115 115),(R (R Z2241 u105 105) u123 123),Z4927,Z6586⟩⟩,⟨⟨⟨Z160,(R (R Z6952 u18 18) u105 105),Z160,Z160⟩,(R u89 Z1335 89),(R (R Z2813 u51 51) u53 53),Z5694⟩,⟨⟨Z347,(R (R Z7318 u18 18) u123 123),Z347,Z347⟩,(R u96 Z1651 96),Z3427,Z6070⟩,⟨⟨(R Z667 u73 73),(R (R Z7657 u58 58) u122 122),(R Z667 u73 73),(R Z667 u73 73)⟩,Z2016,Z3857,(R Z6324 u105 105)⟩,⟨Z1036,Z2314,Z5063,(R Z6626 u125 125)⟩⟩,⟨⟨⟨Z189,(R (R (R Z7050 u58 58) u74 74) u122 122),Z189,Z189⟩,(R u32 Z1432 32),(R (R Z3025 u51 51) u57 57),Z5816⟩,⟨⟨Z401,(R (R Z7420 u58 58) u122 122),Z401,Z401⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3519,Z6124⟩,⟨⟨Z740,(R (R (R Z7827 u58 58) u105 105) u122 122),Z740,Z740⟩,(R u48 Z2050 48),Z4745,(R (R (R Z6392 u18 18) u58 58) u122 122)⟩,⟨Z1122,(R u48 Z2406 48),Z5166,(R (R (R Z6705 u58 58) u122 122) u125 125)⟩⟩,⟨⟨⟨Z262,(R (R Z7167 u58 58) u122 122),Z262,Z262⟩,(R u89 Z1504 89),Z3264,Z5862⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R (R Z7509 u18 18) u58 58) u122 122),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1871,Z3651,(R Z6186 u74 74)⟩,⟨(R u112 (R u96 Z822 96) 112),(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122),Z4817,(R Z6442 u123 123)⟩,⟨Z1175,(R u112 Z2473 112),Z5298,(R Z6794 u18 18)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z6803 u18 18) u58 58) u122 122),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1193,(R u112 Z2479 112),Z5342⟩,⟨⟨Z283,(R (R Z7188 u18 18) u74 74),Z283,Z283⟩,(R u32 Z1535 32),(R u112 (R u96 Z3306 96) 112),(R (R Z5943 u58 58) u122 122)⟩,⟨⟨Z548,(R Z7535 u18 18),Z548,Z548⟩,Z1901,Z3699,(R (R (R Z6222 u58 58) u74 74) u122 122)⟩,⟨(R (R Z931 u81 81) u114 114),Z2204,Z4853,Z6462⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6903 u18 18) u74 74),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1236 96),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z5568⟩,⟨⟨Z309,(R (R (R (R Z7275 u58 58) u74 74) u105 105) u122 122),Z309,Z309⟩,(R u96 Z1607 96),Z3352,(R Z6022 u123 123)⟩,⟨⟨Z621,(R (R (R (R Z7564 u18 18) u58 58) u122 122) u123 123),Z621,Z621⟩,Z1977,Z3825,(R (R Z6284 u58 58) u122 122)⟩,⟨Z995,(R u48 Z2261 48),Z4981,(R Z6594 u123 123)⟩⟩,⟨⟨⟨Z176,(R (R Z6968 u58 58) u122 122),Z176,Z176⟩,Z1380,(R Z2838 u115 115),Z5727⟩,⟨⟨Z352,(R (R Z7367 u58 58) u122 122),Z352,Z352⟩,(R u96 Z1657 96),Z3437,(R Z6094 u123 123)⟩,⟨⟨Z697,(R (R (R Z7686 u58 58) u122 122) u125 125),Z697,Z697⟩,Z2021,Z3866,(R Z6344 u123 123)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z2344 u105 105) u125 125),Z5105,(R (R (R Z6643 u58 58) u105 105) u122 122)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7087 u18 18),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1450 96),Z3109,Z5828⟩,⟨⟨Z471,(R (R (R Z7487 u58 58) u122 122) u125 125),Z471,Z471⟩,Z1809,Z3613,(R Z6142 u105 105)⟩,⟨⟨Z765,(R (R (R (R Z7852 u58 58) u122 122) u123 123) u125 125),Z765,Z765⟩,(R u112 Z2071 112),Z4760,Z6416⟩,⟨Z1133,(R u112 Z2431 112),Z5198,(R Z6714 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6820,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1198,(R u112 Z2483 112),Z5414⟩,⟨⟨Z288,(R (R Z7206 u18 18) u74 74),Z288,Z288⟩,(R u96 Z1549 96),Z3319,Z5960⟩,⟨⟨(R Z561 u73 73),(R (R Z7539 u18 18) u105 105),(R Z561 u73 73),(R Z561 u73 73)⟩,(R Z1919 u97 97),Z3706,(R Z6238 u18 18)⟩,⟨Z936,Z2224,Z4870,(R (R Z6482 u58 58) u122 122)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6910 u74 74) u105 105),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1244 96),Z2787,Z5583⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z7293 u18 18),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1643 96),Z3388,Z6040⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z7575 u58 58) u122 122),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,Z1993,Z3830,(R Z6294 u18 18)⟩,⟨Z1018,(R u112 Z2285 112),Z5007,(R Z6604 u105 105)⟩⟩,⟨⟨⟨Z181,(R Z7007 u123 123),Z181,Z181⟩,(R u89 Z1398 89),(R (R Z2866 u52 52) u54 54),Z5741⟩,⟨⟨Z359,(R Z7398 u18 18),Z359,Z359⟩,(R u50 (R u34 Z1728 34) 50),Z3452,Z6106⟩,⟨⟨(R Z723 u74 74),(R (R Z7791 u58 58) u122 122),(R Z723 u74 74),(R Z723 u74 74)⟩,Z2027,Z3872,(R Z6352 u18 18)⟩,⟨(R (R Z1091 u81 81) u117 117),(R u48 Z2364 48),Z5111,(R (R Z6652 u105 105) u125 125)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7093 u18 18) u123 123),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 Z1458 96),(R (R Z3184 u54 54) u58 58),Z5834⟩,⟨⟨(R Z480 u9 9),(R (R Z7494 u18 18) u105 105),(R Z480 u9 9),(R Z480 u9 9)⟩,(R (R Z1817 u97 97) u115 115),Z3620,(R (R Z6158 u58 58) u122 122)⟩,⟨Z775,(R (R (R Z2108 u9 9) u33 33) u57 57),Z4775,(R Z6424 u105 105)⟩,⟨(R u118 Z1140 118),(R u112 Z2435 112),Z5237,(R Z6734 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z6860 u58 58) u122 122),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,(R u32 Z1212 32),(R u116 Z2673 116),Z5505⟩,⟨⟨Z293,(R (R (R (R Z7212 u18 18) u58 58) u74 74) u122 122),Z293,Z293⟩,(R u96 Z1559 96),Z3325,Z5970⟩,⟨⟨Z567,(R (R Z7545 u18 18) u125 125),Z567,Z567⟩,Z1924,Z3759,Z6258⟩,⟨Z967,(R (R Z2238 u105 105) u123 123),Z4903,Z6572⟩⟩,⟨⟨⟨Z141,(R Z6946 u18 18),Z141,Z141⟩,(R u121 (R u89 Z1293 89) 121),Z2807,Z5671⟩,⟨⟨Z336,(R (R Z7313 u18 18) u105 105),Z336,Z336⟩,(R u96 Z1647 96),Z3412,Z6050⟩,⟨⟨Z659,(R (R Z7627 u58 58) u122 122),Z659,Z659⟩,Z2009,Z3854,Z6318⟩,⟨(R u116 Z1028 116),Z2300,Z5053,(R (R Z6618 u58 58) u122 122)⟩⟩,⟨⟨⟨Z186,(R (R (R Z7034 u58 58) u122 122) u123 123),Z186,Z186⟩,(R u32 Z1420 32),Z3009,Z5745⟩,⟨⟨Z382,(R (R (R Z7408 u18 18) u58 58) u122 122),Z382,Z382⟩,Z1765,Z3503,Z6118⟩,⟨⟨Z737,(R (R Z7812 u58 58) u122 122),Z737,Z737⟩,(R u48 Z2044 48),Z4734,(R Z6370 u18 18)⟩,⟨Z1098,(R u112 Z2388 112),Z5142,(R Z6700 u125 125)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7142 u58 58) u122 122),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u89 Z1497 89),(R (R Z3258 u123 123) u125 125),Z5855⟩,⟨⟨Z518,(R Z7504 u18 18),Z518,Z518⟩,(R u116 Z1852 116),Z3645,(R Z6170 u74 74)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z2145 34),Z4799,(R (R Z6438 u58 58) u122 122)⟩,⟨Z1161,(R u48 Z2465 48),Z5277,(R Z6765 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R (R Z6881 u58 58) u122 122) u123 123),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,(R u32 Z1221 32),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5541⟩,⟨⟨Z297,(R Z7229 u74 74),Z297,Z297⟩,(R u96 Z1602 96),Z3331,Z5994⟩,⟨⟨(R Z612 u74 74),(R (R (R Z7551 u18 18) u105 105) u125 125),(R Z612 u74 74),(R Z612 u74 74)⟩,(R u118 Z1958 118),Z3820,(R Z6266 u105 105)⟩,⟨(R (R Z985 u81 81) u115 115),(R u48 Z2247 48),Z4931,Z6588⟩⟩,⟨⟨⟨Z161,(R Z6955 u18 18),Z161,Z161⟩,(R u89 Z1338 89),Z2823,Z5704⟩,⟨⟨Z348,(R (R Z7319 u18 18) u125 125),Z348,Z348⟩,(R u96 Z1653 96),Z3428,(R Z6074 u105 105)⟩,⟨⟨(R Z669 u73 73),(R (R Z7664 u58 58) u122 122),(R Z669 u73 73),(R Z669 u73 73)⟩,Z2017,Z3859,Z6336⟩,⟨Z1042,Z2315,Z5065,(R Z6628 u125 125)⟩⟩,⟨⟨⟨Z190,(R Z7054 u18 18),Z190,Z190⟩,(R u96 Z1440 96),Z3052,Z5823⟩,⟨⟨Z403,(R (R Z7431 u58 58) u122 122),Z403,Z403⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3521,Z6134⟩,⟨⟨Z749,(R (R (R (R Z7830 u58 58) u105 105) u122 122) u123 123),Z749,Z749⟩,(R u112 Z2058 112),Z4746,(R (R Z6394 u18 18) u123 123)⟩,⟨Z1126,(R u48 Z2408 48),Z5185,(R (R (R Z6706 u58 58) u122 122) u125 125)⟩⟩,⟨⟨⟨Z263,(R Z7169 u125 125),Z263,Z263⟩,(R u89 Z1509 89),(R u48 (R u32 Z3274 32) 48),Z5865⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7510 u18 18) u123 123),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3663,(R Z6198 u74 74)⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122),Z4818,(R Z6444 u123 123)⟩,⟨Z1185,(R u112 Z2474 112),Z5305,(R Z6797 u18 18)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15244 ok15244)
