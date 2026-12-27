import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s39324 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3457321) (lf 6051225691885624573972) (lf 1106053)) (node (lf 52228882882575) (lf 7526983236581629083676) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341791) (lf 8043708259921224646714) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 1157562554597195818) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7748398205363540017174) (lf 7453250302387237781643)) (node (lf 128104984289447) (lf 7896161312436369653788) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 9372081028500401651824) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 9224038644374604775432) (lf 1827033) (lf 1827033))) (node (node (lf 82209907429036952849072140) (lf 6862891436130552741904) (lf 945840591525789722) (lf 82209907429036952849072140)) (node (lf 97318524510375) (lf 8043744273325080887326) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523139599) (lf 1157506477624295438) (lf 44535523139599) (lf 44535523139599)) (node (lf 69276749652046) (lf 6272559594774731063308) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 31337759285257) (lf 9372026932528314974224) (lf 945847188595556390) (lf 31337759285257)) (node (lf 1499303) (lf 9298122878036193493036) (lf 1499303) (lf 1499303)) (node (lf 14564368581) (lf 1157562553255018518) (lf 14564368581) (lf 14564368581)) (node (lf 140204578791643) (lf 675618016813301774) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 13221798021) (lf 3375433) (lf 7453232284685629177876) (lf 13221798021)) (node (lf 270361) (lf 7379472334386467536924) (lf 270361) (lf 270361)) (node (lf 17114325151) (lf 9372080998813587701818) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 141301337702470) (lf 8389369947) (lf 8389369947))) (node (node (lf 95118293082253) (lf 1135014318951071772) (lf 8560199059796312801302) (lf 95118293082253)) (node (lf 31888924573739) (lf 7822176178857304195102) (lf 31888924573739) (lf 31888924573739)) (node (lf 1044949476249731208) (lf 1157506477221642248) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1925315) (lf 9224065665972369047560) (lf 1925315) (lf 1925315))) (node (node (lf 46731190542357) (lf 6346436645261274316816) (lf 7748398213060121411620) (lf 46731190542357)) (node (lf 3288702993) (lf 9297942731852075089960) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378728590) (lf 909815644944941070) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16980287669) (lf 6272631652368769122316) (lf 16980287669) (lf 16980287669))) (node (node (lf 32437673631771) (lf 7600770210677578252312) (lf 7748542331546732412970) (lf 32437673631771)) (node (lf 12416622745) (lf 8855337970971087274030) (lf 12416622745) (lf 12416622745)) (node (lf 14564384979) (lf 141297579835418) (lf 14564384979) (lf 14564384979)) (node (lf 16980598973) (lf 7453223274187839537166) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 39585103151113) (lf 3359067) (lf 7748542319452104507412) (lf 39585103151113)) (node (lf 98967590600869) (lf 9371729701549977747484) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548449) (lf 9371873843126332932172) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 1157552661676752978) (lf 14832738461) (lf 14832738461))) (node (node (lf 43433863553039) (lf 927851487487967304) (lf 9224110711864247484442) (lf 43433863553039)) (node (lf 33538124898341) (lf 8043564129339985739806) (lf 33538124898341) (lf 33538124898341)) (node (lf 8043708269824413548682) (lf 88519813742600) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905372803241) (lf 747672312316477448) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 954848893111279748) (lf 7600842263873569800208) (lf 8560199067492894195748) (lf 954848893111279748)) (node (lf 12483739828) (lf 8855337967672552390696) (lf 12483739828) (lf 12483739828)) (node (lf 14027448465) (lf 747686058761961492) (lf 14027448465) (lf 14027448465)) (node (lf 139654621610198) (lf 8560054939110678544396) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 837756402579759242) (lf 7895990173451506008088) (lf 8560199085085080240196) (lf 837756402579759242)) (node (lf 138001394393259) (lf 8855419035764380090414) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901705) (lf 1157562554194542628) (lf 8120901705) (lf 8120901705)) (node (lf 2105597) (lf 7748398200965493506062) (lf 2105597) (lf 2105597)))) (node (node (node (lf 6198790635083801870468) (lf 3424633) (lf 6272631657866327261206) (lf 6198790635083801870468)) (node (lf 1035923583082487942) (lf 8855274910680699322396) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5100863557) (lf 9372081009808703979598) (lf 5100863557) (lf 5100863557)) (node (lf 14967070879) (lf 630578722004631560) (lf 14967070879) (lf 14967070879))) (node (node (lf 6420178585566483398790) (lf 5829855753602429288464) (lf 882790194058133530) (lf 6420178585566483398790)) (node (lf 11879686285) (lf 8855274911780210950174) (lf 11879686285) (lf 11879686285)) (node (lf 121509793849541) (lf 882794047046451212) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980467917) (lf 8560199052099731406856) (lf 16980467917) (lf 16980467917))) (node (node (lf 100615582834823) (lf 7527172381168909221904) (lf 882796791127900198) (lf 100615582834823)) (node (lf 12685058213) (lf 9372062974519473537064) (lf 12685058213) (lf 12685058213)) (node (lf 119860996235458) (lf 747686058896179222) (lf 119860996235458) (lf 119860996235458)) (node (lf 16711884985) (lf 9224317869750525509644) (lf 16711884985) (lf 16711884985))) (node (node (lf 86322065875085) (lf 7896134288639582126104) (lf 127550731649094) (lf 86322065875085)) (node (lf 4094074909) (lf 8855337975369133785142) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978075) (lf 1125991177113255974) (lf 67626206978075) (lf 67626206978075)) (node (lf 3408153) (lf 8560199055398266290190) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 7453178241490100633620) (lf 1597575)) (node (lf 86441664369572614550765582) (lf 8043492070646436053020) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 8043735281518988918842) (lf 4228243487) (lf 4228243487)) (node (lf 120410684874907) (lf 1157536168062566468) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 42334217707533) (lf 1135014318145765392) (lf 882787995034877974) (lf 42334217707533)) (node (lf 128105521160357) (lf 9371909845535072895004) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 88520619204628) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810649) (lf 8559964864919107715080) (lf 1810649) (lf 1810649))) (node (node (lf 97316511015053) (lf 7895909104260166680592) (lf 1125984577426145306) (lf 97316511015053)) (node (lf 105015105904783) (lf 9298140884738121613342) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232104534031) (lf 1157509776159227918) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129856913457) (lf 6124994649384040972300) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84122774184073) (lf 6346382606463792283672) (lf 1125991174495911974) (lf 84122774184073)) (node (lf 3825655833) (lf 7379508373079091216430) (lf 3825655833) (lf 3825655833)) (node (lf 121510330671253) (lf 1157518573057687578) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144052860663447770) (lf 6272586617472006963214) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 9224119715764967358484) (lf 11208302727)) (node (lf 1319065) (lf 9297933718055750565916) (lf 1319065) (lf 1319065)) (node (lf 499769) (lf 9150512912042392404040) (lf 499769) (lf 499769)) (node (lf 6241820701) (lf 17247879238) (lf 6241820701) (lf 6241820701))) (node (node (lf 112710479093893) (lf 963877533915988008) (lf 945838392502534166) (lf 112710479093893)) (node (lf 102816082665643) (lf 9150341752166807830558) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 747686057956655112) (lf 1663051) (lf 1663051)) (node (lf 1892519) (lf 738665110377365512) (lf 1892519) (lf 1892519))) (node (node (lf 46181367611413) (lf 7600815242275805528080) (lf 882795691616272420) (lf 46181367611413)) (node (lf 11879702701) (lf 7896026211044618059816) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 1157540562485264398) (lf 5436465225) (lf 5436465225)) (node (lf 16644735156) (lf 6272640659568023879692) (lf 16644735156) (lf 16644735156))) (node (node (lf 31887850700827) (lf 9371657641756916432920) (lf 8560235099588448108586) (lf 31887850700827)) (node (lf 9150418326558640242840) (lf 9371864819434403758126) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122609976631447) (lf 765702107411333156) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089087) (lf 9224110705267177717774) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92919001325703) (lf 3440993) (lf 945837292990906388) (lf 92919001325703)) (node (lf 1368103) (lf 7379517370382741323804) (lf 1368103) (lf 1368103)) (node (lf 2105529) (lf 9372062994310682837068) (lf 2105529) (lf 2105529)) (node (lf 6376087631) (lf 1126015366369067090) (lf 6376087631) (lf 6376087631))) (node (node (lf 42884040622095) (lf 1080973874818842696) (lf 7453232287984164061210) (lf 42884040622095)) (node (lf 11068316686594672508940) (lf 7379508364282998194206) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1679437) (lf 725157614727577612) (lf 1679437) (lf 1679437)) (node (lf 1080992019110232232) (lf 7748398197666958622728) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1237015) (lf 8855220860888101011472) (lf 945846089083928612) (lf 1237015)) (node (lf 1482805) (lf 8043708250025619996712) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 882794047583322132) (lf 16174948553) (lf 16174948553)) (node (lf 139653413519542) (lf 882782500161093644) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 981886983952621706) (lf 7822239225953552613400) (lf 945863681269973060) (lf 981886983952621706)) (node (lf 16845889723) (lf 9298239972726016966702) (lf 16845889723) (lf 16845889723)) (node (lf 14564384969) (lf 1157532867514368038) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 882783596988366862) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7379454317793767399558) (lf 3539321) (lf 8560027923010472411158) (lf 7379454317793767399558)) (node (lf 31338833174565) (lf 7527172387765978988572) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 9372081013107238862932) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587343) (lf 6272532570977943535624) (lf 17114587343) (lf 17114587343))) (node (node (lf 7600842271574581174406) (lf 6715299469142098378768) (lf 882790196742488090) (lf 7600842271574581174406)) (node (lf 6936768500368374268044) (lf 7600959365160463040542) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849485) (lf 141296639983628) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980517037) (lf 945830695921139720) (lf 16980517037) (lf 16980517037))) (node (node (lf 118208171532423) (lf 8043681215233716191248) (lf 882796793812254758) (lf 118208171532423)) (node (lf 31339772698647) (lf 8855220876281263800364) (lf 31339772698647) (lf 31339772698647)) (node (lf 51132995624981) (lf 882794047717539862) (lf 51132995624981) (lf 51132995624981)) (node (lf 69827377979451) (lf 6051198666989325418510) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 6936696433977169445004) (lf 9298122867041077215256) (lf 945866979804856394) (lf 6936696433977169445004)) (node (lf 8389107741) (lf 8855419040162426601526) (lf 8389107741) (lf 8389107741)) (node (lf 50033349713947) (lf 1157532867782803498) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375389) (lf 945833994456023054) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 10000343173) (lf 3359035) (lf 7231862348601457147924) (lf 10000343173)) (node (lf 122606218076303) (lf 9371657643955939688476) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 9371909862027747311674) (lf 12819325103) (lf 12819325103)) (node (lf 8191345281055680184474) (lf 1157552660737228868) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 41784394776589) (lf 878288799225069596) (lf 882787997719232534) (lf 41784394776589)) (node (lf 6789194545579406164104) (lf 9371927859933582409756) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527527676485877768) (lf 141302814277665) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777873) (lf 6125012661583527231496) (lf 1777873) (lf 1777873))) (node (node (lf 97316510998665) (lf 6346391609265000529936) (lf 7453232293481722200100) (lf 97316510998665)) (node (lf 792729753094504590) (lf 7379472340983537303592) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 61029271330831) (lf 747686058359308302) (lf 61029271330831) (lf 61029271330831)) (node (lf 16175145169) (lf 6125012663782550487052) (lf 16175145169) (lf 16175145169))) (node (node (lf 119307280490633) (lf 7526974227183351070744) (lf 8560172049193664806954) (lf 119307280490633)) (node (lf 3825541145) (lf 7379535394676855488558) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 141297579507738) (lf 1761367) (lf 1761367)) (node (lf 1144052309766652090) (lf 7748326143371455447054) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 747680011046158471) (lf 3457359) (lf 7748398204264028389396) (lf 747680011046158471)) (node (lf 28590255439909) (lf 7379481341585722294300) (lf 28590255439909) (lf 28590255439909)) (node (lf 96718788214909369626001440) (lf 8855419050058031251528) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 1157540566511796298) (lf 14832853205) (lf 14832853205))) (node (node (lf 7526974222789667537028) (lf 900827139535339566) (lf 6125057707475405668378) (lf 7526974222789667537028)) (node (lf 129205167055019) (lf 8043555122140730982430) (lf 129205167055019) (lf 129205167055019)) (node (lf 6040420427) (lf 88519813414920) (lf 6040420427) (lf 6040420427)) (node (lf 62129453998121) (lf 738665113061720072) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108525703317) (lf 7600833256674315042832) (lf 882795694300626980) (lf 117108525703317)) (node (lf 11879686313) (lf 9371765736944066543656) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 141296774529038) (lf 7583965261) (lf 7583965261)) (node (lf 17114800311) (lf 7748380185467472363532) (lf 17114800311) (lf 17114800311))) (node (node (lf 102815008792731) (lf 7600815246673852039192) (lf 9224416965435002257450) (lf 102815008792731)) (node (lf 34638576050203) (lf 8855364992568851546158) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 909817295487451172) (lf 1777753) (lf 1777753)) (node (lf 17114816703) (lf 7453232281387094294542) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 92918464454789) (lf 3539297) (lf 6051225692985136201750) (lf 92918464454789)) (node (lf 3624206375) (lf 8043600157037493141532) (lf 3624206375) (lf 3624206375)) (node (lf 9445588753034933305504) (lf 8855419053356566134862) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604055) (lf 1126027460996972648) (lf 8523604055) (lf 8523604055))) (node (node (lf 96216999387271) (lf 1135020368882270286) (lf 9224119719063502241818) (lf 96216999387271)) (node (lf 11879686315) (lf 7600878300367170224158) (lf 11879686315) (lf 11879686315)) (node (lf 44535388872717) (lf 725162012774154252) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925323) (lf 7748515291257270468616) (lf 1925323) (lf 1925323))) (node (node (lf 47832447049751) (lf 7822239221555506102288) (lf 1125990074984284196) (lf 47832447049751)) (node (lf 12416622741) (lf 9371873823335123632168) (lf 12416622741) (lf 12416622741)) (node (lf 50033618231379) (lf 945844442366623764) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070709319761976) (lf 1044912086343794700) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 51129237069845) (lf 7379535382582227583000) (lf 1126007667170328644) (lf 51129237069845)) (node (lf 16845856939) (lf 9371765743541136310324) (lf 16845856939) (lf 16845856939)) (node (lf 16711885013) (lf 1157536166049300518) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 882783599672721422) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11476770955) (lf 3441021) (lf 7231871356900223533078) (lf 11476770955)) (node (lf 26940786647049) (lf 7822338307344378200092) (lf 26940786647049) (lf 26940786647049)) (node (lf 918844288368394372) (lf 9372026971011221946454) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 778329) (lf 8559928836122088685576) (lf 778329) (lf 778329))) (node (node (lf 26939175854093) (lf 7600743184681767469072) (lf 1044919782925189146) (lf 26939175854093)) (node (lf 34637770743847) (lf 7600977379558972555294) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432077) (lf 1157540562351046668) (lf 14027432077) (lf 14027432077)) (node (lf 138554573144236) (lf 1125974681821495304) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 963870386419859607) (lf 7822347307946563190800) (lf 1044926379994955814) (lf 963870386419859607)) (node (lf 12416639143) (lf 7527172396562072010796) (lf 12416639143) (lf 12416639143)) (node (lf 12544200349672429617172) (lf 1157536164975558678) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8523833435) (lf 8559955861018387841038) (lf 8523833435) (lf 8523833435))) (node (node (lf 8117414157133615890572) (lf 9372080980121890029592) (lf 1126010965705211978) (lf 8117414157133615890572)) (node (lf 16980091067) (lf 9372062982216054931510) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 1157536166317735978) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490077) (lf 1125977980356378638) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 11074117765) (lf 3473729) (lf 738671710131486740) (lf 11074117765)) (node (lf 8191210140627843072142) (lf 7600815248872875294748) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819292319) (lf 9371927876426256826426) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956382669815962) (lf 1157562556342026308) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 112710479093899) (lf 918841536836894748) (lf 1044917583901933590) (lf 112710479093899)) (node (lf 8560118009301034123400) (lf 6715371534432717832222) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595131529) (lf 1157502079175065608) (lf 128106595131529) (lf 128106595131529)) (node (lf 1712289) (lf 7453178234893030866952) (lf 1712289) (lf 1712289))) (node (node (lf 7674638256168252850312) (lf 7600770206279531741200) (lf 9224119724561060380708) (lf 7674638256168252850312)) (node (lf 1450033) (lf 7895990182247599030312) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 882794047180668942) (lf 122609439694991) (lf 122609439694991)) (node (lf 1007699) (lf 7748326142271943819276) (lf 1007699) (lf 1007699))) (node (node (lf 7969822190145161576596) (lf 6198817661073102192664) (lf 945849385739665450) (lf 7969822190145161576596)) (node (lf 12416639145) (lf 9150422825756193669166) (lf 12416639145) (lf 12416639145)) (node (lf 52232641470487) (lf 1157540563290570778) (lf 52232641470487) (lf 52232641470487)) (node (lf 14020102025499227422780) (lf 6125057700878335901710) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 40134926016521) (lf 3490133) (lf 882786898207604756) (lf 40134926016521)) (node (lf 99517413531813) (lf 7895990175650529263644) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564833) (lf 9372062992111659581512) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 141300801060938) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046286980976582788) (lf 1135014320159031342) (lf 7453223280784909303834) (lf 7527046286980976582788)) (node (lf 1053944578930204810) (lf 7379481342685233922078) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 129207314784459) (lf 945844441561317384) (lf 129207314784459) (lf 129207314784459)) (node (lf 132506789404873) (lf 747672309632122888) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117108525670533) (lf 9371720687753653223440) (lf 1044925280483328036) (lf 117108525670533)) (node (lf 16174686377) (lf 9150422822457658785832) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 725164212334313492) (lf 7583965201) (lf 7583965201)) (node (lf 17114652887) (lf 7231889365801174908940) (lf 17114652887) (lf 17114652887))) (node (node (lf 102815008776331) (lf 7895981166252251250712) (lf 1044942872669372484) (lf 102815008776331)) (node (lf 11584834534455803985946) (lf 7896161322331974303790) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 5973401625) (lf 90170758905892) (lf 5973401625) (lf 5973401625)) (node (lf 1056893) (lf 9224119712466432475150) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 7453178242589612261398) (lf 92919001391241)) (node (lf 127005338443943) (lf 7527109337371195686940) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 9150666037728258162766) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 5239505895649074839560) (lf 8523603999) (lf 8523603999))) (node (node (lf 96217938911367) (lf 1135039060579942512) (lf 7748398207562563272730) (lf 96217938911367)) (node (lf 103915460059277) (lf 7379535385880762466334) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249052440094493409292) (lf 738678858970333196) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15772246187) (lf 909801896486158344) (lf 15772246187) (lf 15772246187))) (node (node (lf 47282624118807) (lf 7600896307069098344464) (lf 7748398214159633039398) (lf 47282624118807)) (node (lf 1548469) (lf 9298122875837170237480) (lf 1548469) (lf 1548469)) (node (lf 49483795300435) (lf 141297177182228) (lf 49483795300435) (lf 49483795300435)) (node (lf 2039993) (lf 909804097925365772) (lf 2039993) (lf 2039993))) (node (node (lf 85837127537679366701088780) (lf 7896107267041817853976) (lf 1126010965704917062) (lf 85837127537679366701088780)) (node (lf 4094124085) (lf 9372026952319524274228) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 1157552658723962918) (lf 16711884953) (lf 16711884953)) (node (lf 3457297) (lf 1044913185855422478) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13624270987) (lf 3359103) (lf 747680008897871894) (lf 13624270987)) (node (lf 97318121824421) (lf 7896134290838605381660) (lf 97318121824421) (lf 97318121824421)) (node (lf 47284235075655) (lf 9372026973210245202010) (lf 47284235075655) (lf 47284235075655)) (node (lf 729169) (lf 6124985639985762959368) (lf 729169) (lf 729169))) (node (node (lf 26939175837705) (lf 5829873768000938803216) (lf 8560199061995336056858) (lf 26939175837705)) (node (lf 61027123585067) (lf 8043708244528061857822) (lf 61027123585067) (lf 61027123585067)) (node (lf 14832738445) (lf 141296640311308) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574799) (lf 639588117598289932) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13745439023113) (lf 9371900831738748370960) (lf 8560199068592405823526) (lf 13745439023113)) (node (lf 12819292327) (lf 8855364991469339918380) (lf 12819292327) (lf 12819292327)) (node (lf 14832804051) (lf 1157552657650221078) (lf 14832804051) (lf 14832804051)) (node (lf 140204713140459) (lf 7231799294908138962958) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 52228882915351) (lf 6641539521041959993372) (lf 1126027458379628648) (lf 52228882915351)) (node (lf 12684992669) (lf 9150485882748046737466) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139083) (lf 1157552658992398378) (lf 138003542139083) (lf 138003542139083)) (node (lf 3473695) (lf 7453160227091591118868) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 1138821) (lf 3506473) (lf 6125012668180596998164) (lf 1138821)) (node (lf 86440483642843358226989070) (lf 7600770212876601507868) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8523341883) (lf 8855364999165921312826) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356811) (lf 107762944622660) (lf 138003676356811) (lf 138003676356811))) (node (node (lf 1155085) (lf 878285499884830736) (lf 8560054944608236683286) (lf 1155085)) (node (lf 101716168335497) (lf 8043735265026314502172) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453701) (lf 9372081032898448162936) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827025) (lf 6051207670890045292552) (lf 1827025) (lf 1827025))) (node (node (lf 82209907429036952849072136) (lf 7379400270195359711248) (lf 9224317877447106904090) (lf 82209907429036952849072136)) (node (lf 97318524510351) (lf 9298122870339612098590) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232104534087) (lf 725162012908371982) (lf 52232104534087) (lf 52232104534087)) (node (lf 61580100878382) (lf 666609715362562060) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 84628054252200188107210772) (lf 9372080975723843518480) (lf 9224317884044176670758) (lf 84628054252200188107210772)) (node (lf 1499287) (lf 9371927868729675431980) (lf 1499287) (lf 1499287)) (node (lf 119311307415701) (lf 738678859909857306) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204578791611) (lf 9224047654872394416142) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 7231862348606289805445) (lf 3457353) (lf 7748380189865518874644) (lf 7231862348606289805445)) (node (lf 270353) (lf 7600833263271384809500) (lf 270353) (lf 270353)) (node (lf 516157) (lf 9371864833728054919240) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 127554154201158) (lf 6241869853) (lf 6241869853))) (node (node (lf 112710479126669) (lf 878304192522305566) (lf 909809595483504662) (lf 112710479126669)) (node (lf 3087368235) (lf 7895963155152276619294) (lf 3087368235) (lf 3087368235)) (node (lf 1044953874296242312) (lf 725162012505718792) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15705358530) (lf 6125057697579801018376) (lf 15705358530) (lf 15705358530))) (node (node (lf 46732801155093) (lf 6420223621556246741008) (lf 8560054952304818077732) (lf 46732801155093)) (node (lf 3288670225) (lf 9371729708147047514152) (lf 3288670225) (lf 3288670225)) (node (lf 122059751022734) (lf 1157536164438687758) (lf 122059751022734) (lf 122059751022734)) (node (lf 16913465556) (lf 738667309400621068) (lf 16913465556) (lf 16913465556))) (node (node (lf 50029859676187) (lf 7822131139562495524888) (lf 8560199070791429079082) (lf 50029859676187)) (node (lf 16711622837) (lf 9150485876150976970798) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748119) (lf 1125988427864424474) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980598973) (lf 7748371179367729233934) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 84122371432583) (lf 3490139) (lf 8560199058696801173524) (lf 84122371432583)) (node (lf 94569275629700) (lf 6862999529118679597084) (lf 94569275629700) (lf 94569275629700)) (node (lf 2105533) (lf 9371900864724097204300) (lf 2105533) (lf 2105533)) (node (lf 16980353181) (lf 115459526344786) (lf 16980353181) (lf 16980353181))) (node (node (lf 43433863667727) (lf 954873085252239432) (lf 6272640667264605274138) (lf 43433863667727)) (node (lf 24741897609229) (lf 8855220868584682405918) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 141296371875848) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789159081) (lf 9224119709167897591816) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 954862087519273109) (lf 7822203192758487072784) (lf 909817292064899108) (lf 954862087519273109)) (node (lf 1491124) (lf 9298059825442386935848) (lf 1491124) (lf 1491124)) (node (lf 14027432137) (lf 1157516373631746068) (lf 14027432137) (lf 14027432137)) (node (lf 139654621610166) (lf 765688909849247756) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 981871590655615114) (lf 7379508360984463310872) (lf 909834884250943556) (lf 981871590655615114)) (node (lf 138001394393243) (lf 9298140893534214635566) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973286937) (lf 765703206922960934) (lf 5973286937) (lf 5973286937)) (node (lf 2105593) (lf 8560054940210190172174) (lf 2105593) (lf 2105593)))) (node (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7231862349700968775702) (lf 7379382255801213173892)) (node (lf 1035927981128999046) (lf 9150422815860589019164) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5637734469) (lf 9298122900026426048596) (lf 5637734469) (lf 5637734469)) (node (lf 14967038159) (lf 9224002615577585745928) (lf 14967038159) (lf 14967038159))) (node (node (lf 7600770206283894702214) (lf 6198790635077291409424) (lf 7453367395972985421850) (lf 7600770206283894702214)) (node (lf 12684992677) (lf 9150422816960100646942) (lf 12684992677) (lf 12684992677)) (node (lf 13758980293) (lf 1157532865769537548) (lf 13758980293) (lf 13758980293)) (node (lf 16980467885) (lf 909801898902110216) (lf 16980467885) (lf 16980467885))) (node (node (lf 118207768879239) (lf 7600959357463881646096) (lf 7453367402570055188518) (lf 118207768879239)) (node (lf 12685058197) (lf 9372080988917983051816) (lf 12685058197) (lf 12685058197)) (node (lf 119861130453186) (lf 1157516373765963798) (lf 119861130453186) (lf 119861130453186)) (node (lf 2056315) (lf 1044912086746726412) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 9371873814539030609944) (lf 1126027458379579462) (lf 103914386186381)) (node (lf 8389107765) (lf 9150485880549023481910) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905995) (lf 1125991174965772326) (lf 52232909905995) (lf 52232909905995)) (node (lf 3424537) (lf 909805197436993550) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597579) (lf 3424565) (lf 693635713857699860) (lf 1597579)) (node (lf 87421577519247) (lf 8855148809891132719132) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341871) (lf 8043744288718243676218) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855771) (lf 945863684692525124) (lf 138003407855771) (lf 138003407855771))) (node (node (lf 42334217805837) (lf 878288798956634136) (lf 7453367393773962166294) (lf 42334217805837)) (node (lf 128104447385737) (lf 8855419025868775440412) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 88521021857818) (lf 44535120453641) (lf 44535120453641)) (node (lf 1810641) (lf 675614718278418440) (lf 1810641) (lf 1810641))) (node (node (lf 114908697059469) (lf 8043483056850111528976) (lf 6272640672762163413028) (lf 114908697059469)) (node (lf 105015105872015) (lf 9371927861033094037534) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556239) (lf 738668406630522894) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161132323012656) (lf 8559964867118130970636) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 101715094462601) (lf 6715317487938654404632) (lf 882798990151155754) (lf 101715094462601)) (node (lf 8120639543) (lf 7379517380278345973806) (lf 8120639543) (lf 8120639543)) (node (lf 14832803989) (lf 882794047985975322) (lf 14832803989) (lf 14832803989)) (node (lf 1144052860663447738) (lf 7231817309306648477710) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 7231889370199221420052) (lf 10134610055)) (node (lf 1319057) (lf 9371720694350722990108) (lf 1319057) (lf 1319057)) (node (lf 499761) (lf 9371873840927309676616) (lf 499761) (lf 499761)) (node (lf 8389369933) (lf 137449758998598) (lf 8389369933) (lf 8389369933))) (node (node (lf 112711552835717) (lf 1135014319756378152) (lf 9224317875248083648534) (lf 112711552835717)) (node (lf 96218878664843) (lf 6862963501421172195358) (lf 96218878664843) (lf 96218878664843)) (node (lf 50033081294923) (lf 765700456466169864) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 7453223270889304653832) (lf 1908841) (lf 1908841))) (node (node (lf 46182978224149) (lf 8043537100045640073232) (lf 7453367401470543560740) (lf 46182978224149)) (node (lf 11879702697) (lf 8043600163634562908200) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 1044923633766301710) (lf 7583965263) (lf 7583965263)) (node (lf 16913170612) (lf 7231871351402665394188) (lf 16913170612) (lf 16913170612))) (node (node (lf 49480036745243) (lf 6715371531134182948888) (lf 945849387618811946) (lf 49480036745243)) (node (lf 1531963) (lf 7822347324439237607470) (lf 1531963) (lf 1531963)) (node (lf 14430134423) (lf 882795697723179044) (lf 14430134423) (lf 14430134423)) (node (lf 14093889002893577273406) (lf 6272640660667535507470) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 110511187370119) (lf 3473761) (lf 9224317874148572020756) (lf 110511187370119)) (node (lf 30239724216359) (lf 7527091322972686172188) (lf 30239724216359) (lf 30239724216359)) (node (lf 1450145) (lf 9372081008709192351820) (lf 1450145) (lf 1450145)) (node (lf 8523604059) (lf 1157562557281550418) (lf 8523604059) (lf 8523604059))) (node (node (lf 42884040736783) (lf 1135017070347386952) (lf 7748380193164053757978) (lf 42884040736783)) (node (lf 11068316686594672459788) (lf 8043591150937750011934) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 44535388921925) (lf 1157503178955145228) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129196200) (lf 8560054936911655288840) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 30238650343447) (lf 9371729694952907980816) (lf 9224317882944665042980) (lf 30238650343447)) (node (lf 1387141674337476628) (lf 8855364989270316662824) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 14027399313) (lf 1157532866306408468) (lf 14027399313) (lf 14027399313)) (node (lf 1693423836756508760) (lf 9224254819355742208012) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 1286173) (lf 7896026202248525037592) (lf 9224317900536851087428) (lf 1286173)) (node (lf 138001528610987) (lf 9372026949020989390894) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885015) (lf 91270270205990) (lf 16711885015) (lf 16711885015)) (node (lf 3482023) (lf 7453367389375915655182) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7379454317793767399556) (lf 3375485) (lf 738672809643114518) (lf 7379454317793767399556)) (node (lf 22542605918217) (lf 8043681221830785957916) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 9298140915524447191126) (lf 117111747289221) (lf 117111747289221)) (node (lf 14966972575) (lf 639585918575034376) (lf 14966972575) (lf 14966972575))) (node (node (lf 7600842271574514024582) (lf 6862873421732043227152) (lf 9224254827052323602458) (lf 7600842271574514024582)) (node (lf 1433647) (lf 7896107270340352737310) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 909815644810723340) (lf 13758980237) (lf 13758980237)) (node (lf 16174915757) (lf 9224317867551502254088) (lf 16174915757) (lf 16174915757))) (node (node (lf 118209782210711) (lf 7600977371862391160848) (lf 9224254833649393369126) (lf 118209782210711)) (node (lf 34638307581975) (lf 9371729710346070769708) (lf 34638307581975) (lf 34638307581975)) (node (lf 46734814781461) (lf 88520752939030) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 6124985643284297842702) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117288054694580748428) (lf 9371909843336049639448) (lf 9224317903835385970762) (lf 8117288054694580748428)) (node (lf 12685107381) (lf 9150566945342316298294) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694811) (lf 93469293461546) (lf 67626072694811) (lf 67626072694811)) (node (lf 3391773) (lf 9224317870850037137422) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 11074084997) (lf 3375425) (lf 738671707447132180) (lf 11074084997)) (node (lf 7010483411371519295630) (lf 6346436651858344083484) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 8855419042361449857082) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675162) (lf 107762944950340) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 41784394874893) (lf 878296495806578716) (lf 9224254824853300346902) (lf 41784394874893)) (node (lf 8560118009301034123428) (lf 9372026939125384740892) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485861384) (lf 17247879201) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105561) (lf 6272586614173472079880) (lf 2105561) (lf 2105561))) (node (node (lf 114908697043081) (lf 6862900443329807499280) (lf 7748380198661611896868) (lf 114908697043081)) (node (lf 855780697969082510) (lf 6862972514117985091624) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 100948774286038799349235726) (lf 1157516373229092878) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145137) (lf 6272586616372495335436) (lf 16175145137) (lf 16175145137))) (node (node (lf 119309428007049) (lf 7822122132363240767512) (lf 882798992835510314) (lf 119309428007049)) (node (lf 8120639529) (lf 7600896323561772761134) (lf 8120639529) (lf 8120639529)) (node (lf 48934106587207) (lf 909815645750247450) (lf 48934106587207) (lf 48934106587207)) (node (lf 1711438235534573660) (lf 8559982882616152113166) (lf 1711438235534573660) (lf 1711438235534573660)))) (node (node (node (lf 1122313) (lf 3375445) (lf 8560054943508725055508) (lf 1122313)) (node (lf 2953117733) (lf 7527055294175667142684) (lf 2953117733) (lf 2953117733)) (node (lf 1564861) (lf 9371927884122838220872) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 1044946175029739594) (lf 14832853197) (lf 14832853197))) (node (node (lf 7527046280383705464964) (lf 927848737299611694) (lf 6272631660065350516762) (lf 7527046280383705464964)) (node (lf 837765199746654346) (lf 9297933719155262193694) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6040436811) (lf 141296371548168) (lf 6040436811) (lf 6040436811)) (node (lf 66527500509225) (lf 9224110701968642834440) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516071190661) (lf 7822194185559232315408) (lf 9224254832549881741348) (lf 99516071190661)) (node (lf 11879686289) (lf 7379535391378320605224) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 1125988427059118094) (lf 5436448785) (lf 5436448785)) (node (lf 16711999703) (lf 8560036924712169029644) (lf 16711999703) (lf 16711999703))) (node (node (lf 120407194837147) (lf 7895963151853741735960) (lf 1125993373519167530) (lf 120407194837147)) (node (lf 67624193450027) (lf 9150512897748741242926) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973401685) (lf 1157536165915082788) (lf 5973401685) (lf 5973401685)) (node (lf 1153061709118423230) (lf 7748380186566983991310) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 110510650499205) (lf 3408241) (lf 6125012669280108625942) (lf 110510650499205)) (node (lf 3624255527) (lf 9297978754052024352796) (lf 3624255527) (lf 3624255527)) (node (lf 1614019) (lf 9150566958536455831630) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 1157562558757945448) (lf 6376054815) (lf 6376054815))) (node (node (lf 113809185431687) (lf 981901280086278228) (lf 7231889373497756303386) (lf 113809185431687)) (node (lf 103915460059301) (lf 7822239229252087496734) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132458639373) (lf 1157507577001721868) (lf 51132458639373) (lf 51132458639373)) (node (lf 1925291) (lf 8560172030501967134728) (lf 1925291) (lf 1925291))) (node (node (lf 29688827412503) (lf 9297978747454954586128) (lf 7231889380094826070054) (lf 29688827412503)) (node (lf 1515701) (lf 7896161319033439420456) (lf 1515701) (lf 1515701)) (node (lf 5839167571) (lf 1044923634168954900) (lf 5839167571) (lf 5839167571)) (node (lf 13872528070709319761976) (lf 76973196492812) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 33537051025421) (lf 8043618169236979400728) (lf 945866977925742662) (lf 33537051025421)) (node (lf 16845856923) (lf 8043618184630142189620) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 945847192018108454) (lf 14564368537) (lf 14564368537)) (node (lf 3375377) (lf 9224254820455253835790) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13624254603) (lf 3473789) (lf 747680006213517334) (lf 13624254603)) (node (lf 57727112224777) (lf 7896125283639350624284) (lf 57727112224777) (lf 57727112224777)) (node (lf 954873085387358340) (lf 9372062999808240975958) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 778321) (lf 639585921259388936) (lf 778321) (lf 778321))) (node (node (lf 44531361898509) (lf 7822104113566684741648) (lf 84669777887258) (lf 44531361898509)) (node (lf 25841409253391) (lf 8043699237328807100446) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738501) (lf 1044923633632083980) (lf 14832738501) (lf 14832738501)) (node (lf 131957100478636) (lf 5682236762817187397644) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 963870386017198214) (lf 8043708236831480463376) (lf 91266847653926) (lf 963870386017198214)) (node (lf 12416639127) (lf 8043681230626878980140) (lf 12416639127) (lf 12416639127)) (node (lf 119311307530437) (lf 945844442500841494) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523833403) (lf 666610817558544398) (lf 8523833403) (lf 8523833403))) (node (node (lf 1302559) (lf 6198817663272125448220) (lf 1044950569653698642) (lf 1302559)) (node (lf 12685058221) (lf 9372080996614564446262) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 945849391041364010) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522845) (lf 6051207677487115059220) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 13221601413) (lf 3506497) (lf 6272640663966070390804) (lf 13221601413)) (node (lf 1318945) (lf 8043537106642709839900) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 9150666026733141884986) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 111061479538758) (lf 1810525) (lf 1810525))) (node (node (lf 112711552835723) (lf 954870333855924252) (lf 82470754631702) (lf 112711552835723)) (node (lf 8560118009301034107016) (lf 6862945487022662680606) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035209) (lf 725157614459142152) (lf 128107132035209) (lf 128107132035209)) (node (lf 9445732885817342951584) (lf 7748326140072920563720) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7674638256168252833928) (lf 7822131135164449013776) (lf 7231889378995314442276) (lf 7674638256168252833928)) (node (lf 3288719405) (lf 8043564134837543878696) (lf 3288719405) (lf 3288719405)) (node (lf 122059751022794) (lf 1157532865903755278) (lf 122059751022794) (lf 122059751022794)) (node (lf 16980582613) (lf 8559982881516640485388) (lf 16980582613) (lf 16980582613))) (node (node (lf 7969822190145161576584) (lf 6420178589958019465240) (lf 1044928579018211370) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 9371783754641110941742) (lf 12416639129) (lf 12416639129)) (node (lf 47834326425623) (lf 1044923634571608090) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711438235534327868) (lf 6272631653468280750094) (lf 1711438235534327868) (lf 1711438235534327868)))) (node (node (node (lf 40134926082057) (lf 3539285) (lf 909808493555925012) (lf 40134926082057)) (node (lf 95119098552453) (lf 8043564128240474112028) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105535) (lf 9372081006510169096264) (lf 2105535) (lf 2105535)) (node (lf 16980353237) (lf 1126010968322555978) (lf 16980353237) (lf 16980353237))) (node (node (lf 1171471) (lf 963877534855512118) (lf 7748371185964799000602) (lf 1171471)) (node (lf 1053944579064422538) (lf 7600842271570151194654) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410282221707) (lf 1157540562082611208) (lf 120410282221707) (lf 120410282221707)) (node (lf 132506789404841) (lf 7453232278088559411208) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117110136348821) (lf 6715398548333900709904) (lf 90167336026148) (lf 117110136348821)) (node (lf 16174686353) (lf 7600959370658021179432) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 1157509776561881108) (lf 14027448525) (lf 14027448525)) (node (lf 17114652855) (lf 765688907164893196) (lf 17114652855) (lf 17114652855))) (node (node (lf 120407194820747) (lf 6715398552731947221016) (lf 107759522070596) (lf 120407194820747)) (node (lf 12685107371) (lf 8855401021365870575662) (lf 12685107371) (lf 12685107371)) (node (lf 5973385289) (lf 90168611422244) (lf 5973385289) (lf 5973385289)) (node (lf 1056889) (lf 7231889366900686536718) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110511187435657) (lf 3506545) (lf 693636813369327638) (lf 110511187435657)) (node (lf 100616656707719) (lf 7600896313666168111132) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 9298239990318203011150) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070935) (lf 5682227753418909384712) (lf 14967070935) (lf 14967070935))) (node (node (lf 113810124955783) (lf 1144046259834699888) (lf 8560054946807259938842) (lf 113810124955783)) (node (lf 12684992683) (lf 7527109338470707314718) (lf 12684992683) (lf 12684992683)) (node (lf 114912724082885) (lf 1157515273583230988) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980517099) (lf 74774173237256) (lf 16980517099) (lf 16980517099))) (node (node (lf 87421443301511) (lf 8043618164838932889616) (lf 8560054953404329705510) (lf 87421443301511)) (node (lf 12148056213) (lf 8855419032465845207080) (lf 12148056213) (lf 12148056213)) (node (lf 120410953392339) (lf 1125988427461771284) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712016057) (lf 9224281840953506480140) (lf 16712016057) (lf 16712016057))) (node (node (lf 85837127663781805736280084) (lf 8043681219631762702360) (lf 1044950569250865222) (lf 85837127663781805736280084)) (node (lf 4094124077) (lf 9372080995515052818484) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 91270270533670) (lf 1794139) (lf 1794139)) (node (lf 3490065) (lf 78072708120590) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11476885643) (lf 3383707) (lf 9224119716864478986262) (lf 11476885643)) (node (lf 101716168335525) (lf 8043708243428550230044) (lf 101716168335525) (lf 101716168335525)) (node (lf 5235081287) (lf 9372081016405773746266) (lf 5235081287) (lf 5235081287)) (node (lf 1056849) (lf 6272559592575707807752) (lf 1056849) (lf 1056849))) (node (node (lf 44531361882121) (lf 6198808649475800924176) (lf 909811794506760218) (lf 44531361882121)) (node (lf 61026049810447) (lf 8855364983772758523934) (lf 61026049810447) (lf 61026049810447)) (node (lf 8117504253868195217548) (lf 1125988426924900364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574767) (lf 7453124193896525578252) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31337759301653) (lf 9298122862643030704144) (lf 909818391576526886) (lf 31337759301653)) (node (lf 12819292311) (lf 9298086849239174463532) (lf 12819292311) (lf 12819292311)) (node (lf 14295916741) (lf 88520753266710) (lf 14295916741) (lf 14295916741)) (node (lf 139105067163867) (lf 675618014128947214) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 52228882915343) (lf 6715326497336932417564) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091037) (lf 9371846811632964010042) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139035) (lf 93469293789226) (lf 138003542139035) (lf 138003542139035)) (node (lf 3490079) (lf 7748308132271480815636) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1597573) (lf 3391789) (lf 6272586620770541846548) (lf 1597573)) (node (lf 86441664369572614550798358) (lf 7822131141761518780444) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228309023) (lf 9298086856935755857978) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356763) (lf 141300398080068) (lf 138003676356763) (lf 138003676356763))) (node (node (lf 24740957921293) (lf 900827137522073616) (lf 765694407407386646) (lf 24740957921293)) (node (lf 128104447402121) (lf 8043744272225569259548) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 88520082333708) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105567) (lf 675614715594063880) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849055752) (lf 7600761199080276983824) (lf 1044919783328120858) (lf 82209907429036952849055752)) (node (lf 105015105904807) (lf 8855419026968287068190) (lf 105015105904807) (lf 105015105904807)) (node (lf 61028197556295) (lf 1157507577135939598) (lf 61028197556295) (lf 61028197556295)) (node (lf 69276682272814) (lf 8559955859918876213260) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 84628054252200188107210760) (lf 5829873772398985314328) (lf 1044926380397887526) (lf 84628054252200188107210760)) (node (lf 12819292327) (lf 9372026947921477763116) (lf 12819292327) (lf 12819292327)) (node (lf 14564368533) (lf 747686059164614682) (lf 14564368533) (lf 14564368533)) (node (lf 140204578660539) (lf 6051225688587089690638) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 9597689991) (lf 3490121) (lf 8560036929110215540756) (lf 9597689991)) (node (lf 1319071) (lf 7895981168451274506268) (lf 1319071) (lf 1319071)) (node (lf 516153) (lf 8043708267617806041160) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 141302814277702) (lf 6241820749) (lf 6241820749))) (node (node (lf 112711552868493) (lf 927848736225869854) (lf 9224281846451064619030) (lf 112711552868493)) (node (lf 3892674603) (lf 8043537107742221467678) (lf 3892674603) (lf 3892674603)) (node (lf 1044953874766045320) (lf 725164211529007112) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1908967) (lf 6272631650169745866760) (lf 1908967) (lf 1908967))) (node (node (lf 46732801187861) (lf 6862945479326081286160) (lf 765702103988781092) (lf 46732801187861)) (node (lf 7583703081) (lf 7379508369780556333096) (lf 7583703081) (lf 7583703081)) (node (lf 122059683872910) (lf 945844441963970574) (lf 122059683872910) (lf 122059683872910)) (node (lf 16913465524) (lf 8560027917512914272268) (lf 16913465524) (lf 16913465524))) (node (node (lf 50031738724379) (lf 8043492068447412797464) (lf 909820590599782442) (lf 50031738724379)) (node (lf 16711622825) (lf 9371846805035894243374) (lf 16711622825) (lf 16711622825)) (node (lf 14564384919) (lf 1157562553523453978) (lf 14564384919) (lf 14564384919)) (node (lf 2072797) (lf 8560027918612425900046) (lf 2072797) (lf 2072797)))) (node (node (node (lf 92918464454791) (lf 3375457) (lf 9224281845351552991252) (lf 92918464454791)) (node (lf 98967322140804) (lf 8043591149838238384156) (lf 98967322140804) (lf 98967322140804)) (node (lf 1515697) (lf 9371927886321861476428) (lf 1515697) (lf 1515697)) (node (lf 1826911) (lf 115457378861138) (lf 1826911) (lf 1826911))) (node (node (lf 25290780835855) (lf 963880284506996808) (lf 7231871359099246788634) (lf 25290780835855)) (node (lf 33538124898317) (lf 9371729702649489375262) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634058123378647646346) (lf 1125988426656464904) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117024664621465800) (lf 765686708141637640) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 954862087250813060) (lf 7895990169053459496976) (lf 9224281854147646013476) (lf 954862087250813060)) (node (lf 1523892) (lf 9371846801737359360040) (lf 1523892) (lf 1523892)) (node (lf 16174948557) (lf 765700457271476244) (lf 16174948557) (lf 16174948557)) (node (lf 139654621479094) (lf 9224137725765430362124) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 981886983952629915) (lf 7379517368183718068248) (lf 9224281871739832057924) (lf 981886983952629915)) (node (lf 12819325099) (lf 9371927869829187059758) (lf 12819325099) (lf 12819325099)) (node (lf 8120901657) (lf 1157518573862993958) (lf 8120901657) (lf 8120901657)) (node (lf 2105585) (lf 765690009360875534) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7379454313395251101828) (lf 3473785) (lf 738672806958759958) (lf 7379454313395251101828)) (node (lf 1035927981531652230) (lf 9297996768450533867548) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5637767237) (lf 9371909876321398472788) (lf 5637767237) (lf 5637767237)) (node (lf 17114587351) (lf 6051171642093026263048) (lf 17114587351) (lf 17114587351))) (node (node (lf 7600842263877932630150) (lf 6346364587667236257808) (lf 7748515301152875118618) (lf 7600842263877932630150)) (node (lf 11611185293) (lf 9297996769550045495326) (lf 11611185293) (lf 11611185293)) (node (lf 112713566560397) (lf 88520081850380) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772262573) (lf 9224281838754483224584) (lf 15772262573) (lf 15772262573))) (node (node (lf 118209782161559) (lf 7822320286348798918672) (lf 7748515307749944885286) (lf 118209782161559)) (node (lf 12148056213) (lf 7527055302971760164908) (lf 12148056213) (lf 12148056213)) (node (lf 1744981) (lf 765700457405693974) (lf 1744981) (lf 1744981)) (node (lf 8523849851) (lf 9224416948942327840780) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506572230797) (lf 7896161310237346398232) (lf 137447141654598) (lf 121506572230797)) (node (lf 4094009373) (lf 9371846809433940754486) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 1157562554328760358) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 9224281842053018107918) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 106661890015364) (lf 3359031) (lf 9224065672569438814228) (lf 106661890015364)) (node (lf 122606218076311) (lf 9150296715071022415900) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341855) (lf 8855401027962940342330) (lf 8523341855) (lf 8523341855)) (node (lf 138003407790235) (lf 1044942876494856260) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 24191134990349) (lf 900827138058944536) (lf 7748515298953851863062) (lf 24191134990349)) (node (lf 128104984289417) (lf 9150566931048665137180) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259986953) (lf 93469293944874) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105565) (lf 9224047651573859532808) (lf 2105565) (lf 2105565))) (node (node (lf 97316511015049) (lf 9371648630159615164432) (lf 7231871364596804927524) (lf 97316511015049)) (node (lf 7010555477762724118670) (lf 9372026940224896368670) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61029271330887) (lf 738678859104550926) (lf 61029271330887) (lf 61029271330887)) (node (lf 111225898279995991730552880) (lf 675616917301673996) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 119307280507017) (lf 6862891440528599253016) (lf 7453367404769078444074) (lf 119307280507017)) (node (lf 3825639449) (lf 7600878309163263246382) (lf 3825639449) (lf 3825639449)) (node (lf 14295802005) (lf 1157532866709061658) (lf 14295802005) (lf 14295802005)) (node (lf 1144052860663316666) (lf 693632412638461966) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 765693305211404308) (lf 11208351879)) (node (lf 1351717) (lf 6715398554930970476572) (lf 1351717) (lf 1351717)) (node (lf 466993) (lf 8855401035659521736776) (lf 466993) (lf 466993)) (node (lf 6241755165) (lf 141304022384710) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552966797) (lf 963877534184423468) (lf 1044917584304865302) (lf 112711552966797)) (node (lf 102815948431499) (lf 7527046288075924013086) (lf 102815948431499) (lf 102815948431499)) (node (lf 49483258363979) (lf 882794046778015752) (lf 49483258363979) (lf 49483258363979)) (node (lf 66528037642313) (lf 7748371176069194350600) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46182978256917) (lf 6420241635954756255760) (lf 7748515306650433257508) (lf 46182978256917)) (node (lf 11879702673) (lf 8855256902879259574312) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 1157552657113350158) (lf 5436465169) (lf 5436465169)) (node (lf 17114800359) (lf 747674508655378444) (lf 17114800359) (lf 17114800359))) (node (node (lf 49481915793435) (lf 6862945483724127797272) (lf 9224317886243199926314) (lf 49481915793435)) (node (lf 33539064422427) (lf 7896134300734210031662) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967038103) (lf 90170758578212) (lf 14967038103) (lf 14967038103)) (node (lf 14093889002892771967038) (lf 7231871352502177021966) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 110512261111943) (lf 3490145) (lf 1044916484793237524) (lf 110512261111943)) (node (lf 29689901285415) (lf 7822239228152575868956) (lf 29689901285415) (lf 29689901285415)) (node (lf 2105521) (lf 7896161339924160348238) (lf 2105521) (lf 2105521)) (node (lf 6376087583) (lf 127554154250344) (lf 6376087583) (lf 6376087583))) (node (node (lf 96216999387275) (lf 954876383787122766) (lf 8560036932408750424090) (lf 96216999387275)) (node (lf 97318390292645) (lf 6863008537417445982238) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 725160913262510092) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621220008) (lf 765686710825992200) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 47830836387863) (lf 7379508356586416799760) (lf 1044925280886259748) (lf 47830836387863)) (node (lf 11363464596172608667668) (lf 9150512894450206359592) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16174948497) (lf 88520618721300) (lf 16174948497) (lf 16174948497)) (node (lf 1693423836756508728) (lf 909804095509413900) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 15944730714125) (lf 9297978751853001097240) (lf 1044942873072304196) (lf 15944730714125)) (node (lf 138001528610971) (lf 9372062977818008420398) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384921) (lf 141298384814118) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 7748515294555805351950) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597722763) (lf 3391869) (lf 9224110709665224228886) (lf 9597722763)) (node (lf 57727112241189) (lf 9371846795140289593372) (lf 57727112241189) (lf 57727112241189)) (node (lf 954875284611965122) (lf 9371927891819419615318) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17114587295) (lf 7453124191697502322696) (lf 17114587295) (lf 17114587295))) (node (node (lf 1187857) (lf 7379382255796850196496) (lf 909811792090808346) (lf 1187857)) (node (lf 26941189349415) (lf 8043681222930297585694) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432133) (lf 1157536164304470028) (lf 14027432133) (lf 14027432133)) (node (lf 16980222125) (lf 1044909887723470856) (lf 16980222125) (lf 16980222125))) (node (node (lf 819742003801809030) (lf 7896125277042280857616) (lf 909818389160575014) (lf 819742003801809030)) (node (lf 11437260579666835849238) (lf 9297978762848117375020) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 51132995510293) (lf 141297311072278) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 6272559595874242691086) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939732) (lf 9371927857734559154200) (lf 1044946171607187530) (lf 8117414157133615939732)) (node (lf 12685107373) (lf 9150666024534118629430) (lf 12685107373) (lf 12685107373)) (node (lf 67626072629275) (lf 141298653249578) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440925) (lf 1044913186258354190) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 13221568645) (lf 3408193) (lf 7453223277486374420500) (lf 13221568645)) (node (lf 8191210140627843104918) (lf 6862945485923151052828) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 9150566947541339553850) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029609626) (lf 141300398407748) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 95117487743115) (lf 878304192388087836) (lf 909809593067552790) (lf 95117487743115)) (node (lf 8560081976655523119240) (lf 9372080982320913285148) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035269) (lf 137449759055994) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 7231817306008113594376) (lf 1777825) (lf 1777825))) (node (node (lf 114910844559497) (lf 7379409277394614468624) (lf 8560036937906308562980) (lf 114910844559497)) (node (lf 855780697969049742) (lf 7379481348182792060968) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100949364644900102929465358) (lf 765700456868823054) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16174948529) (lf 7231817308207136849932) (lf 16174948529) (lf 16174948529))) (node (node (lf 6789122479188201341064) (lf 7895909108658213191704) (lf 9224254835848416624682) (lf 6789122479188201341064)) (node (lf 8120639513) (lf 8043618181331607306286) (lf 8120639513) (lf 8120639513)) (node (lf 48934106587159) (lf 1157536165243994138) (lf 48934106587159) (lf 48934106587159)) (node (lf 1711438235534573628) (lf 693632415322816526) (lf 1711438235534573628) (lf 1711438235534573628)))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 765693307895758868) (lf 22541666230281)) (node (lf 3489988645) (lf 7600842270470639566876) (lf 3489988645) (lf 3489988645)) (node (lf 1564857) (lf 9298239987019668127816) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 1157552661139882058) (lf 16980353243) (lf 16980353243))) (node (node (lf 7527046286980976582794) (lf 963877534318641198) (lf 7231862351899992031258) (lf 7527046286980976582794)) (node (lf 1053944579064430763) (lf 6715398556030482104350) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410416455883) (lf 909815644542287880) (lf 120410416455883) (lf 120410416455883)) (node (lf 61579698176040) (lf 6272640657369000624136) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 117110136316053) (lf 7895981161854204739600) (lf 909817289648947236) (lf 117110136316053)) (node (lf 16174686381) (lf 8043618178033072422952) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 1157562552718147598) (lf 7583965257) (lf 7583965257)) (node (lf 16711999671) (lf 747674511339733004) (lf 16711999671) (lf 16711999671))) (node (node (lf 102814874558603) (lf 8043537104443686584344) (lf 909834881834991684) (lf 102814874558603)) (node (lf 67624193450011) (lf 9298086850338686091310) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401673) (lf 1044925284308811812) (lf 5973401673) (lf 5973401673)) (node (lf 2105473) (lf 8560036925811680657422) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92919001325701) (lf 3441009) (lf 7231817313704694988822) (lf 92919001325701)) (node (lf 100617059377319) (lf 9371765730346996776988) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 9298140911126400680014) (lf 1663171) (lf 1663171)) (node (lf 8523604047) (lf 137449758998638) (lf 8523604047) (lf 8523604047))) (node (node (lf 113810124972175) (lf 1135024766928781398) (lf 765696603746287642) (lf 113810124972175)) (node (lf 95119232770189) (lf 8043600158137004769310) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 725164211797442572) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250187) (lf 882780301137838088) (lf 16846250187) (lf 16846250187))) (node (node (lf 47281013456919) (lf 9371765723749927010320) (lf 765703200816054310) (lf 47281013456919)) (node (lf 12685058213) (lf 9371900844932887904296) (lf 12685058213) (lf 12685058213)) (node (lf 6107603027) (lf 1157552657516003348) (lf 6107603027) (lf 6107603027)) (node (lf 2040041) (lf 1125976880844423180) (lf 2040041) (lf 2040041))) (node (node (lf 51129237069837) (lf 8855274908481676066840) (lf 1044946171204288582) (lf 51129237069837)) (node (lf 138001260044443) (lf 9371864822732938641460) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711885001) (lf 1157540564095877158) (lf 16711885001) (lf 16711885001)) (node (lf 3408145) (lf 909805195021041678) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10403045515) (lf 3506557) (lf 7453232285785140805654) (lf 10403045515)) (node (lf 89464347826477860678582280) (lf 8043699236229295472668) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 954875284410613892) (lf 9372081014206750490710) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 761945) (lf 9224011622776840503304) (lf 761945) (lf 761945))) (node (node (lf 26939175854089) (lf 7895891089861657165840) (lf 1125984577425817626) (lf 26939175854089)) (node (lf 61026049810471) (lf 7822347315643144585246) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 1157552656979132428) (lf 121509793800333) (lf 121509793800333)) (node (lf 138554170245292) (lf 6051171644292049518604) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 963870386419851398) (lf 9371873810140984098832) (lf 1125991174495584294) (lf 963870386419851398)) (node (lf 1515703) (lf 7600977387255553949740) (lf 1515703) (lf 1515703)) (node (lf 14564368595) (lf 945838393777602582) (lf 14564368595) (lf 14564368595)) (node (lf 69827243499579) (lf 6051207674188580175886) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 17044242358287) (lf 6346391615862070296604) (lf 9224416987425234813010) (lf 17044242358287)) (node (lf 12685058205) (lf 8043681238323460374586) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 1157540564364312618) (lf 138003542139091) (lf 138003542139091)) (node (lf 3359007) (lf 6124994653782087483412) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 11074183301) (lf 3522881) (lf 7231871355800711905300) (lf 11074183301)) (node (lf 270367) (lf 6420241642551826022428) (lf 270367) (lf 270367)) (node (lf 12819226783) (lf 9372026955618059157562) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 141300800766022) (lf 6241869909) (lf 6241869909))) (node (node (lf 86321394720901) (lf 963877533110681628) (lf 1125982378402562070) (lf 86321394720901)) (node (lf 1400875) (lf 7379454321087469649950) (lf 1400875) (lf 1400875)) (node (lf 1044953874766045380) (lf 1157503178686709768) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1925351) (lf 8559982879317617229832) (lf 1925351) (lf 1925351))) (node (node (lf 1220629) (lf 7895918111459421437968) (lf 765702101304426532) (lf 1220629)) (node (lf 3288719377) (lf 8855220874082240544808) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378728590) (lf 88520216068110) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16980582581) (lf 693631315811188748) (lf 16980582581) (lf 16980582581))) (node (node (lf 7969822190145161560200) (lf 6862900447727854010392) (lf 93465870909482) (lf 7969822190145161560200)) (node (lf 16711622839) (lf 7600959373956556062766) (lf 16711622839) (lf 16711622839)) (node (lf 12617996333166656897046) (lf 1157552657918656538) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2072827) (lf 7231862345302922264590) (lf 2072827) (lf 2072827)))) (node (node (node (lf 39584029343753) (lf 3359063) (lf 945837291111759892) (lf 39584029343753)) (node (lf 99517145063557) (lf 8855220867485170778140) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548473) (lf 8043708269816829296716) (lf 1548473) (lf 1548473)) (node (lf 14832803997) (lf 1157562556744679498) (lf 14832803997) (lf 14832803997))) (node (node (lf 25840603766799) (lf 1144021519950659638) (lf 8560027925209495666714) (lf 25840603766799)) (node (lf 1417261) (lf 7822203200455068467230) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 1044923633363648520) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835915977) (lf 7748380183268449107976) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117110136283269) (lf 7379481334988652527632) (lf 1125990074983956516) (lf 117110136283269)) (node (lf 8855234388183685070992) (lf 7896107275837910876200) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448521) (lf 738678859507204116) (lf 14027448521) (lf 14027448521)) (node (lf 17114521783) (lf 7453250294686092181516) (lf 17114521783) (lf 17114521783))) (node (node (lf 120409073901723) (lf 7379481339386699038744) (lf 1126007667170000964) (lf 120409073901723)) (node (lf 12685107355) (lf 9150548926545760272430) (lf 12685107355) (lf 12685107355)) (node (lf 8120901717) (lf 141298250924068) (lf 8120901717) (lf 8120901717)) (node (lf 1056881) (lf 765690006676520974) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110512261177481) (lf 3375481) (lf 9224065673668950442006) (lf 110512261177481)) (node (lf 819750800968704134) (lf 7822257242551085383708) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 46184589230149) (lf 9372026966613175435342) (lf 46184589230149) (lf 46184589230149)) (node (lf 14967070927) (lf 6051162634893771505672) (lf 14967070927) (lf 14967070927))) (node (node (lf 113811198697607) (lf 1144052856904466556) (lf 765696606430642202) (lf 113811198697607)) (node (lf 11611234445) (lf 7822257243650597011486) (lf 11611234445) (lf 11611234445)) (node (lf 14027432139) (lf 747686058225090572) (lf 14027432139) (lf 14027432139)) (node (lf 16175161549) (lf 1125974681821167624) (lf 16175161549) (lf 16175161549))) (node (node (lf 100615985504407) (lf 9297996761853464100880) (lf 765703203500408870) (lf 100615985504407)) (node (lf 1482917) (lf 9298239969427482083368) (lf 1482917) (lf 1482917)) (node (lf 981902380739748034) (lf 725164212468531222) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16711884985) (lf 8560235083095773691916) (lf 16711884985) (lf 16711884985))) (node (node (lf 85837127663781805736280076) (lf 9298059816646293913624) (lf 115456103563334) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 8043618185729653817398) (lf 4094124061) (lf 4094124061)) (node (lf 51133398278219) (lf 141298385141798) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522833) (lf 1125977980356050958) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13624369291) (lf 3473791) (lf 765694404723032086) (lf 13624369291)) (node (lf 92919941079177) (lf 9298086840443081441308) (lf 92919941079177) (lf 92919941079177)) (node (lf 5771952199) (lf 9298276037806919712880) (lf 5771952199) (lf 5771952199)) (node (lf 106390194915959185433296928) (lf 7748299118475156291592) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 44533509398537) (lf 6346382602065745772560) (lf 9224281848650087874586) (lf 44533509398537)) (node (lf 34637770711055) (lf 9371873817837565493278) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 1157562552583929868) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 8559928838321111941132) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 48929945346069) (lf 9298140877041540218896) (lf 9224281855247157641254) (lf 48929945346069)) (node (lf 1564855) (lf 9371873825534146887724) (lf 1564855) (lf 1564855)) (node (lf 117112149942421) (lf 141297311399958) (lf 117112149942421) (lf 117112149942421)) (node (lf 139105067163835) (lf 7453160223793056235534) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 52231030431771) (lf 6862900449926877265948) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341815) (lf 8043699252721969889338) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066955) (lf 141298653577258) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522847) (lf 8559964871516177481748) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1138823) (lf 3506477) (lf 693635711173345300) (lf 1138823)) (node (lf 86441664369572614550798350) (lf 7895918118056491204636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341879) (lf 9371873833230728282170) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855819) (lf 909834887673495620) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 42333143965709) (lf 963877532305375248) (lf 9224137731262988501014) (lf 42333143965709)) (node (lf 128104984289445) (lf 9298122869240100470812) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259987013) (lf 88520216551438) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826977) (lf 7748308125674411048968) (lf 1826977) (lf 1826977))) (node (node (lf 79724190736521) (lf 7822122127965194256400) (lf 9224416956638909235226) (lf 79724190736521)) (node (lf 96218744414351) (lf 9150566932148176764958) (lf 96218744414351) (lf 96218744414351)) (node (lf 43435743043599) (lf 725164211931660302) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 666609718046916620) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107194376) (lf 6198808653873847435288) (lf 9224416963235979001894) (lf 84628054252200188107194376)) (node (lf 12282290327) (lf 9372080991117006307372) (lf 12282290327) (lf 12282290327)) (node (lf 14832804037) (lf 765700457674129434) (lf 14832804037) (lf 14832804037)) (node (lf 138004481663163) (lf 6125012664882062114830) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 10134560903) (lf 3539273) (lf 747678909386244116) (lf 10134560903)) (node (lf 1319069) (lf 8043555121041219354652) (lf 1319069) (lf 1319069)) (node (lf 516145) (lf 8855365006862502707272) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 10805428294) (lf 8389369941) (lf 8389369941))) (node (node (lf 95118293049477) (lf 981891931754414110) (lf 8560235088593331830806) (lf 95118293049477)) (node (lf 3892690987) (lf 8855193846986918133790) (lf 3892690987) (lf 3892690987)) (node (lf 8560262142083443753096) (lf 738678858701897736) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257831) (lf 7231862342004387381256) (lf 15638257831) (lf 15638257831))) (node (node (lf 28589181566997) (lf 7379454313390888255504) (lf 9224137738959569895460) (lf 28589181566997)) (node (lf 7583703057) (lf 7379517376979811090472) (lf 7583703057) (lf 7583703057)) (node (lf 5436465229) (lf 945833995731091470) (lf 5436465229) (lf 5436465229)) (node (lf 138555109834932) (lf 738667312084975628) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 50031738740763) (lf 9297870665461944008728) (lf 9224281857446180896810) (lf 50031738740763)) (node (lf 16711622809) (lf 8855355985369596788782) (lf 16711622809) (lf 16711622809)) (node (lf 14967038163) (lf 747687708901818404) (lf 14967038163) (lf 14967038163)) (node (lf 2072765) (lf 738668411596603406) (lf 2072765) (lf 2072765)))) (node (node (node (lf 110510650499207) (lf 3408225) (lf 8560235087493820203028) (lf 110510650499207)) (node (lf 98967590576260) (lf 6863008536317934354460) (lf 98967590576260) (lf 98967590576260)) (node (lf 1515681) (lf 9372026965513663807564) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 141301337931858) (lf 6376087639) (lf 6376087639))) (node (node (lf 42882966880271) (lf 981894683016511560) (lf 747682205236772890) (lf 42882966880271)) (node (lf 90671650296583557193433100) (lf 6862999530218191224862) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8634058124478159274122) (lf 1157562552315494408) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465768) (lf 7453250292487068925960) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 954862087519248516) (lf 8043564121643404345360) (lf 8560235096289913225252) (lf 954862087519248516)) (node (lf 1523894) (lf 9371864816135868874792) (lf 1523894) (lf 1523894)) (node (lf 14027432081) (lf 1157518572655034388) (lf 14027432081) (lf 14027432081)) (node (lf 136354878636214) (lf 8560172032700990390284) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 981886983818403978) (lf 7600878297068635340824) (lf 8560235113882099269700) (lf 981886983818403978)) (node (lf 12819325083) (lf 9150666020136072118318) (lf 12819325083) (lf 12819325083)) (node (lf 14564384981) (lf 882796797234806822) (lf 14564384981) (lf 14564384981)) (node (lf 3416479) (lf 9224137726864941989902) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7379454317793297612932) (lf 3506553) (lf 7453223278585886048278) (lf 7379454317793297612932)) (node (lf 1384489) (lf 9371783744745506291740) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 9372026969911710318676) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 6124958618387998687240) (lf 14967038111) (lf 14967038111))) (node (node (lf 7600842271574581174410) (lf 6420151563962208682000) (lf 8560172040397571784730) (lf 7600842271574581174410)) (node (lf 12684992653) (lf 9371783745845017919518) (lf 12684992653) (lf 12684992653)) (node (lf 14832738507) (lf 76974471561228) (lf 14832738507) (lf 14832738507)) (node (lf 16980517069) (lf 8560235080896750436360) (lf 16980517069) (lf 16980517069))) (node (node (lf 100615985488007) (lf 7896107262643771342864) (lf 8560172046994641551398) (lf 100615985488007)) (node (lf 1499191) (lf 7600842279266732589100) (lf 1499191) (lf 1499191)) (node (lf 48933972369429) (lf 1157518572789252118) (lf 48933972369429) (lf 48933972369429)) (node (lf 69827377979483) (lf 1125976880844750860) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 103914386137229) (lf 8043735262827291246616) (lf 8560235117180634153034) (lf 103914386137229)) (node (lf 8389107757) (lf 9371900852629469298742) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694859) (lf 882798996258062378) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522841) (lf 8560235084195285319694) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 9463472261) (lf 3522871) (lf 6125057704176870785044) (lf 9463472261)) (node (lf 105014032031887) (lf 9297870667660967264284) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325111) (lf 9298122885732774887482) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 1044942874347372612) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 41783321034765) (lf 981891931351760920) (lf 8560172038198548529174) (lf 41783321034765)) (node (lf 128105521160329) (lf 9298140883638609985564) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 10805583942) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810593) (lf 6051225685288554807304) (lf 1810593) (lf 1810593))) (node (node (lf 114908697059465) (lf 6198817656675055681552) (lf 747687702794911780) (lf 114908697059465)) (node (lf 855780697969082534) (lf 9372080983420424912926) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 61028197523471) (lf 738668412871671822) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577380161131920359472) (lf 6051225687487578062860) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 101715094446217) (lf 7379400274593406222360) (lf 7748515309948968140842) (lf 101715094446217)) (node (lf 8120639541) (lf 7822239238048180518958) (lf 8120639541) (lf 8120639541)) (node (lf 8117540287063797563540) (lf 88521021374490) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135045110511911098) (lf 7453178238191565750286) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 7453250299084138692628) (lf 11208417415)) (node (lf 29140078370853) (lf 6862972507520915324956) (lf 29140078370853) (lf 29140078370853)) (node (lf 1056825) (lf 9298122893429356281928) (lf 1056825) (lf 1056825)) (node (lf 8389369885) (lf 945866983227408458) (lf 8389369885) (lf 8389369885))) (node (node (lf 6346382602072256233604) (lf 1135014320024813612) (lf 1125982378402889750) (lf 6346382602072256233604)) (node (lf 102816082649227) (lf 7600833264370896437278) (lf 102816082649227) (lf 102816082649227)) (node (lf 5235114059) (lf 1157532865501102088) (lf 5235114059) (lf 5235114059)) (node (lf 66528037642281) (lf 8560027915313891016712) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 99516339658901) (lf 7379472327789397770256) (lf 8560172045895129923620) (lf 99516339658901)) (node (lf 16174686383) (lf 9150404808059149271080) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 88520216395790) (lf 5436448841) (lf 5436448841)) (node (lf 17114800343) (lf 7453232280287582666764) (lf 17114800343) (lf 17114800343))) (node (node (lf 49481915809819) (lf 7379454317788934766616) (lf 1044928579421143082) (lf 49481915809819)) (node (lf 67624059232299) (lf 8043708253324154880046) (lf 67624059232299) (lf 67624059232299)) (node (lf 999917878962176150) (lf 141298250596388) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 17114816735) (lf 747675608167006222) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 84122371432581) (lf 3514795) (lf 1125981278891261972) (lf 84122371432581)) (node (lf 3087335463) (lf 7896026204447548293148) (lf 3087335463) (lf 3087335463)) (node (lf 2105505) (lf 8043744299713359953998) (lf 2105505) (lf 2105505)) (node (lf 6376054863) (lf 141302814326888) (lf 6376054863) (lf 6376054863))) (node (node (lf 87420906365063) (lf 981897981551394894) (lf 747682207921127450) (lf 87420906365063)) (node (lf 97318390292621) (lf 7379517371482252951582) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458688525) (lf 1157506477490077708) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056427) (lf 9224137723566407106568) (lf 2056427) (lf 2056427))) (node (node (lf 47832447000599) (lf 7379517363785671557136) (lf 9224416962136467374116) (lf 47832447000599)) (node (lf 12416622757) (lf 9298086847040151207976) (lf 12416622757) (lf 12416622757)) (node (lf 1728595) (lf 909815645347594260) (lf 1728595) (lf 1728595)) (node (lf 1693423836756377656) (lf 945832893065248780) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 33537051025429) (lf 9371765728147973521432) (lf 9224416979728653418564) (lf 33537051025429)) (node (lf 12550758555) (lf 9372080992216517935150) (lf 12550758555) (lf 12550758555)) (node (lf 14564368585) (lf 909818394999078950) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 8560172033800502018062) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10403029131) (lf 3416479) (lf 6272640665065582018582) (lf 10403029131)) (node (lf 57727112241161) (lf 7600977378459460927516) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 9150666042126304673878) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778333) (lf 7748272096877392019464) (lf 778333) (lf 778333))) (node (node (lf 9346855575561) (lf 7526956208386795044880) (lf 945840589646643226) (lf 9346855575561)) (node (lf 61026184060971) (lf 9371846796239801221150) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912724033677) (lf 945844441829752844) (lf 114912724033677) (lf 114912724033677)) (node (lf 138554573144268) (lf 9224416946743304585224) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 963857191877664902) (lf 9371864802941729341456) (lf 945847186716409894) (lf 963857191877664902)) (node (lf 1396149973036613654) (lf 8043618180232095678508) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 12544200349672429731860) (lf 909815645481811990) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 68727731871803) (lf 666610814874189838) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8117414157133615939724) (lf 9372026936926361485336) (lf 9224416983027188301898) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 9372026953419035902006) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961290) (lf 909820594022334506) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3473693) (lf 9224416950041839468558) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 10000375941) (lf 3440961) (lf 8560027921910960783380) (lf 10000375941)) (node (lf 8191210140627843104910) (lf 7379454319987958022172) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819292335) (lf 9298140900131284402234) (lf 12819292335) (lf 12819292335)) (node (lf 9224362949183415074970) (lf 1126007669787672644) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 112709673787531) (lf 900827138327379996) (lf 945838390623387670) (lf 112709673787531)) (node (lf 8560118005452542083208) (lf 6420223629252828135454) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906181) (lf 725156514947497992) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105553) (lf 693629114103578632) (lf 2105553) (lf 2105553))) (node (node (lf 7674638256168252850316) (lf 7526983229984559317008) (lf 747687705479266340) (lf 7674638256168252850316)) (node (lf 855780147877691534) (lf 7600842277067709333544) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858300559) (lf 1157518572252381198) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011328954544) (lf 693631313126834188) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 7969714099905612644488) (lf 8043483061248158040088) (lf 909820588183830570) (lf 7969714099905612644488)) (node (lf 12416639157) (lf 8855274920576303972398) (lf 12416639157) (lf 12416639157)) (node (lf 48934106488855) (lf 945844442769276954) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020102025499227422780) (lf 9224065669270903930894) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 9224137730163476873236) (lf 40133852274697)) (node (lf 3490021413) (lf 7822203199355556839452) (lf 3490021413) (lf 3490021413)) (node (lf 1564849) (lf 9372026963314640552008) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 111061479833674) (lf 14832853149) (lf 14832853149))) (node (node (lf 7527046286980775231620) (lf 981891932828155950) (lf 738675005982015514) (lf 7527046286980775231620)) (node (lf 1053937981860438154) (lf 6862972508620426952734) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 113813212455051) (lf 1157536164036034568) (lf 113813212455051) (lf 113813212455051)) (node (lf 136905372803303) (lf 7231871349203642138632) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 99516339626117) (lf 8043555114444149587984) (lf 945846087204782116) (lf 99516339626117)) (node (lf 11879653521) (lf 8855274917277769089064) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 725162013311025172) (lf 5436416017) (lf 5436416017)) (node (lf 16711868599) (lf 9224119711366920847372) (lf 16711868599) (lf 16711868599))) (node (node (lf 120409073885339) (lf 7527046284777389129752) (lf 945863679390826564) (lf 120409073885339)) (node (lf 67623924883483) (lf 9371873826633658515502) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901719) (lf 1157552658589745188) (lf 8120901719) (lf 8120901719)) (node (lf 1056895) (lf 747675610851360782) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110511187370117) (lf 3457393) (lf 693636810684973078) (lf 110511187370117)) (node (lf 96218610196615) (lf 7379535384781250838556) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 9371927887421373104206) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 141304022384750) (lf 6375989279) (lf 6375989279))) (node (node (lf 113811198713999) (lf 1144034165206794330) (lf 7453250302382673575962) (lf 113811198713999)) (node (lf 11611234469) (lf 9297978755151535980574) (lf 11611234469) (lf 11611234469)) (node (lf 12249052440094493458444) (lf 1157509776025010188) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846250155) (lf 9224254817156718952456) (lf 16846250155) (lf 16846250155))) (node (node (lf 47282624069655) (lf 7379535378184181071888) (lf 7453250308979743342630) (lf 47282624069655)) (node (lf 12685058197) (lf 8855401018067335692328) (lf 12685058197) (lf 12685058197)) (node (lf 6107619411) (lf 88520619048980) (lf 6107619411) (lf 6107619411)) (node (lf 2040025) (lf 8560199054298754662412) (lf 2040025) (lf 2040025))) (node (node (lf 51129237020685) (lf 7822320290746845429784) (lf 111058056986694) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 9371927873127721943092) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564270233) (lf 1044926383820439590) (lf 14564270233) (lf 14564270233)) (node (lf 3440913) (lf 945833992576876558) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11476787339) (lf 3539325) (lf 7748380190965030502422) (lf 11476787339)) (node (lf 89464347826477860678565896) (lf 9371864809538799108124) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 47834058006599) (lf 9150666044325327929434) (lf 47834058006599) (lf 47834058006599)) (node (lf 761937) (lf 6051198663690790535176) (lf 761937) (lf 761937))) (node (node (lf 44531361898505) (lf 8043465042451602014224) (lf 7748542322750639390746) (lf 44531361898505)) (node (lf 34637770743823) (lf 7896134291938117009438) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758931085) (lf 88520082178060) (lf 13758931085) (lf 13758931085)) (node (lf 138554572898476) (lf 6124958620587021942796) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 1253401) (lf 8043735258429244735504) (lf 7748542329347709157414) (lf 1253401)) (node (lf 12416639143) (lf 8043708252224643252268) (lf 12416639143) (lf 12416639143)) (node (lf 121510330785989) (lf 1044923634303172630) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255135803) (lf 6124994650483552600078) (lf 8255135803) (lf 8255135803))) (node (node (lf 34636696870935) (lf 6420178592157042720796) (lf 1126015363751723090) (lf 34636696870935)) (node (lf 16980091061) (lf 8855337977568157040698) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 1044928582843695146) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408159) (lf 675621312663830548) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 13221666949) (lf 3547567) (lf 747678906701889556) (lf 13221666949)) (node (lf 270365) (lf 6862963500321660567580) (lf 270365) (lf 270365)) (node (lf 17114325167) (lf 9372062984415078187066) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 115459526115398) (lf 6241869901) (lf 6241869901))) (node (node (lf 95117487743109) (lf 981891931620196380) (lf 7748542320551616135190) (lf 95117487743109)) (node (lf 32438747504683) (lf 7600815249972386922526) (lf 32438747504683) (lf 32438747504683)) (node (lf 972891882211803272) (lf 725160912994074632) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1892547) (lf 693629116787933192) (lf 1892547) (lf 1892547))) (node (node (lf 29139004497941) (lf 8043492064049366286352) (lf 7453250307880231714852) (lf 29139004497941)) (node (lf 7583703087) (lf 9150368779262130241576) (lf 7583703087) (lf 7583703087)) (node (lf 114363102478478) (lf 141296774201358) (lf 114363102478478) (lf 114363102478478)) (node (lf 16711852213) (lf 6125057699778824273932) (lf 16711852213) (lf 16711852213))) (node (node (lf 1269787) (lf 7379409281792660979736) (lf 1125993373518839850) (lf 1269787)) (node (lf 12416622761) (lf 7896107279136445759534) (lf 12416622761) (lf 12416622761)) (node (lf 12617996333166656798742) (lf 88521021702170) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 16980599005) (lf 738668408912248846) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 39585103085577) (lf 3424599) (lf 1044916484390305812) (lf 39585103085577)) (node (lf 99517413499013) (lf 9297942725255005323292) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548465) (lf 9298086866831360507980) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 1044950573076250706) (lf 16980353229) (lf 16980353229))) (node (node (lf 43432789811215) (lf 981891933633462330) (lf 738675008666370074) (lf 43432789811215)) (node (lf 26941055131661) (lf 7895990176750040891422) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478226456770) (lf 1157552656710696968) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 128108608430249) (lf 8560036922513145774088) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 810733705035423876) (lf 7527055287578597376016) (lf 7748542328248197529636) (lf 810733705035423876)) (node (lf 12550856885) (lf 8043681228427855724584) (lf 12550856885) (lf 12550856885)) (node (lf 16174948559) (lf 1157515274120101908) (lf 16174948559) (lf 16174948559)) (node (lf 15503909047) (lf 7748398199865981878284) (lf 15503909047) (lf 15503909047))) (node (node (lf 120409073868939) (lf 7600842268271616311320) (lf 7748542345840383574084) (lf 120409073868939)) (node (lf 16845873339) (lf 9371909855430677545006) (lf 16845873339) (lf 16845873339)) (node (lf 5973385241) (lf 1125990077601628196) (lf 5973385241) (lf 5973385241)) (node (lf 2105599) (lf 7453250295785603809294) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110512261243017) (lf 3408249) (lf 6125057705276382412822) (lf 110512261243017)) (node (lf 1035927981531660455) (lf 8043618171436002656284) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 46184589230149) (lf 9372062995410194464846) (lf 46184589230149) (lf 46184589230149)) (node (lf 17114587355) (lf 8559919828922833928200) (lf 17114587355) (lf 17114587355))) (node (node (lf 113811198828687) (lf 5756068777307456864272) (lf 9224137733462011756570) (lf 113811198828687)) (node (lf 11879686309) (lf 8043618172535514284062) (lf 11879686309) (lf 11879686309)) (node (lf 114912724082829) (lf 765700456734605324) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175161517) (lf 7748542312855034740744) (lf 16175161517) (lf 16175161517))) (node (node (lf 118208171548823) (lf 9371783738148436525072) (lf 9224137740059081523238) (lf 118208171548823)) (node (lf 1482901) (lf 9372026945722454507560) (lf 1482901) (lf 1482901)) (node (lf 117661972979906) (lf 738678859641421846) (lf 117661972979906) (lf 117661972979906)) (node (lf 16712016057) (lf 945832894944395276) (lf 16712016057) (lf 16712016057))) (node (node (lf 85837127663781805736230924) (lf 9371864807339775852568) (lf 1126015363751493702) (lf 85837127663781805736230924)) (node (lf 8389107771) (lf 7896107283534492270646) (lf 8389107771) (lf 8389107771)) (node (lf 51133398212635) (lf 1125991174495322145) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375385) (lf 7748542316153569624078) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13624500363) (lf 3506559) (lf 7453250300183650320406) (lf 13624500363)) (node (lf 128104447402149) (lf 9371873816738053865500) (lf 128104447402149) (lf 128104447402149)) (node (lf 5772001351) (lf 9372063014101892137072) (lf 5772001351) (lf 5772001351)) (node (lf 1827037) (lf 8559955857719852957704) (lf 1827037) (lf 1827037))) (node (node (lf 82208726765350394861289480) (lf 6420169578360718196752) (lf 8560235090792355086362) (lf 82208726765350394861289480)) (node (lf 61026049777679) (lf 8043735266125826129950) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523139655) (lf 725160913396727822) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826438094895) (lf 639588120282644492) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 31337759301641) (lf 9371927853336512643088) (lf 8560235097389424853030) (lf 31337759301641)) (node (lf 12282290327) (lf 7896161321232462676012) (lf 12282290327) (lf 12282290327)) (node (lf 14295916693) (lf 1125988427595989014) (lf 14295916693) (lf 14295916693)) (node (lf 139105067032763) (lf 7748308128972945932302) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696838159) (lf 7379409283991684235292) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341807) (lf 9371864826031473524794) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356819) (lf 1125993376136511530) (lf 138003676356819) (lf 138003676356819)) (node (lf 3424553) (lf 675621315348185108) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p39324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3a45ec7c10f7e2fcc3da8131025e2f9c5e8862707c61e6a400c395071e273c0978bd0815b1f143e093110dde1bc43df868d089e110c4008a55015a07c2400d3190f7e1f0c5f887c517de1f045f987b50d26113c224862f07d21e6c3ff886d085a0e4c1ca87c71662273c429819d0e1e017c29a8be48fff0fa431787530f36217c22ec86f10d909de3e287c126221bbc37893190f7e1f0c5f88bef17e61ed4346844f088636dc5988393064a117408e82770ea6217c43087c70f9221b442a870f0cee14e43cd895507d20294989427784ee08b422e811d0f8a1f0498886ef0de21efc3e18bf1117a1a5c349844f089216f42e085c517ce2f944e78467033a4c1402b800d093a026c1a382ad261509de22e811d0f7e1f145f78db716620c943e18bf107264c643da8693089e112440087530cf2171438789cf10aa06743e480330ffe09da919c697089e113498d445d8f6a1f043df8bf30f862fc498c854f1b6e2cc41c9923308b920063df87c517de0c943e18bf107261f0498886ef0de24c643da8697089e113443088650f921f2c42a88010e1e09dc29c803312aa4c6e052811aa46716f431387530ade20d442f445d9b6e1f143e093110dde4c643df8be708ba15fc6aa445d8f7e2f9c3e184c90f8a1b34240846708b9352e1a4872488bb11749198d4a9b6f1f143e093110de20af498c87bf117a1f0c13387250d460d2411c86a5046236da98cd3110f7e1f0c5f887c517de1f0434b86930d561ab45f286ef0e464c5e233849ca62b218c43847e78f9e1f9a989c1f114a94c463e1869d0f7e1d0a987c6d10d3a1f143e187c10d2e1b1c362823925b21bda986c1a50ede3692985c7c30f821f1434b868d089a110c17486f10dee1a7436886c509f64c262338722a60f1f143e086970d1a008437886f70da213ea982c693089e11240cc802703394c0e1e98346a60338b42828e56a5ff01d40e452fd87a6070297dc6970d26006c00784a6a5f305e4020522588ae489297bc07500194bd638c8e46a5e71f143e086d30ddd4bc63df86690d3506e620981b9042d4bbe1988239052128a697783df07b628a2977ca1f07ce2992976c7bb0b6e191c33e52dd8a864b72975c6850a454ba621d8685042d4b9e0da800ca5cb01bc05952e38cfa1eac9598844a5c3089c1f7840f08a14b7e06080bf13354b76233849e95d3114c29e865d25aa2ba434d84b50b9e11d2671cce119c6114296dc6850d0e114296cc4670c7213ea96bc6bf0d454b56318863308e934fe69f8d3d08a14b4e4d080bd137d4b46179824ca59f205421852cd8822105c1a352cb82a2271a574c53d0a392ae657480c1017e2ae2574cae9017a2e72964c29105361a9c13252c788a611ca95ac7ab256a10c2962c23905354b0e03780aea5831f3c42852bf8ea24af63e48860a57719f43f5886f108d4ae64378804a56f089c32080ad03dd20d64378834909b1f34426867c859718ac16584d9100e20b6427882ca56b204c959c87b10f14ac625a8610a55f1f1c42f874ea55b1aa413152ab860a0aea954c6cf0de94a9e2c68140a54b1b3c951c6a90d454a861e48379068d4a7e36786f299b7336c66c8450a53b0cc41f9823905d14a6e11492830d261142405c86310154a6636b86a2a52f0fcc1988450832b08a40ca4213844a084a94ac50708f5350e6a08d4308a14a4e6e18dc508a14a4622b857b0ac14a3e1e8928d86be0d12932c36724c94a2e2e99282a5131324257528786b604fa6a3cd451a8e1142942c35d0685066e11485d703354a0e114819aa503141c8db527f844a104c109527d80620032937c3e924dd49ee22a86d9098d49e62cc85950cf949de2bf8560a4e71b5c939527586fa0f5a933c45724cd49ce1e882ba8f5b1edc32a87aca4e31edc3d6526f8f7218bc21881df102a49b643787eaa4d710c442b8859103149a61728246a4cf15f42b0436b80e20b54057436986d20dac218483d90f620f2932c3ab068d498e1b28246a4c31f143e087bf18c21bec62d4b3985ea0bfc68b4b378f8a1f0c59c8b330d5a2cda92fc2f3054d497601280e2a4b701b491f4c6f8f8a1f0c637525983ea06ba92bc7c50f861b1492ac48108f5494e00a800c97db1f143e186b10d662fb2637c6b10d6631ba901c7c10f7e1b3c9018788a4a31154917c6cf0d45480e91786cf0f821efc3c583ab07a2480c72392091be9493e22a801b09ca11d2901c6cf0f821efc3c585db0f861c8c2b29202a48f1f143e09246a49b0af411b524b839a06b2924c0270019491e16b86f0a48b0bd4151524385fe094a917c6cf0f821efc303878b07a248ba920c48708f548fe00d800ca47b0734096523b8af61c8a919c7c30f8215fc391522f8bb61f143e0922f24661bba91cc107004a48de03680e4a46b0bcc12752339c7248c626484b0a45f1f143e086ef0992176c1d59209096237c2916c7c30f820d74392522b88ae1a8a914cdb304da38d2913d21f068d48962bd8474a4470af415152218ab61c8a90fc36704a54876015800ca43707340495219801e1a8490bc06d242b009400652138f861f0439252119b4238e42f48e46a41f315c37d8c50a41b141423f520b9afa0bd46b3520985ea0a9a903cdf905ea393a902c5050965480e90085910ab148063e187c10f7e1d148ffc33f0e4947f61c086a90e8547ee72382f51ba9) (ReplayFast.packedGroup 6 0x260498587c318fe01244f783950b8a020c2268449107200cc01a8b5f24de48b4148434d8066112422687bf0f8a00d45af926f052208b401b8c3717aa1aac3e18c7f072a17143da83e325de2f64657834ca4df1f143df8685089e10ec016802f04ae340410c8bcb017a2c321f1c7c10f7e1f14640868d089e112422183e907c60f7c5498bd9183a07b497781b1005a095c5868d01017a2f2a41cc221030e0414406c7e310c61f5a1b6c6970d2611342248299094a38c20adc7cd107104c63df87c50d2e1134227811913021a4c342852d0a6e14cc62e8c3712de1474272849e80931efc3e18049026205840b187448263056c024814901061f143df88db0f861f04227800d00e201b4037807302624ba45498b0d06da02b40b28c710ca620340d091ff1839324617d8ddc901b1f043df87c519020fa4317821f0f6a110c21d81dd0fd21fc43e887cd0fea21d4102879708021d8c1eb8c1c86db1f043df87c519020fa4317821f0f6a1a34342840506da07743f487f10fa21f343fa8875040a1e5c32687630c2a31e21b6c4050f7e1f0c3e28c7f07161f0464083e90c5e1ed43468685034631e430a876324061e5c1b6886b10f620320adc693089e112400b800f033901262268449088610ec024929a82631a34227844300de4c2c0f64049801e020c3e287bf0f82320446d87c318fe1a4c227844903320474098800d0092012c0ad8043004a2d7c3668b45161a26041c98c911af234b419181ff03ea49bc6ce81e1152504c622784490d26066408e87bf0f8a1a1421d806d04322c349a8813115254d463e087bf0f8a3204317821d010648543f887cd10ea0fa49a7c7b50f354aee10f81a30c9a4aec0ee534d90da1e6a9a5c59b18e14d261ca874f030e4d1e4339207909e1f926e4cdc9268a121c9038dd8a68b37346f682f51c5137266f48e1505ea37229a0c07926814d0e7128e350a0a393a639c7c50f861efc63f8c3918be31cc5e684770dfa38a29a0c02d00194c6e0b29282a42b0fa40ef4865a42a2194702848d1c212d163e287bf168a1ab498d4b458f8a1efc5a28c36a58b113422492c4a67f1f143e187c10d8a4cf634e86f0a6774cc442253398d2e113c22680d3022d4cde33e87e310c6212299ac7cb0fb1056e3498685089e112421d815b2506009410c53338fea081a998c87b0fe94c5698a8836a65f007c23a532d830e2d1c0ef532b86be1c9a994c35f264f0e041a1532580de4ba2991c18902e54856432848f24294c864aa931f8aca118a98ec11b13014c6e3598b5e968b1abc5a241318f861f04098812f0e4d4c662d78740890b1f043df86850876113c10c8b0f0f86320c3da86970d2612746968e111c4a35e461d8201090a19f43a992bd10914c4e5e786fd18c10d960008365027e0124122530b86be484a90ac4891c4938c63e287c30d9a1efc63f89ef16be30dc359803b197d36de3e287c30d2e1a4c22684490522127c35386c4995f1d4c404886f10bd312624c8470988f1f143e186a7050a1b1a621c55b03911f763e787dc988307d46964bf197e21f5a611c6a50d8d2ffe015811897e31f245f7c8610e9d2f5634b8693009a12925d4c697089e113402e811a94ef1f143e186a704fe1b1a4b7c7c50f82113422186f712de4bcc4efd22d05d125be04187c10f8a1bdc4ef803305ba1efc62387b50d2e1a14226843b0dde1b3c3688bd514ee02844b78223064e14e408292190fb60c4c29087cd1752310442d86fd0e152d1e3f5886f0fc1277e3e087c50dee0b7417287c30f7e3124623844d08922fc414d8b470d5e1bbc36786d10e4a394c4ef806f17dd2fc63e087c50dee0b7404187bf188e1ed434b8685089a10ec35586ef0d9e1b445ea8a77014225bc11183270a721c3c42d87cd0fb6040405d83130a422ea40608c4097ab1efc3e08c4b0f6a1a3434284430876087c31783e90f3621d43e687f103ba067c1eb861517fe069462249df8f821f1437b87c30f7e31246258c470f6a0e4c19286af13be028453b862f07d21ffc3cd867910e61c3c42bc7cb10ad277e3e187bf18921f1462386af064a0e4c5ea87b50d26113c224896f016214e438788550f9221843a985bd0b8a310c4ef813b03392fbe3b187bf0f82312c3468685088610ec1eb861517fe1dbc6224bd58f821f1437b87c30f7e312462587b50d26113c2248bd5014e005c53b8bef001e06744ef85c5072a1ffa5f7c7c30f7e31243e28c470d561ab497d8c2297ab1f0c3df8c490f82312c3e28c470f6a1a4c346844f0892110c5f78013047e08ec00e8bd5168e06740f8838f0d5e277c53b85c50ffd2fbe226844325e60ba2432ccb3195e121c65f48238ea6124c432885910452f96226844905260a64598c01324292956982800c92ab1f0c3e08722917b01f40064277864e14e408240ada6221efc3e18bf10f8a1f04349868d0dde09dc05685bd0b8217145f38be5139e119c2c781350e4920062f68e30815b02b408e93190f7e1f0c5f887c517de1f045f987b50d2e113c226880114aa087c31783e90ffe1e6c2168393072a21b443a8b31139e1f1c3e688530fe21c3c0ef85350a72020c5f2895500be046a400c0ad023a1f143e093110dde1bc498c87bf0f862fc45f787b510021d4c42f886110ce1f1c3e487cd10da21543f288bd139e08840c38033246625545e8c3270a72)) (q (ReplayFast.packedGroup 6 0x1efc3e28c8107d2087c02487c318fe1ed434b8693089e11343f0885f01e22f6407989ef0b8a0e540c281830066048408d8c67130200d401b8b5f186e03d41168239170a02140af8caf094d057e190845908ce25bc29982ca81eb1ed42268449195e0a6a079c693089e1124408885f00921efc3e187c518fe1ed434b844f089a03d463885b701e6260408d87e300b22d7c1c9875081e71efc3e187c518fe03d463885b701e22f6442f88470fee1f04640862f043e01243da815f037610941c9838b16be02b40b1815d03122c34329867d041203dc0798c9883771efc3e280f518e2217c3df87c30f8a31fc2db87f482c7113c2248693033a00cc98287bf0f861f1463f85b7108e1f543e08c810c5e087c46d87b500be015461b85370cfa4bb4081865318f202ec58692e9037600320afc0490f8a1efc46d8693089e1124216832306420c745af8b8517964a74155815f033a015452a415f8f7e1f0c3e28c7f0f6a0624101875281eb1efc3e280f117b2217c40a87c119020fa410f80490f8631fc3da8697089e11340af816502c62c34056838b080a10c407a8189026a046c63389810b7a0c8c190875316be2e14101c6ab258903d63df87c501e22f643fb821f00921f0c63f86970d26113c2268449033a03d41c7898100b2045c3f186cd0176355467a81cd04050e3e02487c50f7e236c1918321063a2d7c5c28bcb00aa4a74155800c81eb1f143df805b00be26041918b5e81e320543fb87e10f821efc3e28c8107d2087c02487c318fe1ed434b844f089a0e3c3ec89ef100a19c42db85c118e230dc40b815f02ca2c3405684050862082405d8117130203c407a48178d26113c2248811a6160662078c7c50f7e1a4c2248427064603c45af820900be2c340af928281eb1efc3e287c318fe20142e08c370b6e31c433887e10fb227bc1c788150fee1f0464083e9043e01243da8cd302be059458680ad080a10c4104832301ea2d7c02f8c98900b1efc3e287c318fe0e3c42f87f58f6a1d3a3f1c05900b62d123ecc38f043e171408f8182809301243e5c7c30f7e47f2286c22126590f8e3e187c124750ee6037800c858f218c3f14131802e0032052c81708610256227806d2649012605287c50f7e236c024800d0f8a1f043df844f089a10ec038806d00de04c418692e917962c3405e8981012e025437b404980921a5c349844d08920064007801b0522127c71841318f821efc3e28c810d1a1a14221843b00e201b403780731a26480c1eb86151a6a30743b78c78819f090c133824e814b1efc3e2804913de236c0038131058e00ac01680d101a62f2c62e80cf1ada358c6be920b0a0a35c436c82b7014a130a067c7bf0f8a04c402489ef058e033c58680d318ba195c0688bcb08120094016836d0d5602ec98587c318fe0e542e2822101061f0464087b50d1a113c221814b015a1d4442e885f0fa21f1c3fa87eb040e067c0f68a930c5e068490a8c1d023e0cfc5ec42c78f7e1f0c3e28c7f072a17143da86970d0a113c226843b0232009c0148047008a08645a286cd161a35e46968dd903fe07d46ce875110ba1f4440882c7061a37e41798bca858f1f043df87c519020a741e78c1d07be0ee2098c7bf0f8a113421d898107c604c401980250052013461b8537058e1aac2868315179514363df87c50f8631fc02489ef072a171411080830f6a0c743e58104858f1f143df81310052113421d8025130200cc1f1804d186e14dc2248293058e0c345e5869725d614346e442c7845a1efc3e2804913de088404187c119020a7416a8b8507ce0c841638105100a21bc3ea413187c61efc3e28981009227bc0988c37006e1f6464e8cb30f8a1efc34b86850a46330c2878c5c8fb3001c3e287bf11b61f0c0168be5069b1a94362413187c60d343df87c513024c2c3e18c7f009227bc1ca85c504421ed4346844f0892110c5ea86ab026202ec016926f18ba14b495f8bcb01b22c3432b87d9084e0c845c292ef17b2047c3a98a9310ba07b43e8819f26651f663df87c5009227bc11080830fb14afe3df87c5009227bc1108083063a1f663ec8100a4df04c405d83e317aa1aac3df87c5009227bc4c0834d0f8631fc1ca85c50442020c3da80db01ba2c345e58409063a1f6408080ff0ce605e410487f50fa221743a947d98f7e1f0c3e28c7f072a17143da87cba57e1f5a098c6930d2e127c09892eb0a1b0f8c3df87c513021f0c63f804913de171411080830f8232043da8c5d04ae2f2c060831d1a62347c080850d0a0a1f6469187cb09ca212c4b7862b0cf9095e226843b04ae0c521f1c7bf0f8a260402489ef0442020c5af803506460f8c7188bf10f921f5c08280ff017604c25f8c7bf0f861f1463f83950b8a1ed434b869310c232bc25243e38f7e1f144c08b5f064601244f780350f8631fc1ca85c50442020c3da802507c62fc408243e38f7e1f1434b86850a5a148c62e434d8f7e1f144c0930b0f8631fc02489ef072a171411087b50d2e1a4c342834d07c614cc296853712de317461b926f16be00d40c38ca10fca00943e6851d10ce1394657849ca4df1f043e18693009a4b74391434da6161efc3e187c518fe01244f783950b8a08843da844d089210ec18e832306422f2c5af8b8504ae0d340c38ca10fca00943e6830d10ce0b541498caf8d561d421f1c7bf0f8a) (q (ReplayFast.packedGroup 6 0x2b407881490f821efc3e28c8107d218bc3e18c7f0f6a1a4c3468685089e112421d85bd01aa067c10a8b0d034631e430a86110ec6153c3cb88710f9220dc2b7811d024203ca06ac7bf0f861f1463f87c1190203c40a483e90c5e1a4c227844902be2012056c0f102921f043df87c519020fa431787c318fe1a4c2278449015a067c06f803301aa319c0af89ef01ea06620afc5bd043e0e540908187168e076a06ac0df015a1f143df80d518f2182403e80f10d261a340af930b0b1d058e0ed80fd81fa1fc20afc1490f8a1efc46d86930d0a113c224843b002a003401282190b5e2c34638814d13de16340cc40df8f8a1efc056819f02be037c633415f8f7e1f0c3e28c7f089a10ec221844901e2052494d89ef072a171434b844f0092046c4c087c119020fa4317821f0f6a1a4c090815f03b61f1c3f687e110be1f240c38753106e00dc3558571186e116425340df8f7e1f14226843b088611240788149253627bc34b844f0092046c4c080ad01aa31e4304807d11b6037c006816306ca00d45af8bd50d7e17c21b2c7bf0f8a1a5c226844f0092046c4c086931932021c96e896e82c71efc3e2844d0876110c2248149253627bc34b844f0092046c4c086930d0a30dc01b8cbb0b5e4d2c65940df8f7e1f14226843b088611240788149253627bc34b844f0092046c4c080ad01aa31e4304860d01be30dc01b8cc70e3232ea06fc7c30f821a4c34684690b1e04f439240d5815a01f407881490f821efc3e28c8107d2072c46d87c318fe1ed4342844f089a1124221843b0bb6058c33886730c92193462e8b0d043202ec06a80df01b626045e5831d038e00343e58365253627bc1b683950d561a943a8874310be0cfc3e38bd910120d2e08f834a86cb03c40a4821f0f7e1f0c3e28c7f0f6a1a4c22784490066004408181990fae27bc3e4839517dd058e3e087bf0f8a32041b28c1d0ede058a1b2c0ad033e03c40a480490f8a1efc3e08693089e11342248443079e03d40cc836513de047c5ec833f262248b417486f081eb02b40cf87c10f7e1f1464083e90c5e087c08e81db0fe21f3443a80f48be31a140a487c30f7e1a4c98c436581e2052402487c50f7e1a4c22784490332333c1b289ee82c702b40cf84a90f821efc3e28c8107d218bc3da85f110821f44435879681e706644f740ad81e2052402487c50f821efc342844f0876085458680f318f2068c3268cd702c627bc0a580ad06ca047c5ec87e31b4a1b543c447e38f821efc3e28c810ede0cfc60e43658f7e1f0c3e28c7f072a17143e08c8107d218bc10f80490f6a1a5c227844d03b61fac3e387e1108e061c33e803301f64c720b1c0f10292205a079c0f102921efc3e28693089e1124079880481fb1f3443a879a81e71efc3e287c301e61f043f18c6702424cac69d40f38f7e1f1421d868501e205242278215161a236c22181f9034230741b2881518ce1fd44f7812101fa1d8c1eb807f01e6058a3fac7c50f7e2054633843b0d0a03c40a4844f042a2c340d08c1d03f21a4c224844325060664008811d0fea03f403f876307ad20563df87c501e205242278693089220463f18805902227ba3fac7bf0f8a10ec34280f10292113c10a8b0d034230741b288db02c7058c00647e38f7e1f1421d868501e205242278215161a1f0464087c318fe1ed434685c5072a0534638855b0c261d8c1f4862f0f2e07de957886c81fb1f043df87c519020fa4317821f00921f0c63f87b50d2e113c22685bd0f2e21b443888750f8e1f243e687e1108e20dc3f8867d0ae24854268896f096a31742968529130230dc08d8ba900b600cc5af89ef0726061a079c7bf0f8a10ec34280f10292113c10a8b0d034230740fc81f7043e1f0c63f87b50d2611243f18c670b7a03f40cc80f313de00cc090934881fb1efc3e187c518fe16f407881490f8232041f4862f043e01243da8697089e1134224844308760474008811b2536057c4c089ef0f8e0e543f08815108e061c21880fd0cf91f8e98587bf0f8a10ec3428149089e085458686930d1a11240cc89ef029a31c42ad85b787a2184a07cc55b0b1d03ce3df87c30f8a31fc227844901e20524349819913de0e5434b844d0092046c4c087c119020fa410f87b502be03cc3e38ccf1942205407c84308a27110c22682e907171f143e086f686cb110c21d86d90daa0f5a0b1c7bf0f8a10ec34280f10292113c10a8b0d03ea012446d844d0892110c1b2838b12de130c99c8981010e332c012802d25363264148816313dd0e2e25487c50f7e12d41c58c5c86cb03c40fa81490396012434984490a26332c0e68d010b6e0d9494145b781e201240fa8ccb039a340400081cb250d144e0a487c50f7e236c2268449088610ec012802d25360db41c7c6a50d450e2e3df87c508761a140788149089e085458681f903ea1134224844301ea21ac43688710fa21f1c3e4882f108e0e2c012802d25360a444f78bf11c610e2e3e087bf0f8a3204317821f00921f0c63f87b50d2e113c2268117130214b433e85130b6e170423e40f58f821efc3e280f481e31f043df87c519020fa431787b501e21f1c9a64203804a080a165c07f0019080e03b800c837716ac1c1874482c700d45af415f8f7e1f1443687c101eb32041f4862f269d03ce3e287bf0d26113c224811d024206744f740f18f82) (ReplayFast.packedGroup 6 0x1704029805513e2018c1ca81070ea6148c18a886118c22f3c43186fd063e215438640558f821efc46e80490d2e1a14226843b14aa01640398071012a01b44c1851b061a2c3c6308bcf017a1bf4698405388864c2c19280d50f8a1f0c366828b0f8201443df88dd0092113c34b868d0d0a113421d81f1152a014c4f88a55267e0ba403f807700f60ab4155851b042e30841b68bcf18c2057c37e8da080a70c9406a87c50f861b3414587c10f7e30ec02880331906237402487b5089e1a5c346844d02ee0e5403187fd022e1164006807700f213ec289405181aa0c9435587c10f7e1f0c64180490f8a1ed40298c3b0d9a170402a805113e2260c1ca834c80a71f043df83250d561f0c64180490f6a015c02989f113060e542e2834d8ea62184431885517a1035634b8693069a127c3e087bf0f86320c227844926161a4c0ce89f10b8a0e5419286ab0f6a1d4c433884f0fca08842418149030a0d3443088631092217c43788290d2e1a34226844308b20f8c234849308ce312c26a81f102362a544c187d9006a2f6c5b180d50715135602485310f821efc46e87b5089e1a34342844301060ee40f68a950c5a19f426a84a90c2231ec2f185e51b31124e3e087bf11ba0d3423487b5064a1aac227844926161a4c0ce89f10f86320c24181490f9a1a342218c6908ea048454a81f101321f3a234c46912a9120e1a68693064a1a5c342849f07c616bc3e187bf0d4a1d021a6c7c3064a1f141a64325a6161f043df87c319062374024844f0d261a342248443064a07b40f8806f0906124c0ce89f10ada30ec3568cbf006e260c04e800c8adb1f043df844f2616120c221868d064a07c40f6806f11ba4bec00644938906110c985868d089e0c940f881ed00de1f043df88dd090b003c006448388864c2c346844f064a07c40f6806f0f821efc3e18c8300921ed4342843b260a27c41108395090600cc013802504322c3c2498c3b0a6a1ab43fe8d551af211640a6814b242612143a58c7517e615b4634833f1885124e24180270f821efc3e18c8300921a5c3498685093a01341f18b630b5e1abc3f544838f7e1f04241432589261f043df87c319064c2c192930513e20e540038a9500921ed42278685087600cc013802504322c3c2f88c3b0d5a1ff46aa8d791a5a1164090814d03ea1d2c6348c751b3a156c0e145f18d2e1a4c3a6849c89271efc3e0832509071a5c3498483094a30ea241c7bf0f824c2c98289f1090611643e18c83072a01243da844f0d2e113435687fd1aaa00dc0bc898317fe35e2241c7c10f7e1a5c3498482864b1efc3e086970d26124c1928483894e219461d432589261efc3e087c31906012434b8693064a1ab424e8c3a864b1f043df87c319061fc42e2839500662a5410f88dd0f6a1d4c433884f0fca0614192800f001a1f043df809500de01b45878c411b390c9619287c10f7e1f0c64187f10b8a0e540198a95043e1ed43a98867109e1f940c281492616124c7088d5511ba1a5c34985f119ea127471281d71876120c242807523fa2f92192c7c10f7e1f0c64187f1072a17143da875310c2218c42a84931c22012434b869316c60c9424e8e251876120c38747f189261a5c349849d26161efc3e087f50f86320c0248c3b0d5a1c8c2b2812b1aa91d2e3e087bf0d261a342c787f118d1124e3df87c126161f0c64180490f6a11644048c3b0a6a1ab42e088110066124c412884f10ce1d2a408c0490f821efc3e18c830d5a237422786970d261134224819d197e27c401b89830236496c08c48098f7e1f0454a86970d261d3425248058f861f04984474d8f821efc3e18c830e9a0e4c1ca8b6300be27c23a6c0330f821efc3e18c8300921ed43a689f10b8a20143578b6300ba260c3a780490a720c9c3e087bf0f86320c2e2821f10c2219c431884f0fae1f940828187010e0484625846718d120163e087bf0f86320c3a689f10b8a00cc1f1821f261601243da86930d0a35547208753024221844338c6910c6213c23388490fca312c0c285310c5a052493c85af18e91d36019821f0f821efc3e18c8300921ed402d805f13062d8c19385390d5e1d34430872310c6119c3eb8c4b010e04123fec5350d5a170441147f58f861f046a547f19aaa38442b58e408fd738947208d790b3631d23f1c13300191f4610f83e901fb18bc07e92148f9f1f0c3e0872308d600323e6c221072a17140c193470ea5058e31783e902c51f2643a87c7909e1fc23cbc6d90d451afe3e287c1267904f609e800c8ce719cc5488a67034e2842339c15f15ce068c60c45f199ea36740e68d548b7b069c6d2436d8f821efc34686850c2a1b3c3c543658f9e1ff20fbd26b0e1d057e0d281a1161503d6221844d13bd03c63df80f1148103ce1db82a481e31f043df8bcf178a4c345cd40df834a3692056c0ad121a022c49c40ad810e022451540498f7e1f1422780490d1a110c0568a93261607c206ad2f3253902b63df87c30f8a31fc226843b088611240788149015a4a6c4f783950b8a1f0464083e90c5e037a056c7bf0f8a1f04640862f07d200cc0568c6701aa27bc3e18c7f0b8a0e5406fc7b503ee1e6a06ac0d501e205243e087bf0f8a32041f4862f043e1ed4349844f0892066408e816281ab03c40a487c50f7e1a4c342844f089210ec0cf8215161a068c4088c78815b)))) (q (q (ReplayFast.packedGroup 6 0x12ca42acc6b0ed231b2420ce3501ea1a7c914826f166232da417c0130019209663e8b5d0d6630d2411c0f50d3e1a5c349849d094a205e0129252808b1dd43b7804490230064121476d8ee61db402240df8d1a1a14221843b07ae185406f88111c0237c46c485ed1bfa37c43e087bf0d2e1a146f6851b0a0a20564018c570ed23152408c69d0f8a1f043f2d2230de1037e34686850c2a110c21d83d701be38046f88d890bda37f407887e5180203c43df92610ed2315a06fc2eb088610ec1eb869d0f8a1f0440886ef0de2132495b80de90231a3434286151c7a365471c83b701e21f9440148098d3e006c23848038f821efc6008c070ece30123fec2fb054d1fd617d92228fe30d9c92147eb96d21be45b345bd889a02ec21d831309521a34342844307ae18542de87eb1726300417d874a8fd712a434686850c2a113c05d92e90a161d2c56f80c3172916f6254868d0d0a185422780bb25d21f043df872705f6142c2b68bb7176a2ebc3b485bc8fcb1a5c342851a8fb71a743e287c125121bba3ecc6a9061d1f3e24384608f9b09f412147538f160aae1d582a681eb1a743e287c10de21a743e287c101ea026c37740f5855603d23a6c3ab0549037e254868d0d0a185425884af0e96037c078c6ff0dfa012206fc7c501e21be45cb8a3d0eea037a3a5cda10bda395a393cda1076e395a386c93f12d6030c48b42ab8f7e1a743e082ab0d9b0f443c542af9bba09f466142ab80fe1a3403d86850c2a113c03b92e9088601c40f7844d0d2e045c21d8521055636546918e39055e17063548314855f1f143df82af0d52374417f894912821be44a542af8f8a1efc2e080bf01822b0c37c8ac4855701dc15582af0a16141c71446bf8be2247c06189468be302fc0608ac0855f34c42828d1e855701fc34280770d2e1484346807b0c2a113c974844300e207bc22681170f821efc1558da119f234c472b85ed18aa29ec62b897315f21da404280bd18022ddc1548bae855701fc346807b0d0a1854227807725d2110c03881ef089a1a5c08b82af1a6a369435f82ab055a15b42e08959034224122e0c56d017a28d40d18bae8adb1f143df8afd15f61bec55d42af80e201fc03d82af0bda179c6cc83e30bda335c3e086970d1a13ec6c684cd12de1d9c61f42af8f8a1f043df8c5118aa315c37d8769175e0abc60045358bda12c2298c6ad18a514ae27b86ee8a272e7461586fb184d143627d86ee89ab2ae44b1406b83ea032a034c06b000201a2251c21f02420e440c3413982720fe40f844a18666045a249c37b068e104c0b6448389421a4425144698a8618cc34d431f863e1c2a0f8c22703e10e4e228834f05d10e2e0ba8171004e0e840ce436d87d21e621a6c01518910c962e486630a7a1a6a13bc45b0a5e136213ac02b01c1095e33e933b04110806100894b063e2602100c327063a2f2a0ebc21f07ca02140ef415f88ae49da06ace4f05ea3762068c3070575025617484fb0ded016600b80710019015627280730161014609086290a19011e42787da808b1f043df87c3190601243da930b064a1aac028930513e208841ca85c50ea6218443187d710aa01540418059008a260c19385390e1a041401a8b63008e318412b8094808f1a5c97540458f8a1f0c2278697089a046402380450d99016602a80830f821efc3e18c832616014498289f1072a0c9435587b50b8a1d4c430886310aa1f5c11080490176015c4c180d101a62f3c630831f0a561bf43864057864e14e408040558f821efc3e18c832616014498289f1072a0c9435587b50b8a1d4c43088630fae0884024844f0d261a34224844303e22a540298983064e14e402a8057017600b40808103010a021c01b8035170e312c61d8b6325de4b74393405780921efc3e0805100a6260c19387b50f86320c985930513e20e5419286ab0b8a1d4c430886310aa14e438686970d0a113421d805700b200bc29183152625025637e8bce80b301640778d0102f2341202ccccf02f2334a02bc7bf0f820144029898300aa012429c844326161a3422781f1152a1f0c641930513e20e5419286ab0f6a17143a98867109e1f94430886310920884342843b193a3264650818503ae052433e821904022c3a02ac049064e1ed43e087bf0f86320c9858051260a27c41ca83250d5617143a9886110c614e43eb8221089e1a5c342844d087600cc0148027004a040c10c8523062a2c3c63080c3179d014e2278697089a046c012811680a30c9435587c10f7e1f0c64187c50f6a014c02a805113e20e542e2875310c2218c42a80571752308a02bc6ab00921f043df87b517a2260a028c7c10f7e110c985868d089e01540f88a95043e0c9406a805300a200cc35587c311ba1a5c226805b13061c8c0068057010a021c5c38c4b25b201fc4ef4057809214e419387b5020a1f6c427885b17a1015619280d500a6014462380330d561f043df87c31906237402487b5089a10ec041805513e2016c02f898316c6088c1938539072604143ed800d109e01c4036880310b60c3413a870d16722f3a02ac08301aa00cc19286ab0f821efc3e18c8300921ed411083950b8a1d4c43088630fae015413b898280ab1f0c06a832500a61f1402e8c2280a7014419280d5188e1aac98587c10f7e1f0c64180490f8a1ed434b8685089a10ec61d86cd0a6a) (q (ReplayFast.packedGroup 6 0x1a5c342851b0876113c04f869f0ac616ac10a873f06861a9441180f517ca1a7415b80eb01ce2bec02980a11292144c5368505142221046e849499c7225243a58b3e813f027c42aca931c59027e342868d0c261f0c3df809f1c9621542c8859b0e8a0e0c6c0485581ea2b0c5778e3c813f1a7c07a869d0f8a1f04349868510aa164439f85af068e00ac006809f161f0aa4378409f81ea1a7415b809f15df27bc93d4a55942228f44ac409f81ea1a743e287c1089e1a5c3468685089a146c072809f02360054286485581ea1a743e187bf0e8a0d9c1c19201057621541758a5494db1f143df8a6d18621bec6194a6d8f7e2c3c4178a6d15de068c6ce4b0f8f8a1f0437d876718692c3617582528a271f143df851295f703d434f869d056e03ac0738001004a48cc238886490ab1f043df8855008a30443b38c0e958b09b459f4ac3a60211fa4f8c5ed09651f6e02780f50d3a1a5c3468685089a10ec69a8d1f062a34c429182bb079e34244f892010fb6184a533c6b318b127c607a869f0d3a1f143df84c71a4614142f6920f175d21563e087bf10aa302a4efc1cd011927563e287c3186231dc3598b5a92b31f143e189de8edb1db44a3c0f50d3e1f0c5f28823166e2604358893f8d5e2fe2407c02b127d19560e681a886df0f4c3c5404f809e113421d86a9061e480c68986a50d5225649018ddd1b9a37641b7836707061cfc520894686df1a9441186a91bb21a7c07a8be5105e37343df87630f861ed434986850e8a04f42c885af080e05241b7880f103e22043d5865508fd25663df869d0f82480c6ee8dcd0f12176c30392051ba10bb61bf817481bf166c23f404f81be0bb468b8e011bfa1f0c3df844d0892110c21d8ded0d4a1aa46fc830f2526013c3a283670706359c4ac8df50b36251e07a869f0f8a208c5f28a67105e1bec4a3495981ea1a7c221843b12b2208c5f283d7105e260437d8252930320bc3e287c3104a1da459b8c1b0d662fda412c7c50f861f04412404f81ea1a7c34e86930d0a110c21d85910e7e0d1c1eb804f0b5e18244f784c692971f143e0824b0df62d743b38b5a85db1aa4176494796ae31bc616482f8f861efc0248b4512961ac461c42ed889a10ec18782ed01be03d434f86a513022f9441189d506ce0e0c39f8959128e20bc97a89f114ce2a4e38c8e2094cf21ec52ac2531483358c2cd8dd490f71f143e1887a93e31f143df8e251af239042cd8bbf17761be4515482f9c5a3604417859b1c95251e4a3871923f5275635288230d3e03d45f2844d08760c3c34e87c50f861efc34986850e8a013c2c885af0c12131c27e882f13e228445158a3d13aa2f1a51ec6af0d622e8a515c47f1c4925266ee89491c9d28463e087bf16462c843b38b1a93e34d144f7c4fd08fd20be3e287c31cae251c7168e53105e236c4efcbc7163a27563598ba0930303d434f869d0d2e1a1469a8523098e182438c8d2892b31a7c3048562809f03d4105802b009e09d249fc20b02e9236e37c847e905f394c34e87c50f861f043df86970d2601245e686ad105e2e92176c6a905d921ee5de8b190d5e2eea417c93f0ddd0bb643d86ab088610ec1eb80f50d3e1f143e1844d08920c3c46d876d05da2e645cb86af0d5a2c4c5c882930532013441742ed90f6236c221843b07ae0d1c3b68685089e0e0c10a873f01be1a7c3e2869308924d144ac82f505da358c37d8c0d15c2166c0a68dd513aa157c0cc8135068925666988ddd0d5603d434f8be510460d144a48b3685db1aac3e187bf0d2e1a4c0248c1f05da1ab45fd893f89c6127246ec0f10f8a1efc60186fb180d236e21d844307ae37944a3922690f71aa43528e531b3a035443cc3b7054d1f6e3e187c124410bb634e87c50f821bba09ec7c50f8604f45f68be10d5e2f8a09ec7c50f862cb459786ad164d04ce009924881bf037c68b86a91bfa37c407a869f0f8a1f0c34b8685089a10ec18786a51bf237b428d850517ca208c1768938809f1a7c07a800d089e1a4c224834302da04cc027819c81bf037c69186a91c7203d434f87c50f86113421d830f1ba20bd43528e3517ca208c4208b15163a1ab458f40df81be03d434f86970d0a113421d86a50d520c3c28d87db10c204f45f28823127e21b49a1887905561f143e083470e7e236c37c8b970ed22f2243cce2905562372436c7c10f7e2edc5da88138ece12ca09ec6a50d521f6c226843b061e03d434f87c50f8603549a2894717ca208c09e80f105db21b437d8b4b18b21acc613413d8d4a03d435480d510c2377417682f111ba04f439f9200827b03d443088dd0d52377435288230d3e2f943e287c30f7e1a4c3428745068616442d78949027a0da65a58b4d0d5a2cea09ec94b1926067c3e085030f5a21e443f887b109e204c3fd8207027a0094661848d16862a743b381bd167d04f61a483ab01ea21846be8c930d3e1ed407581bd0ac2159409e8d5902b204b415283e506d1252e3e187bf168a2d8246ec6a91bba1a94411869f01ea2f943e08345068e1cfc46d8949166e1da45a788dd08ee2d0a4a4c44f0d261124136826f1b7a330c1ad80250026066403349479cae0bd46f247db9a62347c28287da927f394c98089398f8a1f0c5d98bb10d5a2e7246ec7c116b231bc61748db968a31ca436c7c30f7e2d1462f48618056082c075485d89fa) (ReplayFast.packedGroup 6 0x1e663dc87988e171ef438547f3903e1fca3fdc84f0ff520c642c883090572164415483f90c620fa41bc863106d20a643788288cfb214433e4849909619f2423c8490cf92116423867c9037211433e4431903610c240cc81908610826229925a840b08741024207843a081a081c223020504e610e8208814f029c09c44a18456128202ac01b00a911ce01084729587007493140578446015a55fc7bd17a12aa600c9306954f114c9974a9388a64b52536c5cf25b906e611281b894cf0e7c977436b80320daa52ac0f124c1046e115811a823308ac08c41ed844e07b2238c45308e1045e115811683d7089c0f541e9844e07a20f7c22703dd130e22a84c28433089410c4215844a085238bc7c50e2d11be229846e88eb114c23a455f88ae157a2aec4570ab911b6229846c8ac3115c2b0456388ae158a25fc455097d131e22a84c6833b08a40ce41978452065a0ccc2290331130622a84c0898b11542624217844a085a3d9c7bf0f65210e0388842869b114c1a64a4187f24ada51ec07f24f528ae4098dec9423009c991481d886219f4960881c93ab10c440f881c9303082c071495980da041c059486184164bfa292c07510c1147e17f82fb22a90c5e29286830a3d0c461888437062d252e133825092931b641c7494783ea2be24a2ca77009e1f143e186c7188e36da49fc455071d236e00f800c81a301dc068487f80f60f3c15d42ed805e0bb243dc7c30f7e012462f86ad1855210e36982dd0571205605085051a45200e183802d04c91e5e22a8796808b200c022856c889f01243e287c1089d204e342804f0d261f0c3df87410e860e0c2d7880188ae1ace36986a28adb1f043df8814889f300c3b48c5a86d3013c35141bb81de032209ec0112491013e354804e80a737b46fc84871bd1013e226804f08921a9402940f595fa02f44ba4053a45a0a4a027c6a9089e04f4029804f017603d434f869d0d2e1a1429181bb10821a1434b804f0176148c3df844d08760c343ed80a1176e1f045da86a506d237620ddc04f027a1f6c05d844d08760c340dd444f889a10ec09e804f01760c343ed85ef0d56210a09ec6a9009e02ec21d844d062a04f21f1c26d046504ce3e2813307c61acc3578c2687c71f143e18c590d6230a21b4c04f0142480c72988131c6904f634e813d01ea0aec1e781bb8d4a1a1434b804f0176148c22792e900a61f0c3df88430bde393c4008d9d0ada07d40dd8d78827b014c02786970d2604f435283e306d104f635280f50d3a0aec3e187c123fe04f242ac26f04a104f6227804f017603d434e82bb079e4ba402982ff0f8a1f0c3df8da11c9e1d142d58d7d03ea210c09e824b15522a9c3568a9c9087014c34b869307c70f8c24e48418c12131a412c7c50f862c5c5d986af1761208e0248c5f0d5e2d42029c6a900a52006712850f1c9d17be3e1880086d302ec21d844d062a1a1434b85230f8a1f0c6ee8dd9104a144c41781330df6299a099c7c50f860da204fc7c3127e2cda029c04f0d261a143528053013e164439f85af068e04cc2f788250d9a0f4c41148259b9a143c6ee482390aa013c2878e470e32395a2f7c04f0fb602ec21d844d062a1a1434b85230f8a1f0c5d88bb3162e1abc515409f809e014c3ed80bb0876113418a86850d2e148c35287c30f7e113c3a283670706086404f82530bdd1b36221843b24060f5a2f7ca411b99027e05d87c50f861efc2278697089a2eb45dd8bbf177a2afc37c80bf1c9e251443d86ad023201745cf4053809e02ec21d844d062a1a1434b85230d4a03d434e86930d1a1b3415d83cf0c2649ec05085ef0e7e16bc0998053013d17be02780bb01ea1a7421d844d062a2102050c76d0bde38a204fc6850d1a184c3e287c317622ecc5d78b1701421abc72940538d0a1a3430986970176148c3e287bf00a637346ee8dd51bca143c04f920e80a71a1434b80bb0a460bfc7148e4f242238e4029850704962d22400c959147a2c7c3568b148fb71f6c17982ff1bf91f6e6488dc4826703d434f844d08920a4c09982988edb142c2878e1c8d9b1a743e087bf0d9917be2838e38809f1aa40274531982a1abc59a40a1813e20046cc409f8bd6179c6ca40538f8a1f0c5f58be90d5e2caa027c04f0d3a1f043df86cd009e014c1e7834706ce03d434e82bb05d6027c1298de4813f013c3ed8053079e0d1c1b380f50d3a0aec17586a5013e094c6ec409f879e0d1c39f876c80a7013c3ed86a501ea1a7c3e187c1013e2f9441180531c5238b46e68e250a6202842f79221240117be411869f01ea2f94712882f1b9a1a743e287c1128e26043b486f90dde491c25a8daf04da2d3a050c6a51c4a38a4411869f0d3a1f143e085630e7e0d1c0508b0f0f862952298c82f1b2238b471487c30d2e1a3434286150a3638742f689d50df214c461240538fb6013c352809f10461a7c07a8be50a9e1f0c3e087b500a637947298e57105e25242c8873f027a101c4a584a911b620942f7922113a917be310864b0bde1eac421884f10fd252e5618e3c929303d434e87c30f7e1d141b39201161a0aea029c04f0fb6027c3e187c100a6488435287c30f7e1d141b3876d1bb22c3407a869d1083480415d476d8d4a48043b64053813e1a7c2b1859100a603d457740a1905e252c09e4053813e1a7c2b1873f068e1a743e287c1161e))) (q (ReplayFast.packedGroup 6 0x3560298453009e48bc06a40f584fa2e9206ac70900a61a5c349868506d2146c3f28513094a00542298813009e1f0c3df80d51bf2380407a8ba50fb6345c01281bf104503d67008513009e1efc342843b17aa017402f81bf040202ec3ed80f504ca0e1c10c42018f8a1efc1008a550066110c21d8d17247203943eb807507fe0f5c46e41bf94aa1f14221843b0df61d9c22781bf18a1035638482f50d2e1a141b4851b14aa1a4c3f28513094a014c02787c30f7e0bbc5d280d51bca1d9441142ef85f60bbc17c86970d0a0da428d8a550066116440987bf00ba017c4378765009225d43eb8539010613dc081896f0faa18ac41484d88faf1f0c3df87b50d1a110c0248c5f12ea278c111853902060e542e287d7008e0b1c218818707d204740f88a7e90df0bd417d80330f7e1134221886f1a6a379437d923904fa33f41748dc105862df2384c0530d2e1a4c34283690a361f9428984a5002a114c40987c50f861f043df87b5176e2ec45da8bb310f620943848bd500ba017c4a089bf04460e544328b7917422e4c1ef840313aa21dc3ca4ba1855638025bcc7c1176a1efc5db844308761da43b38b93175e06fe1eb81bf00192dae3678b2e90f71a5c34283690a36204c5b547e586d21a5c342851b102612043f2850510f624e45b5cdf910da1d4c729487b902621ec6fc87cb01a921ee34b868506d2146c52a87e50a0a120402988131742123443d86fb10ca1d94437c7c5089a110c7008cc705f60bd469a8de5247209f467e82e91b820b0c5bc486588a6013c91747e589021a5c34283690a3638943f289390f96213a3f2ca2b0f8a1f04078850d0d5a01245e487530eca38b23a9c7c50f821b3c3f2450d81e21f143e187bf178e1be45e640538d2e1a141b4851b0d2612745b5851300a638d470e84871c11014e5b587c50f82014c264850d0a0a1d4c7088c3b1ca61b3c37747538d261a5c24e868506d2146c5b5851310ca204c5d0893910de3124629450d8d261a5c24e868506d2146c5b5851310ca38947028c4b127213342858c432472347a029c6930d2e127434283690a362dac289805310ca1f043df8ba7188e1b3c28692390ea6314e3498697093a1a141b4851b16d6144c029868d05f6312c61284871a59143634b83690f8a1f04346850c988f38b470c84871ca52e9e3498697093a1a141b4851b16d6144c43287c50d1a311c61d8c4b10da142c68f923909f625bc37c8ba698971a4c34b849d0d0a0da428d8b6b1c4a2e84289805310ca204c17d886f1a3e312613e8c4898771a4c34b849d0d0a0da428d8b6b0a26014c43288130a0a121c43680d518760bec13e8d2d189348e404a4c478d261a5c24e8e051c22141449c887b0eca29525b5ce4f1c2a38a42439320812b1f143e086970d1a113422180948fd731043f58b6a988711342248443087633d4674848719c5310607887c50f7e2de437d8b7c987f1b4403984eb098530ee027886510de2e960148260974317bc07881328a271f143df851301e22e8437c8ba486d31154368836897cb00b45f24c399986393c1378ddc986f1b442614c35844621244239335058e040c216818698670fbc0f74c318c621852616c079001930ae1ad8344985300842384c27883a085a612cd191a361a6a611c60b0ac11b2624086c8983f14142574c1d82ee019a60dc6690a3530466bc8d7708a1303e22e92ce981b15942ed856098171644603c5650abd30162b2855c9807182c2b14bff88ae4bda5fdc3f3065211425fcccf119de11425fbcd991b2e11425f9c26717e30d9c1284bef89123a725f6c33b01c92fae3be872a973b12645ce4be985d60a9a05cc0b9000602d25f1c36716c52f862838b1a97b716449638bd9890211f258dcb1b08f52f460d380ca979f15ec9634bcb8aca11925dfc5db0b22158a2ffc01b002a39822fac5f50bfe1a6a5dec01b08e12eee2bd855e821304240574bad87a62c620f2c1c3044e079434d4ba384d608ca5cfc2fb05452e7600a92c68ff71fec2184b9985e6094a418c83110912e5e2408565258d2e462ed84b0970f0bcc1514b85891a11f25b4c48f1d2d2d9e28384ae96c705e40ab4b61831201825afc20b04e90f361df834487870f0c1e64b5d8a8e04621e6c3cd08a12d6e2ec814489eb13d423a4b59883208625abc48908f92d461af8b20969f15ac2324b4d84ce08ca5a5c27304652d16152823716270eac5894b4380de48fa59fc2eb05452cee3cf878e812303bc0484b3786fe4c0a598c06f0036114c0064b2f88a61a8a596c18902812cae1ae8b20964f008423a4b2389fa12ba590c3d306892c7e0108246963b01d490e4b1b895e12042648470963301bc0f081c6962b0d2411b4b1386920d12587c50708fd2bf63858afb90ae2122577c58d154d0e4e1f983928b7b0a742de40fd843e03f2437c8131b911ffe3dc87fe90c7188c95d40518b7e01420b1c21f02c5216696f92d290a3013c92b40539026014a420c07d1081128e2df84a2863f1ef418f42778c4a09da1b6c7b906d9213e40993449097087c90a481f873e4a5a3a8c7bb0ea1077610f81dc83b7087c0ed41d9843e07620efc21f03bd1eae3db87aa81ff088c07f474f8f761d3a3cac7b90f29041611181048203088c080470f8f7a1c3a0c3c221030d060e1108182830b08840c2479b8f721e6a3c9c7b90f25) (q (ReplayFast.packedGroup 6 0x93a3a5c50508f51c9e03a89808e1313f423d40498dae0122366cc1703422a3a34bc2eb055d1a4e0f680b88d1b0dfc0b6468580e202ca2f7c00f12b116f6142830e8adb099c11a4531802e07840a3452b84d60942289c029001914363b38ae689b301fc15c444f80fe0aea226c07309ca130a224c59108f9110e16a8810887710343d54369880e1eaa18fc01f08e10be695987aa85e3004c3e642af84da093a12dc5db0965080616e84fa808b204c3e5804482670d9c1a48342808b0114226843b061d03c6136825081ab0bfc127409f8022003204ec6d305ba01c415b4095857a0a9202fc23f0689017622e8844809f01d40e0809d01c1013617a8252809301ec1ea82ba808b013c1b48049013e02545978045089a1f0c3e2804f00921b1c22486c506d2027c04a849905220134714805d1a621a5c342851b00be2aa4123930f12a9017e4098dfd057a017c050c74d0689027e0268369009238a4022805d1a621f0c3e2804f0d8e1b1434b86850a3648e406a405fa53a48e4533405d81422142022c369009a38e44098dfd0f861f1402780490d8e1b1434b86850a361f04346844d088610ec53b8dbd008a0284698802d00ba33e45d482e90586039437880750d9e1d2c393861507ae2dba02ec04d06d201140508d310092027c4a24045809a012453b894506d238e43e187c5009e1b1c34b86850a36204c3e0844d0886017c17484f700361bbc23a809f00ba1b3c598804480bb013c3e187bf00b9017e3e287c125121bda026c0490f8a013c3e186c506d2204c3e0844d0886017c04a8499009a29dc17486f714da2552026c13300921f1402787c30d8e099c02680f110a104ce02487c5009e1f0c3638267009a017c1b4809501e21a5c342851b10ca04ca078c0f10a0a093c6e64133909e21b471640958f861f1402786c70d8a204c34b8693093e0a2c04a405f8f861f1402780490d8e099c36283690d2e1a1428d881300be035491c81331672093a099c0490f8a013c3e186c50d8e017c06a86970d0a0da428d9239009a204c2268449088610ec6e692930a0a344c17d886d0ea6379206ac7c50f821a5c349844d0892127c14884f705ca1bda02fc04d0f861f1402780490d8e1a5c34283690a361f044a284f700361bbc23a86cf013e017c5158d1f1c5a1db417d886c80bf1a5c342851b1026013c3e187bf0a0a0114598805d84b61d0a022c685088610ec61883d7008a38042de8d34809b110c409836900920174226804d05d238743e187c5009e1b1424086970d0a146c02f8dd1128a027c40a847a813f00b4104405f8f861f1402786c7089a11241248851052248e440a404d86d2012402e8db3102637c470e87c30f8a013c36386c50d2e1a1428d87c10d261bdc37886a10d9e38f402f82c319da13dc4a2849f1ba248e4007804d05ea20545bc405f8f8a1efc3f5405d902637c43e187c5009e1b1c1338a771ba2014e17a824e8093013c02984530d46204c029805d06d2017c6768e391be21a5c342851b009e027c372804905f60bd46208d231ba20a7c161802d11ba36cc1328021067e091a024c36900ba1b3c71e8e391c6a1a5c342851b0f8a1f0406a85131272143435680490eca2f2206ac053100a027e1b4881300a601746f8805f1c721a5c02787c50f821a4c22684430dee0af41748c29094a027c5d292451ba1027e3e287c10dee4a74909405f86d2204c029805d1c7237c470e8e3508a61a5c342851b0f8a1f04349801b09ee1bbc23886cf094a38f491c8d23102a0bec4128bd516f1017606a8e4f102637f402984530d2e1a141b4851b009e04cc001800700ba34c4050820100be2d0c04f8ba50fb6209204fccf906d202844098dfd0d2e1a1428d87c10f7e113422188651cae21b43ed827d1b7a0ba41618b7b0eca2df202fc7c50f8216f404086cf0a550176099800701aa393c71488131bfa014c34b868506d2146c3e187c10f6a1a3422180bb041201d467c81ef1b42027c01982f9063e099c02e805f05e20abc90186cd1cae1d2c39386150ada297c60a8c1713a6256c28184ff0c5e07342e28c34863f37f402787c50f861a343428ba51bba480c366874b0e4e18542988c1285f30da4409804f05f237745d2827d04ce0bc217ccdfd0f8a1f0c346868524061b343a587270c2a304c60a86ad17e90bc667c8dfd1b7a0bbe1618232813f035403a80071026393c71486970d0a0da428d804f0d261134224843b094a330c08d848d01d2085404f8299037f0e1c132409f9c9e37f402787c504c2377461c92030d9a2d04393809e826703547278e29102637f402984530d2e1a141b4851b0f8a1a4c0df82ef004a2f9401684a5198617bc6ee8c39026620bc24682f1168213fc3d6831f10ae21f2177c0011c9e014c34b868506d2146c4098d310142080401487db12722f5441242019a62393c71486970d2611342528cc3023211c424684f712c603bc67c41bf81aa393c02984530d2e1a141b4851b0d26113422481bf1a62028400680150042129414d8132837f014c34b868506d2146c34981bf2472006c27b84a508e106fe34b868506d2146c0728453089a494c08d40d580a6114c1b486970d0a146c34987e50a26129400a80d50a1603c42828d1f004a0034515836910261a343428443087601d46c881bf260218541eb85ed076e2e520dfc7531455) (ReplayFast.packedGroup 6 0x111c113844b0d1a0cfc14881c116662a740d08d82847b2d04112822719c2335c11e89ff19a608ac112823d122a335c6718b4119c2111c220844b0872332c666423d99ae2d0467084470456089c220844b0872331c11e8cbf120632bc6718c970026327211eccc719ae08ac113823d1206255c65d811f129a253a11eccd71966338c64c8cdd047a29241b3824c993b33a466d4c9999ae331c5a08ce1045608a464c8c9700d2334c64e8255149132661248cc71932335a663ccd7168233846668011192e32bc65f8cc719c610e422584470882332e00e8ccb19b5331e6668011192e32bc65d822b129e255c663894d867e2532663cb41198e3382674c463024608d2671c22b0452099c01a8069192d335e1158225045223b44cf8ce508f60004001822b044a13f405f80e31991333e27e80e2997f000c1128227075606840e08cd4997708f400083671976099c9564cbb800208a4112836702da334465d823d197e09f400e8c9725f2333265fc001045208941b3816d19a22d0467084470882112c21c8cdb199e325c0088ccd19a6267c65f815113b203e44eb81250469334e0908462999f2d0467084390896111c2208cdb0066008c665c235198f08a41138349263e050a65dc22504522a740a589ae847b0004223822b044a110422584390452337411e8069192e32ec666801d19b609ac4938a9d135e32cc1268367029605b46684cb38002000c1158225196532ee1158229047a01a464b8cdd197626bc1378cf319871a943aa86ca81f31a5434780f8997f08a4112899f0006089c0e189db0346335265dc23d045608a40348c9719ba2d0408e8023196e0004112812102f233440b78cbb006a094265dc69504561a3c4b285ab0b1d32de1b39284847b33740028687088e112c21c894b06ce0d0c1a3823d05261a941c787550e861e0c3d94cb385d602f40708cc8995f08ac11382291206263c01a8a17193a0bac524836704aa093466e4a498452089c4c7822513fe00040b68a490296334264ec227044a27fc11589030002000c0708cb314612d0600a801b192e10e422584470882008466d8b4104ce09ac64e8cdc9683005400d8c97003e33346578179168132ce05e8cc8968300041148225003633440b6836704a22d02657c0150036010464b4c9d803610e422584470882008466d801f0492000464e827319e63286353838104c532660008c98993b333411489af193305e45a04c93891e121c6584c91873e0e5c13140e9803249a2073c0e7000e03a2641c07504162184640c1c118ff18dc0f84c7d9ed207d4800491d923a052c47a4c7987d60d1a63bc50f248131d6004800b066e0cac0724c7388aa14fc28d480d872a17140c2880d020531c622986830d021272637c3990656095414c474f872a1d3a10cc66d043131b6013817498d731b41a385a9a4fe104c10b85a918d531b620c816b042e31ae3308562901313944044c6984ca098c1a1834708220cac1cf835908a10b8e17182df08a1319e36886a298c3150462fc65d0a4531760bc812698b7006427582e501653166000823d04c1314e15b800304853146182845098831a9494c4c318db2105c207844e9753196c5d44c27899a1182221c667184d0b5600c82d5088630c46208246989701ec15c4c4985d60ada620c3eb1881311e266846498871b6426c82b7082231061958450987719040f84c398c7a07c261ac48f08c130c616a801908860e7c1234bfb8cce085a5f2c0ef007d2f562a487169793004c13e8bc8979b18e434d4bc984860fcc1224bc780fe130a5dec48908c12ede2438462976b181c2b14bb385760fb415b4bb1850a2e925d4c5c908d10f061e082b8974f18cc27d40b585ba210c05a868507de06dc00b81ec97430e645bd4b9b85762dec15b416b883205ac5c9c66704312df628584b289b31b6426c4b7b86620fb42284b7984c2097434e840f05752d1e0168aaa9687357c6518ae9845608a40148ae8968333743468cd0967336140e68d4095d3004c574468d844a08a43464b31844a089c1e781c095d309f40304ae7845608945554ab1803a089c114928695570c1c0704aa989921192547c26b049d29fe112822908fe09440a78151133129de00f814094cb089c11481408773009c1dc4a558b8e28ae331869a94431e141a349e38c0e13124cac4130cc206f410a498b80da041c00785ef01620fe61fc81ec92eb01e436a84c492df16ac2af49638c5e117493692b90f3207741db82c892b305740cc495589c630da4a2c5d9074e0672497c945010e022c49749459442022448149398bb217343a248dd86b20d0243ec5d9033121ee008800f03e121be0f3886d802e04fa432cb47030506e633381b890a31a7c363484f8c0e1582417c4f71779209603882b708220ae2411c6370c7a158240fc6330c72158240ac0b701620ccc08c4045808a2fea0f2c04503c917d602285f4878701141e14469808a11a2192c04506490e4e0228392902701145744811808a207a402c04525c11a6e022869a88a3011422847eb8e2e0cbc3f2c2d1056d1f6e17a8b9a8d9b1b3458447d7834629923eac659081a4b8a3e6ca07029626523e5c9fb029a262a3e2ca7515e606845fe47c38c16070a3e0c9f51562069455547bf8bd249623dac10700c51eb636b83d505711db699a87ee8ecb0084121475385d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3354044808514b11d9e2208225044e07146d1822b12ba1d9c223844b08721dbc694495d844a089c0e28da3045608a448588f712b625fc3b4897d068a1c841af8b0712ed1dbe1a287210ac11d9e4ae876f0ece257a4aec95d0eea260a6a5c7310e4934fe1ae83448edb1db40824d3b9b161a5434c84271a6b127c07c4d3180f208ac11282eb01c200b46cf82f51b0934b614582428d8b1d5436246c78eaa1b1a694c71917ed348e3e78d9a9617142c25746f98df212ca286c50d0ede1da4585450d8a1a2b7a684cbf70bce364a583c1211a711d3e42688670e9d07f63f387dd1a11060e0fe8539064e207421881d103aa011c903805703ea060a0fec32703fa07ec0fc8431008e481c5834d13844a2b7c113840d080a19cc3988bdc8b87481c02385c31a25347e112838d0e3e2b2a68bc22510ee1c6c68b4d05844a089c1fe840315aa1cc433942a187220c8c01a84310542011c6824d1b8d0e112c21c87b3061e1b5c3c74d178f322c22689c0370a6e34260c38d05839a0412680c6d50d450a8601a83230542061a67ec5c50e9d211e1a3873d0ac520fe38f8a828b3b211c41f859c99f308ac1128913064e2b82531c225044e2b8c0d18a628faf089411387d699eb08941138229131a068c4ce4b0780ae07340c14a8d951a06845834cf1834218bc5844ced844a089c11489a50342265a671c14b07121fec09c4cd7844a089c3ba87690d992b9611282270ece1f5e3eb8ae499a71a1c34c807700fe14822e0c41f0b812cee3198b3a999718dc0f64c7d98fa3fca1fcc63707f1331e1de8344997f0eec1a24cbb8cb616ba659c221043a166c0aa4caf843e08740d54135874204d42e9819c99430c1c1304c9d85f61c0a5e3c6d9178d32662c085870d35322627184c4984b131429d84c697431b3c3ce878e971314fc38b4b41879e1362599c01304052c96304856295930c24181845089eb006c27a4aab8e460e8c3954a9d89ca130252ac40f048e2e84122481f8a76207c2b18a550ac129262b992c688e7114c2394a31801e485a4eec9550cba13124edc6a5165d275e1ba83530681274618780e0938708ac1138019016126f638c8e2a92d30d7412249658c1a253638c8e1692071c6467d48ed84560894225843901ce038c016830e90cb120413386ca909708ac112925c906f26bc0a68a9c8fdf1a54115869904520184034801509391fb669286091a0d1fa634a822b0d3208a424e812500d119c66568dab151e371a213cd8f09123292211c48901f109c6651826b1abd08f63aa872483ff0d7439541df9bd6122465541db8456089411380e101ce000425a80b083b3076c10293310fd105fe34a86870d321a3c612856b1a490496223844b053600a414940f9845608941138229000600045a0823d002e049448188ed122a05fc090896503b203e40e189690346334c6c541d98456089448a822911da089c481816f12ce05346698d6882ff08ac092822911da089c481823d001e005c00c8b410002000c2238441089610e464f8c891a9234fc0ec81ff01f205fc4b286290b7e077c115822911da089c481821b084e2c941c8827107c2060c150c2c70149077e211842510ca077a0ffc22b044a24541138903038625a40d18d3882ff0004223823d002e110421c844b003234fc0078c9f000604945a08d490ce209ac6a1826704e6354c353826105d609c41158225122a08a4476817f03b232241138903043603e44b28629164a0f8411781df0f8e10c40ff840119fe0a845558d4483b308ac1128915045223b40b78967029a34da092c23d002e003c0928c9f03b200d422084470032112c21c8d3f1682109c6a446718882111c22584391a7e109e115822708c21324564823283b308f400b8b41024a089c114898f084e18a409281d9045208944cf8227131e068c0d089d113b619c411e8017024a2d046a48229044e263c112899f03b2067c0d089d1000600043f68441087208ac1eb82a90172132423047ed845208944cf822b01c226f405e8cfe8ce31dfc4ee884b0f8e21d44e141d98452089c4c7823d002e04945a084270c520762213c4631a9107660928229044e263c0ec87ef266a1fb441b87e9266225342a7823d002e34e4112899f000615bc338867913ae081c213810093af089411381c30c12353c2ed8229133e02fc259494d8006089c112823d002e049469c81c1038608a44c78b410d2a1a1c347858f13ae18a40ec87c710ea270c4a6860e93871d8c3bf836d13b925360928227047a005c6a88003044a34e40e1860d0e32356a092c23d168225341148225133e089c4c7800f003200040018a31138607044e881a10249270e0008019001e270a092cd83024a2c924e1ca310452089c4c789c3024b049423149c38452270c19f8a4904ce2c9465392ad1b4e09bc6618db4964b08ac1138461046e1324564c2bd017129260208235194d28c66568dab0082099c13582731b8e3284706494d847a003c5a08001044a08a44a68cad02f200d46b4816d06ce1a341288dc6929b000c000823d0032003c4a6822b044e118426484630172048c926494d888e08ac1128227089608a46538179006a357c0b6894d13fe285c148825501c2255c518494d8452089465381791abe05b401a84470456112c08f894d164a2b24148825501c22e244abc0bd1a192536114822502da) (ReplayFast.packedGroup 6 0x16e42df85c516022bfc3b5872f1a3e19cc4ea8d170e36335a0c1c22500ae03f40d08ced044e060c1c48395071a2b543b58acb0e6219cc38e86cd19e2335c1b6886b25661eac32887371601060e115822500ae03f40d0891f07ba33b434a821b044e1a6440c92cf0862215c90385c315da060c15081cf03aa2074678862d03a218a43e2818715fe1b9c01984670f92129c35581f683ab015c07e81a1044a2a9457686990896075438587c907c31b0c38b41d58176089402b80fd03421a1c34c85110a462be20e9d22f0f65073e10d80fd07ba4b3c0c189d510ee206499a822b044a015c0d0891f0d0e089c21c81d5020219bc04280870f821f1437686cd0f321d8c3d9850c830708ac112805701fa068448f83dd044e14cc29c87c50f921b9c37586cd0f8202144b140fd80ae08ac112821b044e1a64225822915be274c4ad81cf01fa074c3b587bb0b8a2e843b78673081a060c60983e1085f1aac38b41d59032207499a81d502010f863dd87ff0ea2305c43486e913aa0c845b741d380ae344c07e81cf0456256c11489d3044a2b7c10d822717421dbc33987b70ee2304c193818313aa19d42df887718121e6c38d8c1681fb073c115895b0452274c1128adf00ae086c113842f07120e541c687670ed62f4c39886730cb21c7438f86cd181218bc2df81210f3603f443a8085010e21345b787c50a721bac60941cf80ae10a421583e503a60f840e783e916de2f4c60b86e9182622fc115895b0a7208a44e988390b7e1714604871f0ed522fe5b786e317a608ac4ad822913a622fc223844b006600d401b8b3517ea24de11c92d70535235e3cd853300b907de193853903ed22de113822b1216297c02b8321064e289c37487c8908b1b9c57247f98a722bec55f47db8a66021c422882909ad03ee112822700ae2e843ed812303461dbc339864b0f6e08ac489862319ea086c114871b0e3a050c56e8ac70b7e04841c680fa8247015c3ed8cf5174208ac112821b044e08a448089fd0ede193433987b70ff21c6c38e814314ba290c30e85bf071a048c07dcd5b0bda17ac6a7856f0da2257441d8835199a1f9c42280fb030d1fe6112822713fa103432687d715ca18843fc87928fb72e8402b8225044e06940d3876f0ce61dd432584030fb6283c1ef87958f2a1fe617c886a8fb708941148227130a1c6c38e8143140a27e43ecc1231ab51f2611282271516068458247718d32112c3aa87168edf1a1c21c87b28ed7015c3b58c148d9b015c11282270d991dae112822715191d9e02b8225044e2f7456681a3148d1bee03984c48db70bac07345f18456089c49b8087144d015e5d080568767141c2594057844a089c0e280571b0e1b4c34a8687088e1a6422584391b3e1ecc1d985f119a60ae416b8d830db6364c22a8c891b161acc35486a51b0a366c24e82931b1e121c56246db844a089c0e28d9f0d0e10e43d983b30be212a437d45f1844a089c0e280571b0e210c66a8da3147a364c2f885051b1d17c6115822712e6315c6008a7b0ed202140438c5516ee1bb461e43b3844a089c0e28d9f07660bac02b8d870da6111c115844b045217c4683807701a20ae46c282d71b061b6c6c986fb01c6212c0158ca5052235746c7826b0a0a26c454f814b04a51bee34386990a351b6e1128227038a015c6c386d300ee0ae46d1868708721ecc26286ed0ed61ddc3b88c208be3089411381c51b46342421c83b300ae361c369844b01764a8c18a43b3844a089c0e280571b0e1b4c6d184470882112c21c844f0576364c03b8d071b3e334c28583af0bce2fdc2b1859108fe363a1d7c22b044a2be44b980bd175d02b61158225160d015e34384390f661f6c3b38225044e07146d180ad0db6089411381c50d0e1a6402b80bb0be2367c17d8523175d015e14e83af0456089411381c51a0e039c1d986fb15822f1402b93350cb21fe410346fb8d0e1a64698851a80af089411381c51b3e08ac68380e70d3a1a54343869908961da435486a51b0a366c38b8d8f0a360bd45e08079191228ec5e18057098a362c24e80850dda121c5b946db853a1b6c05646f9889610e418946e18d32112c21c87170d4e0c3a36dc44b08721f621d7c447044a112c1148adf13a6306432c840d075e304c19385390db6081c3fc933510ae040c385870f006600d437d86ab166a2e5412c82988db7089456f844b087202ec05e831317290ebe1138a5f0db62dbc37486eb182e2ff431783e9010e0eba36dc22714be08940e2876f07ca02143738c170c5e0ebe3cd87c903b902b63ed8767044a089c0e280ad117e1be435186dd0dbe1dbc5b740ad8fb61d9c1128227038a368c14e83af044a089c0e280ad0ed21a6422584391b3e25fc38b87550e860e046c2830f05ea22dc5e186db0d4502b61128227038a322c220844b045227b446b8a910d4602b463d862f02c61e6c08f887517ae1f1c1ae81dd010602141748b82815b089411381c504561b843718c45017202b466a497f8ee61be61128227038a306460988bf0d461b446c986f91b3d1f6e1128227038a368c4be897f0ee21f6a684c4470882112c21c845508ae3422583c00b0012038a57ec3270a722bf23edcd85053a112c21c8d9f061e1f6a4bfc225044e07143bb8da292fb0e041a3497788aa4a8a4afc6d112bb01cc27584c48edf0af411582270172)) (q (ReplayFast.packedGroup 6 0x33f4253885f08ce20d456e81210ae103465d08057008e33d411582271202034401b8a5703a2187c30e85e114b211840e78a5c83a3011c02b8225044e27f4115890119ea2e843b78673081a193405283950b8a1eec10d81d119fa219c434884d13aa14cc29c8a5914c21bac3738a2883a3089c115890100ae011c67a80d1006e295c01a8a15044a27f41938321063a298450f8a2f0d861b7c0e940d1844a089c02b8ba10ede19cc02389fd0c9a08ac48080a519ea0e542e287bb043607540fe8a6101a210ac1908a1f0dd61ba452c88d70fad0346113821b19ea08ac480822513fa19340fe8a61081a034429981d1108a29620fec3270a7203420eac22700ae2e84023861f0c3a177c2f08a591c76138c2328e1683a7089c023805703462254223844b00660a6412c86a281a30344081c67d0fba040a0e8c22b044e240410d86770a66296437586e714521f5c4ea88770f31060e3578abe81f70894115891304361aac36180fa824700dc29b80ff83fa19f207dc7f915c1029607f804700ae02940d18225034a2b8c34c844b01f633e4080c6c10e2d03ee0528057008e06940d1822515c603ec3eb83e90c461e6c43592b3044e2e843b7867315ca192c08084250f5504060528057008e06940d1822515c603ec3eb83e90c461e6c43b822717421dbc33987b701fe086c4ea8101080e1d9a080c7b7044a228c10d844b087227542058ab704aa1cd4359830e81ff011c02b80a5034608940d28ae30452267411589130c462a6c1c8803501f61f5c1f4879b10e20b1c40584a315ba1c7c1a58ac6814b011c02b8123014903f61248225044e112c21c80bb05fe0c544fb40a5844a089c53181a71419011e02b822b044e03f452f890b008e0c9c3e480a50ee21daa052c0fd008e015c1138a5f0456242c19387c9014a0c8451386df085a08945048229132e227c2e280ff030a052c0a68a51150a1cfc35140ff81fa011c45b86cd044e08ac4858321144e015c52f83270f921bac53a862b08561f8422e80ff0f3103460fa81fb266e0612052c2270456242c1918a1b0452265c34c844b006e0f845354047844a089c07e8a090452265c115890b14be227c02b84470896060c02381f5014a10a41ed83d9144e2914371871d0ed617140688185006600d401b8a1b126e29aa068c22701fa227c02380bb044a2824115890b017a28ec0808a5f00ae19cc06881fb08020be43ef41018d0e112c21c85c103a5029605280d1844e03f4112805701a2297a023c22701fa297c02b8225008e03463b1876f0ee619ca023c183044e03f452f80570452265c115890b008e00cc01a8a1b014a0f6c1d683d9144e08cc52286e314ce08e468680d11b510296114822701fa265c0c181010ed60e543dd8a5f044a2824200821b014a4af4114822701fa265c0808cfd0ed50406114822701fa265c5d0871d0e36291454181430fb1011e113822b01fa242c08081030fa64acc0238a5f044a28242008229132e015c0e8876b101a052c0a681f914a22a143d5873d0ce507460c1822701fa297c1128a090802086c0ea838908620f640e84389844e03f444f8057044a1edc64a867305931b3c150c72d0d450756114822701fa265c1c681d18e3a29120e7c4671c2d060e11380fd044a282402b81cf0ce6060c07f866f14be1b341ef84010f29073e113822501fa2824115890b113e1a1c21c81cf017a28ec68d92a50f65073e07e82270d9a060c3138a83044a015c31587c50cde297c1ef87b9020228242008229132e08ac485821b19c62944398876b072a206499a8103006600dc5368a6a83071b340c180ff8ec61a1c21c8225044e015c36680fd01fe297a0c1c22701fa297c1ef87b90202089450484010452265c02b821b0f3221d443b89d507120e541c68a510ed6291439886730cb221342df883e8203089c07e8a5f044a28242008229132e08ac48580570436112c33d86770a6614e429687c50f9229ec37586e70d9a28a4080879910ee27541c8839514361dac3608b888203015c3438225044e10e43b180ff8ed21ecc33940fd80ae08ac11280fd19da068448f81cf03a2060c21283b507fe34143b585c502021b34678836d10e221cc43b82c7266a07540c381fd030a0734296806b01fd075602b80fd03420894115891f19da073c0e88183084a0ed40808cf10d9a0db443a85c315da21cc42b83ff15820ff456a8033006a2a9463786ab0d862afc3e4410180ae03f467681a1039e07440c18d050ed617141128227080619cc1ff8ac107fa2b541d8822b123e0f74343821b0d3207543e4853905421f043768af3010e18b4164885b008e20b4426810109ae142405d84a90a422be2164c22b044a247c29c88a70d0e112c21c870f0d5e2a943d982550e764a6418742a18a72021416488072572011c42981050e1e00cc01a86ab18de2a920eac225114e08ac48f8687044e1a6422584390dce1ba457980b90e2e1ecc04386a52532337a0e8c22b044a015c07e81a1123e089c3de87b90f922c2437386e915e602e40438c84839f08ac112805701fa068448f8687044e10e419083270f821f2436f86e9039e1e3c3d941cf8456089402b80fd0342247c19387c9044e0c843e086eb15e6021c37486cd0dbe0c7456088a70f1a143467d88430dc21a8a0c1c22500ae03f40d083dd19da086c11381830cea) (q (ReplayFast.packedGroup 6 0x1caa067c2f5248a0af4067497f8a16256a4b9c26d01a9258e179806a92bb120498f44f989e213e245bc2bd116d256e17d806a92b31a6c2fa85790ab924de28591dc923f0bcc15749138c1a1312141c3010505125e31684968c5708dc1a4862a85070c14141490b820e02c2480c48d02f209bc02048d784de093a45fc507101922de26485ee9147141c0354895858608da448c66b042921f613682ee90ef13245e548738a1e0bfc03548698c1a131a433c26b0469217e2878c9c90b7166c42bc50f08fd214e11985c3055d211608380ae90830d2411a483f890e3aba41cc4a300c520d624487d2905b12243ee481f87a20ae240cc48d08f520362f484b2901706540304807891211ea401c38110051ffe2b582f88ff312343e947e189fa037a384c48d04e64be2193c709064d07560ea83d124e6275c56447df890e1f762b584628fb70e0413247d9883a08523ebc5e90ab10c9e19384608fab121c3e784c90e12130a3e9c59b08f91f267cf8f751f4a3e743e2c59b0c391f061b88264832b06540cc85d700c91eee2e3858e8f6b19fc34485ae8f5b02bc059864103d91eae22892db0d2a16ba27cc4f90d351e6e136826b1ce11e561eb83468eeb0cd419d80b28edf0eec1f982b88ed702bc5ae80b68ed3089c11580ae8ecf072c0d6475189861974309474f8702097a387c38326051c2e20b80448dd313c408980b28dc706dc36346df883e1d0a366c40f08a1144626f85108d8f0fbc0f646c5898e3094515428388a20ddc14146c18052098a141c28304c51aee7c78f950a0a3e32357c39b03311ab61148227027d19ee19681188cef107c3d9467585ce0b84228467386fe0d0a337c2f5055d19461db92088c970bd47e0464787a2210a315d21f06811886318863909891876243847c8c33005c0a2461782ee01022f0c3d10689171600792488b870af462445c18c0e0f742dcc81f098d14e62f484b08a6f0f3c1a2453388ee12ca16cc48908c5075616c81d48a2313a434d450d89fa30fa284c13f2516051a26bc1cb057a02da253c4c909471204230449784461f6a0dcc1b90569061e2df818688bb1ef43fc41f7844607da227c22315f910be10e87d4809f000402741e580de0792216c07f188502d603880b485ab104416a41d38a76074a215c4e313b9076e03981da8773003c1dc4429860a2de2212c00f0f69058e3dc8162881b1a9436244038d4a1b1a200c02d19410ffe3688c88852f007c2c692c6852b0a5c222829487fb125c52443e980e62a721f0c07318b50f7e1cd895887bb1b544f143db80ee2b9a1ecc077168d0f0622b884086db18bc1b642598db209620c1c02f0305029620a80a4876319a46394219884208621cac07b16610e3603d87ac87130e9c43e434b8db2113a053c63d014d0c9e26484c286471b4c16b8241048e000c00982b718de0d0a17cc48f08c509ee131826504f609e4628425980fe13120fec3610481075636b83c083a714f423841cf87762b220dcc2b700ee06e20dfc6190cfe185a0dcc007031228440dc816c83071aa40df412387060d0a07fc3390d762e2207dcfd91fda14147f040d18d3a136c238853d098502963c280578cbe1eca023c225044e015c07f8673008e03440d381a501f602943238a070e722244917876e81f71d8c3b740a580ae011c06881a5034e089411380a501fe19cc1fe89fb044a089c448868708721ecc39d922e814b08941138057014a011c06881a50452069c4c283950b8a08ac47c87bb0d2a086c34c812303061f041ed80fb0c42187c30e8a0f140228143738a0b03ee1aac356931713fd03ee43b82250436089c33e879901f6283a0c1c2270456089447c821b030619f4299853914021bac5054183844a089c0c14123814a015c02380d1034a08941148227034e26141ca822b11f21eec10d81cf0f82048c0c1c6210c3e283c3768a008247015c1138225008e03440d3821b014a1eec0d2822b11f208a44c28395039e1f042e28891088e112c0918a0f01f6212442b86e30dd2282c19387f90306207435589f307b227e411c81d18d461aa414941cf87b60c844ea4123814a015c02380d1034a08941148227034e26141ca85c5045623e43dd821b07be1e644ea8875064e0c844268a0b0f8214cc3758a0081ff029402b804701a206941128229044e069c4c283950b8a08ac47c87bb04361dd4325840301fe283c31083df0f3221d443b884d13aa14cc29c83211402282c37587c081ff034420180470c961dd40528057034a08941148227034e26141ca822b11f21eec10d80ff0c3e280437386ed14161f0419383db256903fe02b804701a206940d380fb0806192c3ba80a5044a08a411389850b8a1eec10d92e281f7089c115822511f214cc29c8a010dce282a068c0a50f76011c02b822b044a086c1138cf50b8a0e545d080d10346188c489876f0ce6192c07d80370a6e048c07f884d08560c8443a879b0f821ba43eb40fb808e08941138057174203440d1876f0ce6192c11589130c46029467a85c50f76086c07d85330e9d03ee023805701a2068c112822717421dbc339864b0c46029467a83950b8a1eec34c844b15b603ec07f86e70fae10bc3ff40ff844a08ac489821b15c233e429c80fe830f04840c38571106a1f8207dc22515b62b6411589130b8a1eec34a8699006600d454d846101f6) (ReplayFast.packedGroup 6 0x11546164c938e7e0d0a41cc0470d2a1a1c11284410d3210e441c4ab99ba637cc9048e42922b324c65e84891c4520e60f283d68157143c24480aa89ab2ae4055893d01862452055c22b044a135204dc0ab013613242758d708137116415e84c90d321a3c25484fb05ca0b74372809b107236546d68d9d16ce34326cec6870456089434c802d1b33146c0714d95a5461a7c00484a90d0e1a6422584390a3623b41898b4d04c1364625882a51b1b176c1d580469b1335ec5858d0290731a3c34c8459095213ec05582dd05ca132425486870456089434c844b08720c3c41c8d818a36039a41cc2bd1b1220e46c04d899b722c2c6864d819b022c2c6608ba31bb5360664d8ba31a2120e641c80251afb35f47138b0b1a3935f65b38c1f1a5d35c615e8def1ae220e401480251af3373c5c38d20907308ac11488389ae332d423084891c3516262c185890d3530b60128c2c9adb10541eb4d678efa1c926b1c34f0685356634584a49aab16343944d51868e00bc21b8411092609740c492c88c7b18f43634add88262b72698c5cd0331347e010824516f6091a63cc38118f24c9a3a7c6a90e9d346e35483811a25345e1ae93269a27098c19582649a130fc41eb4d0587420d0a2e6c5cd0ba6157a67ec5c90939046e19b811a99f33ec47db85051f5d08e611c872a99eb171c31d869a99e301bc039861499db085410b8ce9805605ca671c02702d9298e66b90ed14c6474a66bccd723be17b48774cd78bd2179c87a48bd88aa22f2669c073001932de1958060994b1a743774ca188aa1a8422986f10dea19042a284fa992b0ccc1744c8b87ea0d125e0c417081e2f025cac32d056d15362a68b9496ef0d745bb4c8980e604f209dc33f0ac6158409d81c5038e01d40b541f187ea07c261cc3f5187131ee2bc856098e705840064c5187363142637c409040d1b361cb86cc98d31a7c0048c688e170e5c40f870b24e5316e3ce86cf17421e2c32f86310c2131661ba83510685315e1c3802f04c531562bf89ec827f04fc0a2863d03dd31462e6931a98932d8c1b38343188b0d245ae4c43822a0a3424d80689843308461ecc3d0bd217ac8e24c3da39617b48df4c21a1d643942f390e29833454485f85ed2285305e36c807f078a4aaa122c021048930562d38562944f289c8c190cb0bda45da513ca270bd6179c8644a27944e43425adc62116b5304e03f86d9056d30261a78c0186ea0d0a5fec6330c292fd61ae824097bb0e0c3a44bd792de16ac1c1812318da04d40b84bc5978a06fa5e9c371005e2f241a14279860209e25e6c3810d521d225e4c373074205b25e2c6130c662f1a5e1c1c115bb10641a3435586aa0d1213cc27915b92246070889101c92f0636982ba975f190c0f74b838c7a07b256ec2cd17061a7456e425d805e0dfc12e4ba9825e07b25cac33b022d2e0e166830118a52de6000835d06862dde52a834496e709ac674804096df157c0008b0696bb05e409545b98d3a16e42624b5b8b8e1b125a3c6310b8e196c34d4b07960e4b1a59acb5b0e512cc626684b096131524377439d872e0e743924b0788ea2ea42b04b05a58e11c42e38bcc960313942384afda3260bfc8a94afb85e60bec8c04af98bd649622e1c26b1746170c1274af386be14c2576c2c3170d27ee039807d1e1d036e06d81c8815302a409b8c3a85071aa414141d580ee07523dec53d13f5061e314818688bb088c22e444f8f7a113a0fbc7bd03ed10be3db842e81eb00a407a45c18daa1702374c00f0dd11f463dc87d0860f01dc18348038d52200a573c457253126c636a89b0903f1b5c40f442b8da210aa212c0250849244e03e891290d301f4434468d805e1a32572c00f020e00940324ae385d60322570c41d06292b7e06585db075607cc0e442cb88aa0b2a3e0c2eb13a90f6e3ce87888617022401f43078d5200b418383db0f820c2a56ec24118b2090a56dc4550d4e3402360c6a7050a1b02145c28b00260912200c07705710c2e200830706162e6a56cc45526812b56367838e8d9329143644acd8f3a4aa2565c4b50de52b1e2a9847c8a67118c2998558958b1b5c3ce8ac185ba1bd2524c6d514911b2623d86c9049d244e36a891290d31b544344abf8b3614e43eb845b0fa52ade1a4856c954b0f243d8878a953b0d2491e4a9b8d524a62548c33517112a3638386f295171b4c8ab4a858da61b4488f430b870a0c2c1324a838da61b448cb4a7b8eaa1c8a53ac505101929b628280de94d71204114822b00c6109a533c6a50f2d298e2f591d894c31e743774a5f8586491252ec50b10192966420834094af1cdc3944a5186ba03a2524c79d143d1b2613386c8948f0bcc7f44a1f8e561c943108a1e932f15944cb4a458e0e1c0a521c2bd0de528ee3ce872a945f18440234a2b85860a92514c83d0b3d289e2f4917c943f17442c746978d2e49ca429c26d10a5286e33287b2942b1d544f687250c76163a506c1f502b1282e34e87550e821de439249ff8daa131a4fec7550e8527ee34586830a86184c26049f98e3245f207acae901e927ce38c90c091031c648574139a4e204e41b2888093db1d5439449e386ba091a4eeccb704a1275636b82ba85e31c648a8427d8e32451207acbc901ea09f41788263048a0ca420b8c9108a1274e3aa874093631b5c8d2499da2fa1b5c8ab49978692)))) (q (q (ReplayFast.packedGroup 6 0x28ce68e847d193612044988489126a346249dc68d14d2089411483830d72338c1a383ab1276344468a92091a5d24ee34a8699127625b624f84a5129f1b444ed493b889610e4186894f09aa11c425a893b0d7e26fc6ed493b8456089449d49358d4a24d423844d5800e115426a8941097a0e3a4a7c22b044a253c5c580bd159d135626a89410d4a30dc49ac45509721a8a484c4550d2a08ac113869900aa205404d849f096a12e468c84d50d461a944a0470d921224d4045896c84ff08ac112822704fe1c345c68b65010a28ca5c6c0bd01822bc2534c6870d1e29a4308870f0c1d2dc61158225161a09d2534c22517ad108e34a86990845026e11582270ed2026c0584a1d8df202f450e4423893e108a4b0c22b04522e32497c22b044e24bc5348961010a2dc26e0c6870d1e01ec16586149b7b02b405c4d918d2a08ac34c82291b22127a6d7c225044e01ec0e14a77844e08a42be8a769b4b138c238446b88d615826bcc48d1bad24b64968c9a9263326c2468d2a925b143c66040fd9b96389c343822b044e1a6422584391a3a148c18a82ff01fa23fc05f8a348fb701f40e046b9844a08a46d2427f8456089413f86b90fb6022c48880c312591f6e1158225044e23fc06188f88d7308941138089017e021c4fa427f82de021c6bc416f8456089c498808b120902b60b786b90d0e1a6422584390a3602b418987db04fe1d3a3edc7db0002112c21c86870d32146c05683130d7205bc5748695094a36f426a894108e213246e08b0b1b5d370665a8dc11c3536f635c816f15d21a64343851b015a348464d8d2b1a5e34743a688188fb7112c21c86870d32146c056831302de1aa43ed4daf9c4e33046de8e4c815b05bc354822b044a00b407180ad1b5d2f7e112822915d627144cf815113b12bae5758bdf029a2b3a575c14f02962baa6e8c687044a089c3478ab50c1e373603a81c29b9332d40bc8d4e9b8b36246b74941928224547014dc19c6636f634a86870d32123428e84a509a936de28d830f01cd36be03a922f1569250648a8e0d091a32b20b7c941057a05ba4dfc2f31bf505be0038daf044a08a44df816f1b6e16446e78b0f1b9526fe6d789bf05460bcc17d8dda95772aec70d874d1c4d2aee283850f1c6d26fe2258439061e1a1c34c851b044a08a46f78dfb1bd6359428386bf137e2aec6dcc14d08fd36de112822902da0d9c5c38db3a48637ea6d7c22b044a1a1c34c851b089610e418780e71a2234bc9228d149b4b0e0c0b64d7d844a089c0e04d79844a089c51a80bd14052e36013806292831ae434384470456089c2208699089610e428d830f11da0b946bc8def1bf64a4c68a8cdf0e9a0bfc51a8941010e2e326bcc6b905ca1a1c34c851b11da112c21c830f057a08ac1138d791afa36947138ddb1a5e33dc28382f31b5d36966be844b08720c3c11582270e9a36946888cc905ea36be51a80871281369635f82a2971b35f46f74ab58d0e110434784391b4924ee5c6893b017e2ad26d2c3d70c2a011a517c6870d1e18441e9860e8d7f111c220844b087236ba35cc22b044e110422582e9145e028400d882f016201bc6d08da50d9e114c35186950d32129435c86be9b5f0bec17f9292962f08ac11489bf128200d458b47e98d2a1a643f44da58456089c00d80b108a601bc6d086cf0d4620bc34c844b093236ba050ca2f08961104174822b044e0284058800b00de368436786a31b4a1a642258daf8e2e1afe3ce8ca4875f08ac11286bf075d3696225844105d228bc1158227014202c4005806f15aa36823a6c5050a16347207cc22900c64b5c03040a188961104174800f057a1d3405080830002000c34a86870456089434c849f0a3603e4071848903be34745cf8e268143329c11b8cab069202823a6ca2f0896110417482bd1bce36940368d190e9a381c2ed83b31c0536961158227016200046f38da50e9b1d340234da59c0e176c11582251c060ecc68c885d01c53686343868f0c2a20e26c8c061050a12726a5c687044a089c34781c303820f543074a2f84720af4264844108960ba427b8e071b22379a3f4c6a709490ab6343868f055a01ec51746e5845608a42308481169a01a211cc2391a961b6422a86a31b421b9422c823905ae111c22586a50fd20a4c3f74da18472352c6cac455132f1aa435946e58472352c22a82d70992265c6ca86b30d4e1b926cac4551b2a1acc3528c351b69365661a8a671bae0af45d1499784720b5c37684c9194e0af411b899708c935c61e892990f161cec1a34d4b84721164100c6990d1e080250fc7191afd22f66d187191b2d1b9648a84608d7b09cc1378da687831a1c34c852284731164112822708821a64347844b0872026c17484fb0dca1bb422a8239078212d425b8047038600341eb823f0686494439d8788878308e4220844b01361bb4372868f0d32116427d82e90d7a000c263823f156211642208439143e0f0430383d700bd1af622a84410872003445e84bb008e0f5c3c4835d1a960d0a11cc23901361bac372868f0d32116435e84fa89ab08ac11284d48d7b116434a86990d7a127c20646bd80021154225844105d225a4223844b25460a6211cc68f0d32116404d84fb08aa110422586ed0dca0ba42648bcb045608a435e823900d11af634a8699093a1a8c35e8722997b1c8c399855e985b) (q (ReplayFast.packedGroup 6 0x2e4441c8cd10386000c4ec89b51722011c08f83ab054a35924ecc2c313c6357a4dac11f0962176c356804707a235fa256c0e309fa12b235ec0770d7926b608f850b1af51ab608f85db0bda36bc6ae42438042090c35680ac930f114c34384470456089434c844b08720a641018db692db047c2668c371add259e08f84e3095e35ba4b0c0851469249e08f89271a6d248e11282271245028616e80a092af02c449ec2390ed124d608f8cd11ad2003c2118ca2813708ac113801906d6026a492c225044e2492495c60903b109360e6811f0352023407780bd168609346b04927a47a3572492c0750381060603b81809247182447dc07d038523de27e925491d7060436b844b087220de18a82ba8db7047c6c58d1924b235a226ac4d50b6f0f444be44d58302112c21c831524e5060611582250302009434c844b0db61c5c1ec86d70d2a111c11487ef08e60a4c0098063093a0b5c27186f281f308ac07c4181830208ac11283d90dae047c22382270882112c21c84d50d1a16dc6b086db05323044246826f124e285c41b8d5f06d60b5c6688085162120de2258439088e047c22085b70db63044115822507b21a5c6b046db8d7a31022dbc6bd188216da35ec455001211ca2dbc18109aa16dc115822507b2111c225829912521af4115822514fe093c27e86da8d7b2504223844b05321af401086ad85ae090a2dbc6d70d1a0604115822507b2111c22585b705321ab41e8881f11d620dc35e805f12d120de1128229106d23ae115822912ce276401a8b3c8d5b047c34a86870b5e115c326873f253116de36b83d1008e16dc1c7468d8d2a1a6425289db093d19361e8834689ab13540c045b788aa115c6a5823089ab08ac11283d91b960e541e89273008e0bac118824f04de310471144738d0e08ac11286991b310c6e1e8804683031b5c1e8822b044a0f6465482bb05d6489a08fc11f03020894114838317ae338c1a38cb907a21352118c6870d1e115422b861083430d7c356411f86361a340c083950d0e08ac11282270d1e08a41188d85023e00e401d85b711be238423981a30342372c59c88f711d6122466e83d11b8e015430a411f8d1a08c418d8481023e193414b8dc68c9b08c4346831b0912372a239c31b0d1a29dc326411f8636112c3468447006611cc14888fb03020e541188da71a822ce466e8923023e08d2491c31b11f61a340c083951b0a1a1c1158225044e1a3c1148999034606844da89ad07a2185402a864d9b9612246e344738d1a06041ca823106361204115822706d62ac466e8d411672372c2448dc7185211cc2648565011e00de01b8128846308c418d8181072a08941148d8f091a19346cd8d07070605c42c88a67161e364a47dc22b044e08a447d8037130d16de18d8181072a1a1c1158225044e1a3c11480390076237c47081a3034223dc2db88ea84630c6c0c083950d0e08ac11282270d1e08a411880390076237c47081a3034223dc49a88ea921f2ac4484423188961a342238033046227741484231846206041ca868704560894113868f124623ec48781a103462494495893587a22f5c3094923863606041158225044e08a401b89871332248c1b58ab1049e193405e8cc9039a33fa491c24f0c9a255a118c31b04d6112c3468447006608b41488181072a1a1c1158225044e1a3c491803711f6243c0d081a3124a08c4495492383020e543438225044e1a3c1148987133206840d189ad136a08c61e886150db201fc0c0824f05d60adc15e823111c70d24091431b8636238a490c0830d2a1a6400d8d3491c70604112838317ae0d1c70f83d113791ae62bf855e8c9b06041128229005601dc5b8836702d9135638c8cc4863708941c18229089205c217ec22b044e003c0584275899214e20c0c181000e1ae20c0c68d030209d405684d5008e0eac35c800100561da46648cdd24be337a0c0c18100561ae20ecc225044e37320c0c93509aa011c1d5896d127a24d413a80ad09aa0524223822b044a086c1138441089610e4114868d061a0a444b08c8d252632ac6d4826b01de24ac47d88e3121e248c490862307ca068c326831b05fa076410281810ff5258649a868d09aa011c1d58a2b24be369a49ec93d126a111c115844b0452009c00a896100c212643468292937f1334257493d926a135402383ab127a25b66868a2b1a2924f613a844b08721a34186868f0d32020c27d80ad0d0e24ee290827e926b0d7409140fd81fa363c484cd4d039a339213ac4d5008e1a1c112822708821a6421c82750d72001c0e183d70daa148c26346bd92121af46eb49299b9635e465446bf8456089448489290d7e248c05f8a968d7f1afc4df49298456089458b8929017a2a7a484c26b04de36d213ac22b044a112c21c807904ea1a3418744d58456089422584390d1a29a426a8079061e09d226ac225045213542c8838302e1135626a80010d7113563468a69044a08a449d836719c613546e58a3310ae376a26ac229044a24ec1b38ce309aa32c4496847e89ab1a3453482290d2a089449d836719c605b42258439061a001c4848a3304561a645b28deb19ca0bcc07784d512da24f226ac22b089610e4186822911ce111c24084d5007624d414c892296cb1a345348229044a24ec1b38ce302da112c21c830d146611fc23e850f0902135424689351c99) (ReplayFast.packedGroup 6 0x1d4e1d583450692011c2ed80a10ea60edc67d8d33055a07346ad8ab1112a1ac23a9c34919aa22541ae8d8281bb0eac1a2835f01b91be66c58e17076e379a358cda91b7e0edc6c140dd8d0e1a3c1d58047044a089c0e08615068e0d9c06e8d8b1c2e0edc6f38bc706961d4c17582531b8d0376343868f0756011c112822704e2070430a8457088e112c21c86b10db22f1c26c834b0ea60c5406e800d00be0e3c14987ef0df2008a3a9c2250d0e08ac34c83d90a451ac61d58347044a089c0e086b107021c0e6e18d85076e3782358c6870d1e0eac0238225044e09c40e086150d62115c1158227127a02c4368838f0df3245449046b181420eac0238225044e07041a38367068a0d242ed86b11b46356c67d81cd0356049c0fa8179029a34cc662884b13de38aa358c249045608942258439061e1ac447680e109fa009412986f9076e37ac0ef847a8df3361c17a8d9e8d631ab41db8d072486367a356cdb31a290ab60fa81aa84e3011c3438225044e1a3c30987db0c1d0936343868f0a9e179c30783ae81ff004428940ab815a2b32050c271072a047c050824d1a0603fc26480ab08ea006c6688015194603bc5538d370d5a0af44ef8d5c81571ab4138811f0142093468180ab1ade1a1c34c868f0af635cc1568d4b1aba18442f48047055214841d746ad823e028407f84c9159a35fc356857b0e051ab608f80a1015635bc07f822b044e132405c8cd1159a09c43698d7f0d5a11d455380031a6e0ae41d5924b135909c608f80a1015603fc264822b044e359405680b919a209c41618d5f06ba2c7a138c11f01fe132405080ab015a35bc1158227017233445668d7f0d0e1a3c138800308ea15ec6b9860f0bce17c2138c0ab023e03fc26480ad159a1ac46bf40a1823e02ac6b780ff099208ac1138d69099a334405c82e50141093608f80ab08a6093413882bd045608941ec8d61088e110422584390da60b5c6af89db07c63042138c0ff09921a6422586d30de60e3c38b424d81fe1324343822b044a1a640568acd156a374403a857b08ea00046cc40ab823e02ac37c8d73143e1d4c0558021023e0d7412382bd06860d9c1a283ab12d2099c116893504e2163469b8cd101fe132448989331aba093468147538ea602ac08f893504e216342b28cd101fe1324220844b1abe1fa44898933124e0d241a283d11aca0ba416188fc9267047c07f84c912263574055893504e2163469b856519a225d42ed924b1626249a47ec22b044e23f411289f5023e287468147e9823e35fc08f80ab0df21c0a3a9c0ab023e24d4138858d1a6e1be46b98cd101fe13240e68d5d1226287a138c6f9023e334407f84c9045611042258229164e11d42368aa70006005469b896d04e2021c04581cd1aba0e5417488e5024224ca138c11f1abe334422382270882112c3a980cf072a1fa46b282e91ac20a441618271142525b624080ff0992047c36a84c309fa11ec6b5475381fe1324343868f0c26033c34e84c48df303fc264857b08ea11b400a80cf0d3a1a32067c45518cd02ae08f875300f2340c03f8d65000e000c49a8cd101fe35a4264844108961be44b6827f05d208b40678b431b2235ec0558d6a819f047c6b080cf1af525b63a9807907811d4e08f8d690da211544e88d030d46047c6b5893519a203fc264896d09fa047c1158225045211ec2408487091235dc65186a7004a01a46b080e104ce1d4a4e8c11f126a334407f84c91ad225b44b3c6870d3202ec291493581fe132408f822b044e020c03980b100aa24d2358c6b11ac91c0e38c8d728d63047c1128227054a03cc1d581c11ab903fe08f80ff1ade1b4408f8d7b023e1ac468180ff1ade1c0c17582fb05fe35946b0807f056e0af44b38d690d0e1a644dac52312a9259e08f896719a2024465186e516851c0e08f86b11a06259c66887031ad523de16182a28e07047c223822b0882112c21c82290a1e11ec064848101de328c0348267049e3584014828500c6304400a8c771ad11ac608f822b044a1ac41ec8d6501fe35bc03c802d01c235ec07184fd05d61c0c15382a30e0e0eac15e8acb008d1ac608f80ff1ade35ac03c845511ee047c07f8d6f00f208ac112844b0872000435889d091ef08ac11489b5004a212c47b8062936b047c6b0822b044a328c4da84fd01ce0bac127826f13b126d608f881913b11ac608f80ff1ade1b6403f84550456089400089b51a060f6407080e31ac20bac6b584fd1af6093c23d87030d6227661c78d76936b047c4da8ca3002234dc00a8d6908ca27642b58d7293b3047c07f8d6f136a328c0098d5f002a35a4232856513b20eac26c82bd0dc9276608f89b51946004469b896719a20e546ae85610bb6492a4dac11f1ad6047c4b38cd101de03fc6b786d900fe024415e82b705d603242878d7a935b0e546ae4967823e03fc6b7822b044e020c02a80731ad224d44abc22b044e255a49ec00f127a0bf207fc0ff023e26d425480ad12ce1da40368d8892cf020c08f801b126b24d46b546e1801600143b442438456089403680e300021da207fc11f136a3594115822501fe090c5918b3f01cd090e254811f1b8903fe08f8cd113b226d46b284a9015a08ac11286990d1e0b0c6af86cf0f3a1bc437a84fb165e090c37080ff01ce340c4d6896693b312a44da80ad023e35941128227156a))) (q (ReplayFast.packedGroup 6 0xc6a118c0ab0135037604d80dd0155077e566809a81bb026c0c080dd0142077c66492590bb60c6a0efc22b044e170a06ec09b0456089c1d580dd03be06040ec82311992344405c807106d60af417e8670846308ac11385c3008e176c47e8cea83b30eac4be40dd8756011c04d819f0462176c223822b044e11042258439053a02b405c8ceb068a12cc1a484fd03b2037464b835d19b608d41398cf3084f1a9c91741d987560d1c1b3834519ba24d45a2829f04a503761a4844704560894220844b087208a40148ae919b608d413380610006038c493409b8456089c0ec80dd084e026c0ef85c319f633ac4f88cf70a0a339204dc6bd03b217c406e8427033e026c5e384fd19ca11ec2438a6719e51af60ec85f101ba109c0cf809b04b22f1c03f822b044e02e41b58957127a276415e823706920d1415481db0781026e343822b044e1104347843919be0f5c05c883919e2026c1a282bd162a36a2213c1d90d7a109c06e85f103b233546c3807112ae24f469d46bd81ba0764115822703be0e5466a85c385ba02e20efc22b044e36f466f40dd8d0e1a3c0ef85c30c2a17c406e8d931b46133425885e70ea6365a06ec1df0b862ad406e85f112d61af4343868f0c2a278c4ee87530a6a14e472449dd81ba17c40ef85c3156a1a1c347861512d61af44ee49e3899a277671d89dd0e3238ba4eec5630ac215940af8d4f247a0d2464986b292d71a1c3478615014225ac2668d931a4207d44ee81a90ac6073404585911a9e283455883671b622c541a1496b888e1104225843912d6277c6c98da317ee179c25849df93a2277605089dd1c5e242472449dd8142496457c85e91c75274669987191a4925ae343868f0c2a1d4a484c5ed24b1170e0ec808303be170c1ca8def0be213343a985db03b2077c1ca8def166217c23a9cbcb0ac1170e1ca8def1bfe37cc2f3875283bf07640ef8427872a248c6ff87191be5077e2e181df04560894220843907b20f5c4be41df8b8626b427e80dd03b217c421c86870f66109c48485db035a077c59c8dcb08f6122465480111859077e2e189ad09fa25ac0ef8250935b01e45e388ec83bf17c42e189090106076406e896b161a077a484c25913a1077e03c822b044a038401285db035a242423d81df14ce2502484c90919622ac41358dac92d7028404180dd088210e41b3834706860f5c12c85db035a06bc0a8847f06be2422213cd871b1e36145e384fd084e0d9c23d847f090e16446cd86a50e91109e6c780790456089412982eb01c20094213847a8b87170c34381d91b0e1a642918bc68b87076406e80a1088210e42e183d71a2a011c3fdc5db24b1170e05084550be2037412c807f0db22f1c2ed84fd24b234749258cff156206bc68685c31a2203fc9938a13069249322e1c0a1045608a423d85c3090211fc64d806902a2252a338cd0d1746326a2f8c1d901ba1a1c3478de7072a19c467085f104b22f1c2ed861309fa1fb61ca8d8b1c0611fc92585910d7235222f8cd8b1c2e1a1c11582250d1e381c30a85ed008e1b6c25984b1035a13f404580e7055217c2338c1d91bce0e546c58e1701ba1a1c1158225044e1a3c05c8071016200043388e070c2a17b402386db05520382338c22b044e01c417e836b044a09642ed86db07b2076c1758670840f07d468c41d9840e0a7406e87fb156a381c3f68d1903b2176c497c22b044a27723f6c20701ba1fb2488c22b044a089c55689f5010e24423fdc20701ba09fc68c87ed854e0bec709427f84fe00b46e382a705ea384a13fc079045608944974207853a03741158225135a09fc0568ab50fda081c69080750ff624be5f480e08ff71a5434c80251c36127c4978cb4840f0a7455a80ad099a0a941038b231275081e266819f040e07642ed8b30840f0a9c64380a10456089410d822905860afc1628d0d156233fc3fd808511de081c48b47fb8142089410d8227045228044c882078812195c103817b0ff524ee115822712d62dd40428a6e8fdb09fc14e80ad135a0374343869901760a9c175893a84ff037415382eb13be26b414e80dd088210e44f1827f0fda09c41eb807d186d1fb614e84410872153c49183d7008e176c3f6924b19fe0a9455882c31a1909fe04a827e942f387c4918d8e9427347434a8699093e326c497c489125d278e1e089df81ba08ac1128079054e0bac07380e109fa00b401289df05ea33044038e2693bf372c4038ca893a3110421c804703b20f5a4d6c0dd13a226b466489df054e01e4115822505d603840168cf705ea33724efc29d0456089455a8ceb03b2176c4eec2a705d6217407349ad8456089c4d649d9994e108c6d649d181ba08ac113896d135b025405c496d8ffa33da499c01102811ac611582250452030c06088e081bb1a1c34783ab008e0d1406e8cf112661ac449ac35d19b11ac61d5804704e20d1435889230bb624cc49a8b3107560d141ae8db0926b0d746d549338756011c2ed827101ba000c343868f19e2001c6e086b1124624943a989230d0e1a3c67885db0fb633ac493ccc911fb12cc3f4c50b19ed1f6e1618b448ea7379c66f8b311bdd1ac61d58271008e037400180071b821a1c3478cf1068e0d9c1a283490bb602842238441089610e430a86f900f21d4c6c38cdf1a2a28341568591039a157c6a3856515621ac411b808b08c9) (q (ReplayFast.packedGroup 6 0x1a3c34c8035010613ec4918d8b09920af404981cd1a922ac43768dab046e0d242bf872a812300d4343822b044a1a64347854f02fe020c27d84550da2031415e86ed012201e470181a1075a131c073861305d60a8c6b88de683431a3c34c803502fe020c27d8e03075a07e2048c1df006a05fc041868f0d3213ec0628d1909920af40488cad0342081a0efc0350d1e1a640bf808309f6077c0628d1909920af40488cad034211542a786870882112c6c586130db60eac90d8d4915620ba454d88ea83bf011c1d5803502fe020c347869909f6031468c84c9057a024465681a104621b6a0d0c441089610e425b807f09760ebc1748ae9061903163478699006a05fc04184fb0a9e02840ef82fd00fa01e425d8d8b1a3207d40d080c485fb02842a7811f0d2a1a1c115822504520bf470185af0b360c6c65683ad01c6039c01682eb1b8e093c23e8253007224721d6c7e101410c6e0508e030b3627bc42542fd82fe34640ef80830a9e081c6c580ab039a352424b8a64840f05fc3478699006a020c27d8231096a081a118c225044e070a103c17f0d1e1a6401a808309f607e6434894c83bf1a3c34c803502fe020c27d8225044e000c0ef89650385077e001868f0d3200d40bf808309f61b442648d8b03be346436d80ab0756073415c8d491bce004400e8cad1b560b0c04841df8002000c050822b044a038c3f08e0282ff00d434a8687044a1a64670809b03be05fc100820703f207946c54207814208ac11392c30ed2362c03682068403080405641f999c202840ef817f03ea3464036809b1c0e00d4264822b044a000425641df8d1e026c670854f0d0e089411386110c1e01bc97e417f99c2153c06280dd802e068204dc09b19c103161138225141208a44d286950d1e35242c7812115fd026e27580358142026c01a80c50daa244c6c581df057a05fc68c81f919c201cc37d89c305fa130c2ed8dab195a13f406e806b1bce2d2c1798e0d15b6371a0fcc0a1006a026c06289131b1605fc68c81f503be1104225808303f2176c023825907560ba455886551a9107e601a817f1a32026c06289131b16077c15e80ab0db607341d58d4915620d1458a8daa82ff00d4062809b014201e44d683dd1c0613f406f8e0a82830dac08180870117022c47240c5806a026c06286e51a31040e115822704520dac4c4808911bd031605080350462362c0fa80c5015a0af404d85e10692040c67080ab039a352455882371b55040e05080350462362c0fa80c5015a026c03884d4818b00d41158227017217c467040ab8d7a0282028c08b035900d60558051018a112c22080350106028408181f50be20ba42e1809b0daa2ac44b384bf0bb60ab40e68d45173e355a081c09b0156244c08183dd109e000c003856514d6118a081c051013602ac4898d87088e1104225843917ee050408185db008e0eac04a8acc828302842cd8d8e820710e4220844708962fdc11382290ab215942b5831b1a71031604d80ab122602842238441089610e40628d0700f226b41ee8d8f09fa037c5fb40c580a200d4041809b0156244c050822b044a086c113844b087208a4062800300f2321c1d6817f092e05041e08cff061a07344838993140a29c451b817d02f207e426884d3063a040a24bc69508821a3c114858f06be04fa1e0c0a1044a089c114814119fe07344c98a0502960e04526417f844e08a42b2817f028233fa1d6c6d50d0e1a643038523097d0316028809b01561b541158225089610e411483dd098613f40628d251c3e11ec2408489090e32e471f802500d216f407041dba4120bd41d59226818b02ac050809b0daa13141ee803500a2047c34a86870b5e03142cd8deb1c4e076c6e5924505ea170c0a8825283b72f341c08a20818b02ac04d86d5098a176c26184fd08fe156411382290aca15ac18d8d4c80a3026c055807f09a900d604d80ab122602840ed8cd5006a096403f8bc70302176c27e80dd199100d605084470882112c21c8035199201e44d683dd19ca13f406f8bf8806b337c4898cd5014201442ed803524b233641d58d3e80a3011c1d5896c806b335466f80a103ea321425484470882112c21c85db0c0e00d4156925917f20eac1d68345068e0d241b38235046e28340a98391053e16542cc8051018a125c232403599aa337c05081f50bb649641d58345068e0d241b38235046e054c14f80350189076e055809b0ea6112c039809b0daa130c4ab82fd0df610e41e081db061e248456d89408ea701cc26a40dda4b201ac1d587c0815708ac11380dd015608c466a80b905ba02b2118c09b0ea608c218dc35f028502ae06e809b063613346c980ab0ea70894113807b0f86352a372c181015517c62e1891086d7089c114836b13210c6e04d80ab013603742f8831b1722364a2f8c225044e01ec1ea81c086d708ac11489b7010a23ba06ec09b01420894113822901ba08c40c0836b0dca13342f8875319fe073444c8a01132205340a5929914e61cfc5254753814207d42e182d712211b960508d4f1a42073435ec1f50352363415645f18be233fc0e680930ce30af456645f18142089411381f50b86280404881cd193e1b9469e436b81360dac11845c38456089411385c31402021448b45c384560894113808b011223e21b5c79d06d615fc65e8ae686d7067c343868f0c22) (ReplayFast.packedGroup 6 0x365c0508d931b3e29b46c74047824a047c34a86870d1e018c0488611008e0eac1e88ab90d520682048c063024a00d436a8e430142114c22584391c3e4a8c0558dd3061e2ae443983ab1a4a026c0234063824a04fc36a844b0872018c11c80ab061e026c092813f00c608e4225843901560c3c05081df0bb600d436a89db044e08ac02a811f0d2a1a1c22386990a46024425282990062090c126801f01fa166c3e9847f125224c435f892c849b00d4229847109760032121c035004225a2048c035014200540488ab101fa166c3e98b970ab1024601a80150142024424087d31c4e076c6e54239806a1b54100c6a9165d077e36a80a1089610e40558dfb061e370c6f5809b10e63452055c6d5089610e40c083d100fe20da031c035024a04fc36a89db008e0f445978047075602841158225089610e4354830f00c602ac6e18deb0b3611fc43984fd01ce3452031c035014208ac1148e4d1c4e166c3e9847f0902123427e8cc1098e00540038062815700d405092091b961f4c3fe89291a220054055413f824a1a1c11582250d321a3c22584390c22011c1d583d103be1aa4187851b01ce04fc6908def0ffa38da0efc04707a20eac08f86950d0e077c6f78e37241206846e741df8bd2217402383d1023e1a54343822b044a112c21c813f01ce0c3c0d0c5af006a2f343c18b2e827f028402383ab0bd2496408f84470882112c21c8d2f0f561d3468e859b189d049601a84530d0e110434c8439027e09c41d583d703421a8c3cb82b1024a14844ef8da31b2e364c1268d06834304fc13886a90d4a22f421c844107ae1a1c3478613006a114c05081a103be374c71f8e431c9221cc69281f91c5e28f427e88191972005410141f98a0a27c20efc0a101be166c27e8719147a39549068e3a834326f470f413f806a4a4434384410d1e10e430a813f0d520e043cb8794827f00d4343868f0c2a08ac112844b087206840ef86d900fe1a3409f8315040212d40fc80e2840f05e44c742018d0e1a3c30a81df03421b6434680350af611b20fcc001179d04fe36c80350d0e1a6404d813e83bf068421c8687006a1a3c30a82270456015453b844108960f5c187834706ce077c0fc8079013612f447641df887211041eb80a1088e089c225822919ba350c6548b390e0605e44c641a1806a1a1c347861514ee110421c8015185a06841eb834706ce077c0fcc2530d5a2e6417a8d2e83bf00d4113822b0d0e1a3c30a80550bb6361466e8b390e0606b20e8c4e30da21bba0d0c035002a30b43438699027f01fc4da409b806a08ac11280e700f2026c07084b500021a3423841258d0e08ac11286991b0103766a7850b1aad031639b8722815700d401287ef185a261a048c22b045201a40928062806b04fc01a80dd0156031403e8455088e112c558829b01fe0a4a01ac6990d2a04fc24e811f0d0e031405589230b5e00d4112822700fa4bf4138809109920284115822900d224545ef833f0342050c2b2845e834304fc06ec0c50156248c0cf8091006a1324230846501ba15ac71f8487142d03766a984871a9902ae06e80c5006a13ac0ef81a1012213241008091006a08e434a822b0d3208a40f28013093a018c0128d1d121e02aa06ec0c503be1b4422a8447089636b406e813f03a1037610381f903be0244062803509d63394264822b045201a465882ef186a37ac06e8e22840f07e40ef8091006a1324115822904ce01a4100ccb1186a04fc71141f98122129c01a41e5802634b20efc0c5034203e406286d1006a024426487cf08c2024401a84c9044e08a448a84650aca077c71f856b1266354a0efc0c5006a024411c80a10ac2176c25d84b50c0e212c7288d2b24b20eac1db82b91bed068604880350992363c691813f818a03e6368893e81bb299c062c0dd0d1e1a6401a84fb044e08ac0488239258603e404180c5196a108c70d40c581ba03142ed92310069037607c8035012208e4347869909f61b840d086d300e21da406e86a303020274225843912422454353831481bb1a3c343861501ba15842b2813e81bb1a1c347861501f2037404880a10d2a08a42c781df1c76353c6c98e2f1b9217ac2b589e683bf111c220844b0872077c6948da283bf00d426481df0a6a39220efc275006906863478699006a13ec6d0813f0aca00d4367809104721e7439187710de104fe0488aa90069037601a868f0d32037427d40f98d1e1a6401a84fb012224f4038806f0d2a08ac0078229000e018c11c86e11b421b3c07c849c813708ac112802501c1024604885db044a089c04d88fb018b00d434a8687044a1a6434781e509f5026e06284fd006a1a64347809b09f6381c10082431a32142c709409b9b16031427e80910bb6011c2208439147a379c1eb86d5098e000c039807919c2346405581cd1a922ac46d582c30135031604885db0142380c23f80df0b22158c705409b888208a458a813e81230314048809a818b00d426484b11c0d024670180911c161a3c34c8035010613ec4918d8b0da208ac11280c503be068403f84d9056e0eac17586db24961fb41ec8d4909fa371c558884b049e36ac1358cac83bf0244705868f0d3200d404184fb12461b443038bb5008e16441d586db00f227bc26341a19bce1a3c34c8035010613ec0488e0b12461be413f86da82ff15fc1af872a818b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c4022461f8c3e093a32bc657090e2fba32bcb6921e1195603f824c8c93010c057464384e608d21c6c591180e118a0b4c1690391029e03d8c230c160e341ea80a7038d18be13682348c47042c058461f818200fa309d2811f9917e62b182e30ac10f0e1e18c6b17ad17d61a289d7008917c603d9303053214da0cdc421033517ae19c839901f9170e0eb80850ed9040619c810087f71b541fd4275805209d22e0c40f068504e632c80c30dfe04e22dec3c90f22106c1a345b9800e000405b4117865a045a2ccc5770ac116562e481028b1300240058980806b00d49424521874a03f202ec21f0c5e01741b6436586721b0c5ea420586ca081212bc65704ad14461d385d92505066e33682148097012c0cd45018c72150c08144f989f214044d98151135514060a5814d165113e65518999029e2a6226acfb315f6456225ec2651a2632441a384b787d6104407e44b5899a1f3a256c95507fe04fc6d244a18a7a1292162c57b0589046e2a0811a892f14f40814473a30a09cc88b44698e361e22228c55b0e55112e807826f202d111e1368eb7090e3ae2220c26d1cf110e6754883f1d4d10c673e87191d0110b68449099091e3a12211c4f708e90fee2fc84c487cb10dc17443dd8eea1bba1ecc6ef066a0ba218dc01f0afa0c6a1e1cbd70b5602840de856287831b5c3d943af879e0d1a1d6c64307f607b21cac49508e10e4e2bd831a8717115c917431b8636157a01ac03516ed0dae01a8b78864b00d4634431b806a2c1a17ec03516090bde01a858885df00d467a42e3806a2d6a16ac0350d890b1601a8b6e857f00d42dc4299806a1c2a149c035168d0a0e01a86cc84ff00d468f427b806a13e213ac035050509c601a8958849b00d42e04243806a144211cc0350ce9075601a81d4846300d464c422b806a09ea0e7c035039d08a601a82e2844f00d45644225806a295210dc0351735077e01a842c83bb00d45bd41c5806a0b52022c0350089068601a85f4830300d41e1417d806a11a20bdc035064905be01a838a828300d41c9413f806a204a092c03525e1047e01a8810820700d434d40fd806a114206ec003098502b619a8bd481430e0c1a3408b8a1e0bec64e82a30e0e290a044c0790855021e08b84a11729011e1c18c6c806b00d4113822b010e0154023806f003602bc1ca80ac810f00d411382290116000c9538047011601f403a80dd010e348403d8def0d3202243438227089610e428e83131c6e2aec17d8b9f12c20322043c0a1008e022c03d80751a2a021c26484af0a1637ea050c047011601d404380890992089411384b1095e176c0e283ab054a0a9c16282bf01421d3469740a18c92028411582250436089c280850705ee030c06086b111f205ec0be8623191e207206ec087008e022c03e80750992353c67f80dd095d022e023839501fa0eac04540fd9afa011a045c087011613240c085db096237bc1538def0d0e1a6428d88ed1c6e0bec690408b806a138c0434089808e0224675807d044a089c97e808b120633ba044c0870992011c04480870992011c112822701f9022e04384c9008e0894113892319d6022c07ecb910385022e023892319d6021c264808980ea33243f484ae810f049401a80fd0206332404381411936005491240879a3a011c050811f0d2a1a1c69285af0b36021c48989d0810f089c0568d210342022c2588089010e2892081c0fd0142040c67281dd027e33bc2cd81df161e33aa09fcce519be3214023803501421a1c1158225044e1a64114892314ee14746758ccd0a0e04fc2ed81c5095e0eac15382a5017a23c4482816f02fa0f94297886283bb040c6728cdf190a03f4023819f006a0284343822b044a086c1138699045208c44918a77015a14746758ccd0a0e2bc4557813f1232280c19083e50c3e077406589a10f8e0bdc0bd84308463040c67280fd0142047c34a8687044a1a6467785af0b36077c28e8ceb0a0e2bda0efc0471226240a081c0fd008e00d43438699020601f44da416f8142053423c41038d0e1a64056851d157605ba045c0a10be2022c0a6822b044e1c32045c22b04520dac04581028343089411380470bb6071469085e707a634ca0a0c047006a02841158229124629dc0568cff02f2050207ec225044e011c03a81c30342077c51781a10bb6077c01a8a77046200941d5822b044a03f427e80e705d608e4675892f19bd08e60ef83ab015a08ac11485f10282028402380751b3a37240a58253125e370a07ec0ad045608a409f85f1028203f46dc80a082df089c49d816f0112021c5114231808e068403a847283bf249402341a1808e01d41128227038202840238075122606042ed80fd11da13f421c86870f6624ac1d581a1005a077c2cd8ab883bf11fc07e41a1808e01d408f868712561a5411582250b5e112c21c80e1179a0c3a0c0c231008d04fe2598cea81fb011c0cf80fd142e089c03e822525fa26f207ec0fd1c36347455d84b2824b0e5402340fd808e24941d58e1b125e0e546f540c58f9a293a055c5db075606b204dc4e312aa000c2384063802a30b2023c125008e00d40318091977615ec2b087870ef603141a34063808e00d49488035008e2eec09280470ab600d45978cbd0e7e1dfc1a34047824a011c6cb80631b1e02842cd847f1b3e13f42878d07030201e44764063808e) (ReplayFast.packedGroup 6 0x23d4042c0850fa105360818645029a11640ad421f843e218c4d181511391053627c849d09f601a40a6808308821f444418c7d1605075e7ff8ff7240a3fe209cca7d152a283c51f8a53080e04e20adc15b120e18a43138a0f02a2294a0adc571106620ec0ad92b30fe621d43c985b10ca61e1c0eb8a9506d2294a3c3c98306d2254a329cb6d02a22aca2d8cb8112f6075c54342c98f3a0b2439141718d9e05c4351440ba12e42345de8e8682e31b3c3ce872302e21cb43c5417194760d7c0b841a18e5a0f6a0b8ca3b07d60eac3ce87230d9e1bc40d08591159a15141d1890f0c661e14371855f067e0f4c1e883c901fa0ce4197833b0a521e1c0b8865301ce102c2d890a921021ff47bf45b18b2213e40a8814f13364a8c48a440b8b221e1c2af85db0f3a1c8c3b1840b0f9616c408186450c06244435b886d139223a44e389cd0f6e14b42d9805c8d6f048443145b18b6217540a646538c6619749584529928a17641c48c6d0cc2040a205c55f0f0e039c0b88f7f1ff642a484082fb13762e3c0908a2c829b05340a8814f1342267c4c2840b134d05363e586b70ca6053443689c5138e27343db852900b91ade5688acf15ae102e32785290f7201720d0cacd0d9e1e7437885450e4628ec1d188e5121e176c319836d0d2a0684081865f0cc2196c301878b0dc648bc35b92a30e2e040439a8319065e0cec073876307a205bc0cc821f1222245c0908a89147229e45278a0708161f3409c49179382272c4d9891584961352488d049207a4814820436d8f3a1d5c391421f98c6087c6328b7f16a62ee44f28a810f720f9c1c8840b181e0db2487c6cf05420f6a3a9cc2f170227a43a98ba900b600cc543832112f5241e3148627150d240e3d783da91fb204c769826d1d6d23ee1c185ab0e8923ce99383810d5212f23a2c3430ac6157c38f8744870b193414cc2990bc10ae603d83cf10fe17d415c4377870a0ddc07e484786a60d6407e478d8c16308c59083d30e42211c3c647878cc233b20a1c35f068a1ae42bf815f028618643c38637186523be244838d871a11f2476c6d50c0e12fa475c4e31b4a173c23a442b8a162f445be42f789c6255421582f68ef31de459742f7954e0c7c29e82f68edb176c5be446989121d2a0e2c843038a02721eec45720ee0f7438c907a87bb1db41ee84688edb0d241af83531fea23ac22b907708a641c42b5845520ea4c0c1a39053079217a491e8f0904721db425848eb88a641c41ac835308aa41d419f837d174203f42ed84b10992133456682e11e1111a63ce845708a61a8434f834314761c942e887310e6e163c31884688f330d4c60043dd800a115c83b803520be1c6483d845520ea002c350835f0f323164590834520a60eac1e883c90bd241bc07e84b1145613243ce83dd1e1123961af8a3a91c70f3c32c48df804a01b40838890917b04cc11a42558656105c12a830e91330784961408b8da2138c04540ad8f3a11c456680ad0ddd1f663ce86f0883b038c3ec80e481b3000c1c9404988ae01ec05383d5009200340e480d9083a2e4a441c26b04e64092436c9cf02a226a2431c14d029e2b4a216c477085921760148264843f088c10f89069097114c40e884b088e3b4a425c0390076220a41fd12d10731c64899483788a611cc40e482b8eae040a40ec8130872123c244913890273a9c897826f2219110673f84411ced204631285bb109220ac13b480fa21a4454243910e8dff20440a580c10dfe203c7f68e7304de2a82408cb5504962f9a407c4090dfe04e47f68e7304de13e20a5c979123623cc4a8840b029604e23f7c26b04da3b2a239c7ed08e63b023f6c26b04da3bb2054c3f5015118fe2e485430b4e29ec31f81028f8f00bc1bf87c68fd31a0c34885ae8fcb136c08141178daa1134580924f0a7a045a3a2c347014a1d123f0c0010006197433080ea8e831d5434e840d0d960ce414843db8d9e0f6a234c4690e811f1e25e83428f8717f436885f88113022403c82310a2e25523e0c7470e86105450d47ab9a26099464884b68f330d5c1e6479583c221b23c3c55b036e050a2e1c07904990c8619085c287f302c41fc80b288a31dfc228477187024c0a3b6c4c9159905ae0b581c88ed314f42a580e28ea70e3c252474d890e0e3430e471b8a2e130a386c57b08da11ac963470b8b9a090a381c5c90abd1be63008c148dcb238c11a46e18056082236dc0210069035e2a080d68d9b0d7c09146c586be0d0a1adc35b1856089611283428d870d7c1a283ab24bd1afe1ad86728d7b196c30a410980da04222d2c80f02da16940ce43718a1e256a142c3711ac5025e14280968d630ca461f82e88d5b03bc063469b87de06dc5d7456f8f324c542b746998da61f92141c3eb05051a5632e853b020518ee3aa89ed0c761c92289c0730499119e35289d2822f1b5411884670c061312066c48125f1025e3538ba50052114c24c8015069a01942a38513019a025c08b468f89ee0d32346c455191119ee1e88659868a19641a3457d8ac2157c2f985a102050e9e30484e509b6138403e857d0ae6040c0e186671649070e0e481c307de30ea0dac7290e56114c00f8297028a0d141a18147074e0fc45d781b525ce31cc02540d781ae19ea343c95f187e1974275801b1b4a074c23a85cf1526040a33ac50b137d19661cb834b09b2)) (q (ReplayFast.packedGroup 6 0x114c46d41718fd20a4a01dc03b08f9058e3a487430f6a1fa4333815b8b96040a01dc157007609420a8c311065a209418a414d887e07b20a5cfd105ea3eea09cc4170dbd04963d18c94824310842ec873119d9040621f830e81ef173c39440c59452206a02ec41f08221e2a01cc03900ba28ec1f9879d0e460e8c19a80fd0d9e2a9202ec79d14f60172060c661082606f410b40bf8f1e197c3c540bd8a761a5409283da810b1044022405d8f3a1b3c3778a3b00720fcc39183a30eae021402e8aa501f9021626e84e70206180c481405d80720ca4199833105a20b7c170879d0e461d5c02e86cf25461bbc51d808508b213cc27681030f5e1e2c1ed83ab0bb6181434a80e30cc22904073833f06be05bc29480f7094a00cc05e81d709f2031405f8f6b1ed209b47b840bf82b6052c1c88186817b039c080815102b6052c05e8121018202fa080c0e7018a04e40a686bb039a3bfc77d92051df103de073806901ee040405e8151018a04e609c89e12596268209cc6b70242313205ec15b029604845018905017a28d2080c0e7020204e40a8815b0296048405fc9f7017e23fa09cc0e7018a04e40a6c15b0242052a09cc6bb19f2073477a82af1df9040607380c102a2040427c40c182b6052c06180c1024223e2080c0e7018a040409c817902b63e4c0e68efc82733b2c77687fd1ce10406073810102721bfc136812102b6399209cce671d82143c75c410181ce05e4139826f02b63e6207bc1d709f2028e2208883089502163ce87230d9e017404282a10f150216367805d0d461e7439186cf0dde1ccc1e9803905c201743ce87230d9e157c35182c70341017651d803907e61e7439183a30d9e1a7c22a800b000a114c00484570146058c07b8171043e0eac0808591049610dc19a82e105be0ca419883330dde0984032833f06be132452082c7128a0f6c0b9819b112204e418b814d00ba102c0d1808485931a2434884fa84970e8c07e8283082a1d2210fc6cf0f1e1e2c32f86110d1618cc0ffc6ef03030cd438b417183fe150c58441018f3a28ec39183a30072002c0b180a308ae0024002845507e61b3c08084130452047c11c80fd192a0cd419f835f00ca1bbc4a281810cda1cbc676410181ee1e7451d8723074600e405183f30d9e239408086ef066a0f2407e41018f3a0e8c005816302e24a7422b800908a6001422a869f07e6290416383db020210541308229067e3254032894502da092c10f8138858f18cc308868309f505c61e4823882c70fcc36782d101fa0f2c3c589d50203107c02240a38f3a1b3c391836f0e624c0a042c8c51186230445888851192193c2d986270dfa113a02ec0090d3e098446588d911a222e445586fd106d00e63ce87230d9e2b34378854500ba115422b80a3030219b401c8b3b105500e60518acd00ba115422b8181084219b4367879d0de20ec40b887230a8a04040048453000a002c51d83a30ec60fac3c280fd0e260ce4197833b03fe039403287570e62085c0818173033e06c430d8945023a021401c889f1136224c45088970aa216ec1f3856e8073058c46588d1115e22ac444852d00720c82042c8ad11aa221c042889c83031b3c3ce878b07b618cc33081bd0c2105c605186cf0f3a05c43c5899507b505c6051805d0012002c367879d0de21c8c51d83a30762066c10c817103020cbc5f6417181461e743918acd0d9e1bc42a28b3b0cda20aa051c79d0e462b3436786f10a8a0174080800914760b1c0b880a2858f1b3c3ce817502e31cc419f878a8203172c0b880e38c66196c08140a394761e7439183a3159a1b3c378805d0146092c08040a388aa1514367879d058e028c3c580e30cba146a071c009001603ac071832d096d028e2a2845508a618cc27d84570012002c1d8865f0f0a038c30880a303810b1e004800b07b62e841d883eb082a03ac071832d01f9092e22b85cb197605c639783da8203017422a8acd0d9e1e743788545020214740b841ff8baa12720b8c05d08ae002422980050016115456686cf0f3a1bc42a284c914761c8c1ac835f03fe4c0c1a383c9103e0c941c483ab108e1c4c19c832f06761eb40308ca109f6120c3198139029a102c0b8821f034710b40d188ce843f22d445d824b1151068e229842d0aa223320b8c8c511861544463414d88a600140048061090613e40a68aeb11190536229881d106e48243f7413988a60014004806109060f7427c80c502722234445888f1096068c32b413988a6120c575803b103a111c75f410180ba1a7c3d7874881ef1e7453d405d8f3a29ec56682c907b618cc2ed8a3b0f3a1b3c3c583eb02e21bc42a287230ec648bc1b6869502064a8c38b81010e6a1ccc32286050cc2180c18c832f0676039c1af81ff0dc614a40b7814d00ba05440ad814b0442159c2b4812102721ee43c9886b10e221d495982c7109a03dc47c843b121903de07b852d030a0e4450c414b8296087c57a80bd1755087e05f80c11579052e4b8814b1285056e42c88f111c2030c47341519efa3e049028f7a80bb087c2b38569018a04840a889eb13d2278447a87b700b9054643687b702b6054421788e90a5a271a0adc8e1134e268402ec52d00b9031606287cb02a2053c4c2414d81ce1d8c0eb821f029a03142cd9007055a3dba0a6c5450ec618a40a686790b6616ec2df87531372) (q (ReplayFast.packedGroup 6 0x75c1e0486386d20ce2419c58d06be0512314c303057517ae0e783c50c510da600f845304c21b141af928d0b1a05140a383ef154e144404c8c7286734324419884b21c642e4876828b06d24024431837d070641643e287dd21f212043528755081a1b2c19c85eb108e0f34432c71921f9218e1458369201215ac1a18347176e43e435287550e8e1d0c2c88415108e0a345ec86ca86d30d7c62c86c5251a0d9c1be80f121f21a943aa886b047a118c1f8848101fa0a3436541a383460da407e8713080520ce8718e99219221941b388331d32218c435c28b0aca15ac4f6835f2011219674c828b0d8a40242b5886385b243b242cd0d7109b0f4419247818f02158a425c013006920ce42a90f8851743dc145855f0ac615948768bbb21c620cc3c0c4570bb20e3c3c0846690672edc87c428b85160e04942883290770b144794833a1720d0c1a4828b106643e432187b91d3120ce87b828b0d4e169c3aa8822851720cc14590f92192212c41d90b89097432414590f9106603c23e8c2c50fa120ee01a801310aa3a6241bc015072520ce1b392851065208e22b88230d4520ce864828b21f20d9c85c882b84da21041a1428b85164322412c47d10ca0942145c6a50b22209485c90ed06ba00d414580211d322d5c8714825a1ee1d542d385a108ae1a8c3bd85790206208c1b3852b1d32126e24d87110819208e33c834707831d0c20a8783078235b23bdca7b0ac218d43bd8614903b0d7c62a481b8aca3112409c741071d1fee2bd929117761cac32d84510c6a18523d8c6a5071649443ce8755081a0c9411e86cb0e260a0c1f5839f0e861ec407e47f38f6a3a3a3f2c5910b36157c85d47e3a16a00545ed47d181b200323e6c4810e951f2e12d85628f7300a447947b58f6a42ec3dc84bd20a21f2c3e990b68f7342c43dc87cb891a42da3dcc7b920a209bc97c90010d8a0d9c42a47b98f6a42ec38c90c101420f4485f83db21651ed685b87b50b222e123dac55f0aca2eec17c90b483df0f3c05040998c8202640f740c189b2030451e45c18b820d123d7c487252903ee07d87af23da141c8f047af8a1e142c8ea415b8cb6056a2cac65b0b291eae32591aa8f4f15d42be47a38e3240da3c9c719234d11e62838478897b0e04354802f097a19ca0cbc5cd032d1e1e36886f48f0b14fc5e345818b02493a3b2cebd1dce09b4756475787e249d22bec57d0bfa15821fcc01b07f10406208810107ad152603983f8813714fc2a4809a8ea715ec5dd817b08d91cce00d80b6883f145c20f47038e060bfc17d91568e073ec417a8fbe8c97135417f864a8b9f173c3814731803601cc25645998be61662393c02b0e4d1abe56e82148ae715cc1c8449d8a861272033c02700cd1a4e00082fc8c43006c22544f58032112a0efc1df0cb1139e08186210af9077e27c83bb078a07740ef44e1887e0cc434944978aee13d216ac2d50aee23b424b8470822f006c08b42d589c21f92071c6d109ce137407182d48cc71abc6828198897f196c33184be8e3701e438d40dd88da11d429e80dc843315ec01c41638432058a15fc07d0c120afa38bc71923611bfe38c8fc68dbf1c6484346bb8e324652332c8fd1026199413991668d6f1c647c146958e3243aa33cc34707d60d0a1c8c5fd0721199e27384dd0205199613588128cc309bc35a465f89c6022423a436d800e0db232ec4ef00364b92290c3310a410c261e280fc86070c0c1848045096e100232bc3bb07e60ad2329c0fd044e194a0aec15d01c1194e0128077021a2242180c301077603f2322c8bd01e118ce0528bcc8c530eec03b869901f9189e03f85f88c37154c17c4611890e118c2a9861c8bb3158c2e4c6a500ad06d61af81b48153000c1e98b211226183405481c68b7702841e987191ec90d5e1ab8cc6827715841a38345038e04ec61c45b1a522176c1d945af84d6014a2b8c22f25f1066e264823716ba317415e845b0396066c05cc0ed017115be09982348ad30bcc155c25306ce0aac1a34567801e112a2aec2c3174515461359234864f12241934133826609420f5c82303d5151e01687aa8a5b172c2a380e28a5300ac075451d87420112280c3a10fc60672021c04307364a0a27dc07501d513e61cc839f068511ce2e485ae889f1cac43b86f4866f10dc19b444b88aa334a04ac095015d111e1e28c5901f9110651e843b87561fea061c15908fe030c12943f7868e1e3c1a283f7072e03f2217c373068510b661284c509ce040a210c6210b9e107e28c8102881715d42d0855c880f1c648a743e78daa2cba1edc26f00a50f2e0fa817902a90cde19b889086ef104c070422b86ee08aa1d8c71922d5052e1d8814b1f590ec657e82f305f645a21c8c5f302050e262b2803880af1d5423387470836015a1b7d32706db0e0425e436983460a2414380fc86cb0ca419687ac844b08941a2435b8eaa1a9420186cb0a92127a1aac4cd18690cce605847c864b316c01c432186f6354218cc585166901263058048822f01cc08b42e5845a11ca16fc01d06b506d62c681b4858f0f1c5e142a1802e2262149c53d19f909861af8d548497006c580421f87760d5207ac01301e9085e2e7850083db1a9c5d841d78e8e19943a141a386c21e9c11e41a18d4a120a074c4f705ca03a43b2802108ea30a439083650ded066e0bc803c830f) (ReplayFast.packedGroup 6 0x23721b7c38106de0d0c44580010e3e4b1c23a85430baa129236ec56d00ae20cc36e88938702060e3aa8182911f099c3a7469580ae15b441986948d83176c902469587021a543f4456d80ae1b04419888f07020d0c1a3888b06920f141d183010ad9223e41986c100ae218e1c08343068e19e41a483d7082215b62b6874e8d831b0443189f290cb0dbc00492a290c7015c2db805721660e041b78347217e00b41d587fd1f0920ce02b836f001248ba3d7c5e716f91b063d790e500ae1b0487f828b21de121c3a591008eef2df43bb87fc8d830a2c87783810d8244042348e9a8f5f015c3d790b50dba439c99388f3069200a43218e948fd30e044798c79068e00a43f483d68f5f0e2c36e805705160e0499388f318f20d1c1a48029005a1fa41eb888b07460c043a78267046a42f485b87af1f091fa621a843708220a6c3a746dd87161b7402b877b870231e41a3888b078a1d6c07e830105030a043a746dd8716015c1c08c79068e35b44fe448583fe11fa14bc505241a07fe5df84b2813301c424240919e3a1fa474f4057813207fc86887190132432c0ff8057111e024202bc09900ae4314863828b10d6433a02bc09903fe219404c90cb10020264866805703ff2dac36e809903fe0a5a395c077070907fe86290c7090e1f4c829854f0d5607fa36ec0990716432a048c091165d0a5e04c838b219a0a3e14c8883245d0266147877b0dba2dac449886313e5012e00a845318b20a5c0da88330132012c02c45c18b1a0d7c94685c11a121caa431c45310c522662c6835f17d64a3244bc71921e9224e38c910690c71c6443148858d121a0430a840a8fc71c34948888517751dee36e828f0ef61f8a3f4ca311f291dee229828b0d4602443f4877a81230e4c04892911776005438688858b4e1684252868b0c291f8e85d90bd11f641443f190b68fcb009410447e388b215ec5dd87e30fca2e14747486d97463a7a36ec28b051e1b745b5886d0e322212447c57b0e1a29ec24a8bbb0ac2223631a85948dbb1b74147477b90a2020236ec4530d460a2c36e877b21dd222e3e0834690db048c050838307d621b23bdc8512202085486c46dd8af64a445dd865b0ef51a561a3867910d90a462298091071d0a3e148828f0d2a222c147829113e61c64883826d21ea121c231856b0dba4032431c86321be19bc8844863853a218a445c291051e21d438c828b110b43d482e859b241a442243ac75510450a3e147829121c20a2c87590e508ae1acc869877321d11ad6224855e8937122497c440189122dca147c28b09360a3c40090bb21fe43bc243826d0da61f3c26484cd1e321ad416e8a8c851f200487791010a0a11ec359800b0eaa1b4c400848109121b2c74d8267051e03547c885eb08020d141a38bc1023d208e05083830f81126e148828b10ea126c04084570516221444486a30cde43cc24387cf08c613342b28f1d0abe15842c885db170a0ecc4118e9e9113435443590dc910b441c86d91050ee643c2411d2191f29126e148828b00ae020688190d922021dcc87740578eaa115c35180570b4e1684411877b06ea0df42bc80810936040a43ac28b218242cc85f8773216d015e02b856285230a4444288751112439c445869321a5222e43a888921c2439c2a7922f064a07fc005800907924154136824f07c61f4c91a82eb058612347c588911e2a041c74a48898516222414c90d29113438410a90e8910f2b1c2314885910a0a4414c854f064a0eac14581ff110e22243e290d5241243ca444d05710d6416a443d0db241244120ffc79d00721b3c091838306be1c7c3a387bb0d1618e40ff8acc910b0a4414c922f0a9e220e3aa879d064a1c941e4867690eb42d443a828b217a42dc243847b0a0a42fa43ac28b10ea0a648594875a16e085485f429185220e2c87290ef21fe21c6243931f007121ae2829240896b01c425a8f0e85230e2c14890e485330a6432644e186ce2092148c03912ba1ec210ac50505ea1b22040c4570eaa1d042e7835b093e0a44341853d0a86152c19588230ef60e0c2bf821509c2039c011808124f9219638c90d090c71acc86f470d8af61c345dd846d0cb62ff2428c4530d651fa687f826d08a64a64880805321b11dce17a850524121dcc382474380e2171215ac2bd05691a4e1e88345069218ba14cd22f00160a62338c4c90ce119de367803906a6211c38f87130fb2214411c929c8c2f0d24433444382da110c0b9433982e6099c30b428b90c60a2c19c86a908a648bc43241838d521d0c3a381d70cee060c13287e908e61a4a431d0e321da0ce443190f910d612f482c486390c60a2c19c875505021c6487e879d2542211c392486386721aa462b905921da21ac43190f890d71f14145486386721aa43aa86cb090221ac23143c1908e0d1219cc3390db60f0242cc45315a9026600a8453031204f42c68475165a05141fa809887830a2c2a790c921720f0487c826d0e3243f487d805310b11b765f886c4881b09b437243c18d4a0ce422986a3078212641a686dd08190f064389059078243e474c828b0ff243b23bcc6a508a61d541c787410d9610d41cc839f03ae1d0c11e87790f650f064389059219242e474c826b0672218c80480cd0eaa1a9422986a30e821b2c21e83990782275a438d0b91d32432413586e490db276c35287550783)))) (q (q (ReplayFast.packedGroup 6 0x15022a6c01b01a303445974541845e06942a08789103e22ac11784550a9a0924518866500a61ed48e648ab88aa15ac51888ab05b2118c24388ad83b63bb2455c4551462225c44fcbb71d95207e3c48541045e092422a8a31014615ba2a0c22f034a18ac2a0477f8a1a11fa315c50d01bd15063c481a5045e01cc22a862b0a8219be2e28f79081a3f3a2e2c2490a9a0bcc91a82af0cca1714847454d8f6a46422a0c56b00e61b540cf846509920b6423186fb0986121c30185230a8215240078eed03b61532315c789045e01cc22a862b0efe3dc43378f728eff09241799235055e028c2e28ffc8c573db48198973206908be11780d500f20f4440f9273057a0bac315408989c6255427e847b09020224236422f81aa113c117430b89021f4a117c0d5045e0c2c2e18f3f0f123d743378f5e861708bc06a830b1e721e247a3866f1e910c2e03c86d508aa225c18587b50efe027c1c78e5e8eff1b5422a8b45057a0e3c782856b15522b32185c6d508aa1ed41c78f40845f03540d2822f0b861dfc1858ed10aba463a185c77f0b860c2a44bc26b026704cc433430b86161f6c764430b84d612245d1830b17791dfe22a8079013e170c3bf8895069229223f7c2eb01c91dfe8188a490e430e2454e422f81aa1e24117856f0f6a1c843f7422f8f1208bc3da9191058649148e6422f80f21154117809f0f6a40cc161924520991d6626385db07121562117c1cd0ade15ac1338463247a04a4240822f02ee023407680688dbb1f8c09140d5849201743c480d5024a1b743da8efc8dbb0b0c43e92451fd904963da8fc281ab15a43c480d51e8225cc7a140d581aa1e240d286dd0fde15343bf81251d991b7600a86d509c602b2092c0ef091a00fa06ac7890eb219ec3c48125034a03545de86711745035606a8e691ce221f472c40d58dba1fbc06a8ecc8c3f09ac40384890c3d0496092824900b9222643991f290d72ed442785910aca11fc23284fd099223b2404d243173246ba092d2510ade1e241c484630902119426482670daa20240928003000e0192404c6d500721e742b284650992130c5668a9119491f8e1a488948fa30e2423247cd89d62b323bfc9730a991d668c98fbb12e6464236ec6dd04da21f433792351dfd1b7636e923500a63fb2390c56f0dbb09ac3f68a5f1cbd15367658fc30eb246ba092c54d0de6049465245178daa257c275884305ba1dfc37a4233802e112a0d2c4550daa1a8c39082330d4a145c03f86d50349145e352919d1ea621f48f041a590a64782049c1a5012508ce35287cd04661b7403c86d50fa2255428b87eb0f3a07423e8c0790daa214c8dc47cd84661b7439086a50f9a462c227c089007108ce33d87210d4a1b543e6919b0c5e09b43ce834904660af422746dd8e42092402e86dc895b0054256405d80fe1b5440f927306520c543ce805c8dbb1a9436e87cd85ea23dc3378f508f97466c3dac26d0add0346068813e8843006c068413f9012006c272844d027e1bea068c0731012493c22680d108411e7e0ed91dc813f009404f47898d4a494239cd2510e4301cc36a84eb098609c6352879d159a32941708b88817b309420580bd0cfe1e7c13887390f1112fe390925085ab12fc16a47218c0e1b542b185610e7e1ce41a187210f111d6613580d48dbb3ef44b9919a8d27009c2b344f984da04cc321408189f202042b6828a89f3020425a889681030a2c25a80911066015c85d875921fe1a7404089730dba214a025c04b06d112d64198057096a43cc85f8479220a1a4c43890dd21d22d1415e82c31e3a13dc56644b58516015c41984b5012215b485d84f90eb31aa486544f9a1fe19bc86c869321fd12d64198057113643c485b86930cde435223cc6a9219d068627b80ac812312d414580570d52227c4198091218e433c28287cd24824312048c4b510661f3425a8057012211e447d889f0d3a43a433790d3110a1af433183a90c5225cc7c54091913e11e413688fb00ae12d4419869f051613e4243886b20b6221435e87cf0cc6402c26681a1252a024227cc8fb0d3a0a2c87988850d7a198c3378889075218a44b98f8c87530dd427c83530eb20ea20d0c4590d5200cc247817903420a544d7447991f6015c354889f096a20cc14590c1216242dc85f87b50a0a1dcc74790b30f961f342c8873f216a0d1c1a18679090e11e41e283530ca63e123e6c8370fc512d6145805710661f4425a889f115622b435490c7219e431418d90030af625bc82987091d2200543e692c6915b1aa486384870f9e309c2648ac51e2122ae44f828b10661f4434984b4915316445dd48a18afe00e244fc8330516227c87844b5a17a0e1485b84b501b242d244dc6a9218d1f463e8883300ae0a2c44d86a911f6228444f88a911560a5c86748ab8d3e09b4337923521d2416c18d900b168a0b0c384809091530a5c86e48a1913621c4145889b1066227e14b9104913b005c90e489b8fa220cc02b86a9218e4354878866f21e51f4641980570d3e0a2c85990bd216e1aa485890bf07b614147479241216a00543e848338d4a015a36ec0771f211b066238565056118a603b85eb0c520d1235ec17f02be1ae43d286bc8d2b1b0494845d581b20e122b6c5050966155c23f42b18d82158202bc0570ada1a5436e883304eb114c1c0836f0052099495182750562) (q (ReplayFast.packedGroup 6 0x12042b7826d01aa1ec47ec40d5833e49641d58324817b067c4269198815315ac23284630ab214bc2da856f04d209b413584911042209c41e87e70b3e0614327812909663d3202ec19f109a40b2029c6d500a6181c02e8079098e494405e897480bb014c02e80d50c0e07dc2b1405d81aa02a402e81310ad23e72098c86b00a5035602e80a901a30a7409840a980ba014c30386d505ee158c2b0824d0b8e000c05484e305a902a6029805d0caa21ac88d405381a20174029814d015242ea068c05d00a604fc0b390ba819303bc246826f007d017602e80a900ba170c02e80d100a61b5406490e50cf6436416081a51e310326068805300ba01e422a80d521b20b0478c90ef019228c474d42c194be440206ac05d00f2034402982c080bb0354039824d01aa0344029805c864f0e3c8d4405d80ba059c7c8405d82ce0c9c877805d22010c9e0b3807321b20b0634b8a6721fd07de2c884e313de23b206dc0a902cd032636a832680a71ce4029405d8a1e0bd45c380cb246a25cc92182c1080a09a464e81f70191014e06d80a90896014c02e81db217d036e0b3805d00a6112c2b48f8480bb112c029805d015219ec859405d8492112c029805d02ce42ca029c4d301520f8c06d84d30896018c2688e5b04d6014c78e44d189a6036c1f1844b0586018c0ed886c87c7134c06d867b08961b540318e9309f2276c86d40db89a60f8c054c60d10d201e422a80a907a6036c97b444d8c2e2c821f1c4d300f2112c1f18f151e2e1b543c487d51e350f8e3ed83e309a601e422584d10f121134869869721cd113633d844d0fbe436a268c07908aa027c33d88971d250f8e22584d105861e241f190f089a7059c22584d30492145c77986d508aa48d4136838f1e35134e269816790d201f430686d502cd134e225824909a6017426f844b1f121b544ed851489bf112c12484d300ba137c22590d30daa11541c48463090e0e3c86d44df8daa137c434860d00fa059e0b3850c8a2f01747894515a1ba25cc86d450d87a6143433487908a1b4c0c1e98b590391137e22584d109a615a477944d385862bb49228f9489a3112c33d90d481970bcc065416780fa183422a80a926060f4c00681670391113633d90048897153c0a64129839a15ac09444218a1e11ea117c0152491075683586931d6106962108b2e829b03440a6867b2242076c8a4414d83aa04fc0a6822f034a03440ed914d2262018c1fdceb104de12345c2885500821f4c2c8836702ee33a483541d5827e053411781a501a219ec88d912300c63a94137848d10aa2e1402087d306ce16440bb8ce920c1069606886d50cf6069436a80d103b60752117c7890cf6053409f807901a21b5411781db0faa4532121c1db22390536068913b01a2076c17b413f81a21b54121814d0f120fec7d1844b027e3e72225c0d100e61b5422a8459064e399400792490f910fee12183fb0a2e034422586d503b604fc898444b8daa04fc88d43fb8f12053412180d107f6451c63b914887f7034436a867b0ad2448c24380730fa60c9c83086931d4904fe09f83e685ef19ec88e424384860344124805d1f36076c7d3424384861e240a6856904920174068911b01a2448c89282ff11ae3a9400a850f08f612046d242438f12053412180d110e2451a121c789029a0344254867b045e090c7d28d0b1a1e3bd43e7848709a6134423d847d03b6193c28a85931061090e2b4822f90e2448a0eac9db226106964ed911a829b092402e80d102633e7c2b4911c81a308bc06882430262181c2054131845e03440ea822f01a204c40d2878904861b540cf82f707f6006c272844d029a160c27e84de87f7463c8e3826d049e0bd48e442f78f1201cc36a845505ee027c44b881e85ef090c34480730daa0c9c039819f103e13ac4c5424380e61b5417b84c3098e180c12142f780e6146420f824307f504660ed8ee881a319ec11781190f1204c40d2854d0a26005c2258073049203440a48549006212b47e640d18a2601cc068850d05ee3f32286c551123e1432068c513002e1b54068918e8a9b04c4117851302321e2403981a50daa15343ea88891fcd153628988970df61914286d0a70d1a3b9a08cc131045e144c0d287890a1a1b5408c85490a9a3f322a4c6d50cde258c17984fd055e11348e34119845e144c0d281310f12143403986d5033e15243bf8f7f02323f323bfc2f3151e48d437dc24904da1d9434990a68a9301cc36a819f231e420408cc01b09ca11340e986930df60fec08c85488a1b01cc36a85130efe225c45587d51fce14344b148ab80e6207c34987d5214d207e3ea8ee68eff1f548d4466f9f8221cc8d544d78992135a30cc1db1fd1150624082bd169a2b92098c67b0261053603984e5089a1bec10480d307f1046640a814d023104c60d281310b3608bc3bf81a489bf49542374131845e01cc2a08131002e115490e8789013e1ed444b8e88826308bc09885410daa005c06841318a8208bc0d2813109bd13a61be83c9068d137e26f87890a8208bc03981a508aa13a433745c58f6a3f3a274c6d500e61f540ed86c31fd9137e3c48541045e01cc0d2845509be17147dd44df80e61b543ea889721061a347654131849205240398455026200c42cd86d501be13f426184c709d2137c2ed8603020615640c8856506be18622a0c22f022e) (ReplayFast.packedGroup 6 0x35402e805307b212d459083d313ae0d248cd81db07c63d8c2068025001e041c11a823704ce0af4150880a87c71f8c59043d987b2466c0ed8f6307c610363f6856e87b31f6c8cd41918292035402e80532382468c2a4802503222c841e989d70692225411a8f5704ce003c083928d1015064606a80532346153c269410d80ba1cac206810d07b21ed406a805d00a606443ed80d500ba076c85686e11ec5061603a802b03090646841802b032229d48d743d98f6a0354029817d2345064625a8075030b061c0c2417d83b647b2086c40d07b215343da80d500ba014c086908f1e16101425a8b2107a6275c22683491d1208d40128a31001e041c133880b15ca018426f8bad18e206440be410d81aa04348c881db23990436029805d01aa101425a844d021a22b4765410d805601d4590930307a6275c105834906f6218497e82350bf618141fa826710f603f42dd8b1d021a2b942c487690a3515363da80d50a9a1f6c841454d87b203542a686dd2321153620684cd0fb6035460f91ae87b315343da80d500ba014c8e090a11eae1524015800f020e15bc1ec826716c2410a2a6c7b501aa014c8d186dd2141103602e872b081a03542a68383105603540ed91e0881b035483e840d2335154603a84488a9b1ed484c454981aa014c44b8ee08a83176c2f484b507a6218210ac6a5042905a624c87b081ab03542f881688a5f099c1ad4519892a040a0c2c6e10309145e244847d0aa60b6228ac239021203f226fc01100ea078448542918c72163a0d3c4cd08ca1554598416981aa2c841e98169260506161e98b2100ea082c64183f525f903560d380d5034e0a440c2444b80360e4a0c2c05300ba12d40c281a70896145426f88971dd1137e0ed84de8a2b114c1a68a310992143460f91ab1ebe12c4049c2c301260a92286d1a1098f076c8f4444b830a112a0d3c1a700ba1cac26344f980da227226fc8971d91128e251842489a70c9401c83ab0aca0a943388464898f0614263918f09a3076c8e444c780a60c943ce84c707920efc389839d908e03f41ce8342898f1b3c01c879d0aca2aa43774491899a2cc422dcc0d08c9112e3cf91988893114c40b44058bd2101203dc56b00f6118a202c5330a72116c56343e3968a22dc29c43d98ad6119426484630a8217ba066c77904d603320c2c05d0e56014c2a7818487ab166c58742f7a4ce40b216ac26700f507ee1578fe680f71204661404987aa01ec22b860b0092300a0e4cc810391029e3678a450fb10126053804880bb07ec16a805300ba12d4590930306ce0d242f8862f1f8601347f642d580ba014c25a930306ce2c841a4862f0be22022117c453045d07ee02e8053096a4c0c1e98b210be205a6367838f0d9e19dc3ce841b0f15012602481690019030e2cd80c2818b427c43991e880bb031416a805d00a607ec0d6c1ad0f6a0a5c7f642d5818a07ec0b3c7b51fb10316062805d051e059a160c7b51dd9031602980c503f60b04135823506921ed41a185e106ce4b448d142c18f6a3b82130c457071d03160628260856b1ed48d1429989021122130c16700ba098414780530ad241fc43991a484c301740b38261051f141c2424261833e0174635816704c2014c2b491a484c3143c23f92430b220d9c6364167818a059c0fdc05d034f115c56a41a584c222643628735165d03562298c4081970e0c326405d81aa01743da8fe70d4a3fa40ed82991f81017602e805301aa069428387b5252a032c24081a723520e141e8864d0006001c0508367214e09440fa815304ce307409f41a78d4a2c3c2c8850701960a64283866f2356420417f87050f522f72065c2f30966032c0d382a6834b06943da91e6834b06948f440d580ba0354029828f03f61ed42b68fec851f07ec0d64269859e03f20fdc6a5033e0a3a06ac05d00a603520d2c6a503ed035606a80c58dae031206ac7b5034a03542b491ae834b15a445f86a50eaa06948c68b2f136207de28782ff0d9106962b782670d961204443414d8aa6118a02ec14d1fae01740a681a4835f1ed48d441a5834a2b1401c84c909ee159423291b6834b15a48cc414d80ba191c029814d033e06942f48fbd064a0eac258867105490696029805d029a069402981ad8f6a3f820d2c647033e061636786a511061a8a0a6c05300ba053432381678ad21f2a0a6c14d14ba191c2b4919c829b2b5434f82990263465c0ed91d681ab2974098405d80ba3f5c02e80d4827f0924135876481ab014c7a7819f064a0f44576919880bb014c02e8ef91e9a29747a9405d80ba014c7ed819f03b621347de405d81aa0172098c973248615a41b3864d2345035642c8aed0d9e1f2c062c3d10c9a0d141b3834904a608dc17582b480bb01748db805d1f92017402991b514ba46ea05ec4cd0a7102a601c88770179017602e805301aa02a47a78b3123a502a6657819f0152339c77c832500720eac2b29259035e06b423284630ab207ec31680c481532cc40548fd481ab014c09885e91faa02a47a640c58a5e16d406240a9a51e2bb48cb405d80a6017405480d502633d3c8e98129899a1f4206ac5db0ad6119426480bd97421b3c566879d077e0f441ec40a9a07617a481e405d80ba02f40548fd516623be2054c2f302520354054412991ee3d3a05ed03b16623c0a02ec19f00ba02f42b580a908c6))) (q (ReplayFast.packedGroup 6 0x18c0c382090c23014c308862d8ace3aca308c7f30ca218442468e5d1cee3a940e680ab8cb202ac0b0441d883a18b431b843ba17a3e9421d83c320d118de31b83c30cc118de0a48636883b1074316c6392299107620e912f071a122475781db2246189e47d8626883b014c20e874d2265107620e866888731b4403c841f0cce130a20ec6d10c0a10e420e874d2169107603c81490bf217f420e86512236121c316441d80f219640b083bb078a17cc32983750e8a05c42d0857d083e1072334c8fb0cc31d34831462d871a446a313c65907760f143cc86528c0b0b1430244a18002001c4aa88eb09423692302c6050c5a189c75790bd229a3e940139069087710ec322c1db2245189e31386398e9a44c2223c001000e111a313c627004e18de3a690b520c63e740ed843b2235111e32c8161088e044416785fd0c6d10ee32c843b02c118de034870b016518b60198627878600c2302c0250c0a3abc477912e8c0b00943138eb10c0a44c2313c0250873159c75384390719182e1af814306324a0a2b3c26f091a11ec2b3824e8c0b12341c645678dfa1982235d111222e159c06d911908d61c64889446b80fa115488a910f0c1215842b185910b8e215c7cc8605001a182c23585770c37107c260460ba21e203c23e4605804a2e147514567a22a443c3028567004a00ac751905f091a182c3e991128c17009416291151d461234305460d8992159438d857c8acf1814858910f0c1a444c2b380790c36018c751461ba22a206427e89548acf4454887880f221a115403c87d320be048c1a4861b1d46027c2b3900f1e3e15ac91e461b8c3611f2306d115221e18340318ea30c2f1234308c8a908f91836887880f0c170e348864605a22e44548878f990c161814889860d1d46009c42d905e8c1b443c7cc850f103118167cc82c5221e143c302460ba22e443c7cc850f222a182c40c8ea3002a0b2c045910a8c17443c302c80f08f502c607680b08bf71c648d945c196fa142c17d8adf0ff902e626481f524b206a425581cb0172031a2dec08121e516ee2f38b308a9302048804379850a0de42a445b58bda0edc925459f8d3a0ae220ec10f0839046e08d80e08b130edc3fe45838c1201f42fc455ba0ce017483a455580420e4a2a9c6d305ae314a2a6c57f0a61152613c821f01f9150639e87908a6715942c88c488a07133429a41a1803606820d2c1a50b81137e353877a888f0eec22343f78b7a0fda19bc32b066d0486397812086cb10fc1b243218d7e0c82094c67f0251136e369862888df1aa443240dd89b60372180c305060110b6368842c889b1a9440043fb89c61e1a1b6c6a906d9058636c86268087058402143e38d9e1f620b8c55b02e10f6631b86e284af1aa462b405d845a017210ec21d04ad04863368120815b1b3c05642b9875e0ae420b887e858317b45be41298c6a0bbc2b0410d8bee31ea065c3b71211024e049810d0252032a0bec80d0969032e04980530582032c282880d096a1c3c1ec40cb81260b04029817d0e1e12d402e88bf01963e6a0bec0930582014c1ec817d09690f6602e93030be20d9c83080c31f3505f60be809285830174029911d056b17c4426412983b60174029812902fa12d4981836717323e9a0bec05d117e3e9a094c05d01a10436049805d00a6043409482b502fa14142a084b28253076c08682c1012604a41ec861100ba44c21ecc0530126150402e8185096a14e40508f270756014602882a485830434370809300ba04a430891308253017489d410d81260174094810d03b60ad428280df058105f602e872b224904360be805d021a1f140d38f22821b0174029810d000601d425a8539099244ec2cd87d30fae12042b2846f226104a602e812903b60b0402e82b50a0a037c04942c18e564182094c12901250ad6395911c825304a40be805d0f8a44ea0bec05d20d504a6036810d80ba44c402e844907f644ea049c05d2292024c06ac1db224102a6423834281270174395864d0fe23e8a02ec0930f6a017406a810d0152225c22b821907b23d1a054c10d0fb6017439580d52322225c41b8eca812705f4086845701aa01743da80930152076c4778f6314620b02054c72b07c5024e08688a100a604343c684b501061ed402e872b01aa04a4049889520860d2413b834508a202a2094c1290569103679f918f0fca3b22086c40d021a03543da84de881b0174395810d01aa06ba0bec7b50a06017406a80530a6605f420681db0fb63d8c22691cc881b115c24881db1ec628c4206453380ba1cac06a919a8a07017408680d50e5646a426fc1db23e51136162820881272cc4266809287b328c476942778ac6157c2ed856524962c4c91e41a18d9e0682086c05d0e5604320c8cf4114623b2a086c191021a035402e805304ee1ed40be83d90b361f4c24087db089a12d403a930308920d9c01d882f1cbd11362cd85390fae1324202c56508d90f660ed87b501aa478213bc10d07b209da1f1cf411462225c76543d98f6a03548cd859b08fe14148d7427781aa014c15a4191821a1ed41ec859b0322035402e80bb00a60f8c25a807526060f4c1b387d308fe00ec27e850304a6056417581f318de03ac97f87f7004a176c4148ed3166214cc13b84b087c7166c20287d70fa611fc65991911c1e140c27f85390fb620421ecc1910292) (q (ReplayFast.packedGroup 6 0x444c02986512295035606a8155030e1f4c1b88175891239920aac1551d1d035601680d509121f4c2cc415589121f4c8284121a25644b4090910d00a620e2090d12d005a0552055c093003e02ac8958eab0912108423e8fa10b2200ac12b846a815702ac0908215024205d425e80d581aa3a8a0bac489097a11ec28781db1f31048641f8053040102ae0558e8f097a3a8c02982f510f23aca055c0ab08aa01e40158489097a003423e859102460e0c352874902ea05cc3a381210a01095e1c3833904ad02ae85a80ab040312f488640ab80a619448994093803e024c895913f1d5612242108fa1049e101a049c01f012602ac14f81550402061a14fd12d042b3ab401d8fa2840320d442d8e64830f3a0c01d8f7482ab3e7442d90628157036c055802d2226003417a8154830b1a941c787550f32119c445874108361ecc3418681093d0556352825306ce0802055c0db02aa02ac41a80db0e3241b20aac0db1071024e06d808d897a03fc006403b8912108200fc03b106e00ec10a9125003e450c7588093011a055488b906b05e6176c1d984b305563e9c27e82eb0726000c00087e10d5e03aa0aad06b05e6176c1d9802d1f4d02368a18eb10122055488b82ab0ad23e9c3708f27063640640e6848509fa036401582eb0a5203940f980ed03520a7c04641558f8e1a9c30b914c812700ec10a8eb1224a061c835883b222e061401d8215224a007c8a182f30bee18042ed84b30962132415582eb0126085403a803b02f224048a68155000211c41fe851885e715842b192670aca16446249018805b00b4479418791f600ea049c31b203101462d88fa6807708548a49125003e450c01d8051217e061c0499116830f014485f88bf1f4e00944794093a29214e4264834d229a1c64049915080a315447d3871922a24c0c1b387b91732445a01dc215224a007c8a1803b217e0144835859b0a721f4c3eb84c909021012028c4bd0142445c1d580511e4e1b840c2c5691f4d01462f480510a7100ee10a8eb1030a41ac0c391170b3600ec1b38719260645420c3c7190ee245420c2c215003e450c0c2801b0dc22f847d34185842a007c8a1832d222e3ac48928f27030a3e9c28382f30375061610a801f228606148a885e7030e12ca196cb3705e1061e10a9125003e450c27e85071f4e01d4370802b0a4a1c9c0c382eb065a0a9c18783ab0866320a10ac215003e12b42209120895b085400f856d223d085610a8695003e11ac41d8215895a08542b685c78f720f6e0ed9112842b12b42e38ead0a8e444c1ed8215228d151e28285468b8f15b425645a581be16660ed905e8aef29d4040454b80de17022a3cb1b000223ca256c01f227e12b425cc7b908d512b600f8eab095a12e227dc6a5040112e6833846b097240542c681a506be14c40da44b98b362d8c06f8b8506ce143c8a08343068e3e843538546895b007c23ac4bd08d7076c88844418d2a447a0aac4fd09f603940f980ed02aa11dc01e43e788a64a921b7c0df20d90c7e03c841f13fd08061a381c38eaa1f0207fc6a510e9007e4a784a9003e003202ac6a906dd007e0e18201003e2b6422a807d01fe06d403e801f09ca078402a88150a960c7a0e1c1c304031aa41f387e8838720ec06d807d097a1aa44798381264e0004016888b02c61c7c1008475249e12e40e142f989c603642cc82f888770f3c42143538aea0d4c3b08728883b13ac56044078fa6419a1d3c5f90f4e0e4217cc75312a90036235800d04de0be40ed914285f3447c8a18719228a1cac32687f11f4109be006846b00a6101c2358053001a0bc42358053001a037423581db08d60034137871900a644cc893807f0db21f52137c26f002a197c031807f095909be02987190c59093e09183830056082c5e4835f0b49037638c913c81ab014c055c7191d65018e0298719224d0036235800d00c6450c0ed911f150a0ae2031c00d08d6018c30481610156090c89d40ab8c12158c2c8807d0bf2058405580d501ba3e942b4912281bb03742b48a8481bb18747ce40d58c124a42055c0ab229a18240b08644815702ac30485630b22035430e913081ab02ac30485630b22058430e81db223502ae30485610ac6171c03e8577074e186a031d137227e451c8a480631f4602ac63b912c81573e8c17f88d71d5a01f42564063a28e018c896807d0da21f52031c0631d5a0f6c4719120801b11ac006913f226a4504055874d2255032645086bc8157450c8a088370ace3aaa006c46b001a44dc055913b216e3e7c1e1906505fe014c89e924300d619441b384fd223a11041a340aba27202ac89490b72276014c89e86510192447475486d905f2183461a40c9a276076c313911c815744ec0ed911d0db215ec06e857c801b11ac0069147229202ac89680c918ee3e8a064c079228e42ec029914b0faa1b643289120815745248a380ab019201fc06a40c99f460bfc46b84ad1d5902ae8a491470ace018c756400d801a11aa01fc4e500364892006c4550c0a107401f862101563e9c8a68f2701b2003400a80c91d6102ae01f843b0c0a10743108837083a181406c80aa841321cc3288f9a8157061c308403f883a181403c806301564534758848d04de11ec01f824f09fa03b43f740ab8c0a01e420e8187041218dc85e8f25202e07340ed80ab224518de3028079083a) (ReplayFast.packedGroup 6 0x124027913100aa1cac1c2867b1f4e01c48a18f27099a11946058b0e80ab04b400f80ab009201547d3813509520c8209ac12d009201547d3808d003e450c36c816103be196415c85db0b5242fc0aa83ab0092007c12e827c825b007c14f8055025a01248a183211f4d04b6024804f20323e9c898808d003e1b640b086590572176c1d590bf2496496479388ef03a901560468055030e032400f805501570f3c94640558092013c898808d08ae406402a9143055630645988f27146205d202ac049009e023422b801f0db2058418386590572176c1d590bf24963c9c518816a809f023400f85d5009d014639586d7086610fc32b85b70629013e024808d01560144046831b0092007c03b808d08923ac402a91172032013c8358901089a4532093c17902ae302c5ae404f8092007c04680bb015612a48a88dbb02921b840278f27217e306492581cd07560ed4259834509fe12c41a481270356133c09685bf043902ae024808d003e450c36c81610cb200fc18d82b90bb60eac7939019249642fa024c08d003e04d4024867b012202ac14b867b0e563e842db911110e6156a055c08d003e04d4395867b0c9a0d9c1bf80ab1f42490c888413586de0612027c07708ae48741e785370416275c43081c1026a17dc0f883f5044e013a0c2c185001a0cb41b8912b22220234352875511160d9c1c682d504a109be21a826e86e3007c0c2800d011a115c4a4435382c217f42f9843906a6136a19cc381075d06161968339003e0dc4895818509be49048a043719b2a007a12ec25d17a60c02196c08d003e17541968371015602321b8c055001a0cb400f86a514ce44440fb8fa080ab007c26f87b900a90cb6196836f852e0232196c339011a0034226801e864330641d942f18bda0eca176c071092e13dc16e88430d8e1cca0ffc4ef072902ae28284a903fe02aa046c08d05e109f692c906a811b023400f8371227e09f48a5829f05d909f6395864d0b6e3e8c1b3832c84df11141b980a8811b0dc400f808d0e5609bc190408d811a0dc413e871906dd09f6282827c811b0dc400f814906420e0c1d7808114ea02321b8c01f0db212a422a846f0429054636c895f05ba13ac04e815101690d365e28a3c8673200c00f42f1a292007c19c906b0b360bc47d3871922a219342f88367141a42fa19cc01f07060ce2178c01f0e560bc219cc64d05e1061e00f8187060f1b64183432da486444a190c67b0be20204326838314ea419a179c7f1075d0bb60fc80808557007c14fc6d3057109be0c280de84af1aa44498274842b0e3c00642098db201fc219843f062a2eca0c2c5050a1e3e82055c85708fe14147d04007800e23ca049c6a90715007e0559125003e3e9c0c287b90ad2445a00fc0930156007c8988457030a28c4793802d030e12448a14187895208520c2c0930156007c89881759d6212241c6913082d7445c22b84a904de1a943aa8185111616841b3816a82cb1b1435c8165028502ae04981750156061c14b911e830f170c5da81871f3505d600f80ab2236024c0ba8f9b0a1e490423f91230b2217620bac093003e02ac88d845702ea447c3608f21146211a47524175812602ac254802d221609bc352875511160d9c2ec8591104905ae297825082431a9c1c540ab81560a5c04940ab824202ac0b58fa1007612e4755416b83b600b48884155903a0032055c1210126115c0aa80ab00a61b543038bb50b220a7c7cc861d084e3e92055c155012602ac0b5813704ae05d4287820912b615a43dc90b08413095c2c4905082eb3dd47c282090f723e620b5c0ab02aa048404982ed02d61b543038bb50b2205d414fc7fd075615041a3416b82d6095c14f82ab0a1e0bec4ad8e8f037627ea176c16b049a095c14f82ab0a1e256c4038e8e855723bc732429fa0a216247ba4257a1823ea41b8906c82d701f430485630b2205d43fe83ab02d60d1a0bac17508f905560aa87b9042b03e400641558126048401681db11de3a8a09bc6d10b0504d61a28137038100be3e3802f06fe19cc15f8c6b05da2f4c0b685a3026a0674427837f0ce60d1c33c835106420f5a090c093003e02ac0aa912b20c63a9c10a8f9d005a048210ac50f12b642d403e86090ac2158c2b2859118921ff480883ab163204ea0c3c59110ad02ae47d8093803e024c8989149015641ac0c3859b0e3245441c484650ab212ac06f41878126450c00f9131229202ac83587c5229a1c643c491508157024c00f91250156452425491310e32454438784d28157024c8a49143097a445c02982f08127024c05585c7224102ae0558093030e41842cd920d223e1ee4031910a840313844454187830e14143dc85a4830f1ee4006871903b61a948889251223105563dc812183b6443206ac1f3199d02ae0559121097a0f6a055c56d015611d488f40ab897a003435284551a0203fa049c01f012644c48a485171d61024e04991210156418400f911b106a3a92055c01f0126446c7528489224202ac282880d21664a541278f9a8157024c890911f0e32449c25e80532215024e00f80930156035428284691d5a037c74140d58a0a44b406f9062815702ac04984690ada3ab2055c0930952007c8968577003e024c896870f2266179c9024093803e024c055812101aa44fc755883520cd035606a8ead217612242108fa3005a))))) (q (q (q (ReplayFast.packedGroup 6 0x29c07d8257097a0e0484f90a921560bc42a49327075e0db42e09080820b025c07d84bd0b6e086c840409784ae03ec0148459014e04140b181570a920e041a383ab264e0d241d786a911161ee40be8755012d055e28388a30d520e0425982eb0bda21740ab4163a3d647a41c0850f04c646841d7818700d6490423d82eb23ce12240f68184820b029c07d82570052058c08287710a91088e08882a0820b141c0fa88a30966177c2f28b67018e1334265831d0446490423f88070b2e041422e933510921edc3808e4482c70c5c0a491e90d520e043b8850f02c6061c0fa895b114a4a648d0421da51a40c2053c0fb04ae029c8e991df0702477416090ef264e0ebc1a3834907524662053c02904ae03ec8e9821d0502029c8ee428181f6466210ec38500e2477433a8f4e81f70a0407d821d06fe15b41ed437f843603ec10e82570b6e0e52140c21d04ae09d410e82570b6e086c7df42758e323f9207dc21b043a095c13a86a907021ee41a183470cf20d247358fbd0c9a0ebc1e2888b0b7a0e8c406830101fa190c14080fa84eb087412b8fd4843b08741968274860f12f42db908484eb086c0148257043a09d43dc84590e3247c4183842084eb1ee42db8ec70076469210ec21b0f72095c10e9197233a0e043d78a5d068e467c1e985bc843b095c13a8313097a0e0410e83af0b790c4e25e909484eb095c13a85b707020d1c1d783ab1066298c92c42758b6e0dfc38c83810686478c1a48642825b1c648ec4029825a00a413a8fcd04ae46fc28391c9062e1aa425e8381211a058c131918f075e43940fa8b7d114a4a6461e427584ae00a409682751f963f4438c8a751fa61dc47c5427584ae00a409684bd06261dc413a850701be42443d790928627061c45f8275a386216c8454265961e215c8e142578d52033a10dc3810769060e1c086a900fe305c36c888b06860d1c1d1830104361d3a014c7b90051025e76491a90e124ca48184029805204b404b838b03063fa42a38fde83070f9c25e838104ae099477490a92652060c824870923e509961c08263868e0eac3fe4257870212f476490812652060c8188709235103463ce809a812f095c36b89db04e900a6068809700521aa41c08d1b04ca098c18982670822296204bc0d1012e09d2068c389025a0e041c580d1076a0e521f8cfe1170a39b21cacfc51f7e14144068719030e1dc47e340d187160e040688343068e0d241d48381068e276c0c187710f06061c5e688bf0b220e52068c4bd07ce034438c90a50ada42ba1edc7191fe10ed61a1834706920ea61d5817c87171aa41c540d18b36215c38c80d0872b215c8d2438b88a6319a1c4c453132d0e1e38c8e7486ff1c6476e42758d52114c94c8274825b04b47e48fd707ce0dc638c8fdc86df3f7438c8fd685f71c647e6417d854e08d4175888e825b04b40be82fb112646da17dc12d06e20dbc17d437186de0c5c0be86a7025a0dc48e98243097a0e0484b8163075e20cc0df8a63128d0dc61b7817d025a0e041d788330e32479452e91d886df03e40bec12d0d5205f40e0827505f6477c8ee91d30eee466217dc4bd0e32467c8f291d9213a0bec4bf88f721ea152c7aa417d825a0dbc0be91b70f721284479417d8e32467c8de91e505f623dc0be436f8d5209d40e0d1bd0e3246da0bec7311ea904b609683e7236a46ec8db850b02fa029c8c5417da36a17c40be409b83a2026c0e0436385f610ac3fe432d8a0e12cc2ab8b0e86430e3c7f7431fa3d20bc48fb405988ae0162183cee509124712179ceef0912473a155c5a106b5029e28582fb0fea029a13ec01b084509760f380fc848724dc7eb421d94ba426a108c36310dd07a6017913a83ab468c3218ec6811b023488e40bf8d9e00e43ce80bf0461071e01c85850b1610e4301831e83830fec0c081d0835700bc8a841878d52015a0c2cedf03f23ba20bac081221105ae1f583f10479054e0bc815282af47dc8e584691dd503467788b8523f102ae108860f038d01de083800f00c1014616180f280931c648ee402f809202ac809802f0f1a42dc03b864d0caa17841c2872b06ce44d402880711f3e31ac18b81e91e46142c0e692431406443c0fa837f20c901de024911d00ee443c0b580d082ab2e0c2b04077809202ac88e802f0f1a42dc0168f9f00ee44d425e897f20c901de809884f0aca0552017c049227a01dc7cf802f02ae061485b82c102e9061602480771f3e055c88782f3005d055e01780ab009201dc7cf913d02ae42dc6358185058244d20c2c65903be05841d5825d0bb649648324157867200be02480771f3e447401781358ad2443a017c7b90156012403b911d227a404c0ab80491f3e3aa488e82fb026a44d40178879216d04d60248b7d0bb612f4993856110364192017cea90c1200bc2b185610a66419203bc0ab009244f422b816b00ee0614012809908923c8c8948803026a42dc2818175809205d209ac457026906160b580ab11f6065c1d484da82eb44d4533800c82d7012488e802d02af076c88741358b3e1aca055c04f226e02ac09a913502ae17c485b85e90e562df47cf4157809e055c121910e82af013c09a9135015644dc0168f9f0ee2297485b4155897a0e043dc9065068631147544135809e02ac029910f025b1b544bb40ab809e037489b405589d602d2027c01f011a) (q (ReplayFast.packedGroup 6 0x199466185cf06b509fe352827e85072d8c762427f8506070a0f4c06d108900de16f803703d206061ae81810db62924122c003006906061ae879d0e4a00e45288b2b064a0f241df8245042a2b3411485210ebe06044b44245848a0e9413f42879e7e13348d04241869e10ba112c2df06ba08f44f6863b0d4a089412087a10d461df450589d70f7603f4143824484830f241be8340844b001411241fd87920dec1a341e986ba07a412081fd05ae2fd465f834505120c22120c35d064607a20f6c3cf1895074e0e9851a83d3212c12081ed05224a141b381e910aa3b12148c6db04820b7c1488241006e07b436884551d920a6c3558326853700dc8d480370ace46aa148c719232a40dc4168ece83db09040f68037043507b6148824105be0a6c01a8019057e07b478042bf85220a6c01a8019048215ac38c8c471e890a6e5288241006e0d7479f829b0aca00d400992851d920d9c42a89ed23510a6e6238291806e090436d82818d76463a132c7192389097e7758ee90ca23a6a10dc7932341023e1ae8536806f00dc1ae8345078e4a141b38c090452023a01bc555006d07f6166828717e9023e4a58bf4806f00dc942836704a2094c13382eb0aa500de42581fd048200dc86a90d31d26122401a821b05161d2c86e4037848207f452882df04be3cec816918b1d8a073401a835d04ee086c1a28451232e15842668565011e00dc22f425f848207f452882df04be0994244828104c640d401a874b043640ba131c26308f90a067a1803504360a5c79e42659d9a00d410d82971d8d098e2c8827684bf3ce48159193052e09dc8c685910b86215c7dd41fda50a0d741b38345081e0f5c1f6894b03f90906942835d06ce0d1412883ab04ce0a9415e824084af0df4126415599960552126c3c7068d082e012807501c2082c405423f83e6054a0c0c79d00720854566817d047e1c942e8858f0d16060210dc00304990856164829083db40dc2dd902e83d303e48cd41d9899a11f42c88b3108be176c60241d586220cf2069c1d509ea30fc06983e08373062422181b883ab30fc1f08c6112bd019e2408066836f0bd452341b580da13bc31141a594621292025c58d036a0d7c298804a830b16340da8af306d105960b2860a82eb12d40ba418380da242a0bec6cf14c1012e02581a482c7013c0f44077804a01da0abc6d1083904a63458128826b013c89d4121805a444a003c22d000d00b6016802881f71c648cc40a7814e03ec090804f226d04860278029221e013c0f4804f01ba1b0c947911c820b0c6c0f440fb809e048407d911d00521b6425481048243013c07d911d024200a4887864d06ce490c89d4121809e44f489a80fb223a1b4c15c90b7058244ea082c457042903ee014804f0269029e0278f9e805300a4003932903d100a6027800780520e041a3932706921ee43548007014e1e343e08755020a00a400387b9030616441c080a70f1a4c9c35483470f821d5407d834907e205f473986431fd9041673586431fb1029e3548381068e029c3e0932718f20e8c0b18ab70e9d029e014932706da001c2db824d04363f147de82971f7d001e01483c3000e00a4082878d014e4c9c35483810f72222c1a4834707561ff474586430eaa42b2003c029020a029c00380fb07860e041d7908502fa41fa082c0a7000e00a41e1932707021ee41a48347075604143fe905b1d16190c85680f90242428c17890ae820b00a40c18591264e0d243dc83c3014e001c082815710ae421474584df0c8642b20b1c41106020f5a0abc3070b6e0a5c83f40a78436001c01493270d520e043dc834902ae058c0c280910f1a0ebc053888b0bb61d541d981d4830b060c2c88381068e0eac99383490f72496411a88570bb6099c2b0874f0aca0bac16c88a31dc5060e1c083470c66158a0bed3270d520e043c6888b0e3e0ac20b1c02902ae0e0400387450b2223cc000839304c9055e014810501f74c9c1b6824d01f5041699386a907020db4126888b0746060c1a387b918f20f5c21b84110e9e1d5414d40978b3e2142003c029020a0614014809702fa001a082c157012e041400384a90052058c048817d264e23cc354838111161244000834707463d4c05383c7047202940db92c30b7214b45e64157812e001c01481d90672055c285818482af00a40ab84a913e202420ecc097020a001c2548029067202440f691e503b224220f6c50b058201ac24882eb013a3d5204bc029000e12a43c680910b6e07b410d809683db4c9c354838106920d1c11a83ab04ce097c175806b054e061e285919c830b0f0c84d415787864272082c02902ae001c014810502fb1aa43b680a682c7058c8f280cb2339058e285895b0582467a0abc83b237504160148007020a0f0c3548b6b21110416254878d012204143548381068e0eac3fe8b6b237504161c087b90b6e1d14762918b233a16445be83cb0bb60bda003c029000e0c4c1e193270f720d24742864301f2426204bc3c320f9001e0038097264e1aa41c087b911160d2476c86430eaa475204bc007005203ec04b8862800f00a400385b70436465a003c007049903ee15f8609014f158499383810e3e222a04bc1610cb2176c1d5925902c21824124889b0f2d00a607d80971fd2025c07d802904ae3f7c05387b908d239ba053c09701f63f5a04bc105012e) (ReplayFast.packedGroup 6 0x17b41db802a826b00dc899804b03550466025802e80b7005c298814703ce0f5a012c02500b60a2401b81db026901f626480e680b7009402d807d0232076c2b48fda8233115c51881db112e3b6a03ec7db03b63d4a02dc037009b029c026806d00a2058a026c10b05e9009609d803700b6014c14e8025023201f4362928d081e0f5c21f843d07de0fb4026815900e608cc00b82110c921daa0afc3871cdd0136362836706be115403c809f009a005c27c850880fb046422a807d0d8a0d7c0ac801703c21e541cd8c73026614220acc6c506ce013601b80530fb601340c74119806e014c14e81370d8a4a343ab817e82171b140af81430d7200446284025804a04ec01b805b00a605940b8811902161c642b48158821715a40854119804a016c09d816502e2046444b803700a6115451881b70e32076c77841b7806e014c12f411982e211545188897006e014c218845508b209243cc824f02321c642b58e8d08c61f14240881305e505c60b885690f6a0e340ed856f0902099c6618fec82e311545188170836b0aac2ec417191de1ed40ed81710719059609d816500b5063e7b387191ebd05963ed87b501f2076c7b1405b804a04ec02d816500ba063c38c86c30d8a3f941b387db0a563d6c0da8ee4831f063c36186c5251a03241b383ab1fbe14ac9048ee3036b2d142b782bd0367099c0d2418fa51a0eac9048a2b1eb1057e946835f02fe15fc0af869b028d059602d80250276059402e8719208a01743ed8f5b168a2d3c2b48401057a13247f285ef1dc9059602d813b004a059426388ef031d067635287550bb2222c2d385a106ce040c388894b0805063e22b818f1462076c2b48fe2831f076c77141658fb6076c7ac405b804a04ec0b286c506ce4a341d5825305d64824361805d053a063c38c87db1fe2016c7b3418fa51a0eac90486c3031e06747f480c986be1534064419d831e4a341d592090d863fa42488efe831f1b141b3825305d6017414e818f033a016e1af801706324a34362840f0d9a016a0ced28d075648245158f5e831f014403a80c8826704cc1a8818f0f290596012813b02ca01740ce81b30e3215b482741b380ba412c3b99048833b009409d819d00ba06cc38c856d0ad23fc20d9c165033a15a430c419d80ba067438c856d169e2d143ed84c908020af40d985ef1de106ce38c805d1ecd06760b2819d168a076c2b78401057a099c77481a595ca129c2f7419d82ca1f6c0ed8f5e82cb05942b4805d052e0e343a684811fda1d5466186a517e6222a0b2c45702ca28c414b838d11de1d340b8c48108ae00dc1248eed0f32204a0b2c49100ba0a5c1c6874d090a3d8c23b86a50eaa080209dc037009d016e62c805b11be0f5c941886e80b7005c03681e1058e0a42012c02500b604ec2b48037014e01747e982fb0da2160c7c58037014e01747e986511fa104ee02d80250ad20be401b80a700ba04ec0acc1db1fe104ee01b80a70e32042e0db80f903f5016e012805b021504ce1ab81e1058e03f411c8222821715a40ed8fd080b70094085805b0ad23f5c01b80a700ba0dc2085c02500b600dc053805d021615a47f58fe50ada3fc2085c5690e323f7c3b98fe8812b1264661405b806e029c0ed87db0ad2112c77f402b8ece0252012c0250056016c02e810b0381043e35281c28217042c2688455021e28c438c805d23a216bc76b410b82160174132810b00ba1c642b691d081ab166c06f80d502b1043e02e87190fb63d2a085d1bf00ba472c3b991c881cf08e4566405b806e0a74166802b88a6009414e80370056014c03c82bf00b6006c3708581249e092c2c3841f07d205c42e481a5036a1ef4085865d03c606cc35880e681131c647aa405b80b6076c7a9887d01f2478202dc079011100ae2298025057e00ac3708a3100b620bc240805d02ca01743e9825680b7012c4178481023209ac0ed904925f242a2015c05d0f32012c14e813b02460e0c050802b02660d646b683d7259a124c209893902de06742d6801500b6074c073405b802a043c02d82fc827704ec144c79f00ba05960ed871923c904ee02e813b0aa205940ed871905350596025805d053a076c286910120923d7c2da91f6827704ec0b2805d04af076c4404165806e09243e981db09021de4172856e8277046413581db1ebe28ac93282508267154412740e580f210e42f9842c80a3115c028402582ca01e422b802500a315fc1af8143013e23ec2888728804b1e640b282f900f200dc029845705ea04cc51887c311f634c401281db23a243a40288f48804b009403c810d0c12095c09d840b077a107c08180fd0982043c2a180e5065601a2099c28903b604cc76a42f5806e058a0b2c29d006e059402e82cd0593017415fc0370096058a0b2c2bf02ca00dc0ed845714620a7416687db1e91059615f88fb0f320a2417a816503b646ec76a90912072240412882c92399059600b816485eb076c01b829d059a3b542ae8f48859b007c89442bf906e0afc00d82cc85af4a445dd857b05ad0b360ed857b1776012c01b859112de058c3ed82cc85af00dc124877914f6125444642cd809617fc7838f531e1a24045b18f6305930d9c27d42bf858a15ec91292c717fe150c44284a50c7e2eea0aacb45057a1ccc0aa863d19150a6e3ed8f66852331641ab81e10a290a2601b824904ce))) (q (ReplayFast.packedGroup 6 0x2dc11c81fd0e3245d2070c3ef07b22e0c46940b38012002c0078189092602ca063c45701a2002c22a800f018e45ba059c239016602dc088825c818f45dc28383b3144e0efc1e484af01fa13243ba8239253d02c603e83ab08ae002c22a83dd03ea03848b791770a0e06a40e584af018e132405840e188aa0eac1ee87bf032a45b2042c02b008e034400484530016003c06a8437087e1114042833f01c201dc57281510bae089c19483650bde062409c849c81c3111421b81070012002c0078157066e0cac0ee8c75031203842f7866b084a085c0a240858056035421f8437020e011c00484530016003c1a18085023e055c19b8c75051a0574508829308490216222843f020e1154004800b00ee2b940ae808524720384335853d0a350576083800f03d204bc3d64151820e0024005815d11bd0356030834301aa0e6c1cc807681ab103c007880501fa0fb40f44061820e002400583eb008a12dc1bb80fc808b0e841cf80768057011c22b80d1001e0d1c1a2839700560484030807d020e05ec02280fd07e60fd40f4404588ae0344030807d068e041c0bd845322ca0d141cb80090016035446f8337008a069206ac10708ae03442299165068e0024005800f251a0d940a8815703660382030c45701a211548bb916f0a0e0d141a4845701a2002c3508455001e0ecc11b85db144e0af425783f709920444059402b868a0d241a384550d3e011c02b80d10016003c03085e901420f740ef80d5005601f4156853909ae08da015c397020e05ec01588de82f70024005817a81ab034405083dd08aa1a7c023805700c20d1c1b388bf00fa041c004800b01a9077e06881b7809e443a015c45701a21a8422a830322aa00ac192917483670f7c03b406188aa1a7c0238057068a0d1c06891110142034422a916d072e0d9c004800b07ba166c506807d020e01840bdc41708320382030c45501a2114c8b1834911be01140d98234808f0184023845508ae03440bd9177036e0f4c4fc41b788aa45b422b917701420f740d8c07d032b166c42b917a83270f4c5d0417b88ae0344030804700fa05ec8b781930e3245d41e9825b1741064e06881838a1645ca0bdc04701a2018403e832d08ae034435082b900c2011c03e9159001603ea084c45708aa0c5c26a88b281f717048c04065804a15b42fd4047804a018412f86a10572115c22a804700ca086c0128507233e115c01280fa80cb009408440478d420ae4012806104be115c0328061004a097c02386a10572115c22a831711660bfc2fd91aa8213097c22b80658dfe3f02030c0470012002c22a800f020e48e4070866b00c206c4084818280c301842228009008e002c08380e1041e48e43358455001e0d1403281e10416047c05981098a76146a07ad16522de121c8bf4065888a003c11c810880c30024023800b020e0384107800f00c20d144eb80fd03c60fcc0f440618012011c005810701c2083c91c866b16be115c34f800f077a06c407e818304f6064c21283750eba11cc3a340478d420ae406880f5008e1114187404781ea1a8415c80d1001e011c18680fd077a078c2fa81e8808f1a8415c80d10012002c007832b02220ca4030806501660a8496181950bae1904188854302060834393817b008d06b638c81b681eb105c12640d18d3e03d4016407d9f5e0a247d987191f7209947d884550daa0e3c7da80d11f5a01f40ef80a705223bda068c4550daa0e3c068407d848a0a247d98719035a01f47d84291890e0a247d981ad00fe1f4c7d586dd1eed077e03981ac80fb3ee403e82891f66077c7da80a11eee1f147d7407d85123ecc274879907a63e1c2f48b31096201f477b41df9f5e077c7d882659f6e0a242b68fb283bf1a941448fb324a21c647dc41a38f324a141be81a2835b0a247d984550e323ee436a838f1f6a1f547d7414788ae045435286b3028d059e2bd8bbb2522125439181290b29058617c8841024b14dc3fd8344822b04941448037014e04540b088370f350586092828917e204941448037014e0d0c1a481610f3608d20b0c837022b045414481258052051c1bc9284822b00dc0538167006e029c2e28125006e029c47787b51ce20f0c3cc81ad00fe196436c816103be0eec1e285fd01fa05c41c68691022a120403486630216111c02c41ad806e06b4053405980b2042a0a3c265051200947de8265051200dc09280a70ade099c0a34125806e029c012812485130a247d6929105f2176c7d88cf909650a261448e6711de3eba144cfaf051209847db86d1052e3ec2144c8371f5a3ebc3a68fb484cb345c014425f806e0174053424188220cac18a4229836e45520c5c07f06961a64184417383fa0904114416d886a009c1b9818b02e62fec0b64257a08e04f48534223840217ac16d82270695080660981cf09b1014e01b805283f700b488541d383a63b0a0f3d1b312e63f1a0edc26d04d63bba0e9c0251d9d070e01b912900ba46f20e0c037227201748f141b7806e447402e919e8357131462f84c2831b0e4460a417f8ea213120abc43f06621eb209cc7550d4a04e4187832f066e100a0a8c6891316063426484a281af0e3c8c340b5813a055c275895f187e18d405a8151020e035a0b8c57d0aea139a0b2c05d0f25056602e8280828f330c14c8780827701742b7826d0e2d00ae083800f00da) (q (ReplayFast.packedGroup 6 0x18544428d58801b028c068800d0af6158418d844b01aa0d6463f83490bb6157c32d8555106e03243b180d9058a0434163884712de1684082810301d213b438a869d08da03b41b3834711160eac0de871d0ed2038437b40ed81da009475c812720e503b68cd862f22a903a622986a301aa15ec2b0831b08960d6463f80d9058e211c08680a301a2176c2af865b058a25bc2d0873f02060d1c27687150756265423686f30ed2038615e811509660a940c340a38262009a006c0d50692003405140d58af6157c39487370685028e05180d190760342051c2c511e60c6c2aa88371cee39e4051802502c239ea006c555058a0c6c00680e101aa40fa070c64320250036162800d01ab23cc068c555106e1de43aa8166801b155441b831b1076028c06884a9046a0032068c31b0af6157c2c88b8520860ac482640c99076032406882f9004d0346064821922ea4a442ed92052311032616480370492032489e82f9004a08a441b81251dba0d241358037046a44f2064c57b01922e7416b40c981a20324124883703b605840e940d1819200dc41b8eb28193032401982d704d600945dd8591170a05848d840c988b204d205fc0b7075646040649022816f460481180b7017e032690d82bd183e136401340bf8992408c0e6819f2496176c12c8027144e12ac36b878f075a296c3958316816f408c1e8819f2496176c5138a3d04b213f4271847b01f203d2007c2bd004e067c264916f016e02fc00785ef22b21a1403e809d01da141c57140bf8992432c01380b70bde01f41b19180816f45bc0138ebd08d24602042c027219602148b740b1857a1b4c0f640af8096459436c807f015b03e43ea917e81574a341e790cb0133009c042c1f9230101d61af806f0a621e542e98343073604cc366928280cb03f41678200808f457c3ed91188017002c3a1402b961601f2013c027016e4442013c04722c6009c0159176808f02ac88880650d3a01d415c804722ad01d60139177063602ac888902122f6019403a882f090213dc13e916d05da10848ab807d00da055203ac02722ee45b479780d122ae167c145883704c63aec246844d22f10196013917710a2455c02380852221009e0139163015e009c8b1806522f2011c03a4065a2da009c8b180ad00ca011c0588f2f1d7609cc24687f917ca2a2c83a807d04de18a2013c0b72222009c04c40b7810a45dc42586db0132458a055c22d015d011e05680d1008d01d62298a8b071d011e0568f2f053a0b0c0589179054a0a8c1d580b70192011c27684f3017e45f41db828b00ea0d141ac81f101560722064d021075602b414e80651d76011c064917d076e0a2c03a8345068e0d641b38c83039208fc83a40c982fa1c4405f40b780ca0612058c0ad1e5e455c0328ebb05862d2a056c44b22ee019407487190159019603280b12221019641b917701aa0194064868f016d0196032915681ab45dc06a9157056a27e206ad17701921c648be816903410346042911101931f6c79740858aaa45b48b1884b0109026604c916c805745b4042916d019200ac03b8f2f0fb62a2c130402ba2da45ec03e802b2482215c8bc85910f0103263a691788167002c1dc40999d7612243ee902105b21594366835f20ea27b43fc9178810b23bc75d4027810a41d401380b300ee002c04c807d22ae02841d587fd22f502ce04290751e5e1c64059917c810b021403b8f2f0fb61c648ab872b22f9031e064810a815b114c8be80c7003613dc56a80ac818f3cbc75d91110fb645f48ab899d0bc2276c1a4864322f102de058911122da1c6405b917d03423cba05bc71922fa02cc83a87db22ae45ec395885b00f902ce1c180a10c9a0eac51591568163005401a40af8db64442042c1b122d901de0058a3080cb1c644ce82b880172944005406188aa01f418b8311008a0424459804707aa015e28f9172808f1c0c8bd40458056060c8b6402b8a1e141c8bd400b88ae0344004800b008e00ac01280450f32018402b810702f62244032808d00ba041c0bd80d100160954187810100ee10fc194815d068901963508303039e0d1202bc4550d3e015c032837d08ae097c22a8a63037e0d9c10988a7010a3dec921909a810b097c22b81f506dd0196053836700ca2c3400586a105762ecc15b840f04d1019e45f86b680cb009422b82530f56009422a806502c901863cc80450056011c0308067014e097c1a18349068e009422b823504da043c09d91a880cf0d1c33c83430012002c06a8337086e01dc46f851d02b901861a386790686002400586a1001e0f1407e8111059e1eb405782b7025e32da022c04700c205b41b9804506850186050802b004a115434f804700ae115c0338085224246648d0805d235a17b41c181230cf20f5c21b806107663f02042c04700ce00ac0128457010a02340158025035a019602e8064810b011c033802b004a1154042911e80cf002400586a1001e019a042c0250012002c3508455001e0594033c38302460f143b780fd02220b3c3d682b7044e06e2015c4550d3e011c02b80d108a6003c0158085014e01f4058816d018e02cc8b181230d9a0d2481082350ad604ac133846302ee019a059c4550d3e011c02b802b010a034403e800f016205b406384530bd202cc1d991608167031c2f480d10016003c45f8539099202cc80f856b01c2) (ReplayFast.packedGroup 6 0x8494780ab0075008602280af00423cc403883850076021402280211e6202dc0578027017200ae8c08bbd1d7a01dc0154021808a008409080b7015e009c26680bf219614dc0588b14804301140578027011e00d4528835d2196008479885e122ca140c01d41018102433a079c72b007d035e2f8803e817301140578027099a10ec79840b7808a02bc15a8045007e45ba022c00d11f601148b080af004e02dc03e90730da60ae486384911e5a191c42182dd00760eac05c8534816f01148b080af004e02dc42184911e5902de3cc85ea808b0a7c06b8045016e071479a40b7815e009c006916908ae13345b3807d16663b0424481d8808b02bc04880d701e600ec3958045016d03ce0069169015e009c4778ec10bda0ecc03e807709223cd206bc0af004e141405bc0af090a009a057c0d71b2a03cc47190cb016a3cc432c83ab015e02dc8b740af81ae365407980af22dd03ce6ca86d9245604dc0798101218e0d4c03e847904c2143c92090cc8203365405a86d900fe17e42ed81370cb20d4c1d5807d18d64964080924b17ae3c22080c13706a631ac6ca80b502162f5c7fa40f39b2a02d436c807f0bf2176c09b82f9218a3cac085812b203903be2ba87290b96157a06bcd9500fe035a06cc8e300fe0e1436c84e307fe05fc34586310f4a06ac555862881af0e1401fc719007500f67988075204500ee01f916b007a45d401d802701ae3cdc077828f00f9035e01f916b0076009c248803c807f003401ec03f007a1b6c88c403d807e114c8c1803b004e45d4083810500fa41ec0848f37007a005410186dd22bd00f68c1803f0076009c8ba810700fa042479b810520f63b0c01e918701ea1f6c8af403fa30645ac01f902922ea00ec01380d91e6e03bc196807c807f45ac01f82df223100fe01f91830076009c8688a2701ae3cdc8ba88bf01de01f206bc03b008f2cc4013403f845a01d479b8047251900ee8ba812f007645d422a82f90da225548c184fd020a41ec1178ec31032035a01dc03b1e6e00fc814917500fe01e48af807d020245ac0459188807f00fc025916a807f03cc8ba403ba2ea04bc0898ec3026204cc8c1831b205200ec01f807c8227044c8ba4133826201cc272810900fa45d40828aef20f640a4117803b1d8504c65289118825f03cc8b5403f821200fc8c1411380ee01f48c4850f0d2641ec039885701be16448c185630c12157c097916b063613941fc81130ae504be03b807d23121a4c83d850f01be460c42b85910ac618248688c77230e256c226915e81b3009c266845908ca124406c412b8cb20eac9254047879e011a077c07701de3b0a022c04519f1049e16f8180824b0024192411f8122152200dc01b03fd045601b802682031f6c88c81010912121c761918703ca0af45cf918882031f742318333230503be2349188807700ec0139175020e141c403916a807745d407791830076457c416916b0202120412587db1e6d04062109188807703bc8c191750076461c07a882d22d503be8ba88ef05f245aa01dc03b007b09cc372403b807a3cdc05d803322ea00c4310916b0076462201ed07b02f203bc01e9175091245ac082810082131b848ba810520f5041e5f0800d230604142838ddf1bc6006c00a880d09662c3c94a8f371d8617742f185930d5a06ec245867d08120812082c1051e6e0c2c4174105820a3b0c00a8453006a44643ed915f040601f442d9188820b1b6c88c804b0fb640a48af80f50e12461a080c00d230503d636989da81e703cc07c918681e71d3430e8487029a460a076c02d221d03a689b803722dd039e13c80e7048e0d8413c86a90455039e35482d30455038668b802c81b7458406d80e1187e13f431590710d263adc40c80f922cd0386795910d01c2454c16180e701e645aa073cf2b22d203848a9910d058603a483880e70a9e01e40e38a490e424072074c6d10b36216c06f80f300fa13f48b580790eb1039e05083ab01c2454c0a582a681c319ec1d840db804e458453a916881b3460c2b5916a81ab1cd4392406da46201b2068d0c7001245d2064c71922dd01b638c917500d713a43cc80e680af015c036916e80af034c8878c3f09fa01441e18faf016a41cc02b806a80db30fc27586d108aa1c64351827122e9014647d907300da014403b8eb9203e05e40a4819708ae003406486a515aa17643aa859117c6222a064d1611d7208b48b88295090609cc24789ae817b0024367879d245e02f486780c90cf61f442648acd02fa0cd406a80d120a61f1435290cc81ab0ba41f683f30f161cb439240d18a9e05cc5618180819300247888027099a307a05ed22f01a2032405e8026819319ec01c8565245e03240db87db0d4a2edc8ad40d1807215943528bb71e65032616f854f030101862668b66801303445a886cf0f1a2c8498185f101b60f4c0c9879d0f16106c004806102820cd40be82150071018637a86f10a8a2e9a004d3030d9e0f4c3ce878b08360f4c0508b2126060e5c11c8b2b005a17c406d83c102c60174367879d159a0f8c3c580c909e20cbc19d8c1b0d4600241ee923700c1034698186cf07a62dac3ce80c98e761e2a006c00d05f2025c064400d858a23cc006857b0ac20be4064810d0abe196c2d0810309da11b424086b4801b0be400680c981a215ec2b0855f0cb620dc06487630e1a)))) (q (q (ReplayFast.packedGroup 6 0x9400f802700520a5c0228025003e009c00688fb007200a483c9169204e1d3424891851e6a01dc76080af0369007e00f804700b2010c0a3405b80b60ba41f683c080b710cc1f24043857a01140128043054a06dc1d5805f0069016636880790bf2024c34880b0808700945cf8042808f0114012801f0da200a402c84dd0e361bcc0a387070a7e130c0018035008e06da02cc6d100b6016437886f3012612ec2b085630aea063417740938da20e9a02dc6d1006a000c1d34059803e016c2ba86890ac2157c0ad87230dce16440228025036e1c1c368802908fe13f402c84c280b7011401281b70e0e1b4401483910ac2158c171805980f2051c023c02510be010e3ed8f34803f257c2fe80430052007c61f84eb00e61b4402281710a7e1bcc15e8b44803f034c00f404581c200a4021804700b2011404c4047808a016c07080290086011407c802700b2011c3608f290f0201dc2c88b0f028d016e02180e122b901660068043008a015e0709152808f00340228029008603848a988ef1d6901160228029006e010c3da801e808b00a40218457008a0d9c023800d232223bc8d780570322490c0a34057808646bc00691910052020c360810b234640cc09b80cf21b61cfc13b4047807217640ce81290af229ea022c00d068e00e40878045010600a4021845723221d142c885ab11de420c8d78191028e21cc58790db026e468a022c029008601147a087450b2216842d3800d235e464436091a310ae03940a34045868e00e4087402980520d1c0238025008600e4022810f2335011601483430692011c0128037008618bc88e4029808e009401b8043223a0d9c0228047004a010c0148f3b049203e4051800d092202aa014c02906fa00a421b80470086009401c8343068e015c13f919a80af011c012804306860d2401b911d233a25cc3218059028d00a60238025008600dc88e803900520d0c33c834701520d241eb82e100de04343a2810f0df216848cd81030c861ba47624029808e00dc0218025223a0924014834513ae0f041a4823910ce3b1403b81110c5e08d48cd82670e260752014c367008e00940218037223a0cfc02b8029008b03c48cd402981de011c012804300a240b401c802911f6119c11e80450b4e41f4331816b0b220bbc07e8c430505015e19f8a570abd014601c8043251a0d7c362857f009b103c02d404781c2011c887804322aa00e48ba804d1e5a01440a383c320e6015c05180cb218e01bc2e0917280af1b442c1805580ae431a026c047221e010c3ed9154808f068c5289171008e0454796800d109602ac1aa8eb8808f302416f88fb1a6241cc80f86d105f2034c2c180f901563cb48639171039a212c0f584831d72123c1034039801a1b3c22b80390d461e741ae80d5250900e601c88a102c500e6026803900ba024c25f8027099a116c023404d8086024c02e91530fb600e6026805d012600e47958513004e458414b9168809b00e4049804300a900e60498039009a06da01cc09300ba115c56a84bf004e00e405b8f2c807300e42b28aa900d502de14b874d230902d608d80ea816317f407240af84ce126a055c043231600948b040998e9a456a02cc0771d89015688680252235012614781468087015405280430092003422691b9052e4732024c0590042010c248805500921ed414b828f028e01dc2268f6280b301240108055008615bc14b844d0fd901260108043095200dc2a780990f32010c02a80a500b2008402e86d309b61134024814705820702052c7b50041016602184a9018d01560108037008612a406381628087010c02a8021006e013c01080370a9e016404cc29f023d0166010856f004209b4133805d00aa016466182990bb101663cc88fb00aa00848f690a110e6136c0a340558086008401b8055226a1ed413091d480ab0a7454140438db201fc2fc85f30046050c362810b00b2173402180548123476443991f0810f07dc8f8408590a60702034c79909b5012615c8023004200dc02491f123ca05d43da91f901fe42bc55f844d23ed012615c8023004201a402480850e3247a2042c0370e32047c2f6856f16620ecc135818f1fd201dc7744069804201a43da844d23c101a601182b9004200dc04887b500d209848f640698f6a17b424888ef0766051c1308eed00ee3d8a018c38f1ddd008e01187990445008e0108249041202d403f86d900a6026432c83c50062036405281ab010e021434080e3015e304c055824101f21e6424e802302460e0c0b74023804200dc124819900d2008a057c2d10dda0e72055c66b0181029634584dd02fd00c601880210492082403f87c30cb201fc36c879902e2062c26e82a90de500c601884dd0f0900c603f86d9004209240d587eb0dd61c4c60984d9078a0c52011c02300620b2a04cc0210492082405a807f0db22d041e7887f05a22b840e4408f9d421c6474d406587760f1403240858042014c291834c808b1a941ba875b111500fe5f8888a8053029420a8a1b0ac50086010836b0051008601f802901ce008201fc001000600840148279050a087c07e8305078a10a411d82b280530084401802880430084022835d0bc200fa022c02101ae008405b80af004e040445f80f300f9008602280af056a00ec0228021010a025c8654085808a02dc05780988043011405b80af22ca) (q (ReplayFast.packedGroup 6 0x3e00682568013001400a8021006e013c40384890042145c16c84610c4a149c135847d0c3e010412885910b66193c0bb8221029e0d9c2ce800d1a4e33a46ba4005801a00240468035000a006c38c8011006e038401d800d0022089400740118012009a002c00f000a006c004801d0e32449c1c78755251a0d7c6b3400f8036003c004801f003a005c00881fb22463c84752835500c6447a00fc009003e00dc013c02f2249007e00481fb0026038400d800f008e406c3ff8eb4803700340049121006e03848ac400f801e002488d803700ad003e00486db224a0464004c0090e3208b401680070012003c00a805d234e15b48d9400f81f208b4016800700ba003c38c8009845a00b4003856f001a08b4016800704da46a400d80f90011006e006822d005a001c133826d04d646a404a8ec880130034004918f008a08b401680070ade0b542304009801a007c013822d005a002400380292352006c13e87550d4a08c40eb8367007900a6116802d0f6a001a013c00d045a00b4003801f001200a422c808300ee1b842069081002a009c48091a8804f08b401680cd000d007e004822d005a001c02e801f004e099c1358719012a3b3a013c22d005a001c00f805d0d4a1d5401f401f845a00b4003805d003e1c648d880bb03cd007e38c8015001208b4016800700ba3f1c8d880770dc23b3c3fc90868013009c015822d005a001c02e80330dbe00ac00f80090ad608b4016800700ba1a4c00a80ff05b2227a004c027005608b4016800700ba0024015822d005a001c02e87a2804f00cc0138149005608b4016800700ba1c6481b87990d8a00e400f8075002e4a341be858500e608cc02683d6804f0034116802d000e0174013828080670034116802d02b2001a013c02b023a009a015c00d045a00b400381af001a00ac8d0822d005a001c2b7800d045a00b4003826704d6330c764848100ee005494a8fc0805700348c7822d005a001c01586930d9a00547648401206100ae006822d005a001c02e879900e600ac1be80332062087403a8017046600e41eb8585009b08441f683ef0c924a0a019c00d00560d9c116802d000e1e6422a80331d9201dc01ed1ab0c96094a019c00d023a08b401680070066215443391a9064e0d243aa8a1501ee1d02015c00d045a00b4003805d06860d1c1a4802b1d92190c08791a880570034116802d000e017403b91ab021e192c15791a8803f08b4016800700ba1e4c00f8027845a00b4003805d0e3240dc2b7822d005a001c02e826704da01ec8d8401f845a00b4003805d0e321b14946840f034e3d1403a83d702d6003e00f856e80131c643669086800f08b40078007004e1c64004803a800f001c275800f0e3201ac01d400788aa0054007822d0e3200ec05e8006801f0034007802700563cc400a80730da200f40569164807b003400780270d0e00f2015c00d0055003e006800f22ca4604026882f09021d2c00a404d801a00f6798802b80421f6c8ac400f802a08b4254803d02020034015802122b21f6c79884a9001e2d1201ec00d004245643ed8f3100de00f4015804d20ee2d140288ebd00ee03ec03e4051891215c40cd404d801a00848ac80b30142093c1d584d5054d00ae00a800d004245643ed802b1e61002600684a9001204042f48051024a1e741e4839d09621324566833502f9001e0068015009a00b4029916501b6001a026c05300420132028c3590799013608b879d013607441fd871300b5001e010804f0012430c8678051000e013404590c4809b013c0048455219e0144003850f0f3a02f402680df05c20b9c82981fd073901460048455089e431439c80bc809b11543e680bc802b0164016804d00a2019400a91550fb603b2028c04d001a0164016805500a245ba02ac04d00b200b4036803b004e002402a406d801a0164016804d0191019600a8f3b00b200b40128f2c80b3016438c8d1700bf003401b81270075016600680371a2e45ba028c06d0bce17a4068404d804a0034124801523321c64114401580be008401b804301ba014402f8021008600dc36982b90b7a005438c8058802b017c096804d002a114c101805f0e32479452e8fdc80bf0034010824901d2017c05291da80bf03d40264051809a012e0258022809b0034028802100be474c36c8455009a196401191dd18b201947eb800d049203a41c7897323b5017e006804d1086027420883ab09520084124805101d2017401b843b0f320eec87781bf14c6136c07e8fd704860c5c120832f24b2233c5a48403212e1d0c09f4051809a01c401080370e32014422a80530db244f41c7808480a31c64026802100a201dc02f8021006e1cac89e405f8e32017402cc8971db9014638c804d004200dc12f8fdd23b2479452e843b01010136026802100a20164021808880b30a7c006802100b2017c02e8a630e322cc48ec405f804200dc02180dc80b3008401b805301ba1b6401084550e320e3c3da81c080a3003402891d308aa1b641c791db001a008412487b501d101460068f4f009a2cc40068021049203a402e829f19ad013600691b700421c640e14049813e008a023c02122b50116006828680871cac12f40398d8a0d7c026928c805300340259030803f09b48d84007800e01f2006c01f01c2003200fc0510215003602280250052007c0138049008a) (ReplayFast.packedGroup 4 0x240028021006e0204874400b80d20012004c0050012008401b800b001f013c00a400b802a00440078069001a00840218037002e0a7c08f801d23d63fac006802123ee21cc855800b00c23d8200ec017004200dc14f811f003a007c178800d0189007e00680210086005c01b829f023e0074050838305e247a408782ff055e479a00ec00d1fbe07e47f44017804200dc38c8017053e05d200dc021008607bc85240178e320084021856f04da005c45f91ef0d4a021a00bc7191fca3fbc3aa86a5157e208c033400f804200dc008801b014e01fc36c8853002e1c64471801b0db21154007838f001a00540108fe7111243fa007c07f08aa299c007811d0045005e03f8021006e006c05386d910a6115402182b9002e0e3c8834017801a01fc22a8023027a008400d80150086005c8558feb10e647da00bc021006e006c053807f0db21154021801710a60c8200dc07f08aa012200bc02100fe115402180230d8a04f400a83672486030c85740118042010c01b80110e323acc00d8ee508aa1b6403f801680370034010804300d2057c0088719034e398c21d808f14ba3bc200bc853006100463cc84db001a0084021815f00220ebc3f88ee880230034010804302be004476f8eeb011e0b047744011801a008401b8ead08aa1b641c787b51dcd))) (q (ReplayFast.packedGroup 3 0x7e47f5401b802e07dc34e838e802f003418f4011804200dc0538043002209d40108037014e004400a8043002e29d41ed40178e32008402180971f2d004600a832d00420054008828b075e0d9c06187190035004638c8021008647c40488973214a03fc8f74009800a008401b800b014e010c00480170e3200448e284550db20e3c3da91ce8023001401080430016002400b87191fa600542548507117e00440f780df2125005e006800b00123f340028017237e0084011801d0d89005e006800b00123f340028021008612a400f8c21002d007e0068009000a00841d7801d8fe2472200bc00d0016002430984b28023) (q (ReplayFast.packedGroup 2 0x38400380e1001e017c0068005001e00dc38c82df204600d40018001002600641ae92851d7a048c1a28367230241dc1d58153054a07cc3fe82a7057a01f417580b517e900260128005801a00140108043006e005400580a70012114c0258011012e047c00e8017003625cc8f381f923e900760068fdf1fd2) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39324 : (runProg 6 (evenMask 217) (s39324,get4 s39324 0) p39324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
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
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h73 h89 h99 h118 h119 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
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
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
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
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s39324 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3512,Z7188,(R u65 Z19 65)⟩,⟨Z742,Z5064,Z742,Z742⟩,⟨(R u32 Z1575 32),Z5727,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2334,Z6492,Z2334,Z2334⟩⟩,⟨⟨Z244,Z3886,Z7336,Z244⟩,⟨Z1022,Z5172,Z1022,Z1022⟩,⟨Z1818,Z5871,Z1818,Z1818⟩,⟨(R u112 Z2473 112),Z6763,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z377,Z4757,(R Z7470 u119 119),Z377⟩,⟨Z1175,Z5298,Z1175,Z1175⟩,⟨Z1981,Z6104,Z1981,Z1981⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z6905,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z579,Z4900,(R Z7614 u119 119),Z579⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5497,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R u122 Z2176 122),Z6292,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3145,(R Z7064 u119 119),Z3145,Z3145⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,Z7219,(R u65 Z71 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5092,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1608 96),Z5752,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),(R Z6576 u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z287,Z4184,Z7371,Z287⟩,⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z5201,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R Z1867 u99 99),Z5964,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2516 113),Z6792,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z472,Z4784,Z7505,Z472⟩,⟨(R u32 Z1215 32),Z5338,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2027 u119 119),Z6138,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u122 Z2991 122),Z6947,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z621,Z4929,Z7660,Z621⟩,⟨(R u96 Z1451 96),Z5547,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u123 Z2218 123),(R Z6336 u119 119),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u122 Z3191 122),Z7087,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z3733,Z7265,(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R (R Z931 u81 81) u114 114),Z5114,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1650 96),Z5795,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),Z6632,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z310,Z4560,Z7410,Z310⟩,⟨Z1100,Z5230,Z1100,Z1100⟩,⟨Z1919,(R Z6014 u119 119),Z1919,Z1919⟩,⟨Z2672,(R Z6814 u119 119),Z2672,Z2672⟩⟩,⟨⟨(R Z507 u73 73),Z4818,Z7540,(R Z507 u73 73)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5378,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2065 112),Z6182,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u123 (R Z3046 u121 121) 123),Z6976,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨(R Z665 u73 73),Z4973,Z7742,(R Z665 u73 73)⟩,⟨Z1501,Z5577,Z1501,Z1501⟩,⟨(R u48 Z2259 48),Z6400,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7111,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z188,Z3860,Z7308,Z188⟩,⟨(R Z985 u81 81),Z5144,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5837,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2431 112),(R Z6727 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z347,Z4734,(R Z7444 u99 99),Z347⟩,⟨(R u118 Z1137 118),Z5264,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1955,Z6062,Z1955,Z1955⟩,⟨(R u118 Z2768 118),Z6857,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z546,Z4859,(R Z7588 u99 99),Z546⟩,⟨(R u122 Z1351 122),Z5416,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6242,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u122 Z3094 122),Z7021,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z702,Z5030,(R (R Z7783 u99 99) u119 119),Z702⟩,⟨(R u32 Z1531 32),Z5668,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2305,Z6446,Z2305,Z2305⟩,⟨Z3433,Z7146,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,Z7194,(R u65 Z27 65)⟩,⟨Z749,Z5068,Z749,Z749⟩,⟨(R u32 Z1580 32),Z5733,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2339,Z6540,Z2339,Z2339⟩⟩,⟨⟨Z263,Z4044,(R Z7353 u99 99),Z263⟩,⟨Z1030,Z5182,Z1030,Z1030⟩,⟨Z1822,Z5887,Z1822,Z1822⟩,⟨(R u112 Z2477 112),Z6773,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z382,Z4762,(R Z7485 u119 119),Z382⟩,⟨Z1188,Z5305,Z1188,Z1188⟩,⟨Z1992,Z6112,Z1992,Z1992⟩,⟨Z2847,Z6919,Z2847,Z2847⟩⟩,⟨⟨Z593,Z4906,(R Z7629 u119 119),Z593⟩,⟨(R u32 Z1419 32),Z5511,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2180,Z6304,Z2180,Z2180⟩,⟨(R Z3152 u121 121),Z7070,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,Z7226,(R u65 Z117 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5100,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1632 32),Z5765,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2361 48),(R (R Z6588 u99 99) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z291,Z4292,(R Z7379 u119 119),Z291⟩,⟨Z1070,Z5205,Z1070,Z1070⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨(R u123 (R u113 Z2616 113) 123),(R Z6797 u99 99),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4791,(R Z7522 u99 99),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1229 96),Z5357,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),Z6144,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),Z6959,(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z4936,Z7667,(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1463,Z5558,Z1463,Z1463⟩,⟨Z2228,Z6354,Z2228,Z2228⟩,⟨Z3211,Z7094,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z175,Z3760,(R Z7274 u119 119),Z175⟩,⟨Z936,Z5128,Z936,Z936⟩,⟨(R u96 Z1654 96),Z5815,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2403 48),Z6650,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4576,Z7415,(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R Z1119 u54 54),Z5237,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1924,Z6030,Z1924,Z1924⟩,⟨(R Z2677 u114 114),Z6822,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z512,Z4822,(R Z7548 u119 119),Z512⟩,⟨Z1307,Z5392,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z6194,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u123 (R Z3051 u121 121) 123),(R Z6997 u119 119),(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨(R Z670 u73 73),Z4995,(R Z7750 u119 119),(R Z670 u73 73)⟩,⟨(R u89 Z1505 89),Z5582,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2273 112),Z6412,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3333,(R Z7128 u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z192,Z3864,Z7314,Z192⟩,⟨Z991,Z5148,Z991,Z991⟩,⟨Z1753,Z5852,Z1753,Z1753⟩,⟨(R u112 Z2435 112),Z6736,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z351,Z4739,(R Z7449 u119 119),Z351⟩,⟨Z1142,Z5269,Z1142,Z1142⟩,⟨Z1959,(R Z6068 u99 99),Z1959,Z1959⟩,⟨(R u118 Z2775 118),(R Z6865 u119 119),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z556,Z4863,(R Z7593 u119 119),Z556⟩,⟨Z1368,Z5427,Z1368,Z1368⟩,⟨Z2143,Z6254,Z2143,Z2143⟩,⟨Z3109,Z7039,Z3109,Z3109⟩⟩,⟨⟨Z718,Z5045,(R Z7799 u119 119),Z718⟩,⟨(R u32 Z1535 32),Z5698,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2313,Z6456,Z2313,Z2313⟩,⟨Z3451,(R Z7154 u119 119),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3589,Z7205,(R u65 Z63 65)⟩,⟨Z765,Z5072,Z765,Z765⟩,⟨(R u96 Z1600 96),Z5742,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2343,Z6548,Z2343,Z2343⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4124,(R Z7358 u119 119),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1036,Z5186,Z1036,Z1036⟩,⟨Z1843,Z5930,Z1843,Z1843⟩,⟨(R u112 Z2481 112),Z6780,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z391,Z4769,Z7493,Z391⟩,⟨(R Z1197 u119 119),Z5317,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1997,Z6118,Z1997,Z1997⟩,⟨(R u118 Z2878 118),Z6933,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z606,Z4912,Z7646,Z606⟩,⟨(R u32 Z1430 32),Z5532,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,(R Z6316 u99 99),Z2189,Z2189⟩,⟨(R Z3157 u121 121),Z7075,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3684,Z7231,(R Z139 u99 99)⟩,⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5105,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u32 Z1642 32),Z5779,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),Z6604,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z295,Z4384,Z7398,Z295⟩,⟨Z1083,Z5217,Z1083,Z1083⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z5994 u99 99),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2647,(R Z6802 u119 119),Z2647,Z2647⟩⟩,⟨⟨Z498,Z4805,(R Z7527 u119 119),Z498⟩,⟨(R u96 Z1238 96),Z5362,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),(R Z6156 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u123 Z3032 123),Z6964,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z647,Z4944,Z7677,Z647⟩,⟨Z1480,Z5562,Z1480,Z1480⟩,⟨Z2242,Z6370,Z2242,Z2242⟩,⟨(R u123 Z3250 123),Z7099,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩⟩,⟨⟨⟨Z179,Z3764,Z7293,Z179⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5133,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1658 96),Z5828,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2407 48),Z6670,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z332,Z4644,Z7422,Z332⟩,⟨(R u118 Z1125 118),Z5250,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1937,Z6038,Z1937,Z1937⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6841,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z531,Z4842,(R Z7563 u119 119),Z531⟩,⟨(R u89 Z1336 89),Z5396,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2084,Z6206,Z2084,Z2084⟩,⟨(R Z3077 u59 59),(R Z7003 u99 99),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z678,Z5002,(R Z7765 u119 119),Z678⟩,⟨(R u89 Z1510 89),Z5597,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2280 112),Z6420,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3341,(R Z7133 u119 119),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3876,Z7322,(R u65 Z226 65)⟩,⟨Z1001,Z5158,Z1001,Z1001⟩,⟨(R Z1761 u114 114),Z5859,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2457 48),Z6742,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z356,Z4743,(R Z7455 u99 99),Z356⟩,⟨Z1159,Z5277,Z1159,Z1159⟩,⟨(R u118 Z1966 118),Z6076,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6880 u119 119),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R Z561 u73 73),Z4876,(R Z7599 u99 99),(R Z561 u73 73)⟩,⟨(R u89 Z1388 89),Z5464,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2162 u58 58),Z6264,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z3117 57),Z7047,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z723,Z5056,(R Z7814 u119 119),Z723⟩,⟨(R u96 Z1549 96),Z5706,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2319,Z6464,Z2319,Z2319⟩,⟨Z3456,(R Z7169 u119 119),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3617,(R Z7211 u119 119),(R u65 Z67 65)⟩,⟨Z775,Z5080,Z775,Z775⟩,⟨(R u96 Z1604 96),Z5746,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2347,Z6568,Z2347,Z2347⟩⟩,⟨⟨Z282,Z4156,(R Z7364 u99 99),Z282⟩,⟨Z1040,Z5196,Z1040,Z1040⟩,⟨Z1860,Z5956,Z1860,Z1860⟩,⟨(R u112 Z2485 112),Z6785,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z404,Z4776,Z7500,Z404⟩,⟨Z1201,Z5334,Z1201,Z1201⟩,⟨Z2018,Z6130,Z2018,Z2018⟩,⟨(R u57 (R u49 Z2910 49) 57),Z6939,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z614,Z4921,(R Z7653 u99 99),Z614⟩,⟨(R u96 Z1444 96),Z5539,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2202,Z6324,Z2202,Z2202⟩,⟨(R Z3182 u54 54),Z7082,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z160,Z3713,(R Z7253 u119 119),Z160⟩,⟨Z920,Z5109,Z920,Z920⟩,⟨(R u96 Z1646 96),Z5787,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),(R Z6616 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z299,Z4416,Z7403,Z299⟩,⟨(R Z1093 u81 81),Z5225,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1905,Z6002,Z1905,Z1905⟩,⟨Z2660,(R Z6809 u99 99),Z2660,Z2660⟩⟩,⟨⟨Z503,Z4812,(R Z7533 u99 99),Z503⟩,⟨(R u96 Z1245 96),Z5370,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),Z6174,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u123 Z3042 123),Z6972,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z658,Z4960,(R Z7735 u99 99),Z658⟩,⟨(R Z1487 u25 25),Z5566,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨(R u48 Z2249 48),(R Z6386 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7106,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3830,Z7299,Z184⟩,⟨Z969,Z5139,Z969,Z969⟩,⟨Z1712,Z5832,Z1712,Z1712⟩,⟨(R u48 Z2411 48),Z6713,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z343,Z4716,Z7427,Z343⟩,⟨Z1129,Z5258,Z1129,Z1129⟩,⟨(R Z1950 u54 54),Z6046,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2726 113),(R Z6848 u99 99),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4851,Z7571,(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5406,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6220 u119 119),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u123 (R u122 Z3082 122) 123),(R Z7012 u119 119),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z693,Z5015,(R Z7775 u99 99),Z693⟩,⟨(R u32 Z1520 32),Z5649,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z6428,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3395,(R Z7139 u99 99),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3880,(R Z7328 u119 119),(R u65 Z233 65)⟩,⟨Z1016,Z5166,Z1016,Z1016⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5865,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2465 48),Z6751,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z365,Z4751,Z7462,Z365⟩,⟨Z1163,Z5287,Z1163,Z1163⟩,⟨(R u118 Z1970 118),(R Z6088 u119 119),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2795,(R Z6892 u99 99),Z2795,Z2795⟩⟩,⟨⟨Z567,Z4888,Z7606,Z567⟩,⟨(R u89 Z1397 89),Z5484,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u122 Z2168 122),Z6272,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3133,Z7058,Z3133,Z3133⟩⟩,⟨⟨Z737,Z5060,(R Z7839 u119 119),Z737⟩,⟨(R u96 Z1559 96),Z5714,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2329,Z6472,Z2329,Z2329⟩,⟨Z3464,Z7180,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3514,Z7189,(R u65 Z20 65)⟩,⟨Z745,Z5065,Z745,Z745⟩,⟨(R u32 Z1576 32),Z5728,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2335,(R Z6534 u99 99),Z2335,Z2335⟩⟩,⟨⟨Z247,Z3976,Z7337,Z247⟩,⟨Z1023,Z5173,Z1023,Z1023⟩,⟨Z1819,Z5872,Z1819,Z1819⟩,⟨(R u112 Z2474 112),Z6765,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z378,Z4758,Z7473,Z378⟩,⟨Z1177,Z5301,Z1177,Z1177⟩,⟨Z1988,Z6106,Z1988,Z1988⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z6908 u99 99),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z588,Z4903,Z7617,Z588⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5502,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2177,Z6294,Z2177,Z2177⟩,⟨Z3146,Z7067,Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z87,Z3656,Z7220,Z87⟩,⟨(R u48 (R u32 Z797 32) 48),Z5094,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1627 32),Z5760,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),(R Z6578 u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z288,Z4212,(R Z7373 u119 119),Z288⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5202,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1868 u99 99),Z5966,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z6793,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩⟩,⟨⟨Z475,Z4785,Z7506,Z475⟩,⟨(R u32 Z1218 32),Z5339,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2028 u99 99) u119 119),Z6140,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z6950 u99 99),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z622,Z4930,Z7661,Z622⟩,⟨(R u96 Z1452 96),Z5548,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2219,Z6346,Z2219,Z2219⟩,⟨(R u118 Z3193 118),Z7088,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨Z172,Z3739,Z7266,Z172⟩,⟨(R (R Z932 u81 81) u114 114),Z5116,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1651 96),Z5801,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2390 112),(R Z6638 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z320,Z4564,Z7411,Z320⟩,⟨Z1101,Z5231,Z1101,Z1101⟩,⟨Z1920,(R Z6016 u119 119),Z1920,Z1920⟩,⟨Z2673,Z6817,Z2673,Z2673⟩⟩,⟨⟨(R Z508 u73 73),Z4819,(R Z7542 u119 119),(R Z508 u73 73)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5380,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),Z6184,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u123 (R Z3047 u121 121) 123),(R Z6978 u119 119),(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨(R Z666 u73 73),Z4981,(R Z7744 u119 119),(R Z666 u73 73)⟩,⟨Z1502,Z5579,Z1502,Z1502⟩,⟨(R u48 Z2260 48),Z6402,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7112,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z189,Z3861,Z7310,Z189⟩,⟨(R Z986 u81 81),Z5145,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5841,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2432 112),Z6730,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z348,Z4735,Z7445,Z348⟩,⟨(R u118 Z1139 118),Z5265,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1956 118),Z6064,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2769 118),(R Z6859 u119 119),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z547,Z4860,Z7589,Z547⟩,⟨(R u122 Z1352 122),Z5417,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6244,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3105,(R Z7023 u119 119),Z3105,Z3105⟩⟩,⟨⟨Z705,Z5035,(R Z7786 u99 99),Z705⟩,⟨(R u32 Z1532 32),Z5669,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2306,Z6447,Z2306,Z2306⟩,⟨Z3434,(R Z7148 u119 119),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7198 u119 119),(R u65 Z30 65)⟩,⟨Z761,Z5069,Z761,Z761⟩,⟨(R u32 Z1581 32),Z5738,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2340,Z6542,Z2340,Z2340⟩⟩,⟨⟨Z267,Z4056,Z7354,Z267⟩,⟨Z1031,Z5183,Z1031,Z1031⟩,⟨Z1825,Z5895,Z1825,Z1825⟩,⟨(R u112 Z2478 112),(R Z6775 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z383,Z4763,Z7489,Z383⟩,⟨Z1191,Z5306,Z1191,Z1191⟩,⟨Z1993,Z6113,Z1993,Z1993⟩,⟨(R Z2864 u54 54),Z6926,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z599,Z4909,(R Z7643 u99 99),Z599⟩,⟨(R u32 Z1420 32),Z5522,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u122 Z2181 122),Z6310,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R Z3153 u121 121),Z7072,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,Z7228,(R u65 Z125 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5101,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1633 32),Z5767,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2362 48),(R Z6598 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z292,Z4308,Z7382,Z292⟩,⟨Z1071,Z5211,Z1071,Z1071⟩,⟨Z1873,Z5982,Z1873,Z1873⟩,⟨Z2628,Z6798,Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4794,Z7523,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1232 96),Z5358,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),Z6146,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z6961,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z4940,(R Z7669 u119 119),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1466,Z5559,Z1466,Z1466⟩,⟨(R u123 Z2231 123),Z6362,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R Z3234 u59 59),Z7095,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨Z176,Z3761,Z7277,Z176⟩,⟨Z941,Z5129,Z941,Z941⟩,⟨(R u96 Z1655 96),Z5816,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2404 48),Z6652,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4584,Z7416,(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R Z1121 u54 54),Z5242,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1925,Z6032,Z1925,Z1925⟩,⟨(R Z2678 u114 114),Z6823,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z518,Z4825,Z7551,Z518⟩,⟨(R (R Z1330 u25 25) u58 58),Z5393,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u112 Z2074 112),Z6196,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3073 u58 58) u59 59),Z7000,(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z671,Z4996,Z7753,Z671⟩,⟨Z1507,Z5583,Z1507,Z1507⟩,⟨(R u112 Z2274 112),(R Z6414 u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3335,Z7129,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z193,Z3873,(R Z7316 u119 119),Z193⟩,⟨Z992,Z5152,Z992,Z992⟩,⟨Z1756,Z5855,Z1756,Z1756⟩,⟨(R u112 Z2436 112),(R Z6739 u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z352,Z4740,Z7452,Z352⟩,⟨Z1148,Z5271,Z1148,Z1148⟩,⟨(R u118 Z1960 118),Z6070,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2776 118),Z6868,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z557,Z4868,Z7596,Z557⟩,⟨Z1377,Z5430,Z1377,Z1377⟩,⟨Z2145,(R Z6258 u99 99),Z2145,Z2145⟩,⟨(R u57 Z3111 57),Z7040,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z719,Z5046,Z7802,Z719⟩,⟨(R u96 Z1546 96),Z5699,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2314,(R Z6458 u99 99),Z2314,Z2314⟩,⟨Z3452,Z7157,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3614,(R Z7206 u99 99),(R u65 Z64 65)⟩,⟨Z771,Z5073,Z771,Z771⟩,⟨(R u96 Z1601 96),Z5743,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2344,(R Z6554 u119 119),Z2344,Z2344⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4132,Z7361,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1037,Z5189,Z1037,Z1037⟩,⟨Z1844,(R Z5938 u119 119),Z1844,Z1844⟩,⟨(R u112 Z2482 112),Z6781,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z392,Z4773,Z7494,Z392⟩,⟨(R Z1198 u119 119),Z5329,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1999,Z6120,Z1999,Z1999⟩,⟨(R u118 Z2879 118),Z6934,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z611,Z4914,(R Z7648 u119 119),Z611⟩,⟨(R u32 Z1431 32),Z5534,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2191,Z6318,Z2191,Z2191⟩,⟨(R (R Z3179 u54 54) u58 58),Z7076,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨Z141,Z3707,Z7232,Z141⟩,⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5106,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1643 96),Z5782,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),Z6606,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z296,Z4392,Z7399,Z296⟩,⟨(R Z1089 u81 81),Z5220,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z5996 u99 99),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2648,Z6805,Z2648,Z2648⟩⟩,⟨⟨Z499,Z4806,Z7530,Z499⟩,⟨(R u96 Z1241 96),Z5363,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z6166,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u123 Z3033 123),Z6965,(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z648,Z4946,(R Z7684 u119 119),Z648⟩,⟨Z1481,Z5563,Z1481,Z1481⟩,⟨(R u48 Z2243 48),Z6372,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3261 u119 119),Z7100,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z180,Z3827,Z7294,Z180⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5136,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5829,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2408 48),Z6672,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z333,Z4656,Z7424,Z333⟩,⟨Z1126,Z5251,Z1126,Z1126⟩,⟨Z1942,Z6040,Z1942,Z1942⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6842,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4847,Z7568,(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5397,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u57 Z2086 57),Z6210,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3078 u58 58),(R (R Z7005 u99 99) u119 119),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z679,Z5007,(R Z7769 u99 99),Z679⟩,⟨(R u89 Z1511 89),Z5603,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2281 112),Z6422,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3392,Z7136,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3877,(R Z7323 u99 99),(R u65 Z227 65)⟩,⟨Z1005,Z5159,Z1005,Z1005⟩,⟨(R Z1762 u114 114),Z5861,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2458 48),(R Z6744 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z357,Z4744,(R (R Z7457 u99 99) u119 119),Z357⟩,⟨Z1160,Z5280,Z1160,Z1160⟩,⟨(R u118 Z1967 118),Z6078,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6886,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R Z562 u73 73),Z4878,(R (R Z7601 u99 99) u119 119),(R Z562 u73 73)⟩,⟨(R u89 Z1389 89),Z5468,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2164,Z6266,Z2164,Z2164⟩,⟨(R u57 Z3118 57),(R Z7049 u119 119),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z724,Z5057,(R Z7819 u119 119),Z724⟩,⟨(R u96 Z1556 96),Z5707,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,Z6466,Z2326,Z2326⟩,⟨Z3458,Z7174,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3618,Z7215,(R u65 Z68 65)⟩,⟨Z777,Z5083,Z777,Z777⟩,⟨(R u96 Z1605 96),Z5747,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,(R Z6570 u99 99),Z2348,Z2348⟩⟩,⟨⟨Z283,Z4164,(R (R Z7366 u99 99) u119 119),Z283⟩,⟨Z1041,Z5197,Z1041,Z1041⟩,⟨Z1863,Z5958,Z1863,Z1863⟩,⟨(R u112 Z2487 112),Z6786,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z405,Z4777,Z7502,Z405⟩,⟨(R u32 Z1203 32),Z5335,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2024 u99 99) u119 119),Z6132,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u122 Z2984 122),Z6940,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z616,Z4923,(R Z7654 u99 99),Z616⟩,⟨(R u96 Z1445 96),Z5541,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2204,Z6326,Z2204,Z2204⟩,⟨(R (R Z3184 u54 54) u58 58),Z7083,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨Z161,Z3715,(R Z7257 u99 99),Z161⟩,⟨Z921,Z5110,Z921,Z921⟩,⟨(R u96 Z1647 96),Z5788,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2386 112),Z6626,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z300,Z4492,Z7404,Z300⟩,⟨(R Z1094 u81 81),Z5227,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1906,Z6004,Z1906,Z1906⟩,⟨Z2661,Z6810,Z2661,Z2661⟩⟩,⟨⟨Z504,Z4814,(R (R Z7535 u99 99) u119 119),Z504⟩,⟨(R u96 Z1247 96),Z5374,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),Z6176,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u123 Z3043 123),(R Z6973 u99 99),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z659,Z4967,(R (R Z7737 u99 99) u119 119),Z659⟩,⟨(R u89 Z1497 89),Z5573,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2253 48),(R Z6387 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7108,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3831,(R Z7303 u119 119),Z185⟩,⟨Z970,Z5140,Z970,Z970⟩,⟨Z1723,Z5833,Z1723,Z1723⟩,⟨(R u112 Z2428 112),Z6716,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z344,Z4720,Z7428,Z344⟩,⟨(R u118 Z1130 118),Z5259,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1951,Z6048,Z1951,Z1951⟩,⟨(R u118 Z2762 118),(R (R Z6852 u99 99) u119 119),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z543,Z4854,Z7572,Z543⟩,⟨(R u89 Z1341 89),Z5408,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2110,Z6230,Z2110,Z2110⟩,⟨(R u123 Z3087 123),Z7015,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z694,Z5016,(R Z7776 u99 99),Z694⟩,⟨(R u32 Z1521 32),Z5652,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,(R Z6434 u119 119),Z2295,Z2295⟩,⟨Z3397,(R (R Z7141 u99 99) u119 119),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3881,Z7331,(R u65 Z237 65)⟩,⟨Z1017,Z5167,Z1017,Z1017⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5868,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2468 48),Z6752,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z366,Z4752,(R Z7464 u119 119),Z366⟩,⟨Z1164,Z5288,Z1164,Z1164⟩,⟨Z1972,Z6098,Z1972,Z1972⟩,⟨Z2796,Z6893,Z2796,Z2796⟩⟩,⟨⟨Z568,Z4892,(R Z7608 u119 119),Z568⟩,⟨(R u89 Z1398 89),Z5486,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u122 Z2170 122),(R Z6278 u119 119),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3139,(R Z7059 u99 99),Z3139,Z3139⟩⟩,⟨⟨Z739,Z5061,Z739,Z739⟩,⟨(R u96 Z1561 96),Z5716,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2331,(R Z6478 u119 119),Z2331,Z2331⟩,⟨Z3465,Z7181,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3528,Z7190,(R u65 Z23 65)⟩,⟨Z747,Z5066,Z747,Z747⟩,⟨(R u32 Z1578 32),Z5730,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2337,(R Z6536 u99 99),Z2337,Z2337⟩⟩,⟨⟨Z261,Z4012,(R Z7339 u119 119),Z261⟩,⟨Z1025,Z5178,Z1025,Z1025⟩,⟨Z1820,Z5879,Z1820,Z1820⟩,⟨(R u112 Z2475 112),(R Z6770 u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z379,Z4760,(R Z7475 u119 119),Z379⟩,⟨Z1185,Z5303,Z1185,Z1185⟩,⟨Z1989,Z6108,Z1989,Z1989⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z6911,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z590,Z4904,(R Z7619 u119 119),Z590⟩,⟨(R u123 Z1404 123),Z5505,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u122 Z2178 122),Z6298,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3147,Z7068,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,Z7221,(R u65 Z115 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5096,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1628 32),Z5763,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),(R Z6580 u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z289,Z4224,Z7376,Z289⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5203,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1869 u99 99),Z5970,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6794,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z478,Z4788,(R Z7508 u119 119),Z478⟩,⟨(R u32 Z1219 32),Z5342,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2029 u99 99) u119 119),Z6142,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z6953,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z628,Z4932,(R Z7663 u119 119),Z628⟩,⟨(R u96 Z1457 96),Z5550,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u123 Z2225 123),Z6348,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u122 (R u118 Z3201 118) 122),Z7089,(R u122 (R u118 Z3201 118) 122),(R u122 (R u118 Z3201 118) 122)⟩⟩⟩,⟨⟨⟨Z173,Z3758,Z7271,Z173⟩,⟨(R (R Z933 u81 81) u114 114),Z5122,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),Z5810,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2401,(R Z6639 u119 119),Z2401,Z2401⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4568,Z7413,(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1103,Z5234,Z1103,Z1103⟩,⟨Z1922,Z6026,Z1922,Z1922⟩,⟨(R Z2675 u114 114),(R Z6820 u99 99),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨(R Z509 u73 73),Z4820,Z7545,(R Z509 u73 73)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5381,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),Z6186,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u123 (R Z3048 u121 121) 123),Z6981,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨(R Z667 u73 73),Z4992,Z7747,(R Z667 u73 73)⟩,⟨(R u89 Z1503 89),Z5580,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2261 48),Z6404,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7114 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z190,Z3862,(R Z7311 u99 99),Z190⟩,⟨(R Z988 u81 81),Z5146,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5842,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2433 112),Z6734,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z349,Z4736,Z7446,Z349⟩,⟨(R u118 Z1140 118),Z5266,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1957,(R Z6066 u99 99),Z1957,Z1957⟩,⟨(R u118 Z2770 118),Z6862,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z548,Z4861,Z7590,Z548⟩,⟨(R u122 Z1353 122),Z5422,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2136,Z6246,Z2136,Z2136⟩,⟨(R u57 Z3106 57),Z7026,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z706,Z5036,(R (R Z7793 u99 99) u119 119),Z706⟩,⟨(R u32 Z1533 32),Z5671,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2310,Z6448,Z2310,Z2310⟩,⟨Z3437,Z7151,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3572,Z7201,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z763,Z5070,Z763,Z763⟩,⟨(R u32 Z1582 32),Z5739,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2341,Z6546,Z2341,Z2341⟩⟩,⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4084,Z7355,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1034,Z5184,Z1034,Z1034⟩,⟨Z1828,Z5907,Z1828,Z1828⟩,⟨(R u112 Z2479 112),Z6778,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z385,Z4767,Z7491,Z385⟩,⟨Z1195,Z5309,Z1195,Z1195⟩,⟨Z1994,Z6114,Z1994,Z1994⟩,⟨Z2865,(R Z6928 u119 119),Z2865,Z2865⟩⟩,⟨⟨Z600,Z4910,Z7644,Z600⟩,⟨(R u32 Z1425 32),Z5524,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2182 122),Z6312,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3154 u121 121),(R Z7073 u99 99),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R Z7229 u99 99),(R u65 Z126 65)⟩,⟨Z883,Z5103,Z883,Z883⟩,⟨(R u32 Z1636 32),Z5775,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2363 48),(R Z6600 u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z293,Z4348,(R Z7384 u119 119),Z293⟩,⟨Z1076,Z5213,Z1076,Z1076⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5990,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2645,Z6799,Z2645,Z2645⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4799,Z7524,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1235 96),Z5359,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),Z6148,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u123 Z3030 123),(R Z6962 u99 99),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4941,Z7672,(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1474,Z5560,Z1474,Z1474⟩,⟨(R u123 Z2234 123),(R Z6366 u99 99),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨(R Z3236 u59 59),Z7097,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨Z177,Z3762,(R Z7279 u119 119),Z177⟩,⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5131,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1656 96),Z5817,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2405 48),(R Z6658 u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z329,Z4624,Z7417,Z329⟩,⟨Z1122,Z5247,Z1122,Z1122⟩,⟨Z1931,Z6034,Z1931,Z1931⟩,⟨(R Z2680 u114 114),(R Z6825 u119 119),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z519,Z4828,(R Z7553 u119 119),Z519⟩,⟨(R Z1333 u58 58),Z5394,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2076 112),(R Z6198 u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3074 u58 58) u59 59),(R Z7001 u99 99),(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨Z676,Z5000,(R Z7755 u119 119),Z676⟩,⟨Z1508,Z5585,Z1508,Z1508⟩,⟨(R u112 Z2275 112),(R Z6416 u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3337,Z7130,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3874,Z7319,(R u65 Z221 65)⟩,⟨Z993,Z5156,Z993,Z993⟩,⟨(R Z1759 u114 114),Z5856,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2437 112),Z6740,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z353,Z4741,(R Z7453 u99 99),Z353⟩,⟨Z1149,Z5272,Z1149,Z1149⟩,⟨(R u118 Z1962 118),Z6072,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2780 118),(R Z6870 u119 119),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z559 u73 73),Z4870,(R Z7597 u99 99),(R Z559 u73 73)⟩,⟨(R Z1381 u25 25),Z5452,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2154,(R Z6260 u99 99),Z2154,Z2154⟩,⟨(R u57 Z3112 57),Z7041,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z720,Z5050,(R Z7804 u119 119),Z720⟩,⟨(R u96 Z1547 96),Z5702,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2315,(R Z6460 u99 99),Z2315,Z2315⟩,⟨Z3454,(R Z7159 u119 119),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3615,Z7207,(R u65 Z65 65)⟩,⟨Z773,Z5077,Z773,Z773⟩,⟨(R u96 Z1602 96),Z5744,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2345,(R Z6556 u119 119),Z2345,Z2345⟩⟩,⟨⟨Z276,Z4148,(R Z7362 u99 99),Z276⟩,⟨Z1038,Z5192,Z1038,Z1038⟩,⟨Z1856,Z5951,Z1856,Z1856⟩,⟨(R u112 Z2483 112),Z6783,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z398,Z4774,Z7495,Z398⟩,⟨(R Z1199 u119 119),Z5330,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2001,Z6122,Z2001,Z2001⟩,⟨(R u118 Z2882 118),Z6936,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z612,Z4915,Z7651,Z612⟩,⟨(R u32 Z1432 32),Z5537,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2193,Z6320,Z2193,Z2193⟩,⟨(R (R Z3180 u54 54) u58 58),(R Z7078 u119 119),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨Z158,Z3708,(R Z7234 u119 119),Z158⟩,⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5107,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1644 96),Z5784,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),Z6608,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z297,Z4400,Z7401,Z297⟩,⟨(R Z1090 u81 81),Z5223,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1899,Z5998,Z1899,Z1899⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6806,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z501,Z4807,(R Z7531 u99 99),Z501⟩,⟨(R u96 Z1242 96),Z5368,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z6168,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u123 Z3034 123),(R Z6967 u119 119),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z652,Z4947,(R Z7733 u99 99),Z652⟩,⟨Z1482,Z5564,Z1482,Z1482⟩,⟨(R u48 Z2247 48),Z6378,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3264,Z7101,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z181,Z3828,Z7297,Z181⟩,⟨Z967,Z5137,Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5830,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2409 48),(R Z6698 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z335,Z4688,(R Z7425 u99 99),Z335⟩,⟨Z1127,Z5253,Z1127,Z1127⟩,⟨Z1946,Z6042,Z1946,Z1946⟩,⟨(R u113 Z2724 113),(R Z6844 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4848,(R Z7569 u99 99),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u89 Z1338 89),Z5402,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u57 Z2089 57),Z6212,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u123 (R u122 Z3080 122) 123),(R Z7008 u99 99),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z680,Z5008,(R Z7770 u99 99),Z680⟩,⟨Z1512,Z5624,Z1512,Z1512⟩,⟨(R u112 Z2285 112),Z6424,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3393,(R Z7137 u99 99),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3878,Z7324,(R u65 Z231 65)⟩,⟨Z1014,Z5160,Z1014,Z1014⟩,⟨(R Z1763 u114 114),Z5862,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2461 48),Z6747,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z359,Z4745,(R Z7460 u99 99),Z359⟩,⟨Z1161,Z5285,Z1161,Z1161⟩,⟨Z1968,Z6080,Z1968,Z1968⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6887,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R Z564 u73 73),Z4882,(R Z7604 u99 99),(R Z564 u73 73)⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5473,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R u122 Z2165 122),Z6267,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z3121,Z7054,Z3121,Z3121⟩⟩,⟨⟨Z735,Z5058,Z7822,Z735⟩,⟨(R u96 Z1557 96),Z5712,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,Z6468,Z2327,Z2327⟩,⟨Z3460,Z7175,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3619,Z7217,(R u65 Z69 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5088,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1606 96),Z5749,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),(R Z6572 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z284,Z4168,(R Z7369 u99 99),Z284⟩,⟨Z1042,Z5198,Z1042,Z1042⟩,⟨(R Z1865 u99 99),Z5960,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2511 113),Z6787,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z459,Z4778,(R Z7503 u99 99),Z459⟩,⟨(R u32 Z1209 32),Z5336,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2025 u99 99),(R Z6134 u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u122 Z2985 122),(R Z6942 u119 119),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z617,Z4926,(R (R Z7656 u99 99) u119 119),Z617⟩,⟨(R u96 Z1446 96),Z5543,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2212 u59 59),Z6328,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u122 (R u118 Z3189 118) 122),Z7085,(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z3716,(R Z7258 u99 99),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z923,Z5111,Z923,Z923⟩,⟨(R u96 Z1648 96),Z5791,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2387 112),Z6628,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z308,Z4512,Z7405,Z308⟩,⟨Z1095,Z5228,Z1095,Z1095⟩,⟨Z1911,Z6006,Z1911,Z1911⟩,⟨Z2662,Z6811,Z2662,Z2662⟩⟩,⟨⟨Z505,Z4816,(R Z7538 u99 99),Z505⟩,⟨Z1250,Z5376,Z1250,Z1250⟩,⟨(R u112 Z2061 112),Z6178,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u123 Z3044 123),Z6974,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z660,Z4969,(R Z7740 u99 99),Z660⟩,⟨(R u89 Z1498 89),Z5574,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2254 48),(R Z6388 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7109 u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3858,Z7306,Z186⟩,⟨(R Z983 u81 81),Z5141,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5834,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2429 112),Z6717,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z345,Z4732,(R Z7430 u119 119),Z345⟩,⟨(R u118 Z1131 118),Z5261,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1953 118),Z6050,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2763 118),(R Z6855 u99 99),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z544,Z4857,(R Z7574 u119 119),Z544⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5413,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R Z2130 u121 121),Z6234,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u123 Z3088 123),Z7016,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨Z695,Z5019,(R (R Z7778 u99 99) u119 119),Z695⟩,⟨(R u32 Z1522 32),Z5658,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2300,(R Z6436 u119 119),Z2300,Z2300⟩,⟨Z3399,(R Z7144 u99 99),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3884,(R Z7334 u99 99),(R u65 Z238 65)⟩,⟨Z1018,Z5170,Z1018,Z1018⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5869,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2471 48),Z6757,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z372,Z4753,Z7467,Z372⟩,⟨Z1165,Z5291,Z1165,Z1165⟩,⟨Z1977,Z6100,Z1977,Z1977⟩,⟨Z2797,Z6895,Z2797,Z2797⟩⟩,⟨⟨Z569,Z4896,Z7611,Z569⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5487,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2171,(R Z6280 u119 119),Z2171,Z2171⟩,⟨Z3140,Z7060,Z3140,Z3140⟩⟩,⟨⟨Z740,Z5062,Z740,Z740⟩,⟨(R u32 Z1573 32),Z5720,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2332,(R Z6480 u119 119),Z2332,Z2332⟩,⟨Z3467,Z7182,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3533,(R Z7193 u99 99),(R u65 Z24 65)⟩,⟨Z748,Z5067,Z748,Z748⟩,⟨(R u32 Z1579 32),Z5731,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2338,Z6538,Z2338,Z2338⟩⟩,⟨⟨Z262,Z4028,Z7342,Z262⟩,⟨Z1028,Z5181,Z1028,Z1028⟩,⟨Z1821,Z5883,Z1821,Z1821⟩,⟨(R u112 Z2476 112),Z6772,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z380,Z4761,Z7478,Z380⟩,⟨Z1186,Z5304,Z1186,Z1186⟩,⟨Z1990,Z6110,Z1990,Z1990⟩,⟨Z2840,(R Z6913 u119 119),Z2840,Z2840⟩⟩,⟨⟨Z591,Z4905,Z7622,Z591⟩,⟨(R u123 Z1406 123),Z5508,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u122 Z2179 122),Z6302,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3151,Z7069,Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3660,(R Z7223 u119 119),(R u65 Z116 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5097,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1629 32),Z5764,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),(R (R Z6586 u99 99) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z290,Z4236,Z7377,Z290⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5204,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1870,Z5974,Z1870,Z1870⟩,⟨(R u113 Z2605 113),Z6796,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4789,Z7511,(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1221 32),Z5353,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2032 48),Z6143,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z6955 u119 119),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z634,Z4935,Z7666,Z634⟩,⟨(R u96 Z1458 96),Z5555,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u123 Z2227 123),Z6350,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u122 (R u118 Z3202 118) 122),(R Z7091 u119 119),(R u122 (R u118 Z3202 118) 122),(R u122 (R u118 Z3202 118) 122)⟩⟩⟩,⟨⟨⟨Z174,Z3759,Z7272,Z174⟩,⟨(R (R Z934 u81 81) u114 114),Z5127,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),Z5813,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),(R Z6640 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4572,(R Z7414 u99 99),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1116,Z5236,Z1116,Z1116⟩,⟨Z1923,Z6028,Z1923,Z1923⟩,⟨(R Z2676 u114 114),Z6821,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R Z510 u73 73),Z4821,Z7546,(R Z510 u73 73)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5389,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2071 112),Z6188,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z6995,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨(R Z669 u73 73),Z4994,Z7748,(R Z669 u73 73)⟩,⟨(R u89 Z1504 89),Z5581,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2269 112),Z6410,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3331,Z7117,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z191,Z3863,Z7312,Z191⟩,⟨Z989,Z5147,Z989,Z989⟩,⟨Z1749,Z5849,Z1749,Z1749⟩,⟨(R u112 Z2434 112),Z6735,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z350,Z4737,Z7447,Z350⟩,⟨(R u118 Z1141 118),Z5267,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1958 118),(R Z6067 u99 99),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2774 118),Z6863,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z555,Z4862,Z7591,Z555⟩,⟨Z1360,Z5423,Z1360,Z1360⟩,⟨Z2140,Z6248,Z2140,Z2140⟩,⟨Z3108,(R Z7033 u119 119),Z3108,Z3108⟩⟩,⟨⟨Z714,Z5037,Z7797,Z714⟩,⟨(R u32 Z1534 32),Z5692,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2312,Z6454,Z2312,Z2312⟩,⟨Z3439,Z7152,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3579,Z7202,(R u65 Z62 65)⟩,⟨Z764,Z5071,Z764,Z764⟩,⟨(R u96 Z1599 96),Z5741,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,Z6547,Z2342,Z2342⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4104,Z7356,(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1035,Z5185,Z1035,Z1035⟩,⟨Z1834,(R Z5919 u99 99),Z1834,Z1834⟩,⟨(R u112 Z2480 112),Z6779,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z386,Z4768,(R Z7492 u99 99),Z386⟩,⟨(R Z1196 u119 119),Z5312,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1996,Z6115,Z1996,Z1996⟩,⟨(R Z2866 u54 54),Z6932,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z605,Z4911,Z7645,Z605⟩,⟨(R u32 Z1426 32),Z5525,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2184,(R Z6314 u99 99),Z2184,Z2184⟩,⟨(R Z3156 u121 121),Z7074,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,Z7230,(R u65 Z128 65)⟩,⟨Z894,Z5104,Z894,Z894⟩,⟨(R u32 Z1638 32),Z5777,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2364 48),Z6602,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z294,Z4364,(R Z7394 u119 119),Z294⟩,⟨Z1082,Z5214,Z1082,Z1082⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5992,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2646,Z6800,Z2646,Z2646⟩⟩,⟨⟨Z497,Z4803,Z7525,Z497⟩,⟨(R u96 Z1236 96),Z5360,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),(R Z6154 u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u123 Z3031 123),Z6963,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4942,(R Z7674 u119 119),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1475,Z5561,Z1475,Z1475⟩,⟨(R Z2237 u99 99),(R Z6368 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u123 Z3249 123),(R Z7098 u99 99),(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩⟩,⟨⟨⟨Z178,Z3763,(R Z7289 u119 119),Z178⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5132,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1657 96),Z5823,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2406 48),(R Z6660 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z331,Z4632,(R Z7419 u119 119),Z331⟩,⟨Z1124,Z5248,Z1124,Z1124⟩,⟨Z1933,Z6036,Z1933,Z1933⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6828,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z522,Z4839,Z7556,Z522⟩,⟨(R u89 Z1335 89),Z5395,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7002 u99 99),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z677,Z5001,Z7758,Z677⟩,⟨(R u89 Z1509 89),Z5586,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2279 112),Z6418,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3339,Z7131,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3875,Z7320,(R u65 Z225 65)⟩,⟨Z999,Z5157,Z999,Z999⟩,⟨Z1760,Z5857,Z1760,Z1760⟩,⟨(R u48 Z2456 48),Z6741,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z354,Z4742,(R Z7454 u99 99),Z354⟩,⟨Z1152,Z5276,Z1152,Z1152⟩,⟨Z1963,Z6074,Z1963,Z1963⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6873,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R Z560 u73 73),Z4875,(R Z7598 u99 99),(R Z560 u73 73)⟩,⟨(R (R Z1386 u25 25) u59 59),Z5459,(R (R Z1386 u25 25) u59 59),(R (R Z1386 u25 25) u59 59)⟩,⟨(R Z2159 u58 58),Z6262,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3115,(R Z7044 u99 99),Z3115,Z3115⟩⟩,⟨⟨Z721,Z5053,Z7807,Z721⟩,⟨(R u96 Z1548 96),Z5704,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2316,Z6462,Z2316,Z2316⟩,⟨Z3455,Z7162,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3616,Z7209,(R u65 Z66 65)⟩,⟨Z774,Z5078,Z774,Z774⟩,⟨(R u96 Z1603 96),Z5745,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2346,Z6566,Z2346,Z2346⟩⟩,⟨⟨Z277,Z4152,(R Z7363 u99 99),Z277⟩,⟨Z1039,Z5194,Z1039,Z1039⟩,⟨Z1858,Z5954,Z1858,Z1858⟩,⟨(R u112 Z2484 112),(R Z6784 u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z403,Z4775,(R Z7497 u119 119),Z403⟩,⟨(R Z1200 u119 119),Z5332,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2007,Z6124,Z2007,Z2007⟩,⟨(R Z2891 u119 119),(R Z6937 u99 99),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z613,Z4916,(R Z7652 u99 99),Z613⟩,⟨(R u96 Z1440 96),Z5538,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2198,Z6322,Z2198,Z2198⟩,⟨(R Z3181 u58 58),Z7081,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨Z159,Z3710,Z7237,Z159⟩,⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5108,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1645 96),Z5785,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),(R Z6614 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z298,Z4404,(R Z7402 u99 99),Z298⟩,⟨(R Z1091 u81 81),Z5224,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1901,Z6000,Z1901,Z1901⟩,⟨Z2659,Z6808,Z2659,Z2659⟩⟩,⟨⟨Z502,Z4808,(R Z7532 u99 99),Z502⟩,⟨(R u96 Z1244 96),Z5369,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z6170,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u123 Z3035 123),Z6970,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z654,Z4957,(R Z7734 u99 99),Z654⟩,⟨Z1486,Z5565,Z1486,Z1486⟩,⟨(R u48 Z2248 48),Z6380,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7103 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z182,Z3829,(R Z7298 u99 99),Z182⟩,⟨Z968,Z5138,Z968,Z968⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5831,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2410 48),(R Z6700 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z336,Z4708,Z7426,Z336⟩,⟨(R u118 Z1128 118),Z5256,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1948 u54 54),Z6044,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2725 113),Z6847,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4849,Z7570,(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u89 Z1339 89),Z5404,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u57 Z2095 57),(R Z6218 u119 119),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7010,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z689,Z5014,(R (R Z7772 u99 99) u119 119),Z689⟩,⟨Z1516,Z5646,Z1516,Z1516⟩,⟨(R u112 Z2286 112),Z6426,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3394,(R Z7138 u99 99),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3879,Z7325,(R u65 Z232 65)⟩,⟨Z1015,Z5164,Z1015,Z1015⟩,⟨Z1770,Z5863,Z1770,Z1770⟩,⟨(R u48 Z2462 48),Z6750,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z360,Z4746,Z7461,Z360⟩,⟨Z1162,Z5286,Z1162,Z1162⟩,⟨(R u118 Z1969 118),(R Z6086 u119 119),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6888,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z565,Z4884,Z7605,Z565⟩,⟨(R u123 Z1395 123),Z5483,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2167,Z6270,Z2167,Z2167⟩,⟨(R u57 Z3124 57),Z7055,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z736,Z5059,(R Z7829 u119 119),Z736⟩,⟨(R u96 Z1558 96),Z5713,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,Z6470,Z2328,Z2328⟩,⟨Z3462,(R Z7179 u99 99),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3620,(R Z7218 u99 99),(R u65 Z70 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5091,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1607 96),Z5751,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),(R Z6574 u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z285,Z4172,Z7370,Z285⟩,⟨Z1044,Z5200,Z1044,Z1044⟩,⟨(R Z1866 u99 99),Z5962,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2513 113),(R Z6789 u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z471,Z4779,Z7504,Z471⟩,⟨(R u32 Z1210 32),Z5337,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2026 u99 99) u119 119),(R Z6136 u99 99),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R u122 Z2988 122),Z6946,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z618,Z4927,(R Z7659 u99 99),Z618⟩,⟨(R u96 Z1450 96),Z5545,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2214 u59 59),(R Z6334 u119 119),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u122 Z3190 122),(R Z7086 u99 99),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3719,(R Z7259 u99 99),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z926,Z5113,Z926,Z926⟩,⟨(R u96 Z1649 96),Z5794,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),Z6630,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z309,Z4536,(R Z7407 u119 119),Z309⟩,⟨Z1098,Z5229,Z1098,Z1098⟩,⟨Z1918,Z6008,Z1918,Z1918⟩,⟨Z2664,Z6812,Z2664,Z2664⟩⟩,⟨⟨(R Z506 u73 73),Z4817,Z7539,(R Z506 u73 73)⟩,⟨(R u89 Z1281 89),Z5377,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2064 112),Z6180,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u123 Z3045 123),Z6975,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z664,Z4971,Z7741,Z664⟩,⟨(R u89 Z1499 89),Z5576,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2255 48),Z6398,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7110,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3859,Z7307,Z187⟩,⟨(R Z984 u81 81),Z5143,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z5836,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2430 112),Z6725,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z346,Z4733,Z7433,Z346⟩,⟨(R u118 Z1134 118),Z5263,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1954,Z6054,Z1954,Z1954⟩,⟨(R u118 Z2764 118),Z6856,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z545,Z4858,Z7577,Z545⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5414,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6238,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u122 Z3093 122),(R Z7018 u119 119),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z697,Z5028,(R Z7781 u99 99),Z697⟩,⟨(R u32 Z1523 32),Z5666,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2304,Z6445,Z2304,Z2304⟩,⟨Z3432,Z7145,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3885,Z7335,(R u65 Z239 65)⟩,⟨Z1019,Z5171,Z1019,Z1019⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5870,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2472 112),Z6758,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z374,Z4754,Z7468,Z374⟩,⟨Z1167,Z5293,Z1167,Z1167⟩,⟨Z1978,Z6102,Z1978,Z1978⟩,⟨Z2807,(R Z6897 u119 119),Z2807,Z2807⟩⟩,⟨⟨Z573,Z4897,Z7612,Z573⟩,⟨(R u89 Z1400 89),Z5488,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u122 Z2172 122),Z6290,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3141,Z7061,Z3141,Z3141⟩⟩,⟨⟨Z741,Z5063,Z741,Z741⟩,⟨(R u32 Z1574 32),Z5724,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2333,Z6490,Z2333,Z2333⟩,⟨Z3510,(R Z7184 u119 119),Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39324 ok39324)
