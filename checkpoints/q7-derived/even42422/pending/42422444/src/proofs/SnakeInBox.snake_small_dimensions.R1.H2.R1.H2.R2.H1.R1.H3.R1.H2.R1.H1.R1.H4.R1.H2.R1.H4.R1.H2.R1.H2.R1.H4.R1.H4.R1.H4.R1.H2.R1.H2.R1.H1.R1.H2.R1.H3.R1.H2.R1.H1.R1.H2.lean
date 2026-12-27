import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s29782 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7896107262643771342864) (lf 1106053) (lf 1106053)) (node (lf 11879686315) (lf 11141390374) (lf 11879686315) (lf 11879686315)) (node (lf 14832738501) (lf 9076842997451894620174) (lf 14832738501) (lf 14832738501)) (lf 136905641074869)) (node (node (lf 112711552868493) (lf 7822203200455068467230) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702859460773) (lf 1157559258209747018) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269854716100) (lf 1098968479367594020) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 16980598973)) (node (node (lf 101165808427144) (lf 7600878309163263246382) (lf 101165808427144) (lf 101165808427144)) (node (lf 4228243487) (lf 137453047447560) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 9002893904764476096550) (lf 16980353237) (lf 16980353237)) (lf 3326247)) (node (node (lf 1368103) (lf 9372062994310682837068) (lf 1368103) (lf 1368103)) (node (lf 127007486173319) (lf 93468018163726) (lf 127007486173319) (lf 127007486173319)) (node (lf 66528037642281) (lf 137455329755252) (lf 66528037642281) (lf 66528037642281)) (lf 3408241))) (node (node (node (lf 13355786375) (lf 6420178589958019465240) (lf 13355786375) (lf 13355786375)) (node (lf 3154468903) (lf 17248698522) (lf 3154468903) (lf 3154468903)) (node (lf 122609439662223) (lf 93469494558756) (lf 122609439662223) (lf 122609439662223)) (lf 13798705064518622036022)) (node (node (lf 1216014783430656015) (lf 7379481348182792060968) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639129) (lf 8559919828922833928200) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 1107978977157234730) (lf 5973401685) (lf 5973401685)) (lf 1056893)) (node (node (lf 1286173) (lf 9371873826633658515502) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 108861046964236) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 7453367404769078444074) (lf 14967070879) (lf 14967070879)) (lf 3522881)) (node (node (lf 1035927981128999046) (lf 9372026971011221946454) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 110514274869385) (lf 1044919785475604494) (lf 110514274869385) (lf 110514274869385)) (lf 9150666052579048063176) (lf 3506553))) (node (node (node (lf 110510650499205) (lf 8855337958876459368472) (lf 110510650499205) (lf 110510650499205)) (node (lf 1450033) (lf 765703206922960934) (lf 1450033) (lf 1450033)) (node (lf 7583965201) (lf 111062083518506) (lf 7583965201) (lf 7583965201)) (lf 2039929)) (node (node (lf 7600842271574581174410) (lf 7600959370658021179432) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12819325099) (lf 16778330120) (lf 12819325099) (lf 12819325099)) (node (lf 9150562459341049888920) (lf 16778936474) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3547567)) (node (node (lf 855771900802187406) (lf 7896107283534492270646) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1613893) (lf 1125990076191637516) (lf 1613893) (lf 1613893)) (node (lf 1810641) (lf 137453047726122) (lf 1810641) (lf 1810641)) (lf 3195211)) (node (node (lf 97318121808009) (lf 1157560353292206088) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 945847190742679566) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 138554573095116) (lf 963877534318641198))) (node (node (node (lf 13624270987) (lf 7896026204447548293148) (lf 13624270987) (lf 13624270987)) (node (lf 16174686377) (lf 1157560355573907498) (lf 16174686377) (lf 16174686377)) (node (lf 119861130453186) (lf 16778870858) (lf 119861130453186) (lf 119861130453186)) (lf 9445854496202495295672)) (node (node (lf 114908697043081) (lf 9298122875837170237480) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685107381) (lf 945847190340026376) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 8560181053094384680996) (lf 138003407855771) (lf 138003407855771)) (lf 3424537)) (node (node (lf 160531650773029) (lf 7896134315027861192776) (lf 160531650773029) (lf 160531650773029)) (node (lf 8412670172895966150788) (lf 1126007668377944076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 9076707920249398837318) (lf 15638241445) (lf 15638241445)) (lf 3195235)) (node (node (lf 1342130966965370923) (lf 17248141326) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 51132458688581) (lf 1126007668512161806) (lf 51132458688581) (lf 51132458688581)) (lf 16175145137) (lf 9297843639466133225488)))) (node (node (node (node (lf 1597575) (lf 9150512881256066826256) (lf 1597575) (lf 1597575)) (node (lf 103915460059277) (lf 1720481) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 11007115300) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1117027413064843444)) (node (node (lf 112711552966797) (lf 7896026205547059920926) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639143) (lf 141303620452468) (lf 12416639143) (lf 12416639143)) (node (lf 119311441748167) (lf 882796796765044774) (lf 119311441748167) (lf 119311441748167)) (lf 8523800671)) (node (node (lf 972878685320454280) (lf 8855337970971087274030) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325087) (lf 693632417335984140) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 945866983562887206) (lf 16980353181) (lf 16980353181)) (lf 3244331)) (node (node (lf 161631833489447) (lf 9371909873022863589454) (lf 161631833489447) (lf 161631833489447)) (node (lf 8486430125394151096454) (lf 14094024718) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1621361844068098088) (lf 3506545))) (node (node (node (lf 891803995215036551) (lf 9371657641756916432920) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 97318524510351) (lf 1157516374705487908) (lf 97318524510351) (lf 97318524510351)) (node (lf 999913480378728590) (lf 14094204964) (lf 999913480378728590) (lf 999913480378728590)) (lf 140204444672183)) (node (node (lf 87420906365063) (lf 7895990182247599030312) (lf 87420906365063) (lf 87420906365063)) (node (lf 16711622837) (lf 7453124191697502322696) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 1044942876025094212) (lf 8120901705) (lf 8120901705)) (lf 2105597)) (node (node (lf 103914386186381) (lf 8855401021365870575662) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548473) (lf 134149814779916) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 9076680883258471776298) (lf 17114587343) (lf 17114587343)) (lf 3227973)) (node (node (lf 57727112241189) (lf 1157502079175065608) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 6272631653468280750094) (lf 119310502125705) (lf 119310502125705)) (lf 9150666052578913616040) (lf 3416479))) (node (node (node (lf 6198790635083801870468) (lf 8855364980474223640600) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288702993) (lf 1157536166049300518) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 135251339690026) (lf 14027448465) (lf 14027448465)) (lf 113643749955257345633878072)) (node (node (lf 9346855575561) (lf 9371846801737359360040) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001528610971) (lf 891797397742075912) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003542139091) (lf 1108019659087462516) (lf 138003542139091) (lf 138003542139091)) (lf 3326217)) (node (node (lf 999903581619609742) (lf 7896134305132256542774) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 178126521434181) (lf 1125991175703281676) (lf 178126521434181) (lf 178126521434181)) (node (lf 1777825) (lf 945864786552864836) (lf 1777825) (lf 1777825)) (lf 3391821)) (node (node (lf 128104447385737) (lf 1157515273583230988) (lf 128104447385737) (lf 128104447385737)) (node (lf 1486246156383649867) (lf 1125991175837499406) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 138553767592108) (lf 963882483530252364))) (node (node (node (lf 7453250302387237781643) (lf 7896161312436369653788) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1491124) (lf 1157552660737228868) (lf 1491124) (lf 1491124)) (node (lf 119311307530437) (lf 2048210) (lf 119311307530437) (lf 119311307530437)) (lf 139654890217690)) (node (node (lf 7674638256168252850312) (lf 9372026945722454507560) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058221) (lf 8560054936911655288840) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 1108000968060878884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490077)) (node (node (lf 99517413531813) (lf 9371873840927309676616) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 1126010966912876556) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16443547845) (lf 1108000970342580294) (lf 16443547845) (lf 16443547845)) (lf 3342691)) (node (node (lf 102816082649227) (lf 1157516373229092878) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912724082885) (lf 9002902898769591320590) (lf 114912724082885) (lf 114912724082885)) (lf 2007157) (lf 7379409277394614468624)))) (node (node (node (node (lf 11074084997) (lf 9298122862643030704144) (lf 11074084997) (lf 11074084997)) (node (lf 11879686285) (lf 17248993398) (lf 11879686285) (lf 11879686285)) (node (lf 5302214671) (lf 13288816710) (lf 5302214671) (lf 5302214671)) (lf 69827109511255)) (node (node (lf 7527046286980976582794) (lf 8855337962174994251806) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16577388711) (lf 1157560359734657128) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164807) (lf 1098969578879221798) (lf 135804116164807) (lf 135804116164807)) (lf 140204578889919)) (node (node (lf 120409073885339) (lf 7600977388355065577518) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325175) (lf 8559928838321111941132) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 1126010968657707046) (lf 6376054863) (lf 6376054863)) (lf 3359035)) (node (node (lf 127005338443943) (lf 9372062995410194464846) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 16778379278) (lf 57729259987013) (lf 57729259987013)) (lf 132506789404873) (lf 3252619))) (node (node (node (lf 40134926016521) (lf 7379481339386699038744) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015105904783) (lf 1157533966891794468) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465225) (lf 93469628776486) (lf 5436465225) (lf 5436465225)) (lf 140204310323383)) (node (node (lf 113811198713999) (lf 9371729708147047514152) (lf 113811198713999) (lf 113811198713999)) (node (lf 1531963) (lf 1125977981295116296) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 115462009733190) (lf 16711885015) (lf 16711885015)) (lf 3219847)) (node (node (lf 990895282853224588) (lf 9150666020136072118318) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105529) (lf 747682209934393356) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 9076689890457726533674) (lf 778321) (lf 778321)) (lf 3211591)) (node (node (lf 97318121824421) (lf 1157516372826439688) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 8560027918612425900046) (lf 128107668906181) (lf 128107668906181)) (lf 16175112397) (lf 3539325))) (node (node (node (lf 7379454317793767399558) (lf 9372026936926361485336) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879702701) (lf 1157560355305472038) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 134153572876356) (lf 16174948553) (lf 16174948553)) (lf 136905775456441)) (node (node (lf 82209907429036952849055752) (lf 9150512894450206359592) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001260044443) (lf 1107970179856252936) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139035) (lf 7453232293481722200100) (lf 138003542139035) (lf 138003542139035)) (lf 3293455)) (node (node (lf 270353) (lf 9371900852629469298742) (lf 270353) (lf 270353)) (node (lf 112713432342661) (lf 945849389631750156) (lf 112713432342661) (lf 112713432342661)) (node (lf 23757471850) (lf 1098993770953605188) (lf 23757471850) (lf 23757471850)) (lf 3539291)) (node (node (lf 8560081976655523119240) (lf 1157532865769537548) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 120410282221707) (lf 945849389765967886) (lf 120410282221707) (lf 120410282221707)) (lf 8523751471) (lf 1144046259834699888))) (node (node (node (lf 1207006484530069517) (lf 9298239962830412316700) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1387172460931514421) (lf 1157536168196784198) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 134704470319301) (lf 16779214964) (lf 134704470319301) (lf 134704470319301)) (lf 139654822838458)) (node (node (lf 712729) (lf 8855220876281263800364) (lf 712729) (lf 712729)) (node (lf 16980091053) (lf 1126007668109508616) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 7305676356389798494246) (lf 6241820701) (lf 6241820701)) (lf 3227941)) (node (node (lf 125906229469349) (lf 9298122893429356281928) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393167559) (lf 137453047480332) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257863) (lf 1108000970611015754) (lf 15638257863) (lf 15638257863)) (lf 3309929)) (node (node (lf 102266125508746) (lf 891801246435426318) (lf 102266125508746) (lf 102266125508746)) (node (lf 13758980293) (lf 8560199055398266290190) (lf 13758980293) (lf 13758980293)) (lf 64329148440629) (lf 7379454313390888255504)))) (node (node (node (node (lf 13221798021) (lf 6715317487938654404632) (lf 13221798021) (lf 13221798021)) (node (lf 12684992653) (lf 141298653937706) (lf 12684992653) (lf 12684992653)) (node (lf 114912858267791) (lf 16375824500) (lf 114912858267791) (lf 114912858267791)) (lf 69826975260727)) (node (node (lf 25840603766799) (lf 8855364983772758523934) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639529) (lf 141304023400566) (lf 8120639529) (lf 8120639529)) (node (lf 1108004270019068102) (lf 891806195043057706) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1153061709118423230)) (node (node (lf 981871590655615114) (lf 7896134300734210031662) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 466993) (lf 90169349013516) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 1126027461332369446) (lf 8523603999) (lf 8523603999)) (lf 3350935)) (node (node (lf 127005875298439) (lf 9298239993616737894484) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877768) (lf 882790198889971726) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 128108608430249) (lf 3375481))) (node (node (node (lf 92918464454791) (lf 7379517368183718068248) (lf 92918464454791) (lf 92918464454791)) (node (lf 792729753094504590) (lf 1157559255659610148) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 7583965261) (lf 127554489745446) (lf 7583965261) (lf 7583965261)) (lf 1144050661371723958)) (node (node (lf 113811198828687) (lf 8855256902879259574312) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107355) (lf 93467615510536) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 137452242288710) (lf 14564368537) (lf 14564368537)) (lf 3416479)) (node (node (lf 10551960982613844549646) (lf 9372062977818008420398) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1614019) (lf 1044919785341386764) (lf 1614019) (lf 1614019)) (node (lf 1827033) (lf 1126010968926142506) (lf 1827033) (lf 1827033)) (lf 3342663)) (node (node (lf 97318121824393) (lf 1157536164036034568) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769540) (lf 6272640660667535507470) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16980418765) (lf 963877533244899358))) (node (node (node (lf 11476770955) (lf 9371702679952213475356) (lf 11476770955) (lf 11476770955)) (node (lf 11879686313) (lf 1157536166317735978) (lf 11879686313) (lf 11879686313)) (node (lf 120410953392339) (lf 16778838086) (lf 120410953392339) (lf 120410953392339)) (lf 9445854497302812360920)) (node (node (lf 97316511015049) (lf 8855392010868080934952) (lf 97316511015049) (lf 97316511015049)) (node (lf 8389107765) (lf 8560027915313891016712) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 1125993376337182756) (lf 138003676356811) (lf 138003676356811)) (lf 3457297)) (node (node (lf 1319057) (lf 9372080996614564446262) (lf 1319057) (lf 1319057)) (node (lf 8412670172896167502018) (lf 7453367388276404027404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15436906690) (lf 1126034060415500356) (lf 15436906690) (lf 15436906690)) (lf 3473761)) (node (node (lf 1400875) (lf 1157552656979132428) (lf 1400875) (lf 1400875)) (node (lf 981896882577490058) (lf 1125993374860787726) (lf 981896882577490058) (lf 981896882577490058)) (lf 1648386739964330030) (lf 7379382255796850196496))) (node (node (node (lf 112711552835723) (lf 7895963155152276619294) (lf 112711552835723) (lf 112711552835723)) (node (lf 12685058213) (lf 1157560357452955718) (lf 12685058213) (lf 12685058213)) (node (lf 990910679573217476) (lf 882795697253416996) (lf 990910679573217476) (lf 990910679573217476)) (lf 14020102025498824769596)) (node (node (lf 450591) (lf 7896161321232462676012) (lf 450591) (lf 450591)) (node (lf 4228341807) (lf 9002920909869565952008) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 1125993376471400486) (lf 14832853197) (lf 14832853197)) (lf 3211559)) (node (node (lf 1026919682631073957) (lf 9372062992111659581512) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 118210990497927) (lf 1126035156169048076) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 1126034060818153546) (lf 15503777959) (lf 15503777959)) (lf 3244399)) (node (node (lf 33538124898341) (lf 1157552657113350158) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980237) (lf 1044950571801182222) (lf 13758980237) (lf 13758980237)) (lf 68727329169461) (lf 9297942718657935556624))))) (node (node (node (node (node (lf 1138821) (lf 7822347307946563190800) (lf 1138821) (lf 1138821)) (node (lf 103915460059301) (lf 17248337958) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 1126027459721756686) (lf 121509793800333) (lf 121509793800333)) (lf 139104664330421)) (node (node (lf 95118293049477) (lf 8855220868584682405918) (lf 95118293049477) (lf 95118293049477)) (node (lf 1098981675520925860) (lf 1157560357721391178) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1761367) (lf 1107975678622351396) (lf 1761367) (lf 1761367)) (lf 16980549821)) (node (node (lf 118757994471560) (lf 7896026214343152943150) (lf 118757994471560) (lf 118757994471560)) (node (lf 8523341871) (lf 9076842994153359736840) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 1126007670122774566) (lf 14832803997) (lf 14832803997)) (lf 3522857)) (node (node (lf 30239724216359) (lf 9372081008709192351820) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044231) (lf 107761669537806) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129453998121) (lf 137455463972982) (lf 62129453998121) (lf 62129453998121)) (lf 3441009))) (node (node (node (lf 11208351879) (lf 7379409281792660979736) (lf 11208351879) (lf 11208351879)) (node (lf 3154468879) (lf 141302814687336) (lf 3154468879) (lf 3154468879)) (node (lf 999913480378728646) (lf 107763145932836) (lf 999913480378728646) (lf 999913480378728646)) (lf 13798732086116386258998)) (node (node (lf 1216014783430770703) (lf 7527055300772736909352) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622839) (lf 1125976881783472136) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 137450363240490) (lf 5973385289) (lf 5973385289)) (lf 1056889)) (node (node (lf 1279072875734892573) (lf 7896161322331974303790) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1564857) (lf 111060070252556) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 945863685296390186) (lf 14967038159) (lf 14967038159)) (lf 3547567)) (node (node (lf 1035927981531652230) (lf 9372026973210245202010) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035271) (lf 1098962981004148750) (lf 128107132035271) (lf 128107132035271)) (lf 9150666052579048063144) (lf 3187075))) (node (node (node (lf 110512261111941) (lf 9150485864056349065240) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288719405) (lf 1157518573862993958) (lf 3288719405) (lf 3288719405)) (node (lf 14027448525) (lf 14094254122) (lf 14027448525) (lf 14027448525)) (lf 66528440393833)) (node (node (lf 7600842271574581174406) (lf 7896107275837910876200) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12819325083) (lf 747682209665957896) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 1099005862762938472) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 999887088878043278) (lf 8855337975369133785142) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 46734412161093) (lf 7453232280287582666764) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105565) (lf 1126027461600804906) (lf 2105565) (lf 2105565)) (lf 3244363)) (node (node (lf 128104984289445) (lf 141304022499336) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 8560036925811680657422) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 138554573095084) (lf 963877534855512118))) (node (node (node (lf 11476885643) (lf 8855256896282189807644) (lf 11476885643) (lf 11476885643)) (node (lf 16174686353) (lf 141304022777898) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 15570976872) (lf 1744981) (lf 1744981)) (lf 140204713140411)) (node (node (lf 6493974569610265067656) (lf 9371909852132142661672) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107373) (lf 8560036922513145774088) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 1126008769500200996) (lf 138003407790235) (lf 138003407790235)) (lf 3490073)) (node (node (lf 160532187643941) (lf 8855365006862502707272) (lf 160532187643941) (lf 160532187643941)) (node (lf 1630279) (lf 945864782794768396) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 1126010970805190726) (lf 2007269) (lf 2007269)) (lf 3228003)) (node (node (lf 102816082665643) (lf 141297580097550) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 7453376396575170412558) (lf 42336231399437) (lf 42336231399437)) (lf 16174948529) (lf 7600761199080276983824)))) (node (node (node (node (lf 1597579) (lf 9298086833846011674640) (lf 1597579) (lf 1597579)) (node (lf 11611234445) (lf 2105554) (lf 11611234445) (lf 11611234445)) (node (lf 1695823) (lf 11141333030) (lf 1695823) (lf 1695823)) (lf 1135041811574325428)) (node (node (lf 6346382602072256233604) (lf 9297978755151535980574) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16577405111) (lf 141303754670198) (lf 16577405111) (lf 16577405111)) (node (lf 135804250415315) (lf 891803996019802150) (lf 135804250415315) (lf 135804250415315)) (lf 8523800639)) (node (node (lf 102815008792731) (lf 9150485876150976970798) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 6272532573176966791180) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 8560199068592405823526) (lf 6376087639) (lf 6376087639)) (lf 3309867)) (node (node (lf 161631833538599) (lf 9150666037728258162766) (lf 161631833538599) (lf 161631833538599)) (node (lf 8486466154191170060422) (lf 127552879132686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1621357445551554600) (lf 3539313))) (node (node (node (lf 1122313) (lf 6420223625954293252120) (lf 1122313) (lf 1122313)) (node (lf 97318524477583) (lf 1157518573728776228) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480378695822) (lf 127554355527716) (lf 999913480378695822) (lf 999913480378695822)) (lf 136905775440087)) (node (node (lf 96216999387271) (lf 8855220874082240544808) (lf 96216999387271) (lf 96216999387271)) (node (lf 16711622825) (lf 945833996200296456) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 1098986071553638468) (lf 8120901657) (lf 8120901657)) (lf 2105593)) (node (node (lf 121506572230797) (lf 9150548926545760272430) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548465) (lf 135249326424076) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 1126007670391210026) (lf 14966972575) (lf 14966972575)) (lf 3293509)) (node (node (lf 57727112241161) (lf 1157503178686709768) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 7305649321597894688782) (lf 128106595147913) (lf 128106595147913)) (lf 876619) (lf 3441021))) (node (node (node (lf 7379382255801213173892) (lf 7896161310237346398232) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288670225) (lf 141301338390566) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 16778608682) (lf 14027432137) (lf 14027432137)) (lf 136905775554793)) (node (node (lf 44531361882121) (lf 7822347321140702724136) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550758555) (lf 115459056795656) (lf 12550758555) (lf 12550758555)) (node (lf 121510733439131) (lf 137455463514230) (lf 121510733439131) (lf 121510733439131)) (lf 3293453)) (node (node (lf 270367) (lf 9150512902146787754038) (lf 270367) (lf 270367)) (node (lf 178126521466949) (lf 7231889365801174908940) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105553) (lf 945866985576153156) (lf 2105553) (lf 2105553)) (lf 3490125)) (node (node (lf 128104984289417) (lf 1157516373094875148) (lf 128104984289417) (lf 128104984289417)) (node (lf 1486246157188956235) (lf 7231889366900686536718) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 8523751531) (lf 963886881576763476))) (node (node (node (lf 1155085) (lf 9371900838335818137628) (lf 1155085) (lf 1155085)) (node (lf 1523892) (lf 1157559257807093828) (lf 1523892) (lf 1523892)) (node (lf 134704738771155) (lf 134155988795496) (lf 134704738771155) (lf 134704738771155)) (lf 139654890217658)) (node (node (lf 7674638256168252833928) (lf 9372062974519473537064) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058205) (lf 1125993374458134536) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 1126034058268016676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359007)) (node (node (lf 95119098552453) (lf 9298113886230101524552) (lf 95119098552453) (lf 95119098552453)) (node (lf 179225630408775) (lf 1044950571666964492) (lf 179225630408775) (lf 179225630408775)) (node (lf 16443547813) (lf 137453047955526) (lf 16443547813) (lf 16443547813)) (lf 3178857)) (node (node (lf 837765199746654346) (lf 1157518572252381198) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027432139) (lf 9076689875064563744782) (lf 14027432139) (lf 14027432139)) (lf 68727597867123) (lf 7895918111459421437968)))) (node (node (node (node (lf 13221568645) (lf 9298239956233342550032) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 2048161) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302181903) (lf 13557252170) (lf 5302181903) (lf 5302181903)) (lf 69827109511223)) (node (node (lf 7527046286980775231620) (lf 9150485867354883948574) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107989974287311014) (lf 141304023285864) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9076798002144061571270) (lf 1107976778133979174) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204578693311)) (node (node (lf 120409073901723) (lf 9150503890549486485550) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226783) (lf 9076437672385918910476) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 1044950573411794982) (lf 8523604055) (lf 8523604055)) (lf 3473723)) (node (node (lf 127005875314855) (lf 9372081009808703979598) (lf 127005875314855) (lf 127005875314855)) (node (lf 40136939708425) (lf 738675010813853710) (lf 40136939708425) (lf 40136939708425)) (lf 132506789404841) (lf 3277175))) (node (node (node (lf 40134926082057) (lf 7600842268271616311320) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015105872015) (lf 1157536165915082788) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965263) (lf 107763280150566) (lf 7583965263) (lf 7583965263)) (lf 140204310192311)) (node (node (lf 113811198697611) (lf 7379517376979811090472) (lf 113811198697611) (lf 113811198697611)) (node (lf 1414164371881812010) (lf 10335879176) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 14564384921) (lf 1044943975536721990) (lf 14564384921) (lf 14564384921)) (lf 3252619)) (node (node (lf 1302559) (lf 9298239972726016966702) (lf 1302559) (lf 1302559)) (node (lf 2105521) (lf 882790198755753996) (lf 2105521) (lf 2105521)) (node (lf 761937) (lf 1126008769902854186) (lf 761937) (lf 761937)) (lf 3227975)) (node (node (lf 101716168335525) (lf 1157518571849728008) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 9002749776382260445198) (lf 119310502109321) (lf 119310502109321)) (lf 16980517069) (lf 3408255))) (node (node (node (lf 7379454317793767399556) (lf 6715326497336932417564) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879702697) (lf 141304022745126) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 16778821700) (lf 14027399313) (lf 14027399313)) (lf 136905641238745)) (node (node (lf 79724190736521) (lf 9298086847040151207976) (lf 79724190736521) (lf 79724190736521)) (node (lf 9224227824150619963546) (lf 137449289351176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066955) (lf 1125991177313894436) (lf 122610245066955) (lf 122610245066955)) (lf 3326223)) (node (node (lf 1319071) (lf 9150666024534118629430) (lf 1319071) (lf 1319071)) (node (lf 125908377215173) (lf 8560054939110678544396) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 1108000970208362564) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 8560118005452542083208) (lf 1157533965281181708) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 981897982156300482) (lf 8560054940210190172174) (lf 981897982156300482) (lf 981897982156300482)) (lf 7583948847) (lf 5756068777307456864272))) (node (node (node (lf 1207006484530167821) (lf 9372026939125384740892) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11363716799950966136868) (lf 141301338652742) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134704738771141) (lf 16779231350) (lf 134704738771141) (lf 134704738771141)) (lf 2072701)) (node (node (lf 3691241497) (lf 9371729710346070769708) (lf 3691241497) (lf 3691241497)) (node (lf 16980091037) (lf 945864782526332936) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 7453250308979743342630) (lf 8389369933) (lf 8389369933)) (lf 3309861)) (node (node (lf 99517413499013) (lf 9298239987019668127816) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007486189767) (lf 9076842996352382992396) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257831) (lf 137453047988298) (lf 15638257831) (lf 15638257831)) (lf 3342697)) (node (node (lf 102266259726474) (lf 1157533965415399438) (lf 102266259726474) (lf 102266259726474)) (node (lf 112713566560397) (lf 9002920913168100835342) (lf 112713566560397) (lf 112713566560397)) (lf 68727597867093) (lf 7379481334988652527632)))) (node (node (node (node (lf 882795696314450053) (lf 7822122132363240767512) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 6936768500368374268044) (lf 141300398768196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609439695047) (lf 16510042230) (lf 122609439695047) (lf 122609439695047)) (lf 65428660084791)) (node (node (lf 43432789811215) (lf 9150512888952648220702) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639513) (lf 693631317555904520) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568621101254) (lf 115460130684970) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 1153061708849987774)) (node (node (lf 981886983952629915) (lf 8855364992568851546158) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1056825) (lf 91268860657676) (lf 1056825) (lf 1056825)) (node (lf 14967070935) (lf 1126034058402234406) (lf 14967070935) (lf 14967070935)) (lf 3408193)) (node (node (lf 819750800968704134) (lf 9372026969911710318676) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912455614661) (lf 891797398144729102) (lf 114912455614661) (lf 114912455614661)) (lf 128108474212521) (lf 3408249))) (node (node (node (lf 110510650499207) (lf 7600878297068635340824) (lf 110510650499207) (lf 110510650499207)) (node (lf 855780697969082510) (lf 1157560355171254308) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 5436448785) (lf 16778575910) (lf 5436448785) (lf 5436448785)) (lf 1144050661371592886)) (node (node (lf 6420178585566483398790) (lf 9150404808059149271080) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16845873339) (lf 14093975560) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 127557442945128) (lf 16711885001) (lf 16711885001)) (lf 3449251)) (node (node (lf 105014032031887) (lf 9371765743541136310324) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 1098962980869931020) (lf 1630403) (lf 1630403)) (node (lf 1827025) (lf 1044950573680230442) (lf 1827025) (lf 1827025)) (lf 3490121)) (node (node (lf 128104984289447) (lf 141301338144776) (lf 128104984289447) (lf 128104984289447)) (node (lf 7969930299079227113608) (lf 7231871352502177021966) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16980418733) (lf 963877533915988008))) (node (node (node (lf 13624254603) (lf 7600842270470639566876) (lf 13624254603) (lf 13624254603)) (node (lf 11879686289) (lf 141301338423338) (lf 11879686289) (lf 11879686289)) (node (lf 981902380739748034) (lf 14094516298) (lf 981902380739748034) (lf 981902380739748034)) (lf 9445854497302812360888)) (node (node (lf 114908697059465) (lf 9371900844932887904296) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094009373) (lf 7231871349203642138632) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356763) (lf 7305793448880598712356) (lf 138003676356763) (lf 138003676356763)) (lf 3490065)) (node (node (lf 1351717) (lf 7896134307331279798330) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 945863683283124236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908965) (lf 1126035159927144516) (lf 1908965) (lf 1908965)) (lf 3514795)) (node (node (lf 32438747504683) (lf 1157559254048997388) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982089117834) (lf 945863683417341966) (lf 981897982089117834) (lf 981897982089117834)) (lf 1974385) (lf 7600743184681767469072))) (node (node (node (lf 95117487743109) (lf 9297915704756752678942) (lf 95117487743109) (lf 95117487743109)) (node (lf 16443220149) (lf 141304023007302) (lf 16443220149) (lf 16443220149)) (node (lf 1098999269854716114) (lf 891802896508174372) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 16980599029)) (node (node (lf 712735) (lf 9298122878036193493036) (lf 712735) (lf 712735)) (node (lf 8523341883) (lf 1126010966644441096) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 7453367402570055188518) (lf 16980353243) (lf 16980353243)) (lf 3227943)) (node (node (lf 1026915284316102788) (lf 8855365009061525962828) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127007083520135) (lf 10335928334) (lf 127007083520135) (lf 127007083520135)) (node (lf 1108013067185733798) (lf 1126035160329797706) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3285391)) (node (node (lf 24741897609229) (lf 141304022548494) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432133) (lf 1098993767329726478) (lf 14027432133) (lf 14027432133)) (lf 13724936103172250681396) (lf 7896026197850478526480))))) (node (node (node (node (node (lf 1597573) (lf 7896134284241535614992) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 17248583748) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931085) (lf 1126034056791621646) (lf 13758931085) (lf 13758931085)) (lf 1135043461982748884)) (node (node (lf 112710479093893) (lf 7379517371482252951582) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 141304023040074) (lf 1499191) (lf 1499191)) (node (lf 7986733143) (lf 137449960587300) (lf 7986733143) (lf 7986733143)) (lf 9445872513900345000124)) (node (node (lf 118759605141657) (lf 9150404811357684154414) (lf 118759605141657) (lf 118759605141657)) (node (lf 12819325111) (lf 1126034056388968456) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 7453376409769309945894) (lf 16980353229) (lf 16980353229)) (lf 3162411)) (node (node (lf 1324087980348211239) (lf 8855401038958056620110) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8486466157489772093634) (lf 108861181181966) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500509225) (lf 1126034062831419496) (lf 66527500509225) (lf 66527500509225)) (lf 3457393))) (node (node (node (lf 13355835527) (lf 7600770210677578252312) (lf 13355835527) (lf 13355835527)) (node (lf 3154436111) (lf 141303754211446) (lf 3154436111) (lf 3154436111)) (node (lf 8191291231262545068174) (lf 108862657576996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204444672231)) (node (node (lf 96216999387275) (lf 7600842277067709333544) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416622761) (lf 78074452492296) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 891820488694218820) (lf 8120901717) (lf 8120901717)) (lf 1056881)) (node (node (lf 10478164998020239958028) (lf 9150539919346505515054) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564849) (lf 14094008332) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 8560172049193664806954) (lf 17114587351) (lf 17114587351)) (lf 3178821)) (node (node (lf 1384489) (lf 9372063014101892137072) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 1107970180258906126) (lf 114912455614601) (lf 114912455614601)) (lf 8855486620552901755048) (lf 3219847))) (node (node (node (lf 110512261177481) (lf 9298059816646293913624) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719401) (lf 1157532867514368038) (lf 3288719401) (lf 3288719401)) (node (lf 14027448521) (lf 127554758180906) (lf 14027448521) (lf 14027448521)) (lf 113643749955258445950812216)) (node (node (lf 7600842271574514024582) (lf 8855337967672552390696) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16845889723) (lf 765696608175472648) (lf 16845889723) (lf 16845889723)) (node (lf 190221820592219) (lf 1108013062017695848) (lf 190221820592219) (lf 190221820592219)) (lf 3211529)) (node (node (lf 999903581619609754) (lf 9150485880549023481910) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1459212463857270853) (lf 8560036924712169029644) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777873) (lf 1126034058670669866) (lf 1777873) (lf 1777873)) (lf 3293515)) (node (node (lf 101716168319113) (lf 17248124940) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 9002758783581515202574) (lf 1663051) (lf 1663051)) (lf 131956697825452) (lf 1144021519950659638))) (node (node (node (lf 13624369291) (lf 9371765730346996776988) (lf 13624369291) (lf 13624369291)) (node (lf 8855234388183685070992) (lf 1157533969039278148) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1531287651155116117) (lf 16376283252) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 139105067032763)) (node (node (lf 7674566190327676371080) (lf 9150666016837537234984) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685107357) (lf 7453250292487068925960) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 1126010968523489316) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391773)) (node (node (lf 160532187676709) (lf 9150512912042392404040) (lf 160532187676709) (lf 160532187676709)) (node (lf 47834058006599) (lf 1126008767889588236) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876165) (lf 1044950575559278662) (lf 1876165) (lf 1876165)) (lf 3260771)) (node (node (lf 96218878664843) (lf 738678859104550926) (lf 96218878664843) (lf 96218878664843)) (node (lf 12249052440094493458444) (lf 945864782928986126) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1153054011328954544) (lf 7822122127965194256400)))) (node (node (node (node (lf 106661890015364) (lf 9298113855443775946768) (lf 106661890015364) (lf 106661890015364)) (node (lf 97318390243469) (lf 17248878696) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 11409768490) (lf 5302214727) (lf 5302214727)) (lf 2023543)) (node (node (lf 7526974222789667537028) (lf 7600959365160463040542) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819292327) (lf 17249026258) (lf 12819292327) (lf 12819292327)) (node (lf 122609976631495) (lf 115459862249510) (lf 122609976631495) (lf 122609976631495)) (lf 14093889002893308837950)) (node (node (lf 120407194837147) (lf 9298059828740921819182) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 7453124193896525578252) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 9002920926362240368678) (lf 6376087631) (lf 6376087631)) (lf 3326251)) (node (node (lf 100617059377319) (lf 9298239990318203011150) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 134149948997646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1621361843598065704) (lf 3178869))) (node (node (node (lf 22541666230281) (lf 6715371531134182948888) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015105904807) (lf 882795697723179044) (lf 105015105904807) (lf 105015105904807)) (node (lf 999912930287337614) (lf 135250937036836) (lf 999912930287337614) (lf 999912930287337614)) (lf 136905775440055)) (node (node (lf 113809185431687) (lf 9150368779262130241576) (lf 113809185431687) (lf 113809185431687)) (node (lf 16711622809) (lf 8559928836122088685576) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 1107993270808395844) (lf 14564384981) (lf 14564384981)) (lf 2105585)) (node (node (lf 990895282853224602) (lf 9298122879135705120814) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105533) (lf 16778362892) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 7453376411968333201450) (lf 17114587295) (lf 17114587295)) (lf 3342661)) (node (node (lf 57727112224777) (lf 17248092168) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 7453223274187839537166) (lf 128107132035269) (lf 128107132035269)) (lf 876587) (lf 3473789))) (node (node (node (lf 7379454313395251101828) (lf 9298122867041077215256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7583703081) (lf 1157552658723962918) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 111063828348996) (lf 16174948557) (lf 16174948557)) (lf 136905775554777)) (node (node (lf 82209907429036952849072140) (lf 7896134297435675148328) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16845856939) (lf 1044919785072951304) (lf 16845856939) (lf 16845856939)) (node (lf 138003542139083) (lf 7231871364596804927524) (lf 138003542139083) (lf 138003542139083)) (lf 3211535)) (node (node (lf 270365) (lf 9298086854736732602422) (lf 270365) (lf 270365)) (node (lf 117111747322053) (lf 7305676342096147333132) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445732885817342951584) (lf 1126010970670972996) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391829)) (node (node (lf 6789194545579406164104) (lf 1157518572118163468) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486246157188972619) (lf 7305676343195658960910) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 7584178255) (lf 1135024766928781398))) (node (node (node (lf 24740957921293) (lf 8855401011470265925660) (lf 24740957921293) (lf 24740957921293)) (node (lf 1523894) (lf 1157560357318737988) (lf 1523894) (lf 1523894)) (node (lf 121510330785989) (lf 135255500439656) (lf 121510330785989) (lf 121510330785989)) (lf 1144052860663316666)) (node (node (lf 253977) (lf 9372080988917983051816) (lf 253977) (lf 253977)) (node (lf 16980091061) (lf 945863683014688776) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1126035157779660836) (lf 6241820749) (lf 6241820749)) (lf 3178789)) (node (node (lf 125905692598437) (lf 8855401035659521736776) (lf 125905692598437) (lf 125905692598437)) (node (lf 179226167279687) (lf 1098993767195508748) (lf 179226167279687) (lf 179226167279687)) (node (lf 15369543845) (lf 1044950575827714122) (lf 15369543845) (lf 15369543845)) (lf 3211625)) (node (node (lf 102266259734699) (lf 882794047180668942) (lf 102266259734699) (lf 102266259734699)) (node (lf 114912724082829) (lf 1126008768023805966) (lf 114912724082829) (lf 114912724082829)) (lf 66528306159701) (lf 8855148803294062952464)))) (node (node (node (node (lf 11074117765) (lf 9372026932528314974224) (lf 11074117765) (lf 11074117765)) (node (lf 12684992677) (lf 2105594) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300615) (lf 1720474) (lf 114912858300615) (lf 114912858300615)) (lf 66528440148023)) (node (node (lf 7527046286980976582788) (lf 7822347315643144585246) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825655849) (lf 1157560360539963508) (lf 3825655849) (lf 3825655849)) (node (lf 999917878962176198) (lf 137450094805030) (lf 999917878962176198) (lf 999917878962176198)) (lf 1153061709118619838)) (node (node (lf 120409073868939) (lf 9298077843139431333934) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325167) (lf 1125977981563551756) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 1108000968195096614) (lf 6376054815) (lf 6376054815)) (lf 3506491)) (node (node (lf 127004935774343) (lf 9298122900026426048596) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259986953) (lf 747682210068611086) (lf 57729259986953) (lf 57729259986953)) (lf 136904835915977) (lf 3309943))) (node (node (node (lf 1188989886728896521) (lf 7895990173451506008088) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7010555477762724118670) (lf 141301338374180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465169) (lf 111061815083046) (lf 5436465169) (lf 5436465169)) (lf 135805189939383)) (node (node (lf 96217938911367) (lf 7822239234749645635624) (lf 96217938911367) (lf 96217938911367)) (node (lf 172627486801979) (lf 90169080578056) (lf 172627486801979) (lf 172627486801979)) (node (lf 14564368585) (lf 1098987171065266246) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 4228112399) (lf 9372026949020989390894) (lf 4228112399) (lf 4228112399)) (node (lf 2105505) (lf 891797398010511372) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 945866983831322666) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260743)) (node (node (lf 92919941079177) (lf 1157532865501102088) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 9076536752677232869390) (lf 128106595131529) (lf 128106595131529)) (lf 16980517037) (lf 878285499884830736))) (node (node (node (lf 9597722763) (lf 7895918118056491204636) (lf 9597722763) (lf 9597722763)) (node (lf 11879702673) (lf 1157532867782803498) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 111063962566726) (lf 16174948497) (lf 16174948497)) (lf 136905641238713)) (node (node (lf 97316511015053) (lf 9371873823335123632168) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548349) (lf 7231862342004387381256) (lf 1548349) (lf 1548349)) (node (lf 138003676356819) (lf 7305676355290286866468) (lf 138003676356819) (lf 138003676356819)) (lf 3408145)) (node (node (lf 1319069) (lf 9372026953419035902006) (lf 1319069) (lf 1319069)) (node (lf 117111478853765) (lf 1125993374726569996) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 137453047939140) (lf 1876163) (lf 1876163)) (lf 3408225)) (node (node (lf 8560118009301034123400) (lf 115459526590476) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8043708269824413548682) (lf 9002776797980024717326) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523472943) (lf 5829855753602429288464))) (node (node (node (lf 95117487743115) (lf 6715371534432717832222) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416622757) (lf 1157552660871446598) (lf 12416622757) (lf 12416622757)) (node (lf 134705007206597) (lf 747687708432056356) (lf 134705007206597) (lf 134705007206597)) (lf 1711438235534524508)) (node (node (lf 5838725145) (lf 8855364991469339918380) (lf 5838725145) (lf 5838725145)) (node (lf 9298010295745849426076) (lf 945866981549621256) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369885) (lf 945849391376580646) (lf 8389369885) (lf 8389369885)) (lf 3326245)) (node (node (lf 125906229502117) (lf 9372026963314640552008) (lf 125906229502117) (lf 125906229502117)) (node (lf 113812943986823) (lf 1126027459587538956) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 9003056054142271029322) (lf 16577781959) (lf 16577781959)) (lf 3162479)) (node (node (lf 1417261) (lf 1157536164438687758) (lf 1417261) (lf 1417261)) (node (lf 14832738507) (lf 9076707889463073259534) (lf 14832738507) (lf 14832738507)) (lf 68727597867061) (lf 7822203192758487072784)))) (node (node (node (node (lf 9597689991) (lf 7895909108658213191704) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 141300532985926) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 2048154) (lf 113813078204559) (lf 113813078204559)) (lf 69826975031351)) (node (node (lf 43433863553039) (lf 9372026940224896368670) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639157) (lf 7231754255613330292744) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 1044928582373933098) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105473)) (node (node (lf 981886983818403978) (lf 9150512897748741242926) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1056817) (lf 93467883945996) (lf 1056817) (lf 1056817)) (node (lf 14967070927) (lf 1126035157913878566) (lf 14967070927) (lf 14967070927)) (lf 3440961)) (node (node (lf 1035927981531660455) (lf 9150666042126304673878) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502125765) (lf 909811796654243854) (lf 119310502125765) (lf 119310502125765)) (lf 132506789159081) (lf 3424633))) (node (node (node (lf 110512261111943) (lf 9297978751853001097240) (lf 110512261111943) (lf 110512261111943)) (node (lf 855780697969049742) (lf 137449960644644) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965257) (lf 107763548586026) (lf 7583965257) (lf 7583965257)) (lf 1117028512710705334)) (node (node (lf 7600770206283894702214) (lf 9297978760649094119464) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 138001394393259) (lf 127552476479496) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564270233) (lf 134154512711796) (lf 14564270233) (lf 14564270233)) (lf 3482023)) (node (node (lf 122606218076303) (lf 9371864822732938641460) (lf 122606218076303) (lf 122606218076303)) (node (lf 1663171) (lf 1107970180124688396) (lf 1663171) (lf 1663171)) (node (lf 2105567) (lf 1098993769208774698) (lf 2105567) (lf 2105567)) (lf 3539273)) (node (node (lf 101716168335497) (lf 1157552656710696968) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560226109437932765320) (lf 7305658328797149446158) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15369609389) (lf 900827139535339566))) (node (node (node (lf 10403045515) (lf 7600878299267658596380) (lf 10403045515) (lf 10403045515)) (node (lf 16174686381) (lf 1157552658992398378) (lf 16174686381) (lf 16174686381)) (node (lf 117661972979906) (lf 127556905664586) (lf 117661972979906) (lf 117661972979906)) (lf 9445854497302812229816)) (node (node (lf 114910844559503) (lf 8855401018067335692328) (lf 114910844559503) (lf 114910844559503)) (node (lf 8389107757) (lf 7305658325498614562824) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 8560172045895129923620) (lf 138003407855819) (lf 138003407855819)) (lf 3522833)) (node (node (lf 1315079681447624741) (lf 9372026955618059157562) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412634141899923931268) (lf 8560172032700990390284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 945866985710370886) (lf 16443580645) (lf 16443580645)) (lf 3539297)) (node (node (lf 1342130966160048171) (lf 1157560353560641548) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1679437) (lf 8560172033800502018062) (lf 1679437) (lf 1679437)) (lf 13577380161131920359472) (lf 7822104113566684741648))) (node (node (node (lf 112709673787525) (lf 7379481342685233922078) (lf 112709673787525) (lf 112709673787525)) (node (lf 16443154597) (lf 141301338685514) (lf 16443154597) (lf 16443154597)) (node (lf 1098997070630109380) (lf 115459728031780) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 139105067245789)) (node (node (lf 5838921759) (lf 9372026947921477763116) (lf 5838921759) (lf 5838921759)) (node (lf 4228309039) (lf 1044950571398529032) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 945863685027954726) (lf 14832853149) (lf 14832853149)) (lf 3260711)) (node (node (lf 1026919682362613892) (lf 9371900864724097204300) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127008023109831) (lf 90169483231246) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1108013065775792232) (lf 1908841) (lf 1908841)) (lf 3309935)) (node (node (lf 97318390292645) (lf 1319066) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 1108000966584483854) (lf 114912724033677) (lf 114912724033677)) (lf 13724918087124272185396) (lf 9371765723749927010320))))) (node (node (node (node (node (lf 1138823) (lf 8855364976076177129488) (lf 1138823) (lf 1138823)) (node (lf 11611234469) (lf 17248632906) (lf 11611234469) (lf 11611234469)) (node (lf 14832738445) (lf 1126035156303265806) (lf 14832738445) (lf 14832738445)) (lf 1135043461982748852)) (node (node (lf 112711552835717) (lf 7600878300367170224158) (lf 112711552835717) (lf 112711552835717)) (node (lf 7986405415) (lf 141302815146088) (lf 7986405415) (lf 7986405415)) (node (lf 7986667591) (lf 765703206453198886) (lf 7986667591) (lf 7986667591)) (lf 2089087)) (node (node (lf 972878685320454280) (lf 7600959373956556062766) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325103) (lf 1126035155900612616) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 945864784539598886) (lf 14832738461) (lf 14832738461)) (lf 3195179)) (node (node (lf 161631296618535) (lf 9150548944137946316878) (lf 161631296618535) (lf 161631296618535)) (node (lf 7896134315035445444742) (lf 111060204470286) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621361844068098120) (lf 1126035162343063656) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 9297870665461944008728) (lf 13356032135) (lf 13356032135)) (node (lf 97318524510375) (lf 17249026202) (lf 97318524510375) (lf 97318524510375)) (node (lf 936862535504150670) (lf 111061680865316) (lf 936862535504150670) (lf 936862535504150670)) (lf 140204444672215)) (node (node (lf 113809185431691) (lf 7822203205952626606120) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416622745) (lf 6051171642093026263048) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 115461875515460) (lf 5973385241) (lf 5973385241)) (lf 2105599)) (node (node (lf 10478164998020239958028) (lf 9298113871936450363438) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105535) (lf 127552744914956) (lf 2105535) (lf 2105535)) (node (lf 14967038111) (lf 9002893906963499352106) (lf 14967038111) (lf 14967038111)) (lf 3195205)) (node (node (lf 22542605918217) (lf 9372081028500401651824) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 137449289400334) (lf 128107668906183) (lf 128107668906183)) (lf 9150666052579047833768) (lf 3391869))) (node (node (node (lf 110512261243017) (lf 7896134288639582126104) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719377) (lf 1157533967026012198) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 134151828045866) (lf 16174948559) (lf 16174948559)) (lf 113643749955258445145505848)) (node (node (lf 1187857) (lf 9298059825442386935848) (lf 1187857) (lf 1187857)) (node (lf 138001528610987) (lf 882790198487318536) (lf 138001528610987) (lf 138001528610987)) (node (lf 121510733439179) (lf 137454523990120) (lf 121510733439179) (lf 121510733439179)) (lf 3293449)) (node (node (lf 8191210140627843104910) (lf 9371846809433940754486) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178125984563269) (lf 9002758782482003574796) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105561) (lf 1126035158182314026) (lf 2105561) (lf 2105561)) (lf 3342667)) (node (node (lf 128105521160357) (lf 738678858970333196) (lf 128105521160357) (lf 128105521160357)) (node (lf 1486237360290627659) (lf 9076545759876487626766) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 138554572898476) (lf 963880284506996808))) (node (node (node (lf 13624500363) (lf 8855364982673246896156) (lf 13624500363) (lf 13624500363)) (node (lf 12550856885) (lf 1157536168062566468) (lf 12550856885) (lf 12550856885)) (node (lf 12544308438262711230532) (lf 16510500982) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 140204578660539)) (node (node (lf 7674638256168252850316) (lf 9298239969427482083368) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091067) (lf 945849389363314696) (lf 16980091067) (lf 16980091067)) (node (lf 8191345281055680184474) (lf 1044950573277577252) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3440925)) (node (node (lf 1315079681447624741) (lf 9298086864632337252424) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762757857351) (lf 8560199054298754662412) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1876133) (lf 1098993771087822918) (lf 1876133) (lf 1876133)) (lf 3309923)) (node (node (lf 102815948431499) (lf 1157515273717448718) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249052440094493409292) (lf 8560181040999756775438) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 7986913395) (lf 6198817656675055681552)))) (node (node (node (node (lf 9463472261) (lf 9371900831738748370960) (lf 9463472261) (lf 9463472261)) (node (lf 11879686309) (lf 17248977012) (lf 11879686309) (lf 11879686309)) (node (lf 43435743043599) (lf 13154598980) (lf 43435743043599) (lf 43435743043599)) (lf 66528440377431)) (node (node (lf 7527046280383705464964) (lf 7896107270340352737310) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16577454263) (lf 1157559260223012968) (lf 16577454263) (lf 16577454263)) (node (lf 135804653068499) (lf 1044926383350677542) (lf 135804653068499) (lf 135804653068499)) (lf 140204578889951)) (node (node (lf 120407060603019) (lf 9371846805035894243374) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819292319) (lf 945833996468731916) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 9076707902657212792870) (lf 6376087583) (lf 6376087583)) (lf 3391797)) (node (node (lf 96218610196615) (lf 9372026966613175435342) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 135249460641806) (lf 1646665) (lf 1646665)) (lf 136905372803303) (lf 3211639))) (node (node (node (lf 40133852274697) (lf 7895963151853741735960) (lf 40133852274697) (lf 40133852274697)) (node (lf 96218744414351) (lf 1157532867380150308) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 16778559524) (lf 1712209) (lf 1712209)) (lf 136905775308983)) (node (node (lf 113810124972175) (lf 9297942731852075089960) (lf 113810124972175) (lf 113810124972175)) (node (lf 9150418326558640242840) (lf 9076437670186895654920) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384969) (lf 137452108070980) (lf 14564384969) (lf 14564384969)) (lf 3187075)) (node (node (lf 8117414157133615939724) (lf 9371909855430677545006) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515697) (lf 738675010679635980) (lf 1515697) (lf 1515697)) (node (lf 778329) (lf 945864784808034346) (lf 778329) (lf 778329)) (lf 3162439)) (node (node (lf 89464347826477860678582280) (lf 1157515273314795528) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455598217) (lf 945846091231035406) (lf 114912455598217) (lf 114912455598217)) (lf 7181262891) (lf 3506557))) (node (node (node (lf 7379454317793297612932) (lf 9298239960631389061144) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583703057) (lf 1157559255793827878) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 14094467140) (lf 14027432081) (lf 14027432081)) (lf 136905775456473)) (node (node (lf 82209907429036952849072136) (lf 8855364989270316662824) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16845856923) (lf 1098962980601495560) (lf 16845856923) (lf 16845856923)) (node (lf 121510733373595) (lf 7305658340891777351716) (lf 121510733373595) (lf 121510733373595)) (lf 3244303)) (node (node (lf 270361) (lf 9298113876334496874550) (lf 270361) (lf 270361)) (node (lf 125907840344261) (lf 7453250294686092181516) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 1044950575425060932) (lf 942187) (lf 942187)) (lf 3424597)) (node (node (lf 8560118009301034123428) (lf 882794047046451212) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 120410416455883) (lf 7453250295785603809294) (lf 120410416455883) (lf 120410416455883)) (lf 8523751503) (lf 1144031966183538774))) (node (node (node (lf 42333143965709) (lf 9298122869240100470812) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 141304022990916) (lf 1482805) (lf 1482805)) (node (lf 134705007206611) (lf 16779116648) (lf 134705007206611) (lf 134705007206611)) (lf 138555311210682)) (node (node (lf 450585) (lf 7600842279266732589100) (lf 450585) (lf 450585)) (node (lf 12684992669) (lf 8560172030501967134728) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 7231889380094826070054) (lf 8389369941) (lf 8389369941)) (lf 3195173)) (node (node (lf 99517145063557) (lf 9150548940839411433544) (lf 99517145063557) (lf 99517145063557)) (node (lf 179226167328839) (lf 1108000966450266124) (lf 179226167328839) (lf 179226167328839)) (node (lf 16577798375) (lf 1098993771356258378) (lf 16577798375) (lf 16577798375)) (lf 3260777)) (node (node (lf 95669055742090) (lf 1157532865903755278) (lf 95669055742090) (lf 95669055742090)) (node (lf 121509793849541) (lf 945866981952274446) (lf 121509793849541) (lf 121509793849541)) (lf 66528306159669) (lf 6420223621556246741008)))) (node (node (node (node (lf 13221601413) (lf 5829873772398985314328) (lf 13221601413) (lf 13221601413)) (node (lf 11611185293) (lf 141298385502246) (lf 11611185293) (lf 11611185293)) (node (lf 114912858300559) (lf 15570518120) (lf 114912858300559) (lf 114912858300559)) (lf 69826975260759)) (node (node (lf 1171471) (lf 7896134291938117009438) (lf 1171471) (lf 1171471)) (node (lf 3825541145) (lf 141304023384180) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568621101266) (lf 882798995788300330) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9445881521099733975230)) (node (node (lf 837756402579759242) (lf 7822347324439237607470) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 17114325151) (lf 10335911948) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 137453047693350) (lf 6375989279) (lf 6375989279)) (lf 3522875)) (node (node (lf 127005875364007) (lf 9371909876321398472788) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 765696608578125838) (lf 57729259970569) (lf 57729259970569)) (lf 136904835915945) (lf 3342711))) (node (node (node (lf 1188989886728962057) (lf 9297942723055982067736) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 855780697969082534) (lf 1157552658589745188) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 5436448841) (lf 14094221350) (lf 5436448841) (lf 5436448841)) (lf 1144050661371723990)) (node (node (lf 113810124955783) (lf 7896026211044618059816) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685107371) (lf 91268592222216) (lf 12685107371) (lf 12685107371)) (node (lf 16711885013) (lf 1107994370320023622) (lf 16711885013) (lf 16711885013)) (lf 3350935)) (node (node (lf 6375596047) (lf 9298276001523035996206) (lf 6375596047) (lf 6375596047)) (node (lf 9445588753034933305504) (lf 115459056828428) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 8560199070791429079082) (lf 1827037) (lf 1827037)) (lf 3293511)) (node (node (lf 128104447402149) (lf 1157533965012746248) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 1125990076325855246) (lf 128107132035209) (lf 128107132035209)) (lf 16174915757) (lf 900827138058944536))) (node (node (node (lf 10403029131) (lf 6715371533333206204444) (lf 10403029131) (lf 10403029131)) (node (lf 16174686383) (lf 1157533967294447658) (lf 16174686383) (lf 16174686383)) (node (lf 8855378520966094717072) (lf 14094483526) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 136905641107641)) (node (node (lf 114908697059469) (lf 7896161319033439420456) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107771) (lf 7305649318299359805448) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066907) (lf 7453250307880231714852) (lf 122610245066907) (lf 122610245066907)) (lf 3440913)) (node (node (lf 1319065) (lf 9372062982216054931510) (lf 1319065) (lf 1319065)) (node (lf 117111747289221) (lf 7305793435686459179020) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 1126027463345635396) (lf 1892547) (lf 1892547)) (lf 3440993)) (node (node (lf 8560118009301034107016) (lf 141301338177548) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 927853687049044106) (lf 9076563774274997141518) (lf 927853687049044106) (lf 927853687049044106)) (lf 1648379043382935598) (lf 6420151563962208682000))) (node (node (node (lf 112709673787531) (lf 7600815249972386922526) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443187381) (lf 1157559257941311558) (lf 16443187381) (lf 16443187381)) (node (lf 9003002018649834406084) (lf 765702106941571108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1711438235534327868)) (node (node (lf 5838921753) (lf 9371873825534146887724) (lf 5838921753) (lf 5838921753)) (node (lf 1564735) (lf 8560199052099731406856) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 9076563787469136674854) (lf 14832853205) (lf 14832853205)) (lf 3162407)) (node (node (lf 810742502202318980) (lf 9298276015816687157320) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127008023060679) (lf 1126034056657403916) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 1126027463748288586) (lf 16577781927) (lf 16577781927)) (lf 3211631)) (node (node (lf 26941055131685) (lf 141301338193934) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849485) (lf 1126010967047094286) (lf 121509793849485) (lf 121509793849485)) (lf 66528305913909) (lf 8855220860888101011472)))) (node (node (node (node (lf 11208302727) (lf 6198817661073102192664) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 141300801421386) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439694991) (lf 91270471270436) (lf 122609439694991) (lf 122609439694991)) (lf 13798732086666477846582)) (node (node (lf 43433863667727) (lf 6715398561528040243240) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 945832896688652296) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 1098971777902477354) (lf 1777753) (lf 1777753)) (lf 1056895)) (node (node (lf 981886983952621706) (lf 9298086850338686091310) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 96718788214909369626001440) (lf 107761535320076) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 7305793452179133595690) (lf 17114587355) (lf 17114587355)) (lf 3473729)) (node (node (lf 1035923583082487942) (lf 9298239994716249522262) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595147973) (lf 115459056844814) (lf 128106595147973) (lf 128106595147973)) (lf 136904835670185) (lf 3449251))) (node (node (node (lf 92918464454789) (lf 9371765728147973521432) (lf 92918464454789) (lf 92918464454789)) (node (lf 855780147877691534) (lf 141304022728740) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436416017) (lf 108863060230186) (lf 5436416017) (lf 5436416017)) (lf 1144050110474928310)) (node (node (lf 7600842263877932630150) (lf 9371765736944066543656) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001394393243) (lf 135249057988616) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711884953) (lf 135254024339574) (lf 16711884953) (lf 16711884953)) (lf 3514795)) (node (node (lf 122608365592719) (lf 9372026952319524274228) (lf 122608365592719) (lf 122608365592719)) (node (lf 1728707) (lf 137449289383948) (lf 1728707) (lf 1728707)) (node (lf 1810649) (lf 1108000968463532074) (lf 1810649) (lf 1810649)) (lf 3162443)) (node (node (lf 128104447402121) (lf 1157559253780561928) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 7453232281387094294542) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16980222125) (lf 927848737299611694))) (node (node (node (lf 11476787339) (lf 7822239228152575868956) (lf 11476787339) (lf 11476787339)) (node (lf 11879653521) (lf 1157559256062263338) (lf 11879653521) (lf 11879653521)) (node (lf 119860996235458) (lf 135253487173706) (lf 119860996235458) (lf 119860996235458)) (lf 9445854497302006923448)) (node (node (lf 97316510998665) (lf 9150548923247225389096) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107741) (lf 7453232278088559411208) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 1126007669988556836) (lf 120410684874907) (lf 120410684874907)) (lf 3408153)) (node (node (lf 1315079681447624741) (lf 9371864833728054919240) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412670170696942895236) (lf 9002893890470824935436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 8560199086184591867974) (lf 15638241477) (lf 15638241477)) (lf 3162467)) (node (node (lf 1342130966965354539) (lf 141304022532108) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 44535388921925) (lf 9076680867865308987406) (lf 44535388921925) (lf 44535388921925)) (lf 16175145169) (lf 7895891089861657165840))) (node (node (node (lf 95118293082253) (lf 7600842271570151194654) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025317) (lf 1157552661139882058) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364932) (lf 1044925283839049764) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980599005)) (node (node (lf 10330573028833030774792) (lf 7600869301964008489006) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341879) (lf 1108000966181830664) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 8560172046994641551398) (lf 14832804045) (lf 14832804045)) (lf 3309863)) (node (node (lf 1026919682631049348) (lf 9372026965513663807564) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118211393151111) (lf 91268994875406) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 137454524448872) (lf 66528037642313) (lf 66528037642313)) (lf 3342703)) (node (node (lf 97318390292621) (lf 2105498) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432077) (lf 137453047496718) (lf 14027432077) (lf 14027432077)) (lf 13724936101522781667380) (lf 7600959357463881646096))))))
set_option maxRecDepth 524288 in
private def p29782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xccc19885590c0e15e40b481ce9d5b010c006412589ea0b7c0924a119422190c5064eab85a609b2754c3471d4f15443928ea58f461d7a751c5670b853a862a383350662041274fc06300193a76167826c9d37103453d4e998ad637da74bc05d023d3a5616781169d27015c0064df187c637c2748c54b0a8e005c00783c29d1f1aa4353866909c20612717c7011c5e0db2746c333064e009c01282349d1701740064e898d5a1aa42e04e878d4e14a42a64e8584b205a40e6438d86760e3273ec44b1cf93a0e193853d028d3a0602b808e9ccf14d473384669cff11742734821813a026c4104e7d869a0eea736c4b508f5274619c84450a3a39e4736854d079e12d41b049cf939e274419b4e7b869a13fc2044e7989ee13e41b04e77879e109273ac825013220ca38dc71b063d39b62228e6d0a9921f673a809d013621f273ac88d0132241a739c1cd03ae15cc0d14e7186720d7a737c16903ad39b61ce84249cd70cec1ba800c9cd3015c045475d8d821d7244fc8bf0606227a097c1550a0e02240974e678eaa1d363d4874c8e971d6c3a54e65879e139a731c1d5004e0f02516ca2f145a0cda730c55f06bd397e16289c9851a09b24e3c9c9138e0cda72ec25905d205a410d4a3d947a28fc19b4e5b82ae041c2a383369cb315cc2ac4e578ab61562501c2e904b20cda080c157020128065008a03066d29065208a43066d39561e48ded9bda077a083c157020d05060a9830902811b3636687a50e81383e2a88e0f030d394e36787329ca3028c37d86cf8f221b3a727c33d07b51e1e16681f2870b0cec1c2471f863e1e143c3871e9c9b0164102808a9c9715ac2ac4e499bda0f2a4c9c6ad0d521a9c4c985d11319391e110822513d5389e2a58335066602040734db99c4e0daa39bc7530e6d1ace3598db89c8b087c0f04e43830e39060b18e3f9bfe1bda702c0551c090f1e35686a9078e26761ee85c08e1b1ab4355899c8d6f1adc3864e3d8e1a0d1c71dc6b70e5938e62d78e37879a37b40f04dd99bb20daa71ac18b1c671adc3804e318e020dbc717c6b70e7138b63d286cc9c5700440bd4e298d5a1aac2d085a3071e06941b581871c4f1cdc3a986fe9c4b004c0064e23867e0e441ca8a6d1c4227024a9c6ad0d56160c2c28952933b160c2c2899c9c43004c6e24df59bea15423a1c7910e85061635486a7030a19a270fc6b70de9288619e8558830b06145104e1d8d5a1aa47064e1b8436170a70cc1651c2f37fc3824dad8b5a36b270ac6ad0d52081c2e14e1384420772708c5511c1f1be43d287609c1b0fc42e04e0b8352058a704c2250315061635486a709ba19ac16681849c0f103453c4e05802e0032701c00d03ce05fa700c4710c0937fe3d186ec9bf3379c1e54de99b4e1d0a6f2c0d3003a363e02a80be830b06142a986ad0d5217042e18d8f1b2f16ac2d68a589b1f07d41ee84c305620c9c0c08333046e37e435986f10df61ccc3b18d8f09860f746ce870b0d6a1d141e581f50aa61aac3548d97150637942b88dc11502181c6fb826f146637a40af4de5950608842a981810d5a1aac3538a710af637940c381a50b520e3c1b686151bfb187449c4d978442154c19f86ab0d4e152c2a185750ade29c46f28187050a37a431d8269042e120c22c817308120db41c7835e9b1f0ac46fc86b30ec61ccc37d86f103021aac353854b0a7a29641e587470d6e365c2118a57081a0dbc1b58483071e37f431d828504ce363a6fec55303021ab435586a714c215ec2d481a5031218746fdc6151321365e2a985710aea29846e08a5f1bee28ac6cb81609bf31c243a18d9d079629626fbc6ab0d5209f43034df58ece37ac1e64df38ec637020c2c2b1067e06142ac4df1879637be6ea83469bdb1c2c6f5c7530e8937a651981a914fd379e3a285510d6a1d9a6e5c2211b9636720c2c181064e0ccc11b86ab0d4e152c2a3853d0662158c2b285670ab6073c0c286391ba20a1421183b91bca296452a8d9714ba295c2068391118137961108d999b4636720c2c1851b2e16b46ce87090d661d8c3588dc1147606a454846b1947206a4547418586620ccc0c081cf11ca06145368de514d5061619883330302073c47286ad0d5206145308a95152216b41108d99115622bc382857f0be61abc3928348830b23943538de514be16b41108d9911621c1c30986b10df206126f2c5e70c8629fc52e8de38b5636b2472c6ad0d561a9c47588e50ba222b26f0c0551bbf00940064ddd881a0f346edc36f1bb336ec3a04dd78696375639f8dd38f461c926e8c6ab0d4e124431b4dcf834a061a6e6c6b10df20a140c54dcb8e0e1ac437c81869b930a0c1344dc780aa371600e800c9b8701540064dc18bce15426dfc55106de36f63b08dbb8f4a1cc26dcc70903bd36a62a88da903c136de3c887089b6b179c3598db38ec6154247fc6ab0d5223fc48e85f5123d36c624a86369b5f179c6d6cd991b5715446d4c7091b4f1e443b14da59b32368e0c58da18e0e367e3d286f89b3b08846cdc5ad03c1366611081e09b1f154c2b78d8e9b2b08840c54d8f8e1a1c046c78d95031606241108d9794ba06a45154d958d5a1aa452185ad03be364e0fa85c29b1f1c0450b818b031206940be80111b1e36461108a5c9b1f06ac4d64d8d8d561aa4353863b0c6e099c2a986069b170a446c4c5770c71) (ReplayFast.packedGroup 6 0xee35386ab0d5a269414d84ab0d3a152c29e833506660c9c0748021003e00ec01c81490db2169c44e89f9149a0dfc09a860d1446191c3cc86c30e220acc11a8a5d043e24d2159c6a90d4e1ab44d381d90596257416b82b284e71ab4353853d066a0c9c0128149113a0de407a89a08493001c00086ad0d4e14f419a83271cd600944c789ab0292026c44e418f8d4e1ab440a800700021aac4d28ea110a20a6c255814f0d3a152c2a3853d031e0b6421d8435087e0d144c789751cd60924474802d01fe26b4371801d003e1afc21287a107e60dfc3e283b88493000435686a7000e39ac35489a70d5626942a3803d130639f42cd899b0be61814507418f8d4e1aac35689a51d42214414d84ab029e1a741998331064e091c1258249126a23a447e818f04e603fc4d686e3003a008435f82350f4208141bf81cf0f8b18342be864685b31a9c3568815000e000435589a51d42214414d84ab00d61aa44d385470a860ccc1988ee7005600bc016897511d227840e68273011e0b642f485f30f8a266a16cce99141d09ce015833106661a9c356802d11d227840e6815b005e25d44c1857d0d56269414d84ab0d52269c34e82d91d0a24fc2fa8ec104e5278635686a70a7a0cd41938023031e27840a489350132227216cc6a90d4e1ab44d38543066a0cc419682df05b20b5c439893f12ba04b4742810b0046063c44e89e1013224d2773c14f01fe0344772c6e10f3e1b5a771c54b0a8e0ccc19881d507823b121bfc6ad0d4e151c29e8331064e126c14989a101ee010a1bcc6ad0d4e152c19a833306fe00841bc898f01d225d440a802f013626aa6c8cecb1d9e0e446c88a4c9d9f291c1108a569d9729541108a44936b01844da4ec794ea103453f48bf9d8e22fc532839514d11b6635686a70db215fc76746d98d5a1a9c76589748d7b1af436c4ee18a8e14f419a8331064e041c00e8148824f03fc4a881268f1f1e943c74edf836a3b3276ec0571d053b6e03a800c9db315ac3034ec7917e0e5c7634ed782c63b5613786069da7016c0064ed181d62052767c58511d13b362b5817c9d9716044644ec9852609a2763c39314e93b1635686ab0b4e1a9c4d2885111d225d42c2803313793b0e35686ab0a96151c1998331039a0eec2b985a09d83192438787a90f353afe1da835c9d7b0d2c75bceb702c53aee35686ab0ae606fc2d14dc580be371275cc33103ae073c00f8eb1801e0032731cdbd0aa137a611b823b0046370a536c6ab0d52181a4c1c54b0a8e0ccc198803d1cc501162a583350666011407549818cd60b440c2497f8ac21ab43558573036e168a4bec6a90d4e257e166866a92b319ac54949558aa237a41e44345868a24f62b18e88868b24f413786a90d5a171c0fa86a70d5626044c1897f0a96151c2a189590be625f44aa8e890aa6156c2b284771d62190c2bf895f07723744536834514753ac651b815f14d12556354893d0d5a25542e34959927a1aa435685c70d4e1aac4c0897f12b225560ba85c0927b1aa435686a70d5626044c1897f127a25542fa89591c77159c2e049b780ba26d6011800c92b31aa435685c703ea28e4744855b0aca2a3c535857f0b02255e1a38eb702c1255635586a90ac6181a4a8c6e50f521b7a4a3c6a90d5a156c2e047858d7a1e122d4c0ad0019169e2d485530b4d24ee35485c2917f26dc4da83911379219610b85c28e070ccc19881cf03aa00446e246c18d821c0a3fec1c902f51f161a684808f070194006478180f20032254c36d02bb0d24023cdd30e5d010e35386ab12ae1aa44ac85470a86010c02385650ab6158c54785f309022542023c6a70d56255c35686a90a8e150c2e0815d008e12942548951128e0d3423c4109849e11042ee404782ba1ab435485c10b861a9c2a18335065a1f140238865011204c2023c0430d4e1aac4ab86ad12aa1aa44ac869d0a8e0cd419884f505be19e43c187a706320a6414d86b9117e20fc3c081090bba011c21e89468f8b1a9c35589570d5225642a385430bd217cc23d89508f070b7c27a86490cf21e6c299c7a90f4d057635686a90b82170c02186a70d56255c4aa89590d3a150c19a832d02ba22fc14c824d0f8a24ec324879b0f3a1ae435d87a70f06177429984410cf21ff416f80811d6124ee35386ab12ae151c19a83310956041441f47c582ba1ab435485c303ea170402186a70d56255c4ac85470a860cc419685e90be617ac2fa89511276120414183f1069a09b470a85a90562297453f85af0d6b36ac0ef415f82be0d2a357c6af0dda05921a2c34502bf1cb470f816482bb1ab435485c107ba170c0fa80430d4e1f1435581a51c761814303855908c611c4137816902be15cc0ae86b48e5738fc0c446b586660cc4196832714523a3c51e415d82ba1bb437986af0d6a1bdc395834b0312291275bc6f31d6b1d4c3954e3b8d4e1ab435485c306620cb475a893b0deb05a4141415f946e29a40af86f51c760d2a75ac6a70d56255c35489591d5f17d450740438d4e1aac4ab86ad12aa1f14354854b0a8e15f42c0857f117e251c02185630b8617043028eaf069a0ee2759c5790ab1010e35386ad12aa1aac4ab857f128e160445f857d0f8a0cc4196826d04d2010c2b3828280871ab435483330662170c2e0816903ae00f4021800d03ce01e472e4eb182622192757c6ab0d52)) (q (ReplayFast.packedGroup 6 0x8dc52b8a410f3227341a28a5900ca014a1a2c6ad0a96150c29e83c5081a0f8c211840912f60d142e889108f33015c029c18514c50146029800100a11df617786e68a931a9412685830bb904c62a4853f05d604c239ec25b01cd1c7e2d585d7079237ac3be471d8a3e1a6a388c9051bfa24aa1dfc45504c603a21dec3bd0a8a0efa387c4431ced1bd622584f90a991bae22980e68dd3180c28086848dcf055409846e5866e09d410d46e385be19da370c55b0a5a0c5c21f869a8dbb004c2af8ebe8db70a8435d46d78aca0d72361c56506c11afe2578523088a153235dc4b302091ae600e80d90382013234ec22114991926717818886bf15941af4647845e07ca054c6ad0d5615c41cf80a88c8b086c20485c68b37016400645318ace3852297c5751ba1143e36e87230e7914363ad86da819b093c22080cc8a173a4400644a588b20462242c55d087f15bc2ac443b8a9614f421444358676004c1d0835c884b118c302412389ea0b7c33c81230f5e1d6c374437f8ae20f0a1bcc6ad0d5615c42d143018742013a17cc6ad0d52154c2e142d98ac6156214cc6a90d4e19aa139c581152509c610d824684930cec20e83da848f1ab435481398ac6170a065c58105321c7c2ee406f8ad2156201dc6ad0d4e150c19a832d007601bc098887280eb01746ef406f80761a9c356854b066a0ccc12380eb102a01d41a2806f138901d635386ab0d5a26941998327065a0cc41238e5b10a2152c19a803b01d6205403a86a9134e032c09c85f30bea266c49f8e7b12ea3b1401789a900da1bd447e4139941e032e2a5803b00ea150c20485650d4e1aac35689a506660c9c1968331048e396c428829b09560cd407588150d52269c16f84f5029a1a742a3853d0bd204e433c87a70d721d543cd86450c1a125c4d0848513ae26ec0658534848f1aa435386ad134e0b7c27a86ab134a00ac75088510956091a05cc011001901d635486a70d5a269c16f84f50d5626942a38335066201d401580b913360b642528247829a0a6c07f8951024502e603a82f90d5a1a9c05c89a309be01942a3854308f21ab435387d10a8e14f419a8331064e004c006801d0042052424a889d134203d416c40758d5a1a9c03a8247133501d635386ab0d5a26941998327065a0cc472d8851053612ac2a58335007603ac40a86a9134e0b7c27a814d0d3a151c2f9807502461ae437386df0f361aec07f86490e9e00bc2be846712ea0d041e142478d4e1ab41998327065a0cc472d88510a960cd401d80eb102a0be405c89a309be01943e885470a7a091c0068271049200b4474898304e6166424a8379134203d444e42498d4e1ab42a58333066a00ec07588150a8e26a4124806f1cfa0d12138c6a70d5a0ccc193832d0662396c428854b066a00ec07582711029091e35386ad06660c9c19683311cb621442a58335007603ac40a82f90172268c26f824704e325d401789ba848f151c2a1835508f102e617c80650d521a9c35689a705be04843e886ab134a1a742a3853d066a0ccc198832d064e130c180852f0a621434287850b131e22744d08149012e02bc05c80b7083a205449a84950936091c306811d001a117c0c7837f1cb62144771829b0afa15bc32386390f36099c35c893f0e1e17d4138437f829a1a9c35586ad134a1a742a38543066a0cc40158013019e041424086d710a217a435d829b0f3a19121bcc53d064e0cd40a486ad0d561a9c2a38ee1004a008c42884950c6e0dfa180c03b0d5a1a9c2a38335066204144e288510d4e1aac35689a5053612ac35489a705be13d40a6803b0d3a152c19a833302461b9435c86df0eaa03fc29a802b01963b4217cc6a70d5a151c19a833105b21a9c35683270a7a0cd40a280ed11390b66082885085af15b41af42b380c2003203ac6a70d5a1e9c35489a705be13d435589a50d3a17cc33c403b8d5a1a9c03a803b0fa2003402b89fe84872844507418f8d561a9c6c54127829e049a09cc6ab0d523802092c79f0dc101d635386ab0d5a26947508851002a04e42f4829b09561a74199800f06620b640eb857d0c921e7435d871d0aba29b4092889d00ea03cc02141398d521a9c35689a70d562694198832d031d049609c803b0d4e1ab43e8800d002a1aa44d386ab134a0cc4196818f05663a642f486a70d561ab44d28ea110a20a6c255869d0a7a0cd41998331064e003c16c81d70afa19243cd879d0d721aec372871d00ea09b40a286a70d5a3a84428814f00d61aa44d3810b024a21ca03ac0750d4e1aac35689a51d42214414d814f0d52269c34e8267031a257449a82d705f20c7c1238243102a01ec47e42d9802e003c75086ad0d56152c2a38ec51d220eec2b8855d0b450ace74c813900763a8435686a70fa21aac35483330662181c2ae800d001e3a440eb8ec482730cd402a8edc80eb00ec35686a70fa20acc00686ad0d521a9c19a8333064e016402a8057027208d47418935113a026440a807700ea171a159c6a70d5a3a8435489a70d5626942a5854706660cc41968015001e005c0e68ec51d220eec2b885a30aba063e1418eaf127d04e602a805713d202ae0c289fa8153157c2d0403b8d4e1ab40c78ea110a200ec054889d015a263c28b80ab126a0c04012801d00463b8c2be80970d56269414d84ab029e1a741bf860d0c8e1e6436186eb0271) (ReplayFast.packedGroup 6 0xf1e03486a90d4e257c03489ad144e0b2c1368635050a014c0f9821d0aae154c529818b0dfe1d4c546874512f6118454284c31d360f1a4f5c36f0bae1e4439949e3803205ea3cec6ad0d4e1e724f0cdb9031527364cd87328f231e443bc4115859604524e2c1e30b8526b64d6811505f3078c17c49bb9b3e1c9a4d6c05303e626ae1658a2693530b2c27549a79d4e0d2a4c7c6ad0d56263a0b3c1a902cd26960d4816093371e443bc85d8930729cc2438a8a92f3264448e89038ba2262a3cdc6ad0d4e240c48c406980d21e6c50c86a70d5219a42708a5a8f3701a43cd857712f11e6e03489830f36266a4a4c94911bf184c4c3479b8af2151c29e879b0926008c2b986ab087626944d389a9032e064436c88b90c3a237a4d4c579127e064c4d4848714e526a636c892b0ba21c263568708927f155c029800d0aa61aac35485470a860ccc198832d04d2066c0b7893e934f15cc54349a58d4e1aa433582cf14491e6e35386a90cd60b3c2bc85730cd2130c158854b0a7a1374211843b0f3616b445d821d032e06444d086d9117218646d449a38b5a36a24d0ca7f1d8e38e245dc02311751e6e2a5853d0d4e1aa433484dd0846130c33582b100a61ab45418a911c0e29e4711879b1c71266e35386a90cd60b3c4f1498392f201a245dc053066a14f419388ba92f31a9c354866b059e061450b49759c0e2a0a4a9c2cf030901a60348a628f4f1cdc1b747258a7a151c24d86ad14f62a4c54c86d9090e1c94384c8dd0e1a25b2034c7a70aee15e4513806912ea254a36cc6ab0d4e00ec36c87090b0625e246fc61311be1c344b749758a8e14f424d493f9ce6004c23c860505051e9e513806906660c9c11b87a713f615d40298557083a009449f83da8f4f289c034897513061e9c31a895392f62a32495c6ad0d5624aa3d3c56f0876155c029870306660c9c11b86ab0d4e18ec24187a6921716042c1890a8f4f1ab435587a714f62a4c4a98725131f24c445585851211260e02985570a9614f421583db09be27da4bac32706620a4c1998327046e25d24bdc55709be11824bac5470a7a1e9c54c849b0e211c962a986ad0d52173c1b7872f0b820fc43d183dd14de1c943e849539526154c35686ab0d521a9c2a58547007624e42bf8953121d24ae49588a90b0224a24a9c9530b8123f611088fc8173073c0ea803d0171254e1f883b8928b0a140c589438df21e943838d9303b923ae02983350a7a0c9c20e80251177051406247618ec237023b2c7650aa122e635686ab1172254c4a18581128922e635686ab117222ec2bf88b291a338440c4406994c601a454248cf856209b2460c5470a7a0cc4193849b05261c42034c54b0a7a0ccc19380690ade15dc2ba8237084627ec4c1856f0aee15d44fd80530aae1ab4355869d0e0610ec3e289750ba2233c4c5858512c5205646788d10afe2302384c6ab0d4e1b64475406993f61c242bc881512f6263c0cb826d05623a6c034498f902a15e42b9898388762a4c74d89068e231aac3538710920f1ab4355891d123615fc483497b8af225724bac6ab0d4e1b644c8495d8a7a151c24d86ad0d4e2a6453d8e9b090e240e4c485d113091c261998327046e1c22388c71112ba184c308890292bb1a9c35587110086185449749518e8217643bbc7a50eed1c2635586a70a9614f45298a9904421c242b8842314f63a6c48e89210c2618443b1ce3103151c265298221153216bc2a986ab0d520ccc198832d064e2a4c08a82b103c21c243c886f10ec6370454b86071d3209bc7058a3c927f014c0628113022924d62bf88de9223155c2a3853d120b126c23048fd9c22062a478c7690aa11e663b085508877014c2ab854b0a8e0ee471083c080d3154c35686a90b82170c1ee81f500d10456198832702290f4600a817a822b0a4c13640698b5e3952029c5530d5a1aa435388f10cd20f444788115030a1a9c354866b05620ccc0348097064e1e6411d88fd00a61ab4355843b1492088c2d685730af2078453f8a710e0e104c3d2891b123a1cc42bf836a91e323f451380651509220e2e787f70136220a477c8f10b9e23ba1e8c3d10b8123f617c879900d2014c2d785530d5a1aa40fa85c107ba241447e83c8920b104403448fd8e8a1d4c385889d84460772428c22303c120562a5853d0af2108a034c5530d5a1aa403488150b86018402e80550f32014c2a986a90d4e0ccc19681f5043616b442881850cd62924158857703be37dc54187091b6a2a02428c0611509205603489f50aa61ab435486a70b820f4433489fa8fa30e441a340698aa61ab435480690b8501e60da817a80d3154c35686a900d201e42e0406983ea1e6402985af0aa61ab435486a70b820f7403487d10cd619a415884c31c92077a3e8c05d144d1f162ea85d300751e9e1108a5280d31e641e28069022a27ea3ccc6a70d52257c0318a2680a7154c35686a900a61e642e083f10f4e01a453181158d521a9c33581150cd11e9e02e8a188f4315446de836a8f33014c2a986ad0d520d1620285c080a70d1402a89eb00b629640298a5d14aa1ab4353854b0a8e14f41998327085208ec208879914ae0ee41c8879d920e1e6e4b485d112c51e66199832706620cb42bc879914810d162a986ad0d52152c2a18345081217021a2c0651431014e52a833306620cb419385710ae6))) (q (q (ReplayFast.packedGroup 6 0xccc193823d06e5173632186208b031ab440a85cd0b0a16044b145cd8d5a1aac4c5858312c90e0636c85470a7a0cc4193849b05260e0417c437386a201a404b80530aae1ab435586a7066a07bc2e687930ae215d45288a91044a22b41b9870108222a0c1eb83db1c4e3a0c44189288f27173403480970a9614f43c989c514a215bc215892f0e0229324fbc3511d1e2a4a4e2c3511d1e1e4c2e6805303e60b2c4c789ad8ade2a624c7c53d0a9601a404b842b11821c0451148c180d2104c50e4711835606222e6c3510f2623042b885cd0e22261c1bb8e8f115a29322e6c60d0b99261e2b8871106ee257e4568a9292171c341edc4df07b5184e48086ab0d4e2484309891c91831e4c30688c0912f16ac1e647938f26014c4854793844a01a23bdc3510ed31aa4353874589ba19a2384c77b0f250e0630e88b886a301a404b86a90d4e0ccc19387090af215d411e874509060e0421d8351034a1da43888a5114c216b40c386f90f4a1c1c72282b10cd62a623b4c7090aea15e42e6c331064e0a4a1a8c0690e1215e41c0843b0e8a025c1938333047a15d42b880530aae225c3b485cd15221c042088a8307b622ec1a845cd8e1215c42bc857500d2025c1938333047a1d141c0843b112e17343b4c6ab0d4e2934528870112be24a21a8c89700d21c242bc83810876025c1938333047a15d42b880530aae154c35686a90a96151c1968a530b9a2a44456837b0e02104454183d7001a3a441a883c30022386a380c6ad0d56229448e85811235173644b80690e1215e41c0843b0e8a120c04b8327066608f435586a70e220a1470487010e321da44ac895f007624e42e6860f0aa1257e35686ab0c22173c49849598d561a9c4908611123924a601d89390b0222c244bc0690e1215e41c0843b0e8a120c04b8327066608f42ba85710d521a9c1b988ad149a2a4452e87110b5a0a140c586f90f4a1c1c72282b112b10e0603480970e1215e41938333047a15c40298557066207bc1c081cf03aa05ac4bd43818702014c03480970e1215e41938333047a07cc2b885430a7a25f416584e91c9e294c112892908222a121c0c05300d2025c3848579064e0ccc11e81f303de15c42ab855306620dcc1c08897039e05a40b58e02912f014c03480970e1215e41938333047a15c44858225115a225a485c78714a51d163848579066615c40298557066226143a248bb89c606123a2c0690e1215e43a2843b0aea151c29e849700d2025c2bc8327066608f42b886a90d4e24ac526890b15251d1603480970e1215e41938333047a15c402985570aa60cc40f781f30e8a073c0ea816902d60084701474592be102c0298069012e1c242bc8327066608f42b8855711760ddc3e28411115a29fc1ed87090af225f43a248bb92be01a404b87090af20c9c199823d0d5a1a9c3e288ba92bf014c3848579066615c42ab833112be26160e781d5002225ee010800c92bf01a404b87090af20c9c199823d0aea151c29e895f092e1e6a4afc57106e60df417c889792fa2a4a384c7090aee260c1998709064e01a404b89350476151c29e85770926152c215879b112e064c49fc7c508261c4453c48978a7a155c2a58069012e1c2421580530a8e15dc2498333064e24d411d879b0e1a0f5c2b9889705f20f0449f88eb803e00323f5c0530aae14f42a58069012e10ac1eb85530d5a1aa44e287ea912f104c53a47eb80d2025c02981ef11d6389c3f5889701322012139c6ad0d5626144c38273119925264a48988927f152c2a3835107711fae04e809f0fd524d64be8a8c915b1aac45648158d5a1aac40a47098a8e14f424a8708925f104c523470980d21c24497843b012e0c9c199823d0a7a152c215856f0d561aa4353863b050a292c0c586f90f4a1c1c49a866b127e254e2098a7a927f1ab4355891b123a29ec549857f13c124d6034853d0a96025c21586a70d5618ec1588d8d04ce24d41678a9711fe104c52b85ad1c8924d61968327030a0b4a497c53d0a8e125403487090a7a152c04b842b00a6150c4be8327066608f40f982cb09d2393c38686ab0d4e18ec6c68267125e23fc54b492f844a292a494c6ad0d56246c48e827311491c2635486a70e12294454c890b92a619aa456c98f121622b42bf88a08e13151c29e849300d2025c2a986ad0d520ccc1938709046a10ec388828514b6292c2d689431c1123ae35686a7123222ee49485cf125d10ee112822314850be635582f9087522261b787fb9b761c1a392c5530d5a1aa4199832d04360fe42e047098a8e14f4249806912fa1c22386c411082629c2384c097064e0ccc11e83310526294c11287108ddb1fec04c888885f31aac384870d1269045619a85470662041402840698d521a9c034895f13f604542bc806900a6154c2a5853d045e07cc16588bb08460be41e78e8888771c244b7858111850be608a853d0af2155c17c85770a8e24121e3c1650707154475286ec85f327ec08a85770af214f42b9806900a6152c117802303e60b2c45d8423127e10ec0c98724822b01a435486a712be0f1c2ba80690a8614f419883270706045427589fb11d60a4c17c826c822b15d408a47458aea150c29e811509d10e0e1e385750ae2014c2ab8331064e2a34230837707060034149826912f6294c5498745153125ee199833102de073a3a2c2871171) (ReplayFast.packedGroup 6 0x1a9c34a46858d521a121c0c05907010efe0ac83be8dbb0ce436e46db82ae1b6a097c2ef025d1d760338e4e8e4300ec52b431f863e14d43ae87208f270c7c39187208ef300941c6475f80aa034c047442d83520622213c5511b4e1de211fc42d0a76109a11cc239064a08fa398c33f0a8e150c29e8331065a1204141845f135209aa392c97f007a1ab435585a31d763b0a37cc5ab07911bb6141826a807724d419f803b007a395a323c6a90d4e19a2308c36b0aff36ec377416782ce07ca01dc97d007629ea1c1c38302c1064e3af8550807725f401d406980be191a01dc03b00d2063c529405380c6010e16581f28077064c033833d00d200f42a585470a7a25f454c8a9314a61564376842b13f60f5c20980530936010c35686ab0b0200ec0c6879b120e184448143519bce0f34261835108c30cfc230427380260f020c9c0690afe152c29e84230a8e25f454c8a85126a3a6c0c9826d093625742438919031a09ca2bfc97d14a5010e02186ab0d4e252201dc6ab0d4e00ec4c8857f12d11bb601e822f004607cc0cf82cb06690e0610581f086a71c3420689f486a3120c6df4047808e0db219ac3350a7a0ccc1988327045e008c0f7800d02da05140eb803f0175064e19f85470a8614f416586ec82eb08bc01181a282cf0b2c27440698d521a9c034898114f501a6392803d0d561a9c1998331065a0c9c03486390c6e0a14241879315261be43d286ef0326019c1a8826b03e209bc0ba81f502ce28f21a8c7931355064e03481810e4a1e4c21d8a930aaa152c2a385430a7a108c5428e9b06a2087411289fb00be1c0c0f9858105960ee41a984eb08bd01a62a3853d09360604392893512fa2a640c98a930aaa1174034838083270cc419381931d911be639886f906de1f140c548098722201e0ae836a8fdb011c1a347eb850a09a23c9c18505330b4414c477b867e1562392c935067e1b42376c4eb12091b4e02f80c48da300f42ac4613801e3a4a21dc03d0d561a9c2a3853d1b610d4601e86ab0d4e18e431b828509061d8a1a7c7190da50be6728818a84e31d4c3684195890e0dba0c9c333066205c40e740698a96151c1a983b880a7152c2a3834f077100f613880530aae154c35686a906660cc4196803d0ae606540c9800d04d205bc0eb800f00d2386a05cca5714ba0e4452a406986620cb4138855700a600f40ca800d032609a40b783330ae6075c141800f002609b429e854b00d2025c2bc842b032215dc19a85470a860b2c49e8e830812126c3f5893f0086289201ec27100a6155c1998331007a15c44c2403d80d200f4386877b102900f603482f9087614f42a5809708560c9c199823d06a209c40298557066200f41ed86130fda15f405c89068c271aa43538355859e19aa01ec6a90aa61ab42e1832d05f20c9c034843b06aa0b4c135853d0a96025c2158271007a15f43f681690e490d561a886a90d4e19ac3348e8f0ef60d5217cc05300d2025c1938333047a0be40f982cb11810be617c8069012e014c1938333047a07bc4be853d0a9610ac30989ad007b01a404b8327066608f413880530aae154c19881cf03aa37dc0b4816b11fe0034547803d120d184e17c8069012e0c9c199823d0c250be63e2833500d2025c0298327066608f40f982cb1d0607bc29e854b085609c42ab86ad0d560cc417c87930ade073c0ea820502d6039c00686ed007a201c1128a4c900f202404c87ff0afe201a404c8990afe22323c9c22514a10be619383310c1a0a4c17c46ed9136026440442f980a601a404b8327066608f40f785570a7a152c215897d0a8607cc165860d05f213ac1eb8e27066a3a0c2a3849b00861aac35386ed11be262217cc91106a1010e35586a705f237ec02142f98c2218744a5427184e215e429e854b00d2025c215857305f21aa43538793110619ac334877b0562130c386858114ba088c4d0488384e21e4c19982f9064e01a404b823b0ae6257c138857305f201a4441822314b9220e13887930af214f42a58069012e10ac1bdc7c50b0109c613882f906660c9c0348097046a0d442a986ad0d520dec2b885750876293452e8a911d1e16b44a2898686f709c417c835100d2025c02985570d521a9c2a5853d08560dec1ed87ed09c219a23f6c069012e0ccc193823508761c343f6856f0c262a623f6c9f71499184e29e854b00d2025c2158331064e1834149861286f701a417c843b0a7a152c04b842b06660c9c11a832d06f61dec4c782d30ade09b414288150fda2a6240ac95300d11fb64ac8a530ec629ea1bdc06905f210ec1a886a90d4e1c34513866b0cd23a3c1aac2b10986290c71c8a4884e315f4199832705f201a404b823506a2014c2ab854b0a8e150c19687ed087622b41bd8377001a117474883550786004413884808fdb0d44199832705f201a404b823500a6155c2a5853d0fda10ac21d890b0e011fb62be8333064e0be40348097046a10ec4c7437385a219aa17cc3730af214f42a58069012e10ac2bb85730f260be45488a790826160217cc97d06e615cc54983730f2615e429e85770a8e1b643f681971172187424d82f88fdb0cd403480970aae014c1a883730af214f42a5842b0b021c341ed8e8307ae1ab40f788ad1c4e027404f87ed0fd2160c3f347938af215cc02985570a96151c1dc83c1003e38921b9c069012e)) (q (ReplayFast.packedGroup 6 0x232436ac5d11189033629e854b0856018419e803b0d5a1aa42a38333065a0f742e385c10ace159410d83b9019a0f942d484390046007429a86b0887300f40cf86b1087214d2358ca29146e28ac11088ac8b5300f406980ad033e14d44d78a29035628da29ac535137a06a44d84535834e06b452640cd80761ab435483dd0b8e0ccc196833d078a01842e0856704360f94066807b0b51033603585470a960ee404b80cd117e007421cc00f00990f961998eb8819b1ab435488c5118e1fc421c84f3019a0f943a486d48a172a3c19d815b0d5a1aa41ee85c7007a0ccc19681a50d6206b452789bf004e067c2858535016608bc758821a8a6b00f4013819f02b61ab435483dd0b8e0ccc198832d064e08ec0f186ec8a17069401e815b0d62293c013819f06761ab435483dd0b8e0ccc19383890a161d5c540853513b6082c11d47578d5a1aa42e38333064e0f5c0f2823a8a170f742858a8100c20f5a285c53513b6015428543798ab60de229ac3dd07c629ac2b28e8886330a8c32f412582a214d43ab86bd024a033c18c80fe9de7001c00180e701ca097c0274ef18a7e14e425c84b31cfd3bbe27b84ea9ddb00641ae4eeb804e068a4f7c4b5095a0e124f6c9ed13de15322c4c6430b113ba61c785a49b3309ac13482b1050a3662773c25501d53b8e20683c88e3714cc38d4e5188c63942770c45f08c212b4240853709353b7e2418edd88c61172768c4e108c13b3e7628b111d930cfc7494ec5867e3a2a761c1450189275e1748251066d27564eb89d5066d3b06321858c9d7f130c3cd45fb8c8617ea6e7c1dd03ea373c0bd4ebb84f22612757c0050ab11bf638486fc9d3715cc74d4ea587262b32750c44707113a6e0db819e9d330a940ea4e8584fa09a2090c263017d01ce09080729b8700546e14e838ac207241d585a49cfb0e3c241838a9b6336c43a34e7b8aa60e2273cc571071139de1e684c308c239d62418a6c9cd710340ca4a79876a29e204ac09500060242731c45f08ba12247014e618cde19ac188871c9cb70a8c32e4e55879a3946261845e8f4b11bc22f46f1881e1e92359c6b30de13936142861e8f4b1e941b54e49843a062a717c3dd0f3538a66d985510e863ad41e58e278986117c712c4630695388e270845e9c2b15a4238836091830e3c4604e07890611726edc4831bb5381629284609c07132426a854c9c0312bc22e4dfd802e0d726fdc46d08bd37de280866e9bcf11c422e4ddf879a376e26184609bab03540454dd1881a25526e0c1bb033d36fe08c8155025615326dec55d0ab136d6138870a9b631adc0ee431f80260e84738429b85360c7a6d3c39b071136466d98db71c2536360d381609b17398c5364a798026220a539c44306b928962b88a2494db10341b7479f83be0ac43cf4a57850e062a521c21f031528961cf838a9447398c1b64a1d8abe005c441835d095a13fc2a64a1789621972508c3390abe1562507cdd50791280e0d58e0e93ff36cc10f8db703b927ee0d38e0e93ef0ac4142826c938b087c0ee49ad872a0db24d5c3c30a76125a4d0c285034a06824c9c397159126460da8176931f190c2fe498b881e376c1e448b9917206d4140819f03420c3419b4989871e0db24c2c2bb04d50afe15f89848f5315b43d44987889e03a24c2c2c9066d260628482f30dcd25a615881de92c706c40cf495f88060d824aec30f02912566137860892a70e4c1b648c191820e224a5c1ad02c125260ef8165128b0ac43be493f8346068410e81a5127b077470b81608cfb19f4337492f9bde0f22494c6b702c207740d2821d033d244602b801712170ce4006406f867201ba482c64312071e643c7862091bf09f441048c188160f22410c2cf04d51ea600c817e8f4b0f241c783dd06b91e8e1d0802100951e7e135826f078d1e3614e82928efb09bc135476d881e0dba065c24d01951b9617486e486bf0ce41af475b80763642370c6a70dc1048e0a681228ea7208473a473b807a38a205cc03b01710f6e03283da8603004c18046e38d421b8a391c03b1d9d1a961528a028d1b1a7c34640d182a203422eec6a50bb903fe0a780fe8cf31a8433c46758d4219d233bc6a10ced1c5e39187168e331d6c39d46c98e321b22365c7530d951b1e3a986c68e9f1e7c3a747498f521d223b5c7a50ed91b163d286c48ecf1e8c3c647598f461daa2a8c7670aa114d63ac85348eaf1d5c29a47558eaa14d22a4c3391c09033e0a880ce887b10f42a4408381061df2387c51d0e1d1c76353871c8dd31aa4374473d82b21cf2375c1590dd51aee0ab86ba85af006416b46d786721b5a35cc0110d711b0e19c86c2819b054406641098d4a042245cc0111dbd226e19c8e789133112c73d488d802a3932441c3391cc120563e2899281d7056407540e582b20392071c15901c503a60ac80e8825b0554096435d86720d72073c15901cd0f5e19e83d68293054c0a4414582a605122f2c6ad0bc90d6e19c835a86c30ce41b0445d867e117222dc33f08b51e6e2d783ca86b30ce41ac438b86760e2a1c3c33b070d0e2619d838888bf0cfc22f43d3867a0f4a081c157020504160ab810487ab0cf41ea43d9867a0f62330c6ab0cc11a6e353869a8cbf1aac32f465d8d56197232dc6ab0cb5196635586588287054c0a1414782a6051a34cc6a70d311a5e35386968d2b) (ReplayFast.packedGroup 6 0x139c089864500ae0cec01280bb0f3a3a4a483c6a70d52285433485430a7a1f14273874911ee191401a833b0042184a3e2c2430d4e1aa450a86690986365c01a833b007a0ccc198832d064e14bc7478a51149229043e285591b66158c2f38a4e84871a9c3548a150cd21d2447b8645006a0cec01e854b0a8614f41998331004e067c2ac855b0ac6075c0078e9309ce14bc00680550852090c38148ff8bce2a642978a8c91ef00d419d803d0dd923d611081868f8b1ab43548db70e860f343cd87c511df0774451c1f511451e762a583330f3a191400880ea8f3b1ab4354879c82d71ab4354854b0a8e150c204864502d6171a3fdc5330ea91e7603d807d0b8d1e062978a5a8eaf3a9c1a447238e46188a3a4c03506761594368473b9cfa1632381c7030d5a1aac35389788e471c243b246d980c60b440f94045807a018420e80bf008a0e221a9c33306620cb41938e4706a629020b5c16b00220de41e14087810e1e0221cc5af12a90d363958160868b1e643b5858c819b01740a240358872156c356803d0d5616841c780cd0a9614f4211803b0d520ccc1968035068a0d344bf821b0b8e1b641ee87230e1b103438647238e4228c40fd89d28e1b16ac364cdd907910d3621c855b0d5a00f435585a1006a168c0d2838f0d920d342d586ad0d520dac3998743133a0f221a6c4390ab61ab401e86ab0b46069401a8345019a0d3436485ab0e461e7453d46c98b561ab435487c5081a1c845238943030d0d4e111822113d10d3635586ad007a156c2d185a10076152c2a383bb039219121a2c0350b561aac356803d0872156c2d181a50b420e3c066854b0a7a108c01d86a9068a0d340e48de5076a0d4c72381870e761bfc37b872114ca27cc5188eb51bfe1c341a487570e92247c48e85f3152d0d4e21c855b0d5a00f435585a10b460d141a6854b0a7a03342118de5006a16ac01d833306620cb41938a4113d2088c3a48a52869b1ab4354854b0a8e0ccc19883bb039a101410b85c6868b1ab421c855b0d520d1439240358d561ab401e84390ab6168c0d285a1071e152c29e80cd084600ec199832d14e229641a688ef04360d4c3e28223044227d45248de50046363c4dc80c7006a0dac364873886a70cb401d80cd08720d3419988ef043607d452c85ad14e21aac356803d0ab616841c7854b0a7a108c39d8a490e4a23cc1a9836b0ff60772479c0230a911cee35586ad007a168c199833103021cec0e68de506a523be21c86ad0ab624ea36cc6ad0d4e1b621a6c03b14b216b453886ab0d5a00f42ad85a3034a16841c786a90a96151c4bf81c914920eec11081870dfe1bec39b8db706da120c47785c7069a117453e48ef83ea077221cc03d0872232619c88c58aca1562451c3dd0b8d1fb60da860e8f3b152c29e80cd0846159401d803d0d5a1aa43a485c10b8601bc52f84051cba23fa3adca7b0e931ab435485c10b860f740fa88c503b91c0e3e286ad0d561a9c49885cf127110e62a5853d019a108c2a383b908721c0c53f8a710722299a381c5470a960ee429e80cd084610e405c85ad117e1ab435586a90e920f742e381f50fda10343ad8a6907c61c0c6f285c11146158c0ee891f123a2a3c6db85eb1b651d6e2a3854b077214f40668423087222fc01d837b120e1d6c3ce88a28fdb151c2a583b90a7a03342118439117e29d453287ed120e0f8c20887031bca27ca3a4c5470a960ee429e80cd084610e405c85ad117e1aa435387f10e92379445188c5118f0784158866a918b1aa4353870b1bd61e6c26186689147151c2a583b90a7a033421184390172150c11187ed13da0e444fc47498a9614f406684230d5a1aa42a184091c761d223f8ca7b14de0e4454947ed8a8e152c1dc853d019a108c53a837b087202e445f803b04461d6c4f9879d836a37943224425884a0d223abc6ab0d523b5a322c6ad0d52152c2a18333065a1912066c53507ca033435885670daa1d26196803b0666086c2a3854b07721ab4353843901721c0c3a481fb0db31b6447788f28e930ccc198832d064e28dc516839114611c0e1998331065a0c9c4ec89d30722273a36cc7c50d5a1a9c47a85d111ed1b5602d83f907ad1ac619e86d08c1f007c0cf437b86f622b221cc6ad0d4e1e743e289090b9e243a1f2c535007600f435686ab0d52152c2a38333065a156c2d085c30b82168c1dd83f90392086a066c53d0a9610ac205853500761ab435486a706660cb40668439034a1ac42b3856307ca086c2e383cf0cd229ec3078a92870707ec1c1460f8c1e29ba1f2c061067a0f92307c391007a1aac35383470e4e36ec3b583670b1a120c31b86d90c86183c36a8a5e8db30d1c3968e1f14c228ec54a86d50bde058a358c535087214f42a5842b00c20cf401d86ad0d520ccc19685c30b820fe410d816b0d62003236ac5ad1d511ac601187028a6b159470e4439819a00ec01e8535033e10e43588a5d0d3a1d5c45146b18a8e152c1dc86ad115a1b643ad86d48b530e443584439807614f42a5842b0a8e0ee429a8439019a00f40cf840b0e921d5a21cc6ad0d520ccc19685c70b82159c10d85a908711d5e35486a7079e19a454947498a8e152c1dc803b115a1d6c76587230d631fb41b545358a8e152c1dc853d08560cf401d803d0046007445f85350d621bb62b385588a6b1ab435385351142)))) (q (q (q (ReplayFast.packedGroup 6 0xf429885590aca1cc21bdc7450afa0dec1f285f512fa296a2fac035043a1aa435385af1b6636dc46343e58e8a1a9c354866b056200d410e85f507ca1a9c354866909c228622fac6a70d5219a4261816707ba16ac6fc43e58b5e36a21bdc035043a00f435486a706660c9c33586690562130c1bd8a8b067e15642b2897d0926298471c840b07ca3a341c4823b1d2201542fa437b8d4e1aa4334866b008a150c29e86d10bce1a9c3548669098619ac158854f006a087401e833f0dda1da451c897d0ab2297c2b281e11c7229ac38587051d6a37fc1bd840d14ed1da619f803d05b11d2619f82d88e8b01145034703850a1c0613782688da30b3c2734647808a152c2a1853d02ce191c20484e705a20e02358c3dd03ea1a766d883c88bf317e401a416b8a8e152c1dc80451d2205aa2fac33b066a00322e6c0211d6114d601e8333064e08ec11b80230341142e35686a90ace2192249c0450d5a1aa42a58543081238ec322443b8aca1ab43548333065a171c77686d7002e086a1bdc6ad0d520d1c1ee850b06f6171a1f2c975008b17341f2869d0b9a10ec01d80450ed21c02022c53d0d62151c2e684930a6a01141f285f50a960ee435586d08beb14d42e683e5087616b405c443b8d6210ec2fa8a988e0316b453146b1806a173401d818f0bf30ccc19382368beb17d421d803d067a14d402285cd0a8e152c1f283b90d3a1fc43768a3f0d5a1aac35485e70c86064c4bb8dd3068e0d241ee85f90b8e07d41e3443b808a17343b4843b0d611b465458643130625ba21dc5e708762a2a358c7690b9a00ec01a821d0d521a9c33582b11b52296a34eca930ed22a1a2fac5350bea29ba2e6c5350b9a29bc29a85cd0beb191c2718a1a8b9b17342fa89348c3f191c54645f58b9a1a7430f85f48d3b1ab4354820b07f2171a30fc41d0ed2019c29e83270292289c2a1832d09be1b9c08c45f58ed20cf41ed8a268b9b1ac42b3855b006a0cd429a833d043a00f42a585470a7a0ccc193823b00c2107436a838907ae0e3c1e183dd068e1ca46db85cd07b6051400685f3808202f22e6c33306620cb41938a3513aa296c0fd85bd8b5a07722c4c41d0da911de39b836a86f707d40b0433586660c9c01280270479011602285630d61059e01a86ad0d521a9c2e381e30cd5010e2d687a0806b010c1bd80350ac6011635486a7152e1d145444035808a059c02186a90d4e0ccc198832d064e00d419a85ad14c2298c33488bb031e290201ac035008a0dec2ad8353952214bc5434335806a010c022835302ce0cd43c08a6086a71aa435388ff0cd2137445d847715150cd619a8035008a00f40c98dff06a6252c0b081a5035216244e0860f14a116262978477831e292a1a9c335006a010c02286ad0d520ccc198832d064e07d40fd85c707f2277429789d4808b059c02186a90d4e01142d68a630cd2137452d40458bce059c0218035007a064c3b287590e1211dc02286430e0610741a980271dd6067c14281a50c3e17442c4404586f6156c0b38043006a00f452e82230d3a27e4013819f083a1b54022447786f6179c47886b70ab6059c23b8a5d0d521a9c4638a9288ef179c19a88f10d6e059c02186ad0d52190c381847714c607740fa81fb0b8e0fe44ef44778d521aac49b83350bd2010c29a86ad0d4e151c2a1866909ba0f3c23b85c7124a07d42fc83c6866b0dec2ad803d006a0cec02186ed02ce1aa4353833306620cb41938a2b0b5a0cd451d85e711e21adc51b86430e0610744f3822303c20ac43358a3c86f700d419d86d0866b00f401a833b0dda14bc51a42438bce17320f3c225030d059e01a804300ce0cec01e855903de16f41ec816709ba137c51341678086019c01a833b007a15640f785bd07b2150c29e878702cd02ae010838a80871ab435480350676090c01e85590aca152c2a183790812171c2ad85310d4e02ac021806303ce19ac513404386620ccc01e8027033e075c021803d004e067c19d85590a9614f41bd833508510dee19d803d1d5a0e221bcc20b00b207ba055c379048614c401a833b007a15642b185650d5a1aa42a585430a7a10242e381f506f610a4381881500a617cc11280aa8be729245148a4f0b5617d42f583c68b9723fc54b437b80be010c1bd81850e62282a1bdc33306620cb41938a0086f300d419d8243007a15642b185650ab614c42a5833306f2009402f81ef03ea16f4105837b081602fc1c480eb008200321bdc3330662073c35586a906f629fc5348a8f13b216ac1f18955122a17ac489437b807a1aac35388ad0e020e3c1b8863712560dec2e58a8314922a0432181a911c9172e2f98dff0b96269452245f38b561dd40c985d90c2e2a543c388fe8b9737fc6e98161068e06a41f189ca86f70ccc198832d064e28b45198a39138e28ec2d583e30bce25521bcc3330662073c01e854b0a7a10a41bc802107120e3c1bd8a3313ce28dc208870086f70dec38186ad0d521a9c3a487011242247c48d8a69151e172c2f985eb0ead1d263a481a9149210444f4474994fe10444fc437b8d5a1a9c45888ab0b9e22921bcc3330662073c2a58547078622b453f8a4d137a27e451b81a708222292121c0350a96151c29e833306621d2447b82430f8a241c0e6837907861e74214837b150d1e7647b80350e921a9c3548a150cd619a42a1853d0f8a) (ReplayFast.packedGroup 6 0x24de013838c8f43159c101832b064207b40f8800300be05fc0bd823d05da06dc3d0493585c205fa498c03d036a24ae2a981a0924b110c21449218022264248ec4b10cc1246e2948698922b007c0de819a922715e47754815902a1632487c51d0a461182484c4dd08c1241e0f982e303dd19262578648920b10441e648c78af2009c46348ff85460b6433048f7857a07c2477c4f90811231e0cf88c703e5024610583810122239617281110259231e0f78305118b0a7c45548bf861e22ee293814891731044366c3cd0d9a028a456c309029122ae12c82e3066d22960cd88a3860a07ca42ac02310a9055e0ac8157003e00440da804890cb05640a98855845e02ea429c5c30b8a0bb42828684903b206422385e5084608fc131852b0175206622382570bc9205639b87708fe315e41c447c58aa61e862e4879d8b861e0622685e48eeb12b43b4c5230a991d7e26e83d88eb70c242908113028918566cf8dbb06da18540c442ef85de04b23a2c06107b118be3178e5a8e6312c432f472585d20b8c13540cd818602fc293830f01991c861f883d68e0b12fc15681068deb098c0754587835616342c381888dcb12fc08246db8ac205e2368c5570aaa168a364c4dd08bd1afe2028dfc8d6701640f7830703e11ac6281845e8d5f13e427f845e806b00d44eb46ad806a22e2355c03514391aa601a8dbe8d4f00d473146a5806a380a15fc035057d192601a86f48c8f00d435f4645806a1b92310c03513a117e601a86a48a9b00d42a64337806a0cda2f5c5e504ae172e10081ee8b4300d40f7819f0346080414f83368b0318742ec454b87ba151e20583d6884f109c2ec45438d66059229ec26f0d5d14d675b83488a632154079881c8a5f214c07a88188a170b440f844e58ed61e3c2c689a10c41124e0d581868877003c7644425881a1b221f2c487050e19221e8cd9f1c110dee031811e86e713ac22f4353801e1d7a19acdff02c50cce1f189548663009c0d0432d9d6a0d22193ce111c110a6600e8ec4848f07846da80a2830b019c0f8416b80ce07ca0b3c05b07e60f5a08ac48306cd02e6013838a816708141e840a98bce241203cc7770bad010e00f8042808b00742a44043802206d4027403d802201e201dc767032500d602280350d521a9c542866b006a011454282cf143d00d601d833b007a23142d5803b016614c4123854b0172011429e8429006a08bc0b58043022a02a40b38a45030a29ba054c97d0b95010e021833306620cb41938a2d072e02a208ac03b0166091c2a580b9008a14f42148035045e05ac08a821d02ce23c45228e33031d045635486a706e6172a054c0a906660cc40e78043071e00d405c854b008a14f421480b1022a26ba0b3c03b016602e420586ad0d5236cc3a183c907ba0f8c2e381670416277a0c7c1a9030d05ae123803b0172102c0548a6906f62a3c272835312a902ce01a803b00860cd405c854b008a14f421480b3067602a4006816b0c8a003c506818f0b5e00ec05c840b008600d410e86a90d4e0a644e186690cd6130c1588e3685330e5c502418f94aa0e5c4d9416b8a16124a05cc043071e00d401e8335071100ee0548043006a0ccc193803b017215542b288bf0926003c6f440b9806a087405c87210b5e1d6a05cc40d006a087435686a90172170c2e081f507ba1a7205cc16b031e00ec0548043071e1ab43548333065a02e452e843b080a0e544d98581036a386a0c7c0450a9614f4211416b807617e2054c043071e00f435686ab0ab61682021c0350d5a1aa4199832d064e010c2b2816b015200ec2e185c1080a086c4bf823682d7063c5064043806a00f42a58547053214bc021833b1d1a17e41f2840b071a0e240b583c3001a00d419983270476011402a80a50c8a06d429a86db00910f962128045031e14bc53f829914ba010c547835307c91096022818f0a5e29fc14c8a5d0a861ca453486ab0d52158c21245438b5e00d410e86ad0d5236dc3a181dd11460f221a9c5e706a5010e022854b0a7a108c0c7852f0c8e150c2b18a8f14ea151c2a583b90532297435586a912ca259c2f580428c8f01147634543831e0a642978a5d008a29fc2d78035043a1ab435485c30d621702297c299006a0ccc193855b0a5e1c9411b452f928e0f7414c85f912fe156c356803d0d56168c0d280450d52150c2e181f50c8e14bc4ab85af1465191e53385af14a9150e4a383dd0d561ab401e855b0b4600d414c85f9031a25fc74686a90a8629545178d93127d150e35586ad007a156c2d185f912fe06943548d930a85187e2f385508a8700d410e852f1c7a0772297c95714550a6602286ad0d52152c2a182990ab614bc2e14299848e063c14c8a8e848f011435686a90a96150c2b182470a5f170410584088533063c53484e5068e374c1bd82991522179c0c944e5808a29fc35686a907ba0f8c2e3820b13b10dee02285ab14fd0a660c7803b0a5e191c549418f808a0dec0c7803b0a5e187c01d852f0a8614f4272829909cd063e1bd818f0bf11a762d7869c8beb38fc0c345879c661dca1f2c035043a1ab435485af11e2255435b88ee86f70dec54683e50ed22a5a1f2c37b15321d1401a821d0d5a1aa42f3864307ca298c2d78db30f3236dc3b5878f03ba16342c381f5034a171c1ee89550a6a173c72643e586f617a4546833f008a)) (q (ReplayFast.packedGroup 6 0xde41638a2904ae08f275bce330312069c0d48aad1742003c0108ece9d6716bc1e646fd850e062437e82428eeb1dd41ec4eb1970e16bc5c04ead87220db2750c2cd04d526760fa899c9d27146c24d4e9189ba1d7c3bac7751c9d23fe47f8e8f896e1172746c4f70a9902ae2a98dfd06922a9c1c780aa9d1300841d5838a88ff0b2c135447d88fe14fc23e4e8382c617dc2c6496992d209aa73ecbb9177e2f0c2d78e4c9cc70b341c04e5b843a063a726c3910ead391e0d483910a6923de1c981a70a69082610488f687ef0fdc2a64e3f8c92393a71ec32b05c60b94387c05b0aaa2a441eb870f0129380e26e8a8a85170a2c1344d998442366214dc14f0535010e0da8042818700440614d97853e365a233c4a708cd1b362d586cc943f0c1450f46ad803e1ab2354c0570d51032e35180ca9b7f159c701492b836a24aa4f4c02513d123162b588c49307019c4c142d786720b5a048c0590121231e46389128bf7179c2fd498f8bce263a543c4431b7d283614f8a0c94730fc451c48a5845a2292091c6a1024529be2b78a86949b008c53741d38ad629320e8c1d3065e074251fc3b1147d25fe103897e93a3016c4e84e3b85420412498c01f126124e62b0893890cb017c432485580be21521bdc2cb06f538de2d783c89c3b15c474143db867e0f6a180c02106011b8e27a86e2952f159c54b474d86161d32534c30f14d1299e25b8a66946b018451a49378af224da503c529140d286e2b88a1a87cb159c1f24a01862e280205cc5790171273e0ab89ce8c5f12c431746f588aa1bd235fc5650d7d142e031850a8dcb0ab4372469786161a5a70dc56d1dd9020e28180828c2b18542c64e03840e05e40bf8003002207bc50282689bfb0e5c1a44ded82f6000c0f84de98892039a6ecc33b1d65371e4f382689b7f15042a2844506ba0d6c2b4847a9b6b104c11287629b630adc5234d97861a094c11b823d066e017c15b826b0bf207c26c9c48706d9364627d8684953309842c98a50952f005410b817a952b2f9c2068bf08e1f112407480e7001e003404980210e1d1d3633386df8a3e1a62233c0ff08ce1d3436f467989ea19e2549c20703d92a4602d83d8951f07ec1e34a8d8b5a36420a9c15302aa046c4fe44ab8922118214dc4ab05352a2e02d83f907b12a26238845e950f157432585a2950b1044111869c950718a434d4a8184da18cc230467d89f219f253fc4fd02590bbe27e82ee94fb0ae41354a7b8786114422585c694ef0adc1354a7583f605824e0ca61138129c628d849494470e445114a6f845e067a535c2230b5a175a534c5270289299e15486010cc1299612d80ea88eb11cc23a854c94c70fc41ec46cd882208943664a61871611141c645438a9e150a1b4c2f104a2086a0aec15d06d1297e1ec84431c9d297633d866e94b71a141738a5984f209aa52ac32b064a044c1694a538ed61bba528c4470bc9293e2d68550949b09f43054a4b80223712524c4df08c1291e1188229066d257e00b895e948b09ac520c29d04d90dfe29c853b071a0dfc1c3497f8ace25fa462c30502fe2314766477588861abc230877508bd28fe2348882947b0b14147826c9477003c6e34a398e4214741ec4a3784fa3b3251ac15902a6009420e80bc8beb069c2fa8d8c946738fc0b04a318c96181a517c79b0b5e37b2516ca0913fa000c0a98155023213845094a2b83ea0592514c3f900b6171c33283d8944f0aec33549e7854a0a740d04935872e190c1a489e70b190f9600a821702fd080e1c983e48187154c0e28337040624d40f840c18182001c0614a1f85720cda50ec11709fa1b9a50dc3ab00420e2250cc049009e114c39e4a1584d2283e170826c941b0a742b3817c941716ac7714a0786760cf42238422893b3b940674499893a14e424c4a05853e094c0c681d4940314b40a44147828e05041364147861e22fc0a3852108c127e60d181a104d209b41838253054a09ec19b49f5896a12b41c549f38a6e15042144213842a083c19b420d841a084c19b49ed86221494319869a93d303341c646e985da1ba24f3ceb50ee1277e030841d07ad27764a38ea10bc9276e2bc80270fe20e3425783c293b3095c40c89470fe1275e2bb85588cb312c432c49d58892147421549d38ae606824e8c01507f2085c04749cf836a004400f85610ae63a6c0be803d13970684186829d0069271e2b6817c93871ccc1b5492b803e004402182a7054224ac0be404380921bac02149c187860e2a4dfc1ef0006001c4dcc19f0aa605ea4d2c9b9044e078c4d249bd83e207cc10181fd045a0cda4dcc1b70ac2000c003817b03ca3a6a4d2c1b70ac207bc0f889390db608b414e89a492cb08140f781f10d66259234bc51f0cce1a5a4d9c30d060a05aa16bc51b0a9a12bc25682d68c93146c32449b1889e03aa4d7c3e3068d25f610385670b91259600a8205016625944be817e934b0b8419b49a180c607c24cec21d03dd25fe003800103e207bc0bd817f12ea0b844bf497d85c225f24c8c3e3141e0d2a4c1c18503de25fe183897d84a60cda4bcc5070dcd25de28186e692eb05fc152817a92df00440e2817c92cb081400a80b3054a05fa4abc46108be12b424d47f1804e1fc24a3c4510bc9250e17687c4927700440da893a927f13fc2a6493b82f60ba40be4939836e15cc0bd80010341) (ReplayFast.packedGroup 6 0x1d7e259810282bb0e440ae470f8a6e150421145cd831a086610c80488b0b095419b4507852218f2272c313028908660808105097a0132104c08b011e141c09640ab9dda08242c280270e1e156c2a989e70ebe28a4789826f06820a0c77f810506420cac17682e10922139413682850156173410c8027135114d6203854c8433000c1958321004e154c10c81a51df9086610c832b0ab6009c29a8ebd071e0f7402585c701c217922e6c55b004e154c2e689a8945b14747774a2980b2261c141475f8ebe015c5cf475f804e1d7c2ad855313ce17344f2c28306420cac4d4c1d71df91d7e2a989e70aaa01643af8a2d00191c3e2a989e70e1e0a0a3afc9a9070102e61c78483017116161048eed04de2f043af858508c61174241849116fa2dfc4f281a902c61bbc6ff8d9f032628a42d78aa71cb61bf45ea4aa797ae398c6034a299dc62fca4f2c45d0922156c5f88c01050e3adc2d588f08b0b3bb41048bc10ebe156c13789e50b0a28a400780210b9a3b2402c8b8b0352058c6ff8b97032528a62ad8aac8b0b156c1378bc517861d7c2c28bb9177d27967768bc10412156c1378553176627945d8875f175a39f455380210b9a3c4c02c83bf175216bc0c98767131e2ed4248863708ba11841c68a6109ee3a1a3afc55b0daa2a2c20a8a290ebd2f0677682090ab609bc6c58baf17822fe40d481631bfe064c2d58bee955b2ab429a81631bfe064c2d58bf1072e2aa25dcc1930b5e2f247318bb89b17156c137805b175e2f0477281931bfe058c2e68aad8352069c55645cd8aaa1732074c001004203a25f4c2c104da0c340f94987856e0ba40f843678116261c04942099dda08241b343bf85521982104c3bf17120824231845f08ba120c5c2875f1b162fa402b8b7a9b17007c552839306da36ec758879897d308245c4846308be154c22e851b13ce0a0c19082eb05c2052408b8b7a8ebf1c3c26f84dd05060c8c14e8eaa877f2e24104846308be0e043af82cd077d2eae2d58d8a8ebf0fe43af86d4841309bc2ad820900b638f45d58be91e1a2f9c2c281929c7b082402c805b00ae3c3c5c4420984122e120acc39702b1082671e855b171208247588ece9cfb16ac7538dfc84132e2471e8341041105660d6853482ab05540ac808a84130e04170820b0d66154c10482830596099c1df82a91e121a6477786391dc138f65c4870f07f21b54545875f05060c8c1448e3d04d91c3e1fc832b05d6086438740e985d60ba478f80e897c7117c5de846081d30cac17582e901d2022a5dec4ad09012e56148819c8ebf147477c854108550826104875e93e30ba4170818493530b0477b475f85060b34144826c86cf3bb41378b890ebe0d9c4d48bab177a2f8c2ad8be70352058c3778dff1b3e064c2d78e5b179926a64f8836708c61174241826f172a156c73e89a91cc63ae45f885af17a53ae60d4839102c615fc1b649a99d620efe22e845f0a360164105838105c236444d486af09fa171c0498095001e0efa73ec46308be130c22e8483144615445f8873706da0d0c6fc4b9d859a07c25cac46308ba120c5d68bb70ab62ec451185af1cc62ea24f8c4631792388c5ca436788c6117c26e8bed08c61174241845f09ba27c4137855b0daa102c1b3836f0e5e37fc0b181a918050d9e36a840b0ab62f0c1c883671b763b1c3cc49f19756156c5d88eb914451d7e7768b8904de1d7c5d58bbd13e22f8c2ad8be70352058c6ff85ab032527c64f8805b1d222fb23afcb891dda09bc3af8ed70ab639f47238b8a94830a0c1668a408ebf2e2402d83f90ebe2e7273ece7d1cc62f22339c30d006917ee33985fa9e2f0ffc070808e9e2b16b447844e5804e156c231834117123c5c5bd843b08ba3c54552848309222e3c5c6855317163ac4321839709ca1e6278bc0271e2d3c8e34d86689e43151424d4f1f8126113c04543f7860a0cda1f6c3ed07ed3c7620d848d06fd3c6e1828f1a9e27154c7894f1b860e244a3b2c2e5025902ae2ad8bb317622eb45da85ab0eca15443848eb50486120c0554f158ab60de44ec8381041601640138555001a003c78c8f150a8a14e421489da9e3315044f989da9e2b3bfc2468f1509020ffc22f85c71e2319947884f1780b61b5454584150836131c78ac5550aa60034516854d1e2712244fa845c9e230b9c3424f0f8ab62e5c767c5511d6a0d241c88393155a10ec5d04b9d8daa102c2ad8ecf100d2e5e5ce85af172d1da67278a5f0ed13c362d58be29e170c1c0d14f098a6e14e42404f078a82151424041438a42050a782cbcf081a2f3221dc01f08753c0e34285c69c7b137426f82d307f238f277bc0591ded3c0612a80e89dff117423084f709013bf611d819e9def0adc77b8227066d3bc677881049df7086410883369df31474048844908553bde15b81ef03fe0cda2fec5ab0aa116166ff8dd30ece058c1a485850bf93bd614882689ddb2dec4108b909dd708840c74ee58b5a2f445ff855b07f21b545458a29089213340484e5b9cb60de2771c6fd17e93b5e5d685ab0aa23ad476b8bab0ab62ec46fe8aa7001e00847648b929daf16ac2a88737081a0dac1c8855b17613b3e1c88c029d9b0e4c1a44a2995160fe402d838104160de42f586b3047a171c514832b1b213ae62d68ba91d722eda765c4f709fe0f62763c5ad17722f2475cc3810416))) (q (q (ReplayFast.packedGroup 6 0x251a532c08114c916de00c8f8f138e158470d8e710b6e16942d3856f096e1804154865c9d9f083c1308f8e83bb1e446db8413044616b453581dd0bb63b3a509c061147126462a7899093c7039c39e8f8c90c315b44f1415382a6284a298c53110c13f762b283f10e42000c1ae42b380260aca508c57114213f6e003804a8dfb121c37e47fd80221ff27ecc1f51e4f158c7934e1987c61e6a4e2ce1913892e7602c8b9c8a870ac42a14f99840e3e627ebc2cd04d93f560d38162914307ec79647ef91421fbc017882a9f8b1cd438482429c8b3f147224fd38e821d1c6cf8fd18d6e3f3e52189f71c893f362b285c89f9707a47304a0987e21b5a1abc35708bd27f62b98a1092830e7c44141539412054c4fe488f911e250407a8884911f03dc079888e833b06dc2b9819c9f9316bc0ee4153859e13840a94fc7938a3f166d08a429f8700cc01887d69f830cec72b489d8b5a22727dfc41306dd3ef62ba855885670cf41594fbb8fe6027c3f4469d8442103434e4f2b8ac23caa159c01d05653ee618582d29f6f13fc23d4fb584ea09a224bc523092d3ece13e856b0c113e262b6801903823e240284f6386123d8a7d8c4b302093ebe00c89c7115605fa507c291141e3bd25cac57717293eb6230845f095a148c24d4fab8a36117a7d4c49b1dfd247603080c48e631cc477a8a6704fa247422e47318cbe1cc474741a18342094c0d14e05837208ac307469b8d361c747024fa7854e09a2259c4b3097211724dcc25b137136266c48f6b1f4b12c41df4fa384be03aa0b6c16902da182a3fec5610ff93e8625685010a993e7e17686849f3b0a9c0824783867a1e0a1ccc36507313e6e18782929f33159c0bd4f978aa617022c2c30d0b093e5622784089f27096c10d410f821e00327c8c30505253e3e2b6817a9f1b09540f74f5788aa3d5a7c5c059040a07aa462c27d11893e2612d817a9f0f15e471f4f8585d61b9a7c1c11b1f030bac4bb4f7f8c860e5c2c343f7853a0fda4fcc557001227e24b1c22b12c519ce14e8b9d0ce61e1a53bc67b14ba19ac28f84f709cd261e02c898714ed3df62b885589c87069c7214f7b851a05127bcc5770af212627bbc067058208b40f949c78032271a7bac28d03353d2e7658f4a9ee7000c0f74f7180ce07ba145c27505153dbe27c84ea9edb09f42b581789ed70a442bb863e9ed309b43c6826a9ecf1e143894f65822e3d8e187826c937f06c44df4a33817628cc05f4f618046066a7afc4550bc93d7629681449eb7140c0964f598596018c0f54f5784c6039a4dfc1fd044e26fa7aac00104fa09a4462c8c504d53d4e22e80010ad219227a8c30d04ae0cda7a7c60b0c0a12ec154865e9e9b17142e082f10a021a127a5c4ad0ed13d2627b84ad0a3615327a3ce5d0b4919263248e709e8b0f8c1e54f4388a217027a0ca5f1d0e393a79fc29d0546181a324c3610c92117a49fce7106ba12b449f4d8d844a33ba4cec1a71b1a26740c34e35844238d478a4eab8ac63aaa05bc0b7023d021604289789e7b01940338c76815701ac0554043803e010a061c1c10185055e00f81569e3f005478f44cf80ca133a356c56b0d59119e27884669b2f065c6cb4ee38ac63b8a0aac05902a938fe00f8e3e81d300940744f17801e3c5a495c32f1255272e2b089ca946315745184f0d8aba3c323d1c0130f452f060328bc0972f01945cb4e898ae23a2279dc33d004a0aca79cc0a309860ac4099811e9bc30cec6f04f37807e2a9a463c5631bb12196013886500be231a79ac53909cd3cce33d86689e6326ec6fe4f2f96fa00445524f2d83520d32795c1c91e5300440be4ed780be07c24e5c0050012272a4efc061083a00944ef49b5867a26d23bcc41d0ef1229676b88a49e4f19ec2e44a8f8b5a2a3a771c67b04161722452cdbb1b3e0dac771818682af24ec0ab81b5007a07f445249d3836e274a792c4ad0c793c7e0be817f03660832452c8a5066d3c3e2d58bf6939715cc4e54f0d8c96181277ecd630b5e34ca77cc5ad1a653bde33d85c09ddb19ec52e866b0f8a3ba6192871c9dcb09f41f24eab8cf63aaa771c1a51dd13b8618b869a94af16b452b4eab8c16181c7658eaa9daf176c2eb4ecf83ea17126c5c67b1b162972763c67b0c153ae60d281889d6f16b46a044cf882a106c2a683f5099e0f62517c3e303f628ba755c4b708f13a9e18c86089cb7149434c49df8712277c1c64bb3976618da52bc7991b3e088452b49598c82256271fc1571cb528d6325860893bf28d420e8e3f13bd373e1108dce9d0708140bf4e7d8c9618da72dc93b0fda06d401e81a102fa094418689e7066d272e74d81b702fa272c0bd4e3d93ce00d26c5c66912cb0c2c34d415592ca08140aa48c7845e231a5f9c60b17ab18145e4c2a90e611ab601e87ed04a21ab229ac3ff0a69108621084190a992f1637988c19d6a37ac4608346978716ac2088df49783138c1ec4bb98ac634325dac0d301191e2e0d482210f152ece31e831112352ec6151866097530c240a241438ac634020a0c143028228043384a338a5605123c5ca33031d1b065d48192835f06bc360878a975b07540bb4ba99ba61f425cbc4e31c9d151e1ee854706d52b661c887390e5a0dac2a587d093d7088c20989ea8117034c0454aad87222b62553c19f03460a7c0eb4a29835a3a0a4d4c39306d5) (ReplayFast.packedGroup 6 0x1caa821c4b714ce0c64134463b84da1d3431d438d87a63d241c6504184d2068e0d1826c9cf7105473d4a139426018423a84170e4123fe1c88d928c5f156c2aa85530c5e23fa72dc63d0c720c2c72d41a38342068c4f38ff6a07f0184748503d88c2117c81dc48d207311b42a650378bce00ec4c74f259e4a09a2177c08d05de023a700c6651c0140d61488e9ca0670f74793503188e2005c2b48648a05f0a1c468502d9dea0a44136874d1b1117f61c885fd1d5940ae20b83d6892f0e2c24b838886af15a4238835906ae39c2780c4491e0140a6135826905620a1472250278aee1bb2812c3f90b91408e04a85c91d0204b2810c44f0b89375602a8dd4a03b0a2c1064fb5866e083434cc1c302f51a5614981b1066d141e192828d03a90646810831512a2407428385530aee06440bc869520463fda283d01d062a25447da86991cb61a5429c82910a0e24e474286609f6b407418a90211f6a408e12b86631d45408618a8951203a09ac13c833704a609b40cb856702f60014376501f94b20cda80ec31512a2084a7dac2bb059a0cdc11b895185123ed20dfc5ab12a22412052c1bf014924162d58904917316ac45c424980c2092280dc001203315d4248901788c2117480ac38d14c2147427b89f50a99404e2488efe897b12f425c85450a7e0d7c2044943866e154c109894302fd0fde17083f69fd31474221854c9d1312ec32e4a738abe004c7448a79086a286c25684ff0a463fa42a64941873e15c42af849107160e14000894114e611824e5c561139639627bec33b1ef93c96182817f02fa0a7c4554e7d896e3c9243ac56f1cf902962b9860f003e0ce41da80130dba013422788eb014a01dc43a50118456066a71dcfb1097238ec7d3500f859a26ce13589b304d90b9626f83f307d20fbc03284690a9a0b942938a4885cb047c08c82e512f13c060588f00950f2a2c36a851d07f2005c5048565150e1b0c25a889b0a990d162f3864306893f260fd8fc88b7b08842de500d882216ac1f183c893670a740b58185136600d2752c2671cc125d62aa81f103de05fc4ba82531fed11de1ca84768c230e54308894a925f0f8c497499393260e447524993932632ca805c0671d21013e027804908a60ee2395c72b02c540261f185ab1c5122b608c88ad02393896360855095e70e5c0d6816314a61632360c7371d6a0db42fec4831dba0d22285ceb51c49020e0318e2309c2142c1688083023911de20684770bf9152e39b8eb506d6152c1a3458787222bca2a3c7990d8236ec2a3432d8e22161c37f85f706591f463e8834715e70e5c5794f4b89be3d2c23050079dbe090a802cdbb14d93a367468460808f0e4402387d09e97137c0328f4aa007117426386469e973d2c22f500184d6291401a4fff80c63a74339847e8b070c5c7ae443d84c20a7c19b41af887a00c42c181ae9ffb0b4c18282689ff70b14338831104d9399e0038001012522de190832b047521d612a80e6905f147421443698b820da42e2427386c209cc1ac449d895e153218ec30511550c6e173833682a7054c7424125824a0c6c18e80ff893a03fa3fdc2ab066d19e616f867889eb053427a87fb0dc51676130859c8687128c1a18e66905b194c2a6459d8b3a251a40fc81f10ea20bc07e882c90eb03cc07a88b6903f21e440f80f710e93fe624784609fef0b8418383369f1f0f8c2d443318032009c2bc819f0662271c7c7830d1c791886390856514c618845044ff588d215321bac375088a0f0271cc40d044238e27f9c18b1b423f227a9c4711ea53fc62248fa29fdf11142a64e0188b2182a615cc1f035630aa56ec1a915b60e4456e4ad783522ada556cad7155a2b52266c4b51c010f6626683d89fdb0a9c080437f8a3a0dfa49bc579126e298428e854c94e7147427b8469084215343108a728a1307ec0b242f38a42149c23041ff859609b20f5c1ff044e07aa0dec1b9037a0cda096c50905e604b27f5c52509353fa62218fe7875a0d72516c45d145a1182753cea704d13f9623886489fc70cfc72b4edb80420cec00787fd03923b6c1d546ab8abe0d741fe86aa87570eac010804c8c93192422e4e319c62061a78dc26d04d23c6c462c2e1066d045608a845c82a7054c4624f5582a63d524fcc15313f119260a986489c7b054c71e458582a6161249fc153127d3e860a98fa09ea3054c7a84f4b82a63d2a7a0c1531e811da60a987689ea7054c7a9477582a61dd2339c1530ce53d260a98f4887ef054c1fb4faf82a63eba4e5c15313953c7e0a98f1e8a6b054c29a44cf82a6133a356c1530d5910860a984209d23054c74843ed82a60fb277dc1531df5365e0a98d9688eb054c23a4db182a636c2106c1530419287e0a98a1e8187054c06149bd82a626f2109c153042525fe0a9897e948f054c52349a582a626924c1c153130522ae0a988aa85af054c16b45a182a6168201ac15300691aae0a986aa8d4f054c35346a582a61a9215fc153057d191e0a986468c8b054c322462182a61882743c1531d0d17e60a985f88a9b054c2a6433782a60cda746c1530aa60e3428e8a6108ba3c4c7464fe1850a120c1214e7b87d239ec7efc00307ad39ee1cd83e907ae0d740038e7a8837054c20d854d0a023f7a1cec15307e21594361835900060e7c1ce839b1472298c2a684fb1fbf17042e48f8d84ba)) (q (ReplayFast.packedGroup 6 0x160c23243098a7e1514204430385520cdc1fb830b1e6618fc32f853f1e690b26337866b0a3e139c2a084f90b820b1e12e85e4824f12ec2258f42822f19ec76385630c0a0aa40368089067e0cf4174811706120cdc12e85c11eba048208bc0490cf63b1c2b18605055201b404482e9022e170412e83370616158c33d86050bd2144c09341178cf60aa4005811702da397419f80090672001419e855705d2095c79982950616067c10982671f2601343828513093e0c0a12bc4f909ce14ec204416d858a3bea024c67b1d8e158c30282a900da0ba4024825d066e0b140b641af8eaa14cc33a41278f721f243e687cb0f8e1f3c0a58519024d05b633d8f0d1cc209b2093c6a10685012633d8ec70ac61814154806d0016045c19c833d0aae1704024816d04262a5c2d2844b081213e433e830b1e65045e1748201066e0b1c335829503e5012633d85630b8218143298f0d06720cf42ab806d1d8e0aa408b81270b4a0edc0248efb081205a629b84f91b1501262b1867b0c0a170476382a900da194c08b8127001200141748325043602043728048824f01b433d85630b82181400480051d8e167c72e80810dca012a08bc5c10aae045c2d285f904b239740e68535155a1a4c335411786720cec22583ba81133b1c03682e90ac619ec30282a9024e17040d78257052a1b6408b82e90bf205a40444295862a00d208bc5630cf6181476382a900da0ba409385c1035e095c08b8339067a1b640448efb08120b3c33e41178016084c54b897906160c5c08b408980160c9418583170436022408b425786720cf433d866b1e660b2427c8efb081106be33d85630c0a3b1c154806d05d2049c1aa85c108960ffc2a285570552095c2fc85a50cbe18a474e4183852a060c0d7425785521a4418a865f0db23d1a093c67b04ba0afc19b866f0cd61a4c34884d1024e15142ef865e824f20b42f241218cf619ac79984f90a42044c273406d897e19ec036866b0eb63cca036c4bf00da002400585630cf6170c3028ec70552281c2c18a01024e0afc12b8120824f19ec793867d024e19ba25fc5630cf6181476384bf04ce19bc335851f06222a0a297c4f90a36153225fc5630cf6181403684bf0a270cfc19d8499096229c43138f32897712ec1dc44bf80da158c33d85c31d8e18140e98e9d04da0b144fc86e51f561784130826308c9127e3e087c303061eea232c33b067200140048049077a207c232888f0f6d119619d846486070cec19c8005001201241de881f06061edc232c9930f690c0e19d8339077a223c019851315ba2b8a16ec2250f7d026e7998a5d0d26231204cc2dd0136225404c89168137026c04e888085bb200c40787f4813f1d4c3ed87d5013e1f5a07bc5310a5e03f407b881680db158c0368558824f158c793867b0b861134302851f0a9a194c3268ee90bc901b62b1867b0b8618142c7806d0cde19ac312869680db3b1c15885630cf618142e1858f00da120c793844d20a613e433388e508ba099c16782cd058a1b9418184831f1a117426185630cf6181476382a905ba153432f84d913ae15d409342dd893e12ec16e430389f2147473242dd85ba03f407b88251046205c16d882685bb14bc16e851501ea20a441c883b107a1a7c21884f485bb221c442888b05b7144421886a109e901b679385630cf6170c22686051d8e0aa482984c309f201b4352854d0a3e136433582d90b1e197c4eb8575056205361668127986e310c62b8e3918b501b676385630cf618142e190530ab2158c33d86050c9a12c425d84bf0ca6127c79384f90b8611342f486970cd623942f2824104c2095c131814d15de0b744b888fb109a2384408886f052e00cc03682db024d0b7633a87ab0e9e11920a6c995029a265c47c88d71246212c43486a105ba0a5c181871b0dc5414e15485631e66297418582e1066e17842ac86250cbe14e46c54eed8c4a1562577c4f109de21ba34bc6971dd92b6e2768aef03522b6a828c57509220e12827d03d09ae1532826cef5052215dc0d1504b84d2118422e863b0c7e15bc53350498a36126c29f84ea9fcb3f5c339c6731d413f6e03182cb00a640040f84fab84ee09ec19b4de1801e3782540c4e11c4620841678e9d0c0619b41888a810d353e3629081449ebf13741e94f0b8d6e22722a3c3910a8d338619b820d038205da66ec2c7066d2b5e3968e1f0e4e367c56ac189157b1c0c0b149c384a60c340c682368b6f009c2bc819e876b07241da85b6917723d46d085bc90d7121c1438db483bb104c0018a0907e20e3c0ee89c289cb19ec2b4835d1e4e3e342e041398cf604e2189c0bd09ca02fa168c003016b15a47f24083867e018c04182d10db2003408f80b5062622ea41fc1a7035a30e2414c83f01fa20a242fc85f10d2187443547e580063f6a0a6c151029a1f92556c0090aae0c1478547b586720cec28987b515ba2bba3dac03100661ed2458c2631ebd198e314866304d9227e258849b1f561262289c4ed155a0e5c1c98ce089db2b5466e81ab199910de55e8ad715690d0e21b84ed06850bfe288851311a90ab625f82ad0cbd0bf644f82ff05fa22c2407c5d5101d3e3e2098f8e810b0bac0424505895e112c2478f0d0a0a153224ac53b0a8a1252802d0050e811aae00b86aaa08f1064012839b070d0fa61f4854c9d8f158c76350458352) (q (ReplayFast.packedGroup 6 0x121c68340498d4a1182019c4db0a9900c603680310ac63b1c174867b0c0a0aa412e8337009215642c785e50a8a0c5432f40318ac619ec30280891e1a194c7be804d02da126c33d8ec70ac6181415480891e1a01242ac85731d4a17040b48653009a05b42a6866f085e19ac38e82f700da0ba408b829501ce1b842ca8f7d024a03f42be86e5018217a40288029019e00c40a7829701ee026c0a8809d022202640d78033102603d44cf409b8d420b7c37187ad0f621e143c9809b048a092c3fb4031813e00c409f40cf810a043c0974031819e092c01887ad024e19e440d413f82a2213c2e98836819f083c3ef84a10fb900c635e8785019e026c0188840824314944b2404d811219ec786804d0242048e79985251b15048602685630cf6181404486531e1a3df47494111894e128c422409d92d626644a7880d0306249a04dc24d0bb901362b1867b0c0a3b1c154806d05d21704044865300923c340b4811703a6039c752857d0bd20274026842f0a760fac6c586670222026c090885f024e1eb43c28e7f057e09042ee887310c6187443641218cf6158c2e086050112194c7868169022e3b1c154806d05d2074c073809d0bd2048a04dc67b0ac6170430280890ca601247868169022e3b1c154806d05d2039c09080c11b1615642b98ea51efa049407e83dd03ea17a409f8123013504fe6878bc7150a117467b86d909cd026e060809b17d63584112841110b5026e060809b17ea16ac20684250fc6219c42e818310b5026e112841310b5013633d85630b82013402480891e1a05a430286530a9a136435284c3056215642b98f7d0299013633d85630b821814044865300923c340b481171d8e0aa403682e903a6039c2a6813f013a156475285950bd2026c108804d0812220c53c808505590136799867b0ac6170430280890ca601247868169022e3b1c154806d05d2074c073809d0ab23a942ca81250bd22e5c7a0812f0006001c02682ad8e0a048c07b413f8dc2148479940e7889e096c532808101ce153419b8a79081204fc00e891c813b3b1c2b1867b0c0a0aa403681d301123c3402485591d4a16542e0865302d2045c09280fd013a05420d7c24d055a17743c48719035d05464b3894d123e202c0c1898c813b02242b1867b0c0a01242ac85950b82194c7868169022e049407e857d02a225cc409899f133224cc25184310062092c04e83990a1e033a0a8c67b0ac618140448f0d009215642ca85c10ca605a408b812501fa15f40a882ad8ba61fe20a8c24d02a21e2438c8433035f174c493892d121a1284018839882db19bc28f866a82a310cc2ee41258ac6165c2ac411788863fa47438f3281fb158c33d86050112194c78680fd1efa3fac7498f3281fb022402485630cf6181407e85950ab103f62b1867b0c0a03f4372812481fb19ec76385630c0a0aa42e0806d0bd204840b6842f089e03f414a8151035e233443c88c311ae238428b8116835f06bc288851510ed06be0d782c911a6239c2e988ae835f229c46585d311b105460a581510fcd03f60b6842f05b602242b181210cf63b1c30282a91e1a3a942e0806d0bd219ac0e9811105fa0ab417f80fd06aa1a841a1861d10ae22cc0d788b486870d0c46d42ad919a238c2e788dc822f128c08b416d8112158c09082ad05b619ec2e08f0d02d23b1c30282a90ca601b42a6851f0cd605b4204435591da187445e42ad8cf63b1c2b1860501123c3475282ac85b702242b181210cf6170478681691d8e18141548ea500da3ccc52e8d8b061614ec77d8409055b29e4382881e8243022433d85630b820124370845d0241074e1838034824b02242b1867b0c0a194c78685c100923b1c1f583f50a9a136479986e11d4a207a07fc2591cdd03d60a78511022e21c449984f1013a049204cc09912da03d4448409981321fa407a88008133093414b802d10fa110407f40899d8e158c33d860505520264044865f0a72259433d85630b8201b476381d30c0a02245e482a901320a5432f85390a7e0ba433782ad07f205ac774821a855b11742738ea51d39083e3ef87d30fb61f6416d87e081333b1c2b1867b0c0a01b40448bc90cd63ccc7a78355055a0264192820f04b2096c028845d04ce3e3440f8c2918c606b455d43558cf60d52088c111025d026633d866b1d8e01b417485630c0a0aa41628336811319ec2b185c11d8e01b417486050552193404c8089066e0c5634882c50cd5060e127818281fb0c541a1868d0f6614cc09388e1117a03f443d434391c623b446a88e910b21284350843309e90c5646d88a70baa232a04cc3eb07ea153426c868f1e650226036825104b6096410785630cf61814326804913ae170476385e901120d0420083fb0a9a1a3c3358f3309b63fa42978521025e030413385590dca15d418a83c10056207c07b809916fe2df418bc1a91715026604f8099052e119a18ac051103e0c0e21b883f185502262b1867b0c0a01240448eed0cd50b2625081168113158c02485590ac619ec30285c10c5602220d7c4a309e902261678088824f13bc33a41178d4213bc0d7408980da084402485630cf6181422e855904ae189479940499d8e01b417485630cf618142ab833d000a0cec19c8009067e022402481270592045c241830304ba0844107825104b2096c2e0819f009a099c12b87051e66) (ReplayFast.packedGroup 6 0x11c401847b994823f5c3dbc2ed1d491ed61a182928f67401450547b18bb617123d6c57908ba0c5423043a78ae229841d3838a8f5715dc2558491062a11723acce331fa113b656d84ed0eb206b467f479588be12ee26984ba8f270fd41f5854c8f13179c632476f8bce2fea3acc1a709d91a6634c8336874f0e9c2a647558442368c2de4753861a228a3a7c1b103660cda2e6c2890b991cee0fd8e1f125102e61a280b90151092e13e8fb31d0a09ac12586551f211ca61a5815f0e5209bc6db89688e6b05940af86f308c637ac75f845e8347001c0d1473187fa005c740471d9ce23edc1ae41cf84b21fea061c29f140a094c18689c3039e08f402f80c28e370b0419b44278b56109a38cc5e71aa11c262f38d808e0b243c21187052006117a382cecb045312d42a64035845208c401a8ff71dad1b9619782828dc70adc17481ec8b9f00842e746e1844e12be15b833686371e3c18d4315804e0c52079c51b0906190c1b183911d5a126c39a84b3095e1c24421824301e60a14449875b04d91b7e14384871f8a3ab236cce1f1c6606a455e842c8c1f183c59246bb8eb237fc1cb81ad145224d2196c397065a2bca1e3c553078e37d46fc81f508160f742e3845107110a862a98021074a0e24224805105421aea2c5c6430b161632362c19311e237fc7198ad48c1f2c5c3078b2c8813110c20446bd93da19c2350c26b04da3da414e832105051a5e26984c71fea117234ac1a9043e383a307c4e10c1d15fe21981878afe26b2077c56316520efc5958b210ab6179c34a83bf030e121c34b80ef14462c9a34bcb390722190c360865f0f2a2a6c121801f050a1462077c4871e961a5c1c8864309521b04231879508ba117c121851b113e03bc24d84b3095e210a34bcb670a4a16bc5a9465f835a0e5440a89ac877f0efc32f856516ad197e0c383bf209a008c00f8ef50cbe17a413782910ab615941de839916ba2a7450081ad08660e543778dbb0d8a0db401b8483111d0efe0c383bf0c7b007c82645f781e200da1dfc697030e3bd413783bf0ab62ce40ac8a9a894b11643a68f6a877f061c77a8a0f0bee25dc14885531cfa413401180070ac6156c1cc83bf1402129431e469788c617de0c3855b08be158c8164187830e2c6a2c5c7710ede3ad438490070691061e2c581870bee1a5c216469f856e017c2e583368d2f06a437b8dff02c609bc1358b65059e2cd22fbc58b030e10b437f87371d6a17dc2fe86958aca2c7a2fbc58b030e17dc2b28b5a8bef10b437b87591bfe1bfc75a81a90ac60e440b183490b1a17dc5b6469380ce1dd20c3c1870b15174e29887388b17156c593418796360a140d486930b16174c0c386ef0e02058a2e9c5251669162e1428269035209bc0b186ef1b3e061c7758b4c830f367c0c3876b1b760e441b585d30b151a4e142856516c209b47eb82b116963bac6d08d9c8d23155400888ea8d1b118c254467d835214c456b86798e7217f233ac1a9050e1caa336cfab0a0d197e2b1856516bd129e2b784a68ca709b44f6866c810b000c16788211782138c042811c8c5706e416d460f859e18ac02e860e8c9b0094762462f88be09ac7c0811c8c570b3c270866f13020472313c41311120b22312c0651d2118561108ff28c1f117c23085fb84da09ac45f8f828b9f1244746459f84d60a141588da48b3b08747e445978b5e16560fd89488b1f1bcc37f899c8b070f8c5e28a748a67003c28945319c66387c56a452580c62fa47ed452184de17ec75245198aa6410218dc553004e06847f08e8c860f0c1c18d445380ba0312020c04108a603aa28bc29f054a09a2196c26f0fd60cb2278c32509e106f60de860e85430a847d345159c22290a289c33d1da5144607f8268811b363c06080011752042c04644a18aa612820d0c0270342371c78d450f88260652283c98504d20a2419b44f984da19bc13582ed053a0cda27ac41f0a99116e235848b08b506ae0d588f489e3097c519440388060d6a277c5af1a9912fe1fc8092805b1fbc7e187f3005a20c204dc09b0446363225dc4c70a99129e32588750c7a0c4436f43198c0e182c25b83188947190c39d82428943009c77a81a38522068a24fc39503561dac30a4495834e1caa233c169038e070c19b4465961e07ec5d7445584a20954104431589ee27d418a44379e4a09aa219c1ad02c510c653b80308107138404144258b5637721fbc29f0d2906fe20881be87330a446c440438022010a092c1250f510d562b1862e86870c8c283431d801625d218ac027126d0bfe1618f6485fb254439842f78ada3eba16fc5ad13d5053e2b6814e81ff0a9407f42db80464042164c5ad10a107ae02c81ea857f00447c342ad8aca383214bc0191d9d0a56011896285030adc52c4155802a0552126c0111c7d092e2ae8a3481d3001c0744245853e0c72120c4f91fd1083e27d8f10835f14b477041838b5a373a0b4c2810d0628c20a8c5750ade0ef20a7c6bf080a085c54b859d0b89053611385ca827f3c2c78a412f93b216da093c97f0019049643080190d86386c374859d0b8d045e7fd8f22822312547a4410f88a6039207ec5af1a2103de11c82550d6608f207ac1d703a20a7c48940e787fe023a067c4552041027625784530a99026e5dd8221179502661c881a90b5e0d12044c1a700db07ec45d404d9a2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38d465c8221081a0e2a077c26904da0b8416983230505026604c8ca70132322412280ef065a31e465481a9195a0a146098c970b5e185c36c8caa8b170a142dd438184de41120afc285059a09ac1c0826f0c1e0f8c1a5815f0e4e07d46cf8e4903d9026612280ef050a304c04c8c83192632fc662858b194216ee822826f1d41162e649833f050a16bc16c8cc90352411479688d104de17c40fd9029105a2cf45d28a3b15a10cb6196877a813303bc1228c130c2e02641e3832d01dd10b61f18e28865b0b347b48e61061a16ec0f6409998120a1404c8c8d1922321c64785e70b5e064c2a880a90d7637ac2418ac308c2117426184631d6639343ab840b19160e3c3f14099850a0cb404c858b0b5e1ad42f38cc3196a0e4421686c10dfd162e64e8c9f193206a41c8858a8d6b1e646cf8e350d691c065cd8ac914762cd236cc5e711a10cb619685af0e02128e2f38c18865b327464f86d90352190c3b98797065a128c0108ac48e0323c452b86d88d8b06a436246d98db2327204cccbb193632c404c8cbc8da33a9418c46b5885a327230bc67b05b2158c18c833f04ce10c22e0c55b1ef9091636886b5048a03ba1e3c3c70ab10e2e0c587630df6185c4cd42459fc609141c58c9b1cae0f1e0058672871732f42f382851c6909162ad8fe3006219ec21883051e7e0aec19b85e1027217041228efb113216921c4c02507120e2a077c3c701de32dc6418c93195a1b446628cbf072209a413788668da33f8c65f40ef878e304c07786b5191a0cfc6458c89191e0e447eb8c870b5e0b64648861f0e6e364a35acfe319191a9e4d386b507ba3f6224fc03104ee3eac30085e102721b4477d8e5c81df304c3538701195231e4653833f05b2156465585e701de3f5c64b40ef867e06a465285af07061a543cc80ef1732127c40b470198261a9c42d870110be0cfc1348cb1197632f4137883890bf1c047eb855904d209b413782b110be16bc4318cb1197620e465e486390c6179c65a8cc30722219e70586c10de5218e4788da91c3e087c70581651faa2e840fd8acd147603ba42fcc9d1932327c41cc1a9072220e2380c2d900620cfc2318cb119761c04723485b98fa31fc63d833f05b21b7c64046a78d4e3f8c65346a79826216c353485d87ba0f8c7718b368a8709a4136826f0a85216e7f18e5719623f5c134826d19360ac416285af10b636bc65e485b84de00c47d584630c02178447b86d103962b2a353cfe318f919d623084830f650f1e60d8fc1078e32a463c885b19110f1e7e0833b1826302416c8675191e323464885590bce190c7eb826904da321c13785af15e640dc56184630042117c35384c30cca0f1a33ac33b05b2304c604885d0bce3f5c134826d04de0ac46f1867519392176661885b8e0219d242cc221119e36a242bc26f0929214628c8558909f15b410988530f5121364a882131ed919b672f866c90973eac135469f867212120f9c01902a500d601a81f288cf36c4160869e875700440e48a1b1db638741d580a71ead05a60b48467066e17845374845834e1e640c98d9f1bfe210e0c487031fa921062b0843e907f15ac13e8e8504d60c6418286650d0636fc169474d88c209b43a6904a907b00440a9483b8cbe25642bf48399d82294c0b141d3836a007c49881d3033506760ce81d3127120de1fd8e1a9063017c7f247d389221234244856908e21f543e9854c905b3cc43884829844a17be6fe89bb092516362f7858c8713203c1c448279e123bba412c56908e22a246f3860b0a36380427d84ea85cf09f42b58e8506320d0c1fb82e704d5208e2ae8f7c903f1a9481e481b867625ea3e7ca6d081a2732264c4c90f490ece1d987ce894b1184252845c9007103411088029033320c2f38c80902f28ec5634815897212d40254813866e06ec1494811952a104c2088d5e893b146c24e480f89121082406c1fb0ea9202e291854c90070e546dc84929003081c76b46eb874a1532071c0e30dd637a43f147fb840e04923fcc637176218fa3f0c5c90fc2171a177c01705dd1fde22384511fb91f862ad88188ed315a42388de70c8e0d62382c565055a298c3fb85c489eb15947a6444980b63d2c27a87e105de11241eb44f588d211b43b4846086b70d6c2228704882f105c27a47f785e236423fac7f5044a088c67947f5977e08845e747f3802e016c310410f81ca043c2248fdc88f714dc29c847a8fdf131c6fd47eb88da12ec2a687c908c102ce2b680b28fd313fc7fa47e788c2117426b8ff48fc700841c347e188d212ea3efc01312150ee622583b88fbb12b481c4795891212341f487dd0912105481d87948fbb39ec25d83d28fb70e8c3ecc0610976153435783d48a27005428947d78fae26ca04ec061004a0c4c04e83888faf145c15b82c11156260a1d7c013003a0ebc06d804a8fab15a45f984fb15110d7e00983a106bd100e2a687d50806157c1e04403802e11b420147d588da257a3e9c39b1ce20d6400084431b4d1f3e1d7854c8f9b0fa42368f5f1fde0d72297c45917aa3802075c31301d63b9c1928ec287df0a1c72243e987de0fa2267cfa10cdd0fd603283f500ca133c1eb43f587ea0fac29787688f9715c47f14371873a0fc473d8f4914c60f4c001837114111f2628d852307a51f1e030902a8f870fec1d780130dad1f061c786be8f77) (ReplayFast.packedGroup 6 0x179c59e45a18ae215bc2ab8701094610b22c6c80d03f60a142a18a8c8953329464c870107c607ec01884630e510f8660983e1006d128e65b85e719690f862b885ab1822303c20683e11565128665085e7193d03ce0798cac87c30e4c2e9436595a2179c5674353890e02a218dcdbb1cd505d6526817508323e8c5348854835b1b1c39b8395035a17dc4d64187830e252a16cc4a3183500de46480368543306c60b80a9183106ee011822f00be05d448387530b410586011822b1b8100de01b8c14813312846ec403782c200dc0dd833f01320a4477a874d026e0b647d241bb82c200dc15080990522283c13681370582194419b86e103762e52150c161006e02641488ef5141e09b47dc82d30c720c8c325828282c3026401b8161052241347eb874d04da1eac0118c9709060ac465286271731058604c8c091fc605843d5833f05223bd4826874d04da007c16c848313260e64333845f08c60d242548eb519662b240838cb482c33f8c04c8c09067e304c82685ab0f560b640b0429b881a29b46ed8eb2844f0a447eb4037806e30520fbc855045e017c526825f1e6e00320afc483135900de01b8c1c825f1a0c1694037806e306a083c1ad0de61dc42c6843281e7179c65540cd891a12242a68027101e08ac06e80cc806f026401b80ab9fca0b347508fd71cbe001c4f380ab033e17e40f640ab844e3f2c3408336806f0cfc16c815f0132304c01b8ca91956325c2d7833f0ab202ac65285e70f3236ec24389ad01522b1c142801f10a102ae2f3831a806f057c04c8c13006e0cfc16c80ab0b5e327464c8c9f0722121c254846308be117432c80f281570cfc16c81070156179c6618637196902ae19f82d901560cfc72f82d9085a183c0b08851050a0a240978efb0906118422e84c308c637e46fa875707ba264c1b2835317862e6a0b0c01f13261e6447885510d821d5c3b58e1f196632d45148ac8825f293c39b8e6b196602a465a4107993a326464f83910d82187a055cc7f103231ec2438a22806f057c04c8c130b560cfc16c85590f5a120c3bd802710a20a143d9833f0ab21eb401388510512397c2468f1305b227b405585e71986041c36382711d6a37ac46083dd07c6183c77d812f043a06344ec85c70d0219fc19b854d04560a845d18acf0822028c0d6839701da00da097c33f05b2330c72f812f17462414261867108be0aec23181bd1bfa2b3a097c5b7004e378402a84f1154d041e66180271e261eb4379870b020e16dc10e81e1056209ac338826f0d4a10cc1508ace820f1bcc72f87ad091a009c78981a514ea05840b1860f03ea09bc29a850704d6098412f85c7012a19fc3b240ab867e15643d6802710a227b4144828509060b643a8860f149e1e6448188c10f1e0f7c1f086230aa237ac47886b70f5a12340138f130a6a397c77d868b0d12041c2db812f043a171c0f0868105620cdc338822b0986241405541078d4623c435b8e1f0f5a12340138f130a6a397c77d81a502c2058c0fc81f704de0a6c283826b0372098415881070b8e36a4164867f0ba21754055880f10911ece64e80a9193d1dee63f8819190231dc2d7831b86361e620afc15f18391d461f181fb1b56077c4a2873482bf3f040af8fe3197e32f4658855b182620e42d7861f0e6e39aa0afcfc101323f8c6538cb11826395c21882b10062118c2d5840d0ea2269c42e815f19351d46556803108c6264459b89f905760a2419b8efb0bc204e21d1c54d07460e2238bc4870f651a9e20683508c6f10341c885af0ba70dac403873308c61d0c72a40998132302a2e7cf5305a21f7a22dc53f0a7213ac22d451f8d6a1244255845d08d23bbc28f87f88b170a1442b409991920262298cba70a622b4a09bce5b04d9026604c8137195d14c651d8b3e813304dc2988099198113166ff8e0a813304dc04c8355098a3022298cfe31829131665c867d198d0d56248846108ba28b4777901520a227bc29d80210785057e01884630d4d04de433813718fa057c64d858b1975057e1df8cba826f219c6098c0906aa04dc6548ca50282162c64b4141835208842068eeb1c621bfc2418deb08c2130c75941378132219c60483550ef60cfc16c8c13026e162c6598fe51fae017c142815f17423b7c6da4137982604dc0a083bf83523bac37b8dcb1bfe0ac43be8e0a828306a464c8391081a174c1b54137867e304c6618c9d196616bc20682210a62217c56681fb03f20efc51d8141047e08e45d0887f1fa604d409b8e371d660f8426184c508c21d442418717056a189a1aac09910ce3024248877b0b9e12ac3a6828506aa18dc333826b04de12548228acc90db3bac6d08e1290d3017c02c8b931f1e2cba433cc131fc63f04658855b103620e641c8c9a903716bc2ad8221081a206c383874103c2384c71b83cd056207d41ee84c30b8a3fec2f084f890c738245cf485f8442384c7f98707050a36ec73a874c8a63069c1c988450a621b0439686f31d9a17c40b1485b9eb6117a41cc3c71fad206e3bb88a4902f0c94739435788e20d5c6f383590a363dba1c0c28507011f8e14285428133232404c458b8b163f5a3e9c2871e591e5e70b8e128ee711c464c872788be117436cc4c30906109235ac7d31bcd185e64e8b391f9e37845d045bb87c62302196c45f20921172170c00f1035026604c8c1c848b)) (q (ReplayFast.packedGroup 6 0xdbc142872f0a7a09a22f6cfc70fc627fa2e8c56f1cad16e634d86710b430ac4313452f81ee07ba272c5ad1f9d131650980308943004c31044278cf60a0a1e4c3c91c85105626e846108be12b43ba800307e21f243e643e1804214ca1e4c26f1b310e2e1379028869b16b41a643838b5a2dac1a6c1fb0f2e0592180ca211212123426e84ab0d92045c7d085b9082a3d7a16cc1fb069909760448c1483db101427241419596188c5cf4089983a304c01b81470112097408a8141059a3f947eb8ea1053a07b42bb8631191219ac168820185da0a0a0f6cfd71d420a741668e6105da0b6472f8197066e08040f642d9884e32220a0c1410aee15d464583910b5610344978e63166105060a0857b059a3f5c7508e5f032e0a240f686e304020cda0a0c5790b560b347f28fd700b23984598842d0cf60d9208ac25d182600dc0a380891d4209bc7eb8285208a31fc7f28fd71d42017c08a8c7b10d231e41688a4106420cac3718197047904567f28059165e017c5c980031d423f5c2ba8579190631d42d5838b08221bfc37b8deb0ece0f24806852107ba31e470a8c80811330240a380371826022408a8577182e30340a08c0a84bb051c60b4115811230240a380371826045460b825d05b230342d784770aa236cc39b8deb1b6e0c041c181fb0f3d0e0e2a985571566004c3788b7b14762c5a180c5af0aa21cdc7358cac84bb1eec60741158112051c609830104ba18dc08a43659926179c64841158722328464f84a10b56187c726840d0e6e118c08a425d993a09742d786a6860302240a38c13182e103429741e78b5e07ec1f18728811330240a38037011215dc2ba8c8b19320efc659408981123042079c4c5031d022601b85791816304c01b85ab1812051c2a9830103ce022407984a104ba154c436849303f60d942e8831f086a11a41fe881e84bb33142f38cc28113022412e838307c2325a1c1c471063d097612e84930f762b1a12ec7bb192d02266548c9d08e202d418f8017159a022459c41e7982600dc0a38c09060216ac12e85e90bce1284662822110da06a40fd8b3d07060d946f081e717490e0e2f785ed0be22bca12ecc13006e051c60483010b56154c1c1825d0942330c43681a903f617446f085a103cf40a40f3826f098b131437b425d8aa6185c0d485530cf600c423190430c0e09bc7528ebd04da0f741628f271f2e09747d54617993a0f8611083e087070e0c25083651986124e11081a709261bdc6e58dff05621df47ea43838b560e0c5628acd10da07d40fd80311e4e2a6c2358535091a13542304383870619ec018846320863b540ac4383834e327447a86f70cf600c46ff90431daa3f52180c5ab0aa6185c1c188450f32367c1808ca11dd63312180cab3063e38ec18082871d71185e2d586168707325c65481a9108a1a541c18ac7173237845994617885a21146d987991b6e367c36286171599180e0c98dff0cf600c42319043134e181c1ee826f14563c9a297c03108c620221f0c0210b5e19ec018904308d6181c752826d05620b140f0869b0e163ccc6f584c30a5e1a9475983a508160e1a0a3c0370ae60f84646803707c2051c63e8cc10ade32fc30e8c130c72179c65e82cd0ade3f5c13582851cc209bc301849514f22b2a31cc5ab059a1e646cf826d050a19cc704805f173d18762b78cbf0ae232c41668c130c3a179c2188cbc8c3b16ac3cc8d9f04da329c344828510c50f861f08c1c88cf103431c403580be119c01a826a87c300dc0a3856f07c2109c2b8856f196e304c656840d1fca186402c8727167a118c4c843e1806e051c2b7842707c1186e6f386d915110f8660980370ade15c40a383e10c36179c20682cd1fca3f5c75080591cc21c9c23186031956264459d461b982600dc2b781470ae20f8430cc5ab0d4d0f861f08ca5084f3f9475082d10f710f861f084a3059a3f5c33d8e6087c316ac7f28059085a2cd21c5cfe51fae017c1428e091725091639b8deb1ced051e0a380370ae6323401b856f028e32fc60981470b56091464d8c13081a08841c583e0848b00dc30d8147982600dc0a3856f183615cc1228c0a87c308842068e350aa2109c39b861d14d909162b9856f0ae2091460886190b561034110872708e21a9c1f0880d13c21f042e846198b5615c42b7877309421a9a122c5ab18ea31dc63d840d0442320c143818b0ec61bfc2418deb1bbd051e6098037028e33042b78ccb0ae632542b886190b561a9c651822107c2091230cc5711971051e01b81470c32329c2b9868b191a15bc65f861b10d62e7a345c573191a304c2b78cbf0c3610342d58689193608841c5c3e107151a262068557108a0ccc565862394762cda30dc571196118660a38c7c87c3186c30c87ce828f304c01b857107c208fc0a386228ca3179c28a4147828e15cc11c87271c762dec605840d044a21fc07688328c4715cc11c85ab0ae215bc6458cb719322e6c814821f050e295c2088901094619ec75245a1974a179c5d144a98eb223c21f0c0370ae215bc2b9855718260f8451d8623095232246568c9716660a1c40644a98aae15c42d58097005616842548a3b081a1a9c58b86399322118c393462398f2320c63d8b2f0bef0f8c38b45a18aae28ec01580970b5615bc2b985a1081a1a9c25085d107c607ec4c887350d3a17c464845d19676) (ReplayFast.packedGroup 6 0x406c2b881530b110eae19d802100220eac00642e7836e0b9a358c4690fd5023602a808c8c6f14dc3584227802e18da0f6c01703d902ae11380aa86af15a41ab473f853e204a224c017089113d61f884f48e5311c43ea470587e21c1227ccffb09f113c612984f088ab0cac22a46f18a6e1bc220ac5650829030e0c680c2821f1fcc087472588d240ea38fc5790341141e72f85068c7718ec230437f8a360dfa0abc69102ad1c5e2b78fe28e030fc47e641a38aee068a37cc33f00190c562bc831488b30cfc725411188b2044218ec005063913f627e88e480e7056c039441b888a106a0eec56503b91bde37090170213122408442518596018c0ff87531ed108ee1498dc881eb03d445b823b04a23c0a07ac5b701ea0cac12c8f02837b06f435786f10b8d06f63928efb043609440de46f189f63e8422f43c38786150437b85b701ea096419586f08def0f0c2a088b704760944378c68514f51b8e2f38cea8b9b0a3401385790dc609ac7cf85c71c7a17e42db44518f5a122401385791b4e0e9682784cb207903fe14680270af20f0c2a0844b08a21b8c1358f9f14f638f407f85b684ab15e40139041051a0a243d688bf091a12241d2854d0996117c281811b115a0ae450f8003037a09542e646e385120ae450f86850b8e0964128819e8dc3132c3d246b189961ac445646d980ae14dc09584cb11591b1e6f78e36814f205405383868d4f10646d34637880a18da022cb511a46011457346a385f60972345cb0314762dca2f8c05d0ca1162e6d981931b6e37fc2ca43a387ba17c2039c68b1ffe1a2c17d8072821315c424683a280e70424345805d00e619442c545838b5e160a24fc3dd093d188e6ea833680e701cc345858b8b162aea310c40d04421d8a27fc4ff08f101ce311868b021201cc084868b1d3a0a14410826f0e5606943518b2480e7017462782cf07c6310c0fd86210b2e130c365807302391a8e069800f1d3a208414e869d803a0862311c08518b5165e38586f30b2d09162d7840d048a188a34ac5ab08ce1a9a31cc61d0e6e3ad431c89528c3b069c30e46698f12319a090c669024219ba345c08504b91a260f38e510c41194e11083c88ca30ce471046218b5e3d1439f87471bfe1adc2ca45d99572008461f4581954a29cc5c24383943a047a17ccf2702720f742ed871e80e30f8c03841098b020424042825d10423a7417d826f050a0be48228bf885f3021412e88211d3a0a1413782fb1ffe411469d82f91aca3ffc69d882104de0e0c02b82e10b162bf22c0c109010a097417d8e9d050a208413790451ad9020e0418ed0893f375c71b443f8bb629aa084c109087e021412e8e9d050a0bec16788211ffe3ac424f858117f62f44110881b031615bc6cf876117f91606042825d021210fc2e082fb17c910fe042825d1d3a0a1421f82f906c60bec16788211ffe060411c823f093e160217cc40f043e1d8c07d82f88b03156c2078d3d044a16043df8620893f19ec24f84851cc110fe042825d1d3a208417d8fff087d127e24f867b062219aa21fc55b0b82060411c823f0bb210fc697821f08221efa2ecc2851d4a19ec2d58d2f1ad219446b34109810a097408482fb9da2138454088211d3a0b3c329829d0d020a0a084c08517de1a242be808504ba3ffc74e82851a6a087c52186ff0df609c46db8791082616b4164889d14d602842ec82fb03f204247b382b48d1302142e08d5c8ce7104437c46438c86197a31cc4831dba3b3230fc3930ba710342d585d28b0316ac2c087608c2f179c42241e18b5e07822c4c4910956404c22e8545105e27ba2c0c225081e36ec6cf87770eda1604704453d8aca0d621f7c55f06b1063e10f81a9031d0c062f38d3e831f40a40c7826f1c810bbe1428e08828315d446440b7850a09bc3954085810a40fc04280b71d2201945c980851d22019405b814118f602dc0428e911e7a13742308483083d050605b80851d223cf403284dd030212ac64185ad050e39147fd82b11ed1045e26e8461091a12ac22f8301022e0df47d083eb1ebd02160a080b7010a31f20a0c0b70d1231f205bc0b7010a02dc81f80b70282329c8078c9b07de0bbc59b43ef80da069c1598aca828302dc0308097067a403c64d858d166e1624658861f028102de1f78e0307de02dc3448b9e816f02dc34487f3194d02de344853d0c2e32c402d85ad016e17b465d81f50c71185e2d6821f07c240a430b8aca8a7b1a2434543ef8d121a741f786950a7a1634584453d8a7a2c5a1f7c69507de2e6c58481fb06021e2c2b88ba087df13740c08673166a12ac7fd8f69167a16b415883ee8d3b1a2c8058c0c8d2b2cdc3398b9e8d17403c64d44e3810a1a2205bcad91c663baa042c4e3172e018419e8085059e02dc745458b9042162c74e441f88261e9c20f4689972e019427182cf0d1214a433846899d3a0b3c4ae811e8ce707ec2d685ec8a970e2c721452f89063ab2272c3930a95107e38586ff09c90fb61108e3513ee268a1ecc05b07b20f5c72784d907d90f6602d841f082e0fb41ec4081810214ba31cc55b15160fe436a85c509b2177c21542ef80b60fcc0b38a910a9202b417746379df6023a311c70b0dfe08846ce89f70315188621f8d3e8c3f069c1c9854b0c3b1bcc37f88428c2f09bc72145f1871e1b5a29ec909082608940fd84830ec6))) (q (q (ReplayFast.packedGroup 6 0x15c480b81090a821bc4143849518e209bc31f80cd1ffa09aa0acc9f71b59050e0de8c2f015e06f407f8143092631ba0a1c0f5037a2b0207fc1bd189503f62d6842c815f1f2c05740cd8aba11bc13d860a815f06f461783a9028603d43518249015e03fc044876101fa23c40c98e1f156e0b84066815885c307ec3a8894b1a1505665a386bb1689033607e87610aa237ac75a80f1004a1a8416182b904760cbc11b80cd08c21174261875b08c6114c6fe840b1d66342a066c0fd0ec2154475a80cd0996117c2318dfd187103fe3518249015e03d407880251816017476286e1003603fc37080cd05c103fe078802508c211741bf846b0a9a108406b80bd1ec61d6c7b440cd81e201740128489091a203c2a680d7017e02f47b18f69046e044c197845f0526118c134826f02b23462057c0f1004a15e4820828d05121eb4246848901ea03340448ec501fe1fc41c484190d5e132c22f801b0a063bec35480af0129033604480f1004a15e4820828d05121eb437080cd0a87287c42542498d46314a0f3c025045613c42db414381ea03c40a1903f19f2027607880251e3a10742bc87ad1e96276c2a0809c82871a8c62540f58b8203d412483a90286022417d8c2e82870ea40788de100e60fd459681fb0286079c1f184630e6a117c13784c304d60ac451743f580e6312a124c0f501e237840de8d2b19be355c5b08287114106f608b86a282871f4c6bb40f58b8203c407a8061049103d60de80f519e6334467d8d1101e237845a185ad03f6162c2f38d0d17720fd207ac1bd0c0603d461886a319a616bc1f181e703f61d4423187350ec21174137856309123a9a07accef199a16bc68181fb0b16179c2a18d01028603d2301c0f1037a378458d43f58cf6180c3688542837b03c401285790f5a410470289dd07ea1234144828d0a8206f235ac0151d050ea67a583a8849303c4012841d07b60922356cff101751a9e07880250ae217641cf8a250e4a0fbc2008388874f03c401283a70ae210743bc8e79091a1f6a34bc5af1af51a1e0e08e2a87eb03c401283f4875303c40128061083a092612483d709a60c4c22784bb09120e1c1d486d501d519862d784ec8c7f03c401286f687eb0fd480b45d9804a1a9a1fac48d091203c4375838887a316ac27640f187a2307408b80f087a303c452483f501e30f4407885898d7a304a28ac9510d5913b62d68d3889571ba47cb44a78ad21ad42388de70e52122424683770eca1532248ce7b0f2a1a5c23044578af223221fac48907e90f460788c60877f179c6bc437d9a422b944168d3686e71abc2a643559d12168a198c579004e4104198828d0e9d0bbe177826c864f15047838372857f159c15f42ef917e046a07cc461104e1172078c0f101f209c635e8b7a81eb19ec36840f181e20f1417780f907a203d40788567064e006405a8a1104e10c9e2b3818102b60c9c0a98e8504fa09ac15883050526145c1518f6d0c1207d410384631efa0d5475a8b831e5e37f45c543558e16077c5c043278302087c5bd8b8f14ae09445c042718c9210dc231826f171a2e3c81b8b8a843f1dc460341bf8dfe1c2c0c140f98b5603e42ba849101ea104411284ab098606fc1e640f98b56087c35e8c1b01ea03c410f833b0dda0a1c208822501f2382426186ff0df6118422f812104e237ac3c8848d06fa0ddc7d080a10ce6175c06383dd0bb6115a10fc0f1078a087c177d01b02a61d342c4421f81e203d410f85ab1d0a09f4135830503020a4c28b8f6d040e40a46254077867600841d084350f46003422780771de5087e07a85ab18e6087c62585251839087e143851503a3179c63841bf837e1d043438d9f05de18fa08ac2071ee63e62078c3c501ea03c417d811481e30f14193857501e2129c1aa852516fa03d45c583bf170103c61938491078a129c2c48de708ba15d41aa8e3b01ea060429282390b56406401081d1043e026c276882b01e222a210fc49108ba38ec23184ab098640641b185d9043e10443be45d9988a20a42ec4589892215d41aa845d0b121d8c2348bb30ff21984191891a8f1316bc69544a7864e12ac2ba83c51282162424884a68efb0f343a08e2d014603ec0768834864f0c9c5c847718bce3012193c32701ea1df461785ab1896063c637432790460c9c2d580f50b821df43b88cec8efb0f143b9c52501110c9e07a85c10efa16ac3b98287064d1df60c083c50ef70944044477399d6179c478875919b10c9e1938d45031e36123b8cd87031e351a193c5e7064d1dae6a285e71a8d0f461e28f0e81f32414366874101f20f421d3c53f0a7212241d346ad8d5a0b9c42640f58eda231c07a876d0af2173619d86ec87870a2414685070f6e0cda07ac76d01ea15e419d876b078a097207ac76d0af20cec37680f484ab2a5c1f282790e9d03d61e280890eda15e43e583c506761bb43d680270af2410424680f504aa1fc4214892513e6111c2e640f5804e15e43d690410a4a0a34246848901ea1fc422883c281eb10a449289f3088e03d2140c9bf05020cda1bdc2cb00c60dec1408a1c8edb30ec35e8c0a8a4309ac290826c8d7b138476882cf0d7a3a723b5c6ed05f51d961fd83588ec7118422e838509ee135c4f7854d07363bfa28fc22311710b8602b82e1156d0d5628f83548ec3346c2f38d1c8ea716bc575474d9282) (ReplayFast.packedGroup 6 0x19c0d58a6314720fc40ef84c701fe11a41d8853c8417005c2cd40f79516082c1fc837901ee02421d3c56f0b490e963908a3907371c143fb842a85c3019c190832b047a241a122c007209904be0978c2082cf0e4c712412f9852059c1e286a3048a059c614812f05c22edc60f835f86be376c20f42e1881a16b45db822305c20a44123c26d0562189c07d824685c3308c1e285ad19da143c243873313161b3c6db874307c62d041708088870f15cc7f1424582ce30a40978245070d0e261e286a2848b0cfc51d8389048a307c58c835f07c6130c33a4245871209146664389867e28ec611837f185a17dc58c43879846187c55a412188c2117c09181210a022ef21bfc02320990dbe1a5836f07ba102c1ea437d89be117c23084ad0936148c1ed437789061a321a8c3dd0b890cc67d58268864f0eb43ee412f825e30820f0c48f0fcd04be614812f011230a419383310e4e186c1bb84c308c2120c1a881e100ba015c15885fa86ef307c1afc40d1d661d046cf8e3913ee36521a8c72706c6120c08881e1056209ac522862f023a04a414141e194da1ccc6db81e10442307a08cc1110936149c08c433198520bec193861b06a23bd4507857705220cc21a8cc2d064e30a430d82fb081a16b4371835086b7123c2a64331826e0aa41414327825e309a06dcdb70e86036a18cc487050e1882182c5731cad0b8602b80da857f394c05042a380c2105c727412f98520d8c0978c088543104c53542738732199c3478e4f14be10aa0d5c3f105a21fbc0d5411780b6045a097c06509be03d409742518ac609dc32b846b0c11092636a837907f2082c3f0424387e2159400987c30d620d8211dc3f114c628e4274853f0a823b2c13941df80ce1c143fb85ea83571da4390410987220424511418380ce12820acc22111e238cc0ac818a82cf059c6134175844217bc0d584630dfe117439b852e82cf30247a58c28825f118422f811705ca18bc1ea82b90a4625dc45640f589be117c23084ad00ca11b417280f4822f0fcc00b844906b6059a084cedf0ead03fe03084170f260f5a07ac41707a903c64888b2481b7241420882231e720b22066cdb30f3236dc6cf8182813b0f8c2bc85af0139031e1f181fb150902be19d85750dd902a60fd813e814f07ec0ef409d8b0623040d2870b0b3a16da038c0f1004a4064078802500e2124404e86a7014e017c37c80190ef603343d640a780e21a9c053801901e2193460d80710d4e029c2b680190c9210dc13c833108d203c405a864d015240f43528c0b050e074471a8c0c81530e6c41b40a781e200940388549014e0bec05484a709120e942a084190bb2114435082b905861a1411d832f04361f12054c0f108ba411c23483a4814f01c42488088813b03c4012807106be0e8423684691c7610841d78725070d01c60388c1b0d7a31ca038c33b015e027407880af014e01c40c08251075203d42468489106203fa053c33b015e02740538071018e1af41d480db01520efc27688f10f3238cc3c78287025e0424241845d08c6295c1be410984863172054c0f1004a031c35e85ab01b602a424184611dfe130c266838708160f343a181d11b6502a617080f1004a0cec0578dc300e20a1c05481d10859036e05780c7014e3a14038818104fa09ac182829305463ecc35e8463050a0b84637882d1581031e03880af01b6042418c84830712304c06d80c68213045c0848c12825f35d43888af8821303c401280af014e0b8403880db0212120c2308eff098613341c3840b0b560f343a18df31831042614382a10b5e2ae46238f7f1889036e124812e814f01c407880af07560044053864d02a63cec18c84831826031e2d580da81532c9c0548b2880e303c419d80af00e20ea407a8489091a031c04e883104a203fe1bf83270a9a1bc4357897c818f1234078833b149600946e18579045e1c7c08481751ef61b4a038c33b015e01c404ec5710ac21562038c0f1015e02740848071075230d2038c0af01e2009404e81090676370c35e82e10b5601c43b0842d163501c60788025067602bc6e1809d0d7a16ac084805d05c209f474286e104d629f418282b107ee0a4c7b6832f054607d411b8fb308d6108405f80c71862077c38586cb00e22d2204ec0af057e03fc1bb809d025e0c6461a8389891a1224078802500c2107479d87d90626113c7ef409d8f5a027424184ed07110dde05780ff078a16ac1bb848318160e2605780f1004a15e48208285051a145463780a918e103fe07880af01fe302a124c0f101fe20fc1248460857f02bc15f8c0a86330ea407c412f84fa3a142b5826b06320c14097437f84fa36fa1bbc461107e03e2170cc5305031af4607424981e2009435e883102a609f474284c9000609ac1828a69101e0a4c06281f7865e08da06dc2870541029e078802500221be40a985cd0aa610dc13a8fb101b6117477f84cd014d036e0088553086e09d475d80f1004a1be424483770d721f9419b80db037b1a947fd414392a20a341404109804a15e44a89041052a287c146901e81ff3aec4a88e5f066e15e414a40f581e2009402f86f91062118422e84f70a4a28b4275838705e617cc1bf40af815e0ea43b940cd81e2009419d8579045e1c7c52681f7154e29a412c8f58815f03fc0de8143015e03d461783a70cc22b0430b80f1004a)) (q (ReplayFast.packedGroup 6 0x2dbc17c814a815703c4180406f80de35c204ecc69006e03c428787330e861b3c3978dff04ba0d8c3068499090e08fc1808821059e09bc0b28c5b081e16ac1e6895b0986310c0ed80a3026603b408f811b108e015c0988f9c806f02746b58027006e060a04ec03701e202740378d68813b00b401b80ab01e2009c08180db013a097481a88211cbe2dbc4f38411030e3bec21641879042052e0658282815702ac013904d1a7d036e013904d1ae100de01b8c688197015c410812905da3a545008a26806f00b40788c5b0602310c2d58037018e32c45b1805701b636cc2f382f91acd00de30680f1005a15e40139041013a0a14065825d118e20842bc802720820a2419d80370c2617044f240cb805a03c412e882104de10441118f15027e25546d9834f1c3e07e41ef87910146058c535814b01f604d4065890281e303c46344183a09a319a081c5790aee35a2078c4e3182900b60168c4e815316b469540a59ae2179c6b7403796de179c5b6402d806e00b431e810317fa02940548bd10306040c5f780a917a2007c20681950e6e165c078418397fa2ffc3f98b0f0b5a0ccc3b7858a820718f463481030f86097474e82cf10420a2473084330401040e05280a90026007c250841f07e21e0c50486c3071e14041d9810303ba3502081c3f109b20f4c205852906d619c439982b11b6e0b2464d40a98026007c19c8e9f03060972016c037015200b4081410f8446104c123410398d20ce42b2830513ae040c5558bef17a22fe45fe840d08ee18442f3846503da2fea081c339060a15944eb81030446104c46485650672275c1828363047e126412e8e9d104206640cb826f1222246421384870de62bfc0d68d7c82072b9c69f8d351a76104c23b83950c22179c38681f5206634f2037d03504b900b60548037005a2f443f983390aca275c5fe84651556121c0c38314805b02a401b806f0aca043c3f983f106c6350411181dd14721c841d2842b0a8a1fdc2228103055a0da42e28683043609640168aba80df0d8c27189fd00de107c33d8cbf159632f465d84870c8502a601b852506c609742b2900f071a02a211dc6971a8d05365f8865f155101be1488577067201bc428800704d209cc136403b8ea62bea01bc03700762f92078c0f1173d00ee01b845717b500de01d80371ad502a60338f77074a08ec0a682cb109500ee01b84571aa900de01b89fd0b82352201bc0a9083635242bc8d4f1a9616ac01b9035059e231c6a98d510e3200ec29040ab8af202aa20dc457083610e417c8d5c8873115c20d85ad1ace35741118411119215942bb8d690bce04fc6f9843903ea1e441ee87b10bad106e69783019ffe0972054c0a9067a0c12054c0a9118e19ec20f8d488153106c05484e3194d02a646483010fe615dc6b38d6916c6179c054441f855a1fdc20f441b89c6403c691830119310fce396867881b71b3c06d43d98b5e3512193c55f064d0dde364837712110e765548e6b155d082e19c820a871b0cf472c431593fa2fe2180c0270af239ec5088565062a0fc41ce80030dae27d418042f98ac6104411182f903ea2274542870707ba1ddc21f8ef686671f0c33d841e8603106c1c641a18ae60682041c071010634b43128c9883cf11841bb845e83430cfc6de41399af6358c47f8d76817316b46a34099804631a409c857913be219446380990b8206844648285078608ac2db81a504be27a420583d90b56112422780b903ce183c04e83010665079e63481390af2068404c83c300aa0fcc0f340b99aa602e46a7444f99d202e467344498272231c63243d99a6a35c46b78d6d0b5a02e2153c0d5041104e609c822f00be1e1c6344139827231a4011904d07e6097209cc13908a231a209ccc690892008c8268499136a04e472f846b067a0c14271847d089e08ac0cb850704da285414182a705520f6429986450f8a19943a283dd197e121c627804718c50f661de801b09820f62227c4490aa626d472f833d060a01842718023146622c4227801b07f201ec2e2444f89c6397c0308023146626d401f844e8893008c826844888d731a419e830500c213141f88a630f8e107c340866504da09ac144828288a3138c6584449a08211241e1444f8046413472f8f61146603641e14139889e008c8268e5f0cda158c018867b0656410c3038ea50c5604e416d444f804641342b9816107864102224c06109c608ac01184f1033d10ce018867b02da11d2216c0311e4e118c24f42a389b20a8a213c16503f62dac2198a9e825b04b4210c8b10129107e38082c7055906ee2d58d7280d3017c11780230a4a06ec2b9806903de241c1608a3304b60cdc14489150a22066a11dc565047501e603c8798883b1c246c141618ae605821aac3550b49106653e8336882f15a420b41b99f26086c0dc8050882f11cc1ac43698aca0da2201c39107262bda152c5ad1945075e2b382130b8904e615281d70bf20a0c130813886fb01c41be43fd87b630a40388c2487e73a741678821051239841b8c2ed084d0c561b88a63062a0e721edcc29025e0f6c041c083201e02221edc3db078a30a40448525025d00d634984d3098e03fc128803487b73394614812f0d26137c64243b187260ebe1f1870c864f005c3248469064e118426b840307fa3f9a193c48f064e1aaa1d5c4d708450ea60d583a483bf) (ReplayFast.packedGroup 6 0x13c10687fd062a09ac13c82e7066e05c406f808f01ce014218ac2b909fa0cdc06f8e68809f0a3c16f4007867e026c0388181000e2a5c0e4857b0dd9001e04d814f002a054c1458fb1000e03e4245848f0ace2a5c1f282170a6a072413c8327012a22c44294007851600540388ebb147a3384173833706fa05c406f8007099a0142003c20d002a3384173833702e2037c02780070411039e26683b88137039c35e80e71d760cfc038814f002a054c0c0831506fa026c2b38a9707ca085c37681a51d3209842e285c307ba101c1ff8be30d4a083c13682850af6062424586ff0a16117204dc0e71d760c541be814f03b200540a981810ace2a5c1f282170a2e3a6413082a70b8a170c1ee840717c6130c107826d050a026c0c586ff1bd61e6c626437d802a158421b82751f690c56073833f029e00540a98181064a28f4162826d04d60a141bb84c30ace2a5c10b86ed034a3a642c981890b8a1bfc1ee8deb0f36304a073c01501ce158421b827904ea3ed4073833f10820c52193ca7f10b50c5600a814f02a6060418a832706d10c5600a814f02a60c541b4c37700e2412407c431580aa3d8c0ec82ff05860c541368285061a0f441b4437788be3c2409a4369802a054c0a7812b01ce02ac1a743638bce356a1a7c5450ac2005403888d1034a05ec03f84230181039e2b380e68667399c740812901aa0cda18ec26d142a13f4311412b80e23ea2086c015067e370c0a9845f17c63c243578503026a407473340e7863a01540a7801502a601c421b827904ea0ccc1a7820d066e05ec06a8dd504a604ac0738be3021a0eac060435b821a03021a7c015086e09d40c081d48667005421b827504f20c740c082a703ab0c940ea8a96854f015400a820d054e0cda18ec56700e2053c00a8153030210dc13c8a97042e3a6412f833300e2060418e834e8667117c22e851b063a13ac53f8332869f03e47ad8bbd06671abc04a4331a06e2faa193c071063b00a476443159ec60b0c26b8e968603179c58342f9843e0d7c0a542e7866e083434342df858609b2164cb1105322ce20ccc01903310b1e21583d2823719c40d7811a857f19ec01882ad1e4e3bdc0b98ed9096e11e42a082c6816b006405a42b580063a42156c30909fd0aa62d78c60848f0e4412342a386560b8c5d6429f8442280a14dc78909de3482143c5511d6a1e646dd81670bfa2ba2139c2c1095d05de35a820500b2261c2b081770d6607bc134829f19c2281212cc8530bca1e042a08f9f12f9093e1438c06848f0e4c57442458886108a0edc3e30722011c6ed8df080930d6c02440ad83b6144c36a80ad13a1088e1f18e271c3108060df87371bd60a6a08ec11d0236017450041f98c3234820f6c5ab1ba1049e1038f99063a049a04ec413013907ae106817a83bb084c0bd41db8daa27444ea8a8a83a314dc29c82a28377084c34c405380c6014c165821d03e207d42fa41a3844a2c2a0ccc56d037e103439b8deb1c6e0e8c1b5418787f60eb436b418380e20c9a03bc01300ed05960da82e6829b01c424b414b877e35ea051c0a304d1045e0388116826b01c44ab413180aa2ed2078c0150b35036e1ec8d7881a301c47d64043808600da064c92b006d02860ad80a0805b056c0164099813200da04ec9a901920afa037c3db184900de1fe802d805a02840388b85005a028401b863d01b6120c14880d105f63bd42bb8a0f04da396c15482830c961904037809d029900de098802d014203c406882fb1e9600dc5f0813517ea1a2430f8b1308762aba09ac4871e1e04d45fb8467162a187c21d8ab0826b293c0c988f102ce2eac39b8dff0d6e0e742ca843b161904c601680a101e2034417d8f4b17c200dc098852517ad04c62438bf717b22eac16581ff043e119c146884b03d62c52087c289066103ee197864481e3028401680f101f600dc5fb86190c36087a081c071170903ee01686a301e300b41be80d181422dea055c1d118e5028e22e8a670c75028601b802d0156028414880db04da120c2d040a181e202ac01b802d02060bec050848308c2130c2438d7b01f6147a050c0ab006e104c1118fbf05be189c39982b10d9e36dc13580a301422274137813503f207ec15a8441049e1c54389850d0f0a03442bf85dc82070974078c0ab006e00b4038810301e2121c60d40f181e23072081c06509be11844ab848305e6168408f40f19cbe13742dc40db85221294136409d9dea15dc14882fb026e0aa4507809d0e4d01be77a81a31d2215dc03884df0c6e3fe403788ad022e3e12055c02d01560f14351825d0a4a312a055c02d0156036c35187731a71036e01b802d01b603b67a58c1c81b70bec8078377070e0e4464e40ab8156036c2928c4081b70974055c02d01563d2c65780c780e206ac1d4856507e2000c3618f4d0fee1ac2055c2fb201e105464b4037815600b41c48036815700b4041c07118b101be230845f095a18dc77a8291026e18042404037806e01bc0164037806e00b417d825d1d22091472f869b05f601c426e86c91212255c23187c907ba3ccc1a58eb50106128c527409d8c020a0a01bc02d006e01be037807118a901be7a58071197100de17d808900e21054652402d971203c401b802d013a09740dd8c67052207fc0878d40805b0274078802d00de02ac12e903510423a7469f8289018e)))) (q (q (q (ReplayFast.packedGroup 6 0x310a01cc007182900a64bb897906c1001e0038039015a010401482cb06f629147b182f3066e07f47ac8a47029101061678e2309c23b443178977008100a6014808280ff159c0404029807200a42b680190c9211b403f84df00ca0b94230835d0c8e0f5203fc0290032054c0498039012a02b4003856d0c9225dc1e8843704ea09bc236846300fe31146239037189102562b68019086e09d4324846d009e084c09283fb03c21fa2049c02901260f4404a407f8376061c161807f0fcd025601c856d0032192421b827508da02543f383fb024a07d410982c304da0a143aa4095800e00640a98039015a15b4324897708d210dc038807f0232099c02e82f910b1024e014856d003210dc13a8153007202b40278337052e213a03fc071022218bc020c05d05dd00a601c8f4b00fe01c40c080290126351461e8095007202b400386e10dce054c00182ff1d0a0a142b5883d03020a4c39f80411e7e19547b685b50b4e0e3c04d8bcf169e2b943fa809c813710341d781a313c1024e014807f00720a2c0278c471d0a20f4142816904263db40d281890dfe38cc39b8c3d048e0fcc1b5840d1a6d00a604983d1005102562bd8458808309f413582c302a6000c2b58e851eaa02b403883f70526092c7b6832f1e7e195412885b5046e04642d384610082044c05d40938126001c03f80db1ab202540a58158812b18642338b76812700e4145804f019a02cc04983d102d20252049c0b3007201fc049809a816701fc14d80b2819b01fc2a780cd01ce00a404dc039015a013c14583370ace084c343809b1aea05d457c409b81363612073c039009e0a2c0b48093007103362a7807f016700a4628407f80723d2c62583d100fe17a400380b318a602540a58467018502ce1e8856700fe00e405680070516013c19b82130d0e314c04a80b308ce35dc0ba8afa812b00e4003855109523ad46f580cd00220a647128391012903362a88deb1d6a059c71283910806088c55040958592088c5f8407f80723d2c2f48039000e0f44049807f002203343b58b1d0aa207e439b8eb502ce02541f18ae4819b0f440ac85e90bce052c6ad861f160d01fe6258561086e09d401c80ad03760b0c0038f63070617a4049805d07a201fa049c561015a01c4145804f0ade06ec19b82130022024c2f085a3074e193c1dd85410896296c2e340c38bce2de2056c27914f9024e0b781c3083101fe17c80cc807300e403f8019067e02b4049807f018602b6606807f003215b405684150402304a056c07f003215b4324815301c2328c0568c1281270b340498fd680931924234846d147a0cdc10982970b8a0fec02440e1803215b419f84f51412156414b8591128d030e00c856d086e054c19f82070dda1fec7cc8853052e164c3c040b396ea2a8c5b4880316a902b60cc807f80fe0cfc60e8fe5059a3f5c001809381261bb47cc80c31525024e2b08fe5059a3f5c1e380031526365c7cc407f981a00e403f883d00e2303c60e8093182640fc26e86c917c63c1c78486af058d024e00880070b5e2c5c0ed8093182d026e1c885d2812715841004081866e084c343407f80723074607800715660e4c03f848312a61cbc6e98349068e2c5c23183e30d92304a03fc9090ba6304a01cc071182100a61108e8504fa167a003c0390a4a053c00a81530072020400380710052039c1bb876b09be135c09584cd096601fc2b38a9707ca06940e2827901e20b9c161826d050a234477e80db04761b7c6a14081859e00ee71184e11da23c1c78484ce8053005401c8ec9000e054c0388181005202b454b81a501261dac01d8efd205e34c201dc01502a600e40c08ec900e200a4049837709ae04ac003876b152e0694056808100760a6c101823a81270f9413c8a970a2e085c03880ad002a3b24027810d063a0ccc19b84d713860ffc06a8dd508460d6a040c181002a00e476480710052001c0498561010209e421b4093850e30f2040c03900ae0df47b182ff058609b4142830d069d00e600a80810ada10dc13c8275064e026c10280590166082c446803904be0cdc1b382c104623e2a040c0150302020402d809b02ee26cc1028f7113e209d41608a4708aa08f2040c01502a6020404d8177040a016413c8fe504120c9c07c836901c2024c245848f06e503c668f8d291a4e1bf469240818102026c1028b9c8137001c606409586960d1c2318e07072629b45724081810200540a9836881030cfc038800703020a2c0408ebb147a083419b82a7005203c404a826d050a159c54b86ed034a098464b86350312171422e86ff07ba142a04ac0811d760a2c51e8337041a00540a98567152e098412f90230b86101c1078be281030a2c00a815301f2122c247808104da09ac1478279041a0cdc1938a970a6a097c04a4081851600540c0809b05820adc1028059054e0c9c10480810125026e00a8139051606040ea809a8273001c00a8561086e09e41be8a3d051e09b41608ca2800f001c03880ac81370b4c13c82a2800f00540a98071067e053c04d8a3b000e015c30986d917c6130c27084d701ce04ac26684b300fe2a5c1f28217034a07040e2803904f20cdc04782c307ba09b414281890dfe1cdc6f5879b029604e427788d080ff015c79581c90ffa09d4028820d00fe0bfa073c01502a60cfc51d86d917c6015c038828b1f62) (ReplayFast.packedGroup 6 0x1652049c007010a1634596404f809e02040398c60809f005c040804f0c721a241af833f00e62cb45c88a3b1581020600383da802f020400b800707fa01cc04a8d54802f0204003801707fa024c06380f500e62a1c814826f014903d600383fd0eb240a43bf826f07e215944e281f50b8a176c15040c7800e0ff481487ef00e6076400381ab1e963e7c07782851f8e07d438040938126001c1fe8073018d020604080f1800e0ff4061c07318b102964e281fb16c9020600b80810115024e00383fd00e62ffa045c007009e0ff2040c00707fa01cc5c8835f18c101b60368b24802f005c045804f80e631a200bc081002e024c027807318a5024e04581ab00e607646f38a892062173c0c080932092146c168856908e2001c0c08e930a8a133425882510846105c30285b31302169c17f81cd1f46094c7b48a550181024e2b4833f0af61562040c0170102024c003808501e20562049c081002e022c00380850566076407a80ef050a045c47e80a50186069c16c4081802e0cfc049804f01f228ec039808081f3013c03980f1044227ec57840f186c63562049c017000e024c04440e380e601ba061c0c316ed02961808b048127022c2f8800705f62b040558844802f005c0498095800e02147a58cae809f001c0ec804e812706ac003808501ea045c00381d901de0a14037880d162d005e00b808d80e6022e003806e810316345b04017802e314a027c12f19b5005e02785cf0102005c003806f03021a7c045830300d9022e591861b164102062b48f5308e238547388ec50896116c1e085051bcd013e02780170442001c0378b2d03f60d342de826f0e0e3734134404f8102001c0c081d9080a1b0c35f84b500aa1be404480550ca21afc2028183009e0f041ba853b01ae1cc41138211148a08dc04640818102001c14c808881031594324846908da001c04081870a9a123c3f3814681030fb4045800700de07ec436808118d5022e0038b29010331bc5608c59185e06b41ca81068097004409340398db22f8a018c0550115001e0c080070126159c0188039059a081c4008a9304da37b41868253047900c613e803103e63aac0018152806309f433d8ed900623b9446f856708620b1415d804b055a3c9c10981cf0caa0afc51b404b938e0aac17b4039824a020404985670072026c02587fd04260b14136828503ea001c086404b812a024c01c804b0296024c2b3809b07ca09e403f8a970382069410b8007058a13e413684c3050a3a9433f84e70a760292025c04b0072025400380930296159c04d8ebb00fe0c941628ffb04d609b462d8257050a3a9433f822109ce14ec2f285c503ea3fca04ac0930ace00e404d80ad00fe3fec26183251d3a0a140a58007012a2a5c10b8057034a3c5c052c1890bca1bfc2e28deb07ba1e6c0824095800e012c01c80110126159c04d80ad00fe06040a58ffb0986033462d81bf1bd603c470c8905161d00e60408039014a0f9413a8a970096024c0c08e9d1386025407185c10f69038e00380931d3a0a1416781a50302062437f8deb01c6088407c81c309f2130c0828eb3081a315a07ccc630af60ef42c387bd0dd9038e6a58d490632354a04ac0931d3a0a14003804b014a2a5c0d283e504f2085c00a8567015e025451e8189087a1bfc2e28eb507ba313c3e88c62814b038c05280070096170469a8d2316a22b9c1d88d2e81c7024c05280f9000e16b407140f98ace210400281691d7628f40dd40f19a9624145ed40a5800e310c05280070b5a2b2c60980f9015e038e3348158814b024c0718ebb0ace3abc0018e9d10420b3c1c1827502e60c3c19b80f10126038c75d8003059e0e0c09980070b5a060406680a5035e19c426186cd171103c60498e9d050a0b3c4108007009611f42b380af02a218b431a863118b63fb426086710442134426d818b0a9a1bfc2f1835101e1038e01c80931d3a0a141678821015a159c00385ad01c63a9405282210c2a26040c581f502361bfc0bd84c31bd60d0c21e83510f35038e003809302d23a740568567015e0a3c1098c5b037e05ec078843d06a1012e0498567000e006402583f1013a05a444d867f1ff6084c380404b80960202066c05d0221012e0a480931192006419c8567000e06040a785ad019a0ed404d87c30af610d418f83a100421004231847b1f6e12e4025893f1f12250c07182c500ea139c33785bf0f5209bc08c40cd800e305400c814f0ace024c75d802902d2001c0a482cf0236134426d81390b82033209cc093059e00640a785670052046c2618e9d050a001c2d680a50c2a08840fa818b10c21bfc1a1843d1bd638bc0eb40cd827203320b7c567013601fc10982bb04f21a0417a416984ea28341344149800e0524621414b8ace026c75d8a3d00fd052604981410032159c75d8a3d086e09d419b8213052e171409cc3dd000e159c62d80f1037d049604984e30071046665f8cbb206e32f2089c01503d5044675d8e9d10420b3c1c182751f350336066835d04520d8204ac0950ac2024c00380ad1d3a0a141478337038605ec0fa810d8c2a316a052cd6d014a0a7c57a4105814a295c6b840f99962200c65d40f19bd6282c62b40e78596268206dc545020903362a283ad0e3902ce19e86ec813b0d747368360813709d44b740958ac209d40e3817c8127001c6344081800e)) (q (ReplayFast.packedGroup 6 0x9bc03880c9171a09c410f81930f3236ec04980e110220daa049c767131e2e3a040c27101022dfc01b89510192040c076826904da28540e980930162087c0028167154903b6002810301022dfc0648b8d050a0a440768bdd06a62f7a076c271180600140408b7f019209c4148821f0f3236ec08183911b262e3a064c03701ce050c742408180e203240768b9b000e0ff4038808117cd03b6064800707fa03b45ee81a9016e2e64076c0c90a4a001c1fe867d17410326002802100e203245e640b7800e0ff40ff80b708fd039e00280db16fe00845c040db818e00da064c005000e0ff40108bcb0cfa2f4a063ce85052202fe1468165109902c61cc80a983220c2c3a78b94812b0b1415d874e812709c45f0408592a241341488ef5172a3d541368191033a0e62036c0050211013e0da8f28800b16ac04a808500da001402780a901260262027c08500da013c03684e3012a0014058409580da403c036808500d2001404a8f4b192902560428069000a345a042c085040e00e407380051815021604a806d0ace02142d68c428173159c4a8830501e20772042c41509ba0ad436489091ff6054c0b48f071e1212b47d082130f26172201cc951007101b6042806d000a30d41548951189600e601c89bf04e502160368005186a0aa40348c4a80db021405f806c810b01b404285ad188102164a882cd007101b60028c3480c7159c0be817f042a1d3a027c085013100e64df806315250016002803900e616ac154804f1895014e360861c809f014c6094005817200e4029806d000a013c60a4005817200e4029806d00e6001205cc5ad07ea00e2036c03900e601c475b8071007201cc0298cc080cf01b4678405180ce05ac2e5871a800b01440338005192a02e4003858f007d02e60028caf09ca32e2028c05100d102c62d68c86815316b467c405380a60012042d03f006d016600380a880a326fc10385671ee206144d28051060e06cc0bc827f04b101462b382070f3a25f2025c0670eea278c25d87d7099a12cc0284043802628fc1f486dc807f0f6c6714005800a16ac6308047000b00fc80780b1007e010c002804b000e0214103856715261a1c11e830d1fad010e166803e800b02c401f89bf0172001402c89bc800b02c40d980b9007e012c02189bf12fe081c2b38127022a07c40bc8861000a26944f390270f8a199409085ab15e902e601f80b1000602e40d98f98817300fc05889bf00b22a4c01f89bf00c708b43d0833680b30af466e4043937e02e4005805900c6032402180c70aa61fb411681e503d20cdc49082ed1de219ba063c0b900b200f60648011036a007c06d803c81731a440ab81550191012e058803f00be012c117820703dd012e01f805f0162001c01f804b010902c601f80a9106200dc7ff8c0a815301cc1fe40858b562b7a01fc5ab007e001c04a808500e616b466b409587a23adc049cf4b0549011e0768c68807f025404980c7013200dc81f80950126031c04c803701ee0184038833d01ea3be4054863d007e0f5c1ee80b10ab215cc02340b18ab6011e0588047090e02e2058c5ad1a8500fe04c803700c21dd426384d301fe12cc26680230a663d2c37c833d079e04142a985191ef6041c01f80b1033d041e01180bb031a0142082c5590ae604144588a9900a104167cb85c505e206e207bc243207e03d206dc2191432036c39e40c78ace024c4a880c701ee03d400880a502fa0a3407cc1d304d903de0638093036a03d62d68aea818f159c04a833d012625441828a21018e397c078c1b104261d3c34087c4818f024c04a856709c62544063821302f60ad460a40c79cbe024a04ac5ab012602541e88e5f014a02fe2c48098814b159c4a88213007902562d68ae4812716b467c8cf50b5633cc3128c8680d301a401b409180ba02fa040c47f070207fa036c00719aa01cc699404f80ce1c8451c84150356077c1cd402586f209241fc8a8b0daa13ec04880f701a63c02010c0250072005c027802107c201b2010c04f004a00e400b833b000e01b4010861304b901b6038822100da40a41378e43010101b61e48aaa809f009401c801700e2088459281fb009e17b40d485c117f1009600b8025007237843298080804b01b400b8039004a02540fd809313bd0256039807116e1009600b8025007201c459281fb012a024c2dd8c5a812701cc03885710f1635fa036c0170072024c036807300e235541d086be80db01cc0388d5500e229cc063806d014a2fe41c5834c818f004c19d8007056601d412e4093802e00e403880c70442024c0788aed0a962f6a078c07301e201c46bf839f0d7d03c60388073031e2ffa036c1a900d9031e00b8071189e005c01280390a92024e04981a700e201b2052c07116b629cc5b5409380e601c4580408180e22aea02dc007185d013e0fd893c802f005c0784039800e0ff200bc0170102013c049803900b501960d3884280b7001c0428c68807300e431c80651e96001c0428b7b205209bc13d89c5064e07d402d8ad3001e12fa032c06b1e9618e40038085012e0cf4298403980ca1bfc1a080c7014a137c01c40c7800e021419e81d91476031c07782850312069c56040c7800e021426f81e707262b02032c065014b001c0428c1c81270204049804e80cb3ad439b806509be118422f848308c60dba04ac70b0de6) (ReplayFast.packedGroup 6 0x17e01c8025000e0ff40398c6e804b00e400383fd03520094395826f08fe00e40398c1c804b00e400383fd00e631a401c800707fa1c0c079822500e601bc0d481631c3e0a143778dbb004a017c038857d18b20fcc62980170ca202ac560815f014501be01c800702060ff2035c57900dd01a629d8545025500e6034803900d501be073854500e203b2034c06900d71494605400f80e2003a032c4d3121e1d7202dc55b037501662b18ef680af025c050404b8016012a016c02d01e9013619a80a880671034035403190fa3eec3ff402f8dd2364422f402d804600b2014c023006d005600a8339119200a472f86bd0132006405c401590423a7414e82cf006215542b185670ab60a0c1b882eb05d2289c0b680150066171c29a83dd10423a7414e828306560c84017809908fa3ffc2718293019618cc314800b046e3fb4260838f077a01d4074807d1b1e102c026800500e63082026c09901ed00ce2ad85b1084100564108e9d053a00c42b383710ac60a0c513832b064200bc04c855b0aa600541498633128e29440194015805e00c42b38099002a208474e829d0ac60a0c1b88a2705d20c842a984e30b8e23bc184824108960a4c04c863300670e1401940418b92170c22688ee80633a741678821053a00c41b8866b062200bc04c829300820cec7de4041805e00c404c803380de01cc61b40318066001c0178031005e237c23e8ebb10423a7414e82cf0082272c72f83c31bb2398432d807f04261d3c24c867f13023fb41de817b0236130475784db0a9a065c2f180cf04c90106003802f186d00ce0198a97005e3aec0038e9d07ee397c61b4033800e00bc018d035186d005601788211d3a0a741678a5d0ce219bc7fd847d0cfe1a04141856700fe00c43738057002a2a5c08f81bb087a14b40eb85350066198c31980af1fda00ee1de84c0806720843c68e9c80630b3c08e402f859e2a0401d402980520bec75d814f008100a64108e9d053a0b3c464856500b619ec340808d00ca19fc7ff84e3050600640a78059005203341fd85bf023608e4417803302f60b5c25e802f0ae201dc1a183f6805f2dfc00c814f0aca15ec01883b50b32070c0dd8ae113620c3c026809f100a00bc4b0408d800e0a0a032c141011a0b3c74e88c90c6219c4261814106721744340867b10420a742718c351a0e344c20688970e8236ec1b5839515c2052c141405b9d4a18c43354059813a0d8427b8df6802f15a423880710f76005c0d585cf1512117405a84c3090601bc4fe808300b220ec6374059884a2bea00bc0170f7630ea00bc071000e038c0388c59002e06ac30d85cf15f5005e02d8105034e11c422e848300ca1ce41b6838f07de0f740d580650e8e11c422f84c300e2005c04980591a7104160d3856908e200146f384831076024c6a140658b9e016c03281ab0c362bea032ce331c3e0192019c89b0065008626b813d1d2d00160028020820700143624017800a005a03cc00500f1029e00280a681ff001442240f9800a40da07ac0050e75037e002834481a7001447840a9800a064a047c0051b6501ae00285d680b300141e54045800a059a005c00b147500c620984111a09003e1ed8cce8017002c19f8c148017002c19f80a9186d002e00280210016149419d833d001e00c420884131a5900c6002802106760cf4782400f800a1494010800b00b22f6400580df06760cf411f82dc8017037c004833b00160cf400780d31bca02ec29580f5000a00c4197800901be002c06980bb027637942058525067e02a419c833b001e01ac015826b0d3a17e40e5808f07ba011407c8021188503e667e8d070722344a022c525067e0ce419d833d000a03dc01080451a5e16a469d40f799fa34243638cf48063002406f800b01a602ec09d800f01ee09ac522833702520ba401840f78012037c00580d301763794295833b067a003c07ac10b048a04c206fc525067e02a407a81f701ea149419f80a9001e037c11a8337057204a4800803081bf0024007825301be086207ac30d05bd02a62aa8557049a0262028c27904fa01441cc80a904d9013e4a88011003e06d40278279043203e4078c951051a16144dc8336809f159c02740ed938226ac0a640e79e32009c2bc89db085214e440589c0817f02fc74240c9804a2e22058c0050aa102260028ea8810b00143cc4081800a151a012c0810e2e0092028c1b7010900960028025010202c40258b7f04e2087c03887991b76367c5f68c07049e062c24381950baa1c8a025c9cf006d0096040855d01ce0324058808913661f5c170802500960edc2ef83eb0b4e171432a81e300a102260738525016220f404440b181da02c45bf40ed8102272c01b40e1851a084a05bca171d1e1972058c00504e202c410f800707fa21141388ab0816301c4073800707fa09c45f68ab1034e18e45f080939bce06ac241809304de1cac0b182850dde07fc6dd898906ad024e23f882504d502060408b7f000e0ff418b808116fe024c05b8b7a812700140408b7f004209c45ec408184e200dc17e80810aee0a4409b4081806e020400c856d086e09bc324846301922e340388093000a0cc45f34093800a00dc04080190ada10dc324846304de01c40648b8d04e2087c0c980b101260e3c70d8a0907ba2fc440889548163001401b8081003215b421b864908c6))) (q (q (ReplayFast.packedGroup 6 0x1cc012812f000200ac00f80a901a637fc35b802101062d62010c0870a1225140534005803e021c00080051865006e000802d010e0014015802100de0cfc0208037003626da017c00f007228b2010c001005601d2009c32306520b4c5224001808a00fc016802b00e6003c00084630026010403b803d04de306401080f918dd00866368abf08ee317a009c03f008a00b401580130512008412e802994fa019a010c02b04ba00fc015802d008a004c14482830002003c16a826704de00dc0398025025e11b42348463003e021c02e80210c5e1534261842f008e012c54780a90ece17fc27983e70e961ebc33b40138052003c0128269142a09b4077904100ce0b0c07d802e800301c401f80450aca00b4015808700e6003c012864908ba117c000801900261964024875f09864124265849d025e0d641ee804d00ce0cbc28b8289055e086c0179040809b29f4137804680972a3c5944047951e023c3a1879b16d1011601f89cb006e05842b9802920820a241468337005601141378a7d04b9011601f89cb0ae600a48208289005a02dc0398025025e003c2b2802b010e2a3c2b9804d034a168c0cf85db043a01e42068b68807f021c002876c805b00ac0438005005a053c03788f3006d00b600f802b01063132015c00f008d007e039806d0056015c04685730ab601cc0078045010a36ec00f804b15f639ac583401f810a36ec039800f003e2de47358b68803f034c0398045010e003c03880fd005a2bec00f803e811b021c002806f810630d202bc55b010e001419f8f4b0ab215cc605402b80563d2c0078cc68057003c6bb8087000a003c61d900900e60cfc03783db00ae0114042831b005501be1a08b2700de095201ec567003f029401e81b5003e08cc7ba4087801e009462540838c3201ca03fc56307f240940d0812d0b8901be02d807480d3016c03482b900de01fc115810f00a501fe02a80710176031406b83ab01a101a602d805500a201c41358a450042212c77d80d502c208ac6c78423103a01a203dc029006e003c0128269142a09b413b805305a6205c0cd407784d6003c0128269051a0b4c1718051017e1ea403ac00f06d100be007802f0dca1f12039c00f0105019e02080370052017402d805100e20cdc029806704d601bc22980bb01a2096c06c84d700be00a40cf8553019e108a037c2f30eb604d2033c041006e00a4033816100ba014400782670c5e0084265806f033e154c039809104b6098c2e28853002e3e52039c00f00e220742118049088612ac22e406f808200dc014806700a2099c010805b004a01c472e843d04be02442118069801e01c4024844308ba1ba42e3406780ba0144136862b05b6097c02f80910eb60342020c04100b70b0c4e44041801e031c056856712a20144109874f02f22184017804106ed0166109874f02f5014682682911dea0144014403180060004062400f801e00c420a801504b9012629d8f20806300c4007801902d23aec2b2864908d2061c0de805a806301240078031119201c42bd4049801e00640b48ebb0aca0122018c00f0032232419f8058801f0054038833f001e1bb41408ebb00ce01cc81389cb017e254472f8255024201641de8213066e137426a806f00060004107826d00d200d40cb842301d603240728993006101ce0078007002a302a037c56700823a8c1308a9680cf003c00a8ebb064e05bc72f80071815016672f80b8801f01bc02c800f004a01c4097800500cd003e0378059001d01be037805900ee01d40398059002a01c419f85d104ba137448486c91ff2120c24584630f260f4c2058c8b02ba323a03bc073002a0094643825d03f640fc26e890904e2048c1b2813e80eb01640398015191101be1fe801500b201cc12e8e031661016601b837f006e0e1c037855300ea016481f88b104b603542e286af1f29016600a8e5f006e01d41158035207e00a40388a3300aa0304068870f0a3a108c22384090a8a0164095407580de00dc81f8029070e00540128071067e19b41e18a1504da048426a820f0f8a086c02a8087001a3e5c03d881d062501be0148037067e2144037822b078501be19f802910a21d2472f8015006e40fc038819f0786097c0378145018201a4211406f85e6243c06040658e9e044a02fc6ad0189014e1158233066d010e0118dc2807301c482480d0806b0bcc0a2402b8d163002012c0250072001c1fe8073005631bc38b8c72805700d4029802b0072001c1fe80731582314c630803900e601c462c80431722002c34a8b2c808700e4038886b18b100d60218039000e0ff4039805f18e201c462c803910d600d45c8405f8086017c34984df1832137c19f84851835017e34984df004a305a021c039000e0ff40218071018600e2021c05f008600e400383fd00e61864630405f8072001c1fe8073008d010e2f48039004a001c1fe8073008602aa029c0390056001c1fe807100e63164629839300a600e2015c039000e0ff400b802b0026017c03980ab000601ba02fc039004a001c1fe807300871c5c637402b802e00e419f800707fa017c03a802b1b8a1b741ee80430e2e01da021c065008501de03980ab011e1d0c03b858103da2e1a03bc67318c101d602f80170072001c1fe807300ea1c5c0554075807201cc07f8ac080df02146cf80a91bfe00e4039899d1581) (ReplayFast.packedGroup 4 0xc60008c62805f0514519853b1f4500b6015830f12a2154c14a8337000202b460a402b800200a40048951009e00ac2a9829504d6287c60a402b804605e40bf818d0006017a014c95101c100260048042804b0004627401f92a2018c13c801e8043031c02889510ace06dc74d857313a60d541468f51042609e40bc401f8ace016200ec3fd0002001c61b401b80022aea00bc00f00c2139400840098aae15540048017051a410200bc9511e3e09e403240118002004c55d8001186e000404c85670022026c00e81b51276086402980f10335004e000808a801f000462b400d800230da005c001018e0262002c65b00750006000803f00a202fc015825d007e000402d8005065e043a002c02b000a00fc000806704f600a2002c0050002003c012803f01b6002c02880bf1e96004c03f807b051a3bea002c073003600fc0288001017e003c06d800b067e008c02a800d002e021c0388005005e0cb403d8463051a00d4018821d0456212c1588d9b0e163ad46268ecd15f5006e01f8051000202fc007802501b6002c19f802300aa00340438073078a0014009802f00f60a3401a8efb006202f410e822b00a601f442586830562366c2e387070bb61ddc0194005807e014400080db004601a2000c00100a200fa000c00f0156006c0168005007a)) (q (ReplayFast.packedGroup 3 0x401180511d0a2854136841d00a602540cd4005803a0ff4012800312a200142bc82951e35001600e83fd004a000c01189d3001200040078011072602a46e98b25135e318c62d80610101000e014827d000200ac014800912a2008c027847d00a20a3413c810100a61d3c19b819f0b6e3de40028017083a0054752801f0cfe000c51986f501ba075c2a681d11f29005e0008011001e0e4c592808901620f8c00b8c5a805700a44a880231d3609e4029402992a2008c01481b71d361b6c1198212805300a400489510046013c015830f005a05e40bf81a503620634001802f00a2150c00d803100020e5c63280df18cd) (q (ReplayFast.packedGroup 2 0xc00080988007056c00183fd0002001c61b80010132001400c80010132305416f801e800b000404c8019051a007a001c3fd003a00940018001001e013c028800500360e4c05887371b26319a002c00100160144334400387fa00740018027009e0144010806b0af202ca001c02507fa00744a88003000a) (ReplayFast.packedGroup 0 0x13001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29782 : (runProg 6 (evenMask 217) (s29782,get4 s29782 0) p29782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h11 h50 h51 h55 h61 h74 h75 h89 h117 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u11 (R u9 (R u1 Z408 1) 9) 11)
  have u13 := (R u11 (R u9 (R u1 Z417 1) 9) 11)
  have u25 := (R u11 (R u9 (R u1 Z420 1) 9) 11)
  have u41 := (R u11 (R u9 (R u1 Z421 1) 9) 11)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s29782 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4862,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u118 Z1125 118),(R (R Z6182 u10 10) u74 74),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1967 118),Z7161,(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z2988⟩,⟨⟨Z289,Z5228,Z289,Z289⟩,⟨Z1351,Z6620,Z1351,Z1351⟩,⟨(R Z2188 u74 74),(R Z7408 u13 13),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u118 Z3193 118)⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5524,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1580 32),(R (R Z6868 u41 41) u61 61),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),Z7594,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3506⟩,⟨⟨Z936,Z5815,Z936,Z936⟩,⟨Z1810,(R (R Z7041 u10 10) u74 74),Z1810,Z1810⟩,⟨Z2646,(R (R Z7831 u41 41) u61 61),Z2646,Z2646⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4923,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u55 Z1161 55),(R (R Z6324 u13 13) u41 41),(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z2021,(R (R Z7203 u10 10) u74 74),Z2021,Z2021⟩,(R Z3023 u51 51)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5330,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),Z6725,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),(R Z7432 u13 13),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z671,Z5565,Z671,Z671⟩,⟨(R u96 Z1643 96),(R (R Z6908 u10 10) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),Z7644,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3619⟩,⟨⟨(R Z986 u81 81),Z5859,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1848,(R Z7076 u13 13),Z1848,Z1848⟩,Z2675,Z3863⟩⟩,⟨⟨⟨Z180,Z5017,Z180,Z180⟩,⟨Z1201,Z6402,Z1201,Z1201⟩,⟨(R u48 Z2050 48),(R (R Z7230 u10 10) u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3052⟩,⟨⟨Z350,Z5374,Z350,Z350⟩,⟨(R u89 Z1503 89),(R (R (R Z6763 u10 10) u61 61) u74 74),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2292,(R (R (R Z7473 u13 13) u41 41) u61 61),Z2292,Z2292⟩,Z3339⟩,⟨⟨(R Z771 u75 75),Z5666,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1712,(R Z6958 u61 61),Z1712,Z1712⟩,⟨(R u112 Z2478 112),(R (R Z7672 u41 41) u61 61),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3663⟩,⟨⟨Z1027,Z6024,Z1027,Z1027⟩,⟨Z1869,(R Z7100 u41 41),Z1869,Z1869⟩,(R u118 (R Z2781 u117 117) 118),Z4400⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5132,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1245 96),Z6488,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R (R Z7271 u10 10) u61 61) u74 74),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3104⟩,⟨⟨Z392,Z5406,Z392,Z392⟩,⟨(R u96 Z1546 96),(R Z6811 u41 41),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,Z7533,Z2340,Z2340⟩,Z3434⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5762,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1763,(R Z7000 u61 61),Z1763,Z1763⟩,⟨(R u113 Z2552 113),Z7774,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3767⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z6104 u10 10) u74 74),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1929,(R Z7136 u61 61),Z1929,Z1929⟩,(R u118 Z2879 118),Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,(R (R (R Z6206 u10 10) u41 41) u74 74),Z1129,Z1129⟩,⟨Z1972,(R (R (R Z7188 u10 10) u13 13) u74 74),Z1972,Z1972⟩,(R Z2996 u121 121)⟩,⟨⟨Z293,Z5252,Z293,Z293⟩,⟨(R u89 Z1388 89),(R Z6644 u41 41),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2217,(R Z7413 u13 13),Z2217,Z2217⟩,(R u55 Z3228 55)⟩,⟨⟨(R Z617 u74 74),Z5547,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1601 96),(R Z6886 u13 13),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R Z7605 u41 41),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3521⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5827,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1814,(R (R (R Z7046 u10 10) u41 41) u74 74),Z1814,Z1814⟩,(R (R Z2650 u50 50) u51 51),Z3831⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4936,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1177,Z6352,Z1177,Z1177⟩,⟨(R Z2027 u119 119),(R (R (R Z7208 u10 10) u41 41) u74 74),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3032⟩,⟨⟨Z331,Z5334,Z331,Z331⟩,⟨(R u96 Z1452 96),Z6740,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R Z7447 u13 13),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z705,Z5573,Z705,Z705⟩,⟨(R u96 Z1648 96),(R (R Z6914 u10 10) u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),Z7650,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3635⟩,⟨⟨Z993,Z5956,Z993,Z993⟩,⟨Z1853,Z7083,Z1853,Z1853⟩,Z2680,Z3875⟩⟩,⟨⟨⟨Z188,Z5032,Z188,Z188⟩,⟨(R u32 Z1215 32),Z6420,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),(R (R Z7236 u10 10) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3078⟩,⟨⟨Z354,Z5381,Z354,Z354⟩,⟨Z1508,(R Z6784 u13 13),Z1508,Z1508⟩,⟨Z2327,(R Z7486 u13 13),Z2327,Z2327⟩,Z3359⟩,⟨⟨(R Z775 u75 75),Z5681,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6970 u61 61),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R Z7734 u41 41),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3672⟩,⟨⟨Z1031,Z6048,Z1031,Z1031⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7106 u61 61),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u118 (R Z2785 u117 117) 118),Z4600⟩⟩,⟨⟨⟨Z244,Z5172,Z244,Z244⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6548,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2164,(R (R (R (R Z7277 u10 10) u41 41) u61 61) u74 74),Z2164,Z2164⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z404,Z5414,Z404,Z404⟩,⟨(R u96 Z1556 96),Z6823,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2344,(R Z7550 u41 41),Z2344,Z2344⟩,Z3456⟩,⟨⟨Z920,Z5767,Z920,Z920⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7015 u61 61),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2556 113),(R Z7780 u41 41),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3774⟩,⟨⟨Z1082,Z6120,Z1082,Z1082⟩,⟨Z1951,Z7142,Z1951,Z1951⟩,Z2946,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4892,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u118 Z1137 118),(R (R Z6228 u10 10) u74 74),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u55 Z1993 55),(R (R (R Z7193 u10 10) u13 13) u74 74),(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z3005⟩,⟨⟨Z297,Z5273,Z297,Z297⟩,⟨(R u89 Z1401 89),Z6668,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2229,(R Z7420 u13 13),Z2229,Z2229⟩,Z3250⟩,⟨⟨Z654,Z5551,Z654,Z654⟩,⟨(R u96 Z1605 96),Z6895,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2406 48),(R Z7611 u61 61),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3589⟩,⟨⟨Z969,Z5836,Z969,Z969⟩,⟨Z1821,(R (R (R Z7052 u10 10) u61 61) u74 74),Z1821,Z1821⟩,Z2660,Z3854⟩⟩,⟨⟨⟨Z160,Z4969,Z160,Z160⟩,⟨Z1188,Z6368,Z1188,Z1188⟩,⟨(R u48 Z2035 48),(R (R Z7215 u10 10) u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3043⟩,⟨⟨Z336,Z5339,Z336,Z336⟩,⟨Z1466,(R Z6747 u61 61),Z1466,Z1466⟩,⟨(R u112 Z2274 112),(R (R Z7454 u13 13) u41 41),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3320⟩,⟨⟨(R Z723 u74 74),Z5581,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1654 96),(R Z6933 u13 13),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),Z7658,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3644⟩,⟨⟨Z1016,Z5980,Z1016,Z1016⟩,⟨Z1858,Z7089,Z1858,Z1858⟩,(R u118 Z2772 118),Z3879⟩⟩,⟨⟨⟨Z192,Z5053,Z192,Z192⟩,⟨(R u96 Z1229 96),Z6444,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),(R (R Z7254 u10 10) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3087⟩,⟨⟨Z379,Z5394,Z379,Z379⟩,⟨Z1512,(R Z6791 u13 13),Z1512,Z1512⟩,⟨Z2331,Z7493,Z2331,Z2331⟩,Z3388⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5692,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1751,(R Z6975 u41 41),Z1751,Z1751⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7751 u41 41),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3741⟩,⟨⟨Z1038,Z6064,Z1038,Z1038⟩,⟨Z1906,(R Z7111 u41 41),Z1906,Z1906⟩,(R u55 Z2796 55),Z4720⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5188,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1330 u10 10) u25 25),Z6572,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2170,(R (R (R Z7291 u10 10) u61 61) u74 74),Z2170,Z2170⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨(R u11 (R u9 Z516 9) 11),Z5427,(R u11 (R u9 Z516 9) 11),(R u11 (R u9 Z516 9) 11)⟩,⟨(R u96 Z1560 96),(R Z6847 u61 61),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),Z7569,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3491⟩,⟨⟨Z924,Z5777,Z924,Z924⟩,⟨Z1796,(R (R Z7021 u41 41) u61 61),Z1796,Z1796⟩,⟨(R u113 Z2604 113),(R Z7801 u41 41),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3799⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z6134,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u118 Z1956 118),Z7146,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z2956,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4909,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u118 Z1141 118),(R Z6304 u13 13),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2010,(R (R (R Z7199 u10 10) u13 13) u74 74),Z2010,Z2010⟩,Z3012⟩,⟨⟨Z308,Z5288,Z308,Z308⟩,⟨(R u32 Z1431 32),(R Z6712 u61 61),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2239 u75 75),(R Z7425 u13 13),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R Z3261 u119 119)⟩,⟨⟨(R Z666 u73 73),Z5560,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1636 32),(R (R Z6903 u10 10) u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),(R Z7622 u61 61),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3613⟩,⟨⟨Z982,Z5848,Z982,Z982⟩,⟨Z1843,(R Z7072 u13 13),Z1843,Z1843⟩,Z2664,Z3858⟩⟩,⟨⟨⟨Z173,Z4992,Z173,Z173⟩,⟨(R Z1197 u119 119),Z6392,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u48 Z2044 48),(R (R Z7221 u10 10) u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3047 u121 121)⟩,⟨⟨Z346,Z5359,Z346,Z346⟩,⟨(R u89 Z1498 89),(R (R Z6752 u10 10) u74 74),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2281 112),(R (R Z7460 u13 13) u61 61),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3331⟩,⟨⟨(R Z748 u13 13),Z5585,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6940 u13 13),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2473 112),(R Z7666 u61 61),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3651⟩,⟨⟨Z1021,Z6000,Z1021,Z1021⟩,⟨Z1865,Z7095,Z1865,Z1865⟩,(R u118 Z2777 118),Z4232⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5087,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1238 96),Z6464,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2110,(R (R (R Z7264 u10 10) u61 61) u74 74),Z2110,Z2110⟩,Z3099⟩,⟨⟨Z385,Z5399,Z385,Z385⟩,⟨(R u32 Z1532 32),Z6800,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,(R Z7511 u61 61),Z2335,Z2335⟩,Z3395⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5707,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1759,Z6993,Z1759,Z1759⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R Z7767 u61 61),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩,Z3761⟩,⟨⟨Z1042,Z6080,Z1042,Z1042⟩,⟨(R Z1922 u117 117),(R Z7117 u61 61),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u55 (R Z2813 u51 51) 55),Z4741⟩⟩,⟨⟨⟨Z283,Z5202,Z283,Z283⟩,⟨(R u89 Z1338 89),Z6596,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2184 u74 74),(R Z7401 u13 13),(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R Z3184 u54 54)⟩,⟨⟨(R u11 (R u9 Z524 9) 11),Z5488,(R u11 (R u9 Z524 9) 11),(R u11 (R u9 Z524 9) 11)⟩,⟨(R u32 Z1574 32),Z6860,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),(R Z7577 u61 61),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3500⟩,⟨⟨(R Z931 u81 81),Z5787,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1800,(R Z7036 u61 61),Z1800,Z1800⟩,⟨(R u113 Z2617 113),(R Z7816 u61 61),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3821⟩,⟨⟨Z1100,Z6148,Z1100,Z1100⟩,⟨(R u118 Z1960 118),(R Z7152 u41 41),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z2965,Z4824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1126,(R (R Z6184 u10 10) u74 74),Z1126,Z1126⟩,⟨Z1968,(R Z7162 u61 61),Z1968,Z1968⟩,Z2991⟩,⟨⟨Z290,Z5231,Z290,Z290⟩,⟨(R Z1359 u74 74),Z6624,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2189,(R Z7409 u13 13),Z2189,Z2189⟩,(R u118 Z3202 118)⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5526,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1581 32),Z6872,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),(R Z7596 u61 61),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3515⟩,⟨⟨Z941,Z5816,Z941,Z941⟩,⟨Z1811,(R (R Z7043 u10 10) u74 74),Z1811,Z1811⟩,⟨Z2647,(R (R Z7832 u41 41) u61 61),Z2647,Z2647⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4927,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u55 Z1164 55),(R Z6328 u13 13),(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R Z2024 u119 119),(R (R Z7205 u10 10) u74 74),(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R Z3025 u51 51)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5331,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),(R Z6730 u61 61),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),(R (R Z7433 u13 13) u61 61),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5566,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1644 96),(R (R Z6909 u10 10) u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),(R Z7645 u41 41),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3620⟩,⟨⟨(R Z988 u81 81),Z5865,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1850,(R Z7079 u13 13),Z1850,Z1850⟩,Z2676,Z3866⟩⟩,⟨⟨⟨Z183,Z5018,Z183,Z183⟩,⟨(R u32 Z1203 32),Z6404,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2058 112),(R (R (R Z7231 u10 10) u41 41) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3054⟩,⟨⟨Z351,Z5376,Z351,Z351⟩,⟨(R u89 Z1504 89),(R Z6780 u13 13),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2295,(R Z7476 u13 13),Z2295,Z2295⟩,Z3341⟩,⟨⟨(R Z772 u75 75),Z5668,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1723,Z6963,Z1723,Z1723⟩,⟨(R u112 Z2479 112),(R Z7677 u61 61),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3665⟩,⟨⟨Z1028,(R Z6028 u61 61),Z1028,Z1028⟩,⟨Z1870,Z7101,Z1870,Z1870⟩,(R u118 (R Z2782 u117 117) 118),Z4492⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5134,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1247 96),(R Z6492 u61 61),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R (R (R Z7272 u10 10) u41 41) u74 74),Z2136,Z2136⟩,Z3135⟩,⟨⟨Z400,Z5407,Z400,Z400⟩,⟨(R u96 Z1547 96),Z6812,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,(R Z7538 u61 61),Z2341,Z2341⟩,Z3437⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5764,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1765,(R Z7002 u41 41),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7775 u61 61),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3769⟩,⟨⟨Z1070,(R Z6112 u13 13),Z1070,Z1070⟩,⟨Z1931,Z7137,Z1931,Z1931⟩,(R u118 Z2882 118),Z4760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u118 Z1131 118),(R (R (R Z6208 u10 10) u41 41) u74 74),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1977,(R (R (R Z7189 u10 10) u13 13) u74 74),Z1977,Z1977⟩,(R Z2997 u121 121)⟩,⟨⟨Z294,Z5256,Z294,Z294⟩,⟨(R u89 Z1390 89),(R Z6648 u41 41),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2218,(R Z7414 u13 13),Z2218,Z2218⟩,(R u55 Z3229 55)⟩,⟨⟨Z647,Z5548,Z647,Z647⟩,⟨(R u96 Z1602 96),Z6889,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),Z7606,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3524⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5832,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1815,(R (R Z7047 u10 10) u74 74),Z1815,Z1815⟩,(R (R Z2651 u50 50) u51 51),Z3832⟩⟩,⟨⟨⟨Z141,Z4938,Z141,Z141⟩,⟨Z1180,Z6356,Z1180,Z1180⟩,⟨(R Z2028 u119 119),(R (R Z7209 u10 10) u74 74),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3033⟩,⟨⟨Z332,Z5336,Z332,Z332⟩,⟨(R u96 Z1457 96),(R Z6741 u41 41),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),(R Z7450 u13 13),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z706,Z5574,Z706,Z706⟩,⟨(R u96 Z1649 96),(R (R Z6915 u10 10) u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),(R Z7651 u61 61),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3639⟩,⟨⟨Z999,Z5960,Z999,Z999⟩,⟨Z1854,Z7086,Z1854,Z1854⟩,(R u55 (R u49 Z2693 49) 55),Z3876⟩⟩,⟨⟨⟨Z189,Z5036,Z189,Z189⟩,⟨(R u32 Z1218 32),(R Z6424 u41 41),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),(R (R (R Z7237 u10 10) u61 61) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3080⟩,⟨⟨Z366,Z5390,Z366,Z366⟩,⟨(R u89 Z1509 89),(R (R Z6786 u13 13) u41 41),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2328,(R (R Z7488 u13 13) u61 61),Z2328,Z2328⟩,Z3378⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5684,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6972,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2484 112),(R Z7741 u41 41),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3677⟩,⟨⟨Z1034,Z6052,Z1034,Z1034⟩,⟨(R (R Z1896 u5 5) u33 33),Z7108,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u55 Z2789 55),Z4652⟩⟩,⟨⟨⟨Z247,Z5177,Z247,Z247⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6560,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2165,(R (R Z7280 u10 10) u74 74),Z2165,Z2165⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z405,Z5416,Z405,Z405⟩,⟨(R u96 Z1557 96),(R Z6828 u61 61),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2345,(R Z7565 u61 61),Z2345,Z2345⟩,Z3460⟩,⟨⟨Z921,Z5772,Z921,Z921⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7016 u41 41),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2557 113),(R (R Z7781 u41 41) u61 61),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3793⟩,⟨⟨(R Z1089 u81 81),Z6124,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u118 Z1953 118),Z7143,(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2947,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4899,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,(R (R (R Z6230 u10 10) u61 61) u74 74),Z1138,Z1138⟩,⟨(R u55 Z1996 55),(R (R (R Z7194 u10 10) u13 13) u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z3006⟩,⟨⟨Z298,Z5274,Z298,Z298⟩,⟨(R Z1411 u75 75),(R Z6672 u61 61),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2236,(R Z7421 u13 13),Z2236,Z2236⟩,Z3253⟩,⟨⟨Z660,Z5556,Z660,Z660⟩,⟨(R u96 Z1606 96),Z6899,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),(R Z7612 u41 41),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3594⟩,⟨⟨Z971,Z5837,Z971,Z971⟩,⟨Z1822,(R Z7068 u13 13),Z1822,Z1822⟩,Z2661,Z3855⟩⟩,⟨⟨⟨Z161,Z4971,Z161,Z161⟩,⟨Z1191,Z6372,Z1191,Z1191⟩,⟨(R u48 Z2038 48),(R (R Z7217 u10 10) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3044⟩,⟨⟨Z342,Z5353,Z342,Z342⟩,⟨(R (R Z1487 u13 13) u25 25),(R (R (R Z6749 u10 10) u13 13) u74 74),(R (R Z1487 u13 13) u25 25),(R (R Z1487 u13 13) u25 25)⟩,⟨(R u112 Z2275 112),(R Z7455 u13 13),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3322⟩,⟨⟨Z724,Z5582,Z724,Z724⟩,⟨(R u96 Z1656 96),(R Z6936 u13 13),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2462 48),(R Z7659 u61 61),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3645⟩,⟨⟨Z1017,Z5984,Z1017,Z1017⟩,⟨Z1859,Z7092,Z1859,Z1859⟩,(R u118 Z2774 118),Z3882⟩⟩,⟨⟨⟨Z193,Z5061,Z193,Z193⟩,⟨(R u96 Z1232 96),(R Z6448 u61 61),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),(R (R (R Z7256 u10 10) u61 61) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3092⟩,⟨⟨Z380,Z5395,Z380,Z380⟩,⟨Z1516,(R (R Z6792 u13 13) u61 61),Z1516,Z1516⟩,⟨Z2332,(R Z7500 u61 61),Z2332,Z2332⟩,Z3390⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5702,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1752,Z6976,Z1752,Z1752⟩,⟨(R u113 Z2506 113),(R Z7752 u41 41),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3756⟩,⟨⟨Z1039,Z6068,Z1039,Z1039⟩,⟨(R Z1918 u117 117),Z7112,(R Z1918 u117 117),(R Z1918 u117 117)⟩,(R u55 Z2797 55),Z4733⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5189,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1333 u10 10),(R Z6576 u41 41),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2176,(R (R (R Z7292 u10 10) u61 61) u74 74),Z2176,Z2176⟩,Z3158⟩,⟨⟨(R u11 Z518 11),Z5430,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1561 96),(R Z6849 u41 41),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),Z7570,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3495⟩,⟨⟨Z926,Z5784,Z926,Z926⟩,⟨Z1797,Z7025,Z1797,Z1797⟩,⟨(R u113 Z2605 113),(R (R Z7802 u41 41) u61 61),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3800⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z6136,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1957,Z7149,Z1957,Z1957⟩,Z2958,Z4816⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4914,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1142,(R Z6312 u13 13),Z1142,Z1142⟩,⟨Z2014,(R (R (R Z7200 u10 10) u13 13) u74 74),Z2014,Z2014⟩,Z3015⟩,⟨⟨Z309,Z5289,Z309,Z309⟩,⟨(R u32 Z1432 32),(R Z6716 u13 13),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2240 u75 75),(R (R Z7427 u13 13) u41 41),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R Z3262 u119 119)⟩,⟨⟨(R Z667 u73 73),Z5562,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1638 32),(R (R Z6904 u10 10) u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2428 112),(R Z7631 u61 61),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3615⟩,⟨⟨(R Z983 u81 81),Z5849,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1845,(R Z7073 u13 13),Z1845,Z1845⟩,Z2670,Z3859⟩⟩,⟨⟨⟨Z174,Z4994,Z174,Z174⟩,⟨(R Z1198 u119 119),Z6396,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u48 Z2045 48),(R (R (R Z7226 u10 10) u61 61) u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3048 u121 121)⟩,⟨⟨Z347,Z5360,Z347,Z347⟩,⟨(R u89 Z1499 89),(R (R (R Z6757 u10 10) u41 41) u74 74),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2285 112),(R (R Z7468 u13 13) u41 41),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3333⟩,⟨⟨Z764,Z5597,Z764,Z764⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6943 u13 13),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2474 112),(R Z7667 u41 41),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3658⟩,⟨⟨Z1022,(R Z6004 u41 41),Z1022,Z1022⟩,⟨Z1866,Z7097,Z1866,Z1866⟩,(R u118 Z2778 118),Z4292⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5107,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1241 96),(R Z6468 u41 41),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2130 u121 121),(R (R (R Z7265 u10 10) u41 41) u74 74),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3100⟩,⟨⟨Z386,Z5402,Z386,Z386⟩,⟨(R u32 Z1533 32),Z6808,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2337,Z7522,Z2337,Z2337⟩,Z3397⟩,⟨⟨Z883,Z5726,Z883,Z883⟩,⟨Z1760,(R Z6994 u41 41),Z1760,Z1760⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7768 u61 61),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3763⟩,⟨⟨Z1044,Z6092,Z1044,Z1044⟩,⟨(R Z1923 u117 117),(R Z7130 u41 41),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2840,Z4743⟩⟩,⟨⟨⟨Z285,Z5206,Z285,Z285⟩,⟨(R u89 Z1340 89),(R Z6600 u61 61),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2185 u74 74),(R Z7402 u13 13),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u118 Z3189 118)⟩,⟨⟨(R u11 (R u9 Z525 9) 11),Z5497,(R u11 (R u9 Z525 9) 11),(R u11 (R u9 Z525 9) 11)⟩,⟨(R u32 Z1576 32),(R Z6862 u61 61),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),Z7589,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3501⟩,⟨⟨(R Z932 u81 81),Z5792,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1801,(R (R (R Z7038 u10 10) u13 13) u74 74),Z1801,Z1801⟩,⟨(R Z2626 u119 119),(R Z7817 u61 61),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3823⟩,⟨⟨Z1101,(R Z6168 u61 61),Z1101,Z1101⟩,⟨(R u118 Z1962 118),(R Z7155 u41 41),(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R Z2968 u50 50),Z4843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,(R (R Z6196 u10 10) u74 74),Z1127,Z1127⟩,⟨(R u118 Z1969 118),(R Z7171 u61 61),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R Z2993 u121 121)⟩,⟨⟨Z291,Z5248,Z291,Z291⟩,⟨Z1360,(R Z6628 u61 61),Z1360,Z1360⟩,⟨(R u11 Z2208 11),(R (R Z7410 u13 13) u61 61),(R u11 Z2208 11),(R u11 Z2208 11)⟩,Z3207⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5529,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1599 96),(R Z6882 u61 61),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),Z7597,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3517⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5824,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1812,(R (R Z7044 u10 10) u74 74),Z1812,Z1812⟩,⟨Z2648,(R Z7841 u61 61),Z2648,Z2648⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4929,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u55 Z1167 55),(R Z6344 u13 13),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2025,(R (R Z7206 u10 10) u74 74),Z2025,Z2025⟩,Z3030⟩,⟨⟨Z329,Z5332,Z329,Z329⟩,⟨(R u96 Z1450 96),(R (R Z6731 u10 10) u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),(R Z7444 u13 13),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z695 u13 13),Z5569,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1645 96),(R (R (R Z6910 u10 10) u41 41) u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),Z7646,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3632⟩,⟨⟨Z989,Z5870,Z989,Z989⟩,⟨Z1851,(R Z7080 u13 13),Z1851,Z1851⟩,Z2677,Z3868⟩⟩,⟨⟨⟨Z186,Z5019,Z186,Z186⟩,⟨(R u32 Z1206 32),Z6412,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2061 112),(R (R Z7232 u10 10) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3075⟩,⟨⟨Z352,Z5378,Z352,Z352⟩,⟨(R u89 Z1505 89),(R Z6781 u13 13),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R (R (R Z2318 u13 13) u41 41) u61 61),(R Z7477 u13 13),(R (R (R Z2318 u13 13) u41 41) u61 61),(R (R (R Z2318 u13 13) u41 41) u61 61)⟩,Z3352⟩,⟨⟨(R Z773 u75 75),Z5669,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6965,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R Z7686 u61 61),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3668⟩,⟨⟨Z1029,(R (R Z6036 u10 10) u74 74),Z1029,Z1029⟩,⟨Z1871,Z7104,Z1871,Z1871⟩,(R u118 (R Z2783 u117 117) 118),Z4512⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5137,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1250,Z6536,Z1250,Z1250⟩,⟨(R (R Z2159 u10 10) u41 41),(R (R (R Z7275 u10 10) u41 41) u74 74),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3141⟩,⟨⟨Z401,Z5412,Z401,Z401⟩,⟨(R u96 Z1548 96),Z6821,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2342,(R Z7545 u61 61),Z2342,Z2342⟩,Z3452⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5765,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1770,(R Z7008 u61 61),Z1770,Z1770⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7776 u41 41),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3771⟩,⟨⟨Z1071,Z6114,Z1071,Z1071⟩,⟨(R Z1948 u54 54),(R Z7138 u41 41),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R Z2891 u119 119),Z4761⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4887,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1133,(R (R Z6212 u10 10) u74 74),Z1133,Z1133⟩,⟨(R u55 Z1989 55),(R (R (R Z7190 u10 10) u13 13) u74 74),(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z2999⟩,⟨⟨Z295,Z5269,Z295,Z295⟩,⟨(R u89 Z1397 89),(R (R Z6652 u41 41) u61 61),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2226,(R (R Z7416 u13 13) u41 41),Z2226,Z2226⟩,(R Z3234 u61 61)⟩,⟨⟨Z648,Z5549,Z648,Z648⟩,⟨(R u96 Z1603 96),Z6893,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),Z7609,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3525⟩,⟨⟨Z967,Z5833,Z967,Z967⟩,⟨Z1817,(R (R Z7050 u10 10) u74 74),Z1817,Z1817⟩,(R (R Z2652 u50 50) u51 51),Z3842⟩⟩,⟨⟨⟨Z158,Z4940,Z158,Z158⟩,⟨Z1185,Z6362,Z1185,Z1185⟩,⟨(R Z2029 u119 119),(R (R Z7213 u10 10) u74 74),(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3034⟩,⟨⟨Z333,Z5337,Z333,Z333⟩,⟨(R u96 Z1458 96),Z6742,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),(R Z7451 u13 13),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z720 u74 74),Z5575,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1651 96),(R (R (R Z6916 u10 10) u61 61) u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),Z7652,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3641⟩,⟨⟨Z1005,(R (R Z5964 u10 10) u74 74),Z1005,Z1005⟩,⟨Z1856,Z7087,Z1856,Z1856⟩,(R u55 (R u49 Z2694 49) 55),Z3877⟩⟩,⟨⟨⟨Z190,Z5045,Z190,Z190⟩,⟨(R u32 Z1219 32),Z6428,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2070 112),(R (R Z7249 u10 10) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3081⟩,⟨⟨Z377,Z5391,Z377,Z377⟩,⟨(R u89 Z1510 89),(R Z6787 u13 13),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2329,Z7491,Z2329,Z2329⟩,Z3384⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5685,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,Z6973,Z1749,Z1749⟩,⟨(R u112 Z2487 112),(R Z7747 u61 61),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3708⟩,⟨⟨Z1036,Z6056,Z1036,Z1036⟩,⟨(R (R Z1897 u5 5) u33 33),Z7109,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u55 Z2790 55),Z4688⟩⟩,⟨⟨⟨Z261,Z5179,Z261,Z261⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6564,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2167,(R (R Z7281 u10 10) u74 74),Z2167,Z2167⟩,(R Z3154 u121 121)⟩,⟨⟨(R u11 (R u9 Z513 9) 11),Z5417,(R u11 (R u9 Z513 9) 11),(R u11 (R u9 Z513 9) 11)⟩,⟨(R u96 Z1558 96),(R Z6841 u41 41),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R Z7566 u61 61),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3488⟩,⟨⟨Z922,Z5775,Z922,Z922⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7019 u41 41),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2558 113),(R Z7797 u41 41),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3794⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z6130,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1954,(R Z7144 u61 61),Z1954,Z1954⟩,Z2949,Z4780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4900,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u118 Z1139 118),(R (R (R Z6232 u10 10) u61 61) u74 74),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2004,(R (R (R (R Z7195 u10 10) u13 13) u41 41) u74 74),Z2004,Z2004⟩,Z3009⟩,⟨⟨Z299,Z5285,Z299,Z299⟩,⟨(R u32 Z1418 32),Z6704,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2237 u75 75),(R (R Z7422 u13 13) u61 61),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R Z3259 u119 119)⟩,⟨⟨Z664,Z5557,Z664,Z664⟩,⟨(R u96 Z1607 96),(R Z6900 u61 61),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),(R Z7616 u41 41),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3595⟩,⟨⟨Z972,Z5841,Z972,Z972⟩,⟨Z1828,(R Z7069 u13 13),Z1828,Z1828⟩,Z2662,Z3856⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4973,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1195,(R Z6376 u41 41),Z1195,Z1195⟩,⟨(R u48 Z2039 48),(R (R Z7219 u10 10) u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3045⟩,⟨⟨Z343,Z5356,Z343,Z343⟩,⟨(R (R (R Z1489 u13 13) u25 25) u61 61),(R (R Z6750 u10 10) u74 74),(R (R (R Z1489 u13 13) u25 25) u61 61),(R (R (R Z1489 u13 13) u25 25) u61 61)⟩,⟨(R u112 Z2279 112),(R Z7458 u13 13),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3326⟩,⟨⟨(R u11 Z741 11),Z5583,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u96 Z1657 96),(R Z6937 u13 13),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),(R Z7660 u41 41),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3647⟩,⟨⟨Z1018,Z5992,Z1018,Z1018⟩,⟨Z1860,Z7093,Z1860,Z1860⟩,(R u118 Z2775 118),Z3976⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5067,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1235 96),Z6456,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),(R (R Z7257 u10 10) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3093⟩,⟨⟨Z382,Z5396,Z382,Z382⟩,⟨Z1519,Z6796,Z1519,Z1519⟩,⟨Z2333,Z7503,Z2333,Z2333⟩,Z3393⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5704,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1753,(R Z6981 u61 61),Z1753,Z1753⟩,⟨(R u113 Z2509 113),(R (R Z7753 u41 41) u61 61),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3759⟩,⟨⟨Z1040,(R Z6074 u41 41),Z1040,Z1040⟩,⟨Z1919,Z7115,Z1919,Z1919⟩,(R u55 Z2807 55),Z4734⟩⟩,⟨⟨⟨Z276,Z5196,Z276,Z276⟩,⟨(R u89 Z1335 89),Z6580,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2179,(R Z7398 u13 13),Z2179,Z2179⟩,(R (R Z3179 u54 54) u61 61)⟩,⟨⟨(R u11 Z519 11),Z5484,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨Z1570,(R Z6856 u41 41),Z1570,Z1570⟩,⟨(R u48 Z2364 48),(R Z7571 u41 41),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3496⟩,⟨⟨Z927,Z5785,Z927,Z927⟩,⟨Z1798,(R Z7026 u61 61),Z1798,Z1798⟩,⟨(R u113 Z2615 113),Z7805,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3818⟩,⟨⟨Z1095,Z6140,Z1095,Z1095⟩,⟨(R u118 Z1958 118),Z7150,(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z2959,Z4819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4915,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,(R Z6316 u13 13),Z1148,Z1148⟩,⟨Z2016,(R (R (R (R Z7201 u10 10) u13 13) u61 61) u74 74),Z2016,Z2016⟩,Z3018⟩,⟨⟨Z310,Z5309,Z310,Z310⟩,⟨(R u96 Z1440 96),Z6721,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2241 u75 75),(R Z7428 u13 13),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3264⟩,⟨⟨(R Z669 u73 73),Z5563,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1640 32),(R (R Z6905 u10 10) u74 74),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2429 112),(R Z7632 u61 61),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3616⟩,⟨⟨(R Z984 u81 81),Z5857,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1846,(R Z7074 u13 13),Z1846,Z1846⟩,Z2673,Z3860⟩⟩,⟨⟨⟨Z177,Z5000,Z177,Z177⟩,⟨(R Z1199 u119 119),(R Z6398 u61 61),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2047 48),(R (R Z7228 u10 10) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3049 u121 121)⟩,⟨⟨Z348,Z5361,Z348,Z348⟩,⟨Z1501,(R (R Z6758 u10 10) u74 74),Z1501,Z1501⟩,⟨(R u112 Z2286 112),(R (R Z7471 u13 13) u41 41),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3335⟩,⟨⟨Z765,Z5624,Z765,Z765⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6944 u13 13),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2475 112),(R Z7670 u41 41),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3660⟩,⟨⟨Z1023,Z6008,Z1023,Z1023⟩,⟨Z1867,Z7098,Z1867,Z1867⟩,(R u118 Z2779 118),Z4384⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5130,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1242 96),Z6472,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z7266 u10 10) u74 74),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3101⟩,⟨⟨Z389,Z5404,Z389,Z389⟩,⟨(R u32 Z1534 32),Z6809,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,Z7525,Z2338,Z2338⟩,Z3399⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5749,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1761,Z6995,Z1761,Z1761⟩,⟨(R u113 Z2550 113),(R Z7769 u41 41),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3764⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z6096,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1924,Z7131,Z1924,Z1924⟩,(R Z2866 u54 54),Z4744⟩⟩,⟨⟨⟨Z286,Z5225,Z286,Z286⟩,⟨(R u89 Z1342 89),(R Z6604 u41 41),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2186 u74 74),(R (R Z7404 u13 13) u41 41),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3190⟩,⟨⟨(R u11 Z531 11),Z5505,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1577 32),(R Z6863 u41 41),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2378 112),(R Z7590 u41 41),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3503⟩,⟨⟨(R Z933 u81 81),Z5801,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1808,(R (R Z7039 u10 10) u74 74),Z1808,Z1808⟩,⟨Z2628,(R Z7821 u41 41),Z2628,Z2628⟩,Z3824⟩,⟨⟨Z1122,(R (R (R Z6174 u10 10) u13 13) u74 74),Z1122,Z1122⟩,⟨Z1963,(R Z7156 u41 41),Z1963,Z1963⟩,(R Z2970 u50 50),Z4848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u118 Z1128 118),(R (R Z6204 u10 10) u74 74),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1970 118),(R Z7172 u61 61),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R Z2994 u121 121)⟩,⟨⟨Z292,Z5250,Z292,Z292⟩,⟨(R u11 Z1380 11),(R Z6632 u41 41),(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u11 Z2209 11),(R Z7411 u13 13),(R u11 Z2209 11),(R u11 Z2209 11)⟩,Z3211⟩,⟨⟨(R Z616 u75 75),Z5543,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1600 96),(R Z6883 u61 61),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R Z7598 u41 41),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3519⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5825,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1813,(R (R Z7045 u10 10) u74 74),Z1813,Z1813⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7842 u61 61),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4935,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1175,(R (R Z6348 u13 13) u61 61),Z1175,Z1175⟩,⟨(R Z2026 u119 119),(R (R Z7207 u10 10) u74 74),(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3031⟩,⟨⟨Z330,Z5333,Z330,Z330⟩,⟨(R u96 Z1451 96),Z6734,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),(R (R Z7446 u13 13) u41 41),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z697 u10 10),Z5570,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1647 96),(R (R Z6911 u10 10) u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2434 112),Z7649,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3633⟩,⟨⟨Z992,Z5871,Z992,Z992⟩,⟨Z1852,(R (R Z7081 u13 13) u61 61),Z1852,Z1852⟩,Z2679,Z3874⟩⟩,⟨⟨⟨Z187,Z5030,Z187,Z187⟩,⟨(R u32 Z1209 32),Z6416,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),(R (R Z7235 u10 10) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3077⟩,⟨⟨Z353,Z5380,Z353,Z353⟩,⟨Z1507,(R Z6783 u13 13),Z1507,Z1507⟩,⟨Z2326,(R (R Z7478 u13 13) u61 61),Z2326,Z2326⟩,Z3357⟩,⟨⟨Z774,Z5671,Z774,Z774⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6968,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R Z7687 u61 61),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3670⟩,⟨⟨Z1030,Z6046,Z1030,Z1030⟩,⟨(R (R Z1893 u5 5) u33 33),Z7105,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u118 (R Z2784 u117 117) 118),Z4568⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5168,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u89 Z1281 89),Z6540,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2162 u10 10),(R (R (R Z7276 u10 10) u41 41) u74 74),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3147⟩,⟨⟨Z403,Z5413,Z403,Z403⟩,⟨(R u96 Z1549 96),(R Z6822 u41 41),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2343,(R Z7546 u41 41),Z2343,Z2343⟩,Z3454⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5766,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z7010,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7779 u41 41),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3773⟩,⟨⟨Z1076,Z6116,Z1076,Z1076⟩,⟨(R Z1950 u54 54),Z7139,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u49 Z2895 49),Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4888,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u118 Z1134 118),(R (R Z6224 u10 10) u74 74),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1990,(R (R (R Z7192 u10 10) u13 13) u74 74),Z1990,Z1990⟩,Z3002⟩,⟨⟨Z296,Z5271,Z296,Z296⟩,⟨(R u89 Z1399 89),Z6664,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2227,(R Z7417 u13 13),Z2227,Z2227⟩,Z3249⟩,⟨⟨Z653,Z5550,Z653,Z653⟩,⟨(R u96 Z1604 96),(R Z6894 u41 41),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),Z7610,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3564⟩,⟨⟨Z968,Z5834,Z968,Z968⟩,⟨Z1818,(R (R Z7051 u10 10) u74 74),Z1818,Z1818⟩,Z2659,Z3852⟩⟩,⟨⟨⟨Z159,Z4946,Z159,Z159⟩,⟨Z1186,Z6364,Z1186,Z1186⟩,⟨Z2030,(R (R (R Z7214 u10 10) u61 61) u74 74),Z2030,Z2030⟩,Z3035⟩,⟨⟨Z335,Z5338,Z335,Z335⟩,⟨Z1463,Z6746,Z1463,Z1463⟩,⟨(R u112 Z2273 112),(R (R Z7452 u13 13) u61 61),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3318⟩,⟨⟨Z721,Z5576,Z721,Z721⟩,⟨(R u96 Z1652 96),(R Z6932 u13 13),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2457 48),(R Z7653 u41 41),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3642⟩,⟨⟨Z1014,Z5976,Z1014,Z1014⟩,⟨Z1857,(R Z7088 u41 41),Z1857,Z1857⟩,(R u49 Z2700 49),Z3878⟩⟩,⟨⟨⟨Z191,Z5052,Z191,Z191⟩,⟨(R u32 Z1221 32),Z6440,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),(R (R (R Z7250 u10 10) u41 41) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3086⟩,⟨⟨Z378,Z5393,Z378,Z378⟩,⟨(R u89 Z1511 89),(R Z6790 u13 13),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2330,Z7492,Z2330,Z2330⟩,Z3385⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5691,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1750,Z6974,Z1750,Z1750⟩,⟨(R u49 Z2499 49),(R Z7748 u41 41),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3710⟩,⟨⟨Z1037,Z6062,Z1037,Z1037⟩,⟨Z1899,Z7110,Z1899,Z1899⟩,(R u55 Z2795 55),Z4692⟩⟩,⟨⟨⟨Z262,Z5181,Z262,Z262⟩,⟨Z1307,(R Z6568 u61 61),Z1307,Z1307⟩,⟨Z2168,(R (R (R Z7282 u10 10) u61 61) u74 74),Z2168,Z2168⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨(R u11 (R u9 Z515 9) 11),Z5423,(R u11 (R u9 Z515 9) 11),(R u11 (R u9 Z515 9) 11)⟩,⟨(R u96 Z1559 96),Z6842,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),Z7568,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3489⟩,⟨⟨Z923,Z5776,Z923,Z923⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7020 u41 41),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2603 113),(R Z7800 u41 41),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3797⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z6132,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1955,(R Z7145 u41 41),Z1955,Z1955⟩,Z2950,Z4785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4904,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u118 Z1140 118),(R Z6300 u13 13),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2007,(R (R (R Z7196 u10 10) u13 13) u74 74),Z2007,Z2007⟩,Z3011⟩,⟨⟨Z300,Z5286,Z300,Z300⟩,⟨(R u32 Z1430 32),(R Z6708 u61 61),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2238 u75 75),(R Z7424 u13 13),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3260⟩,⟨⟨(R Z665 u73 73),Z5559,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1608 96),(R (R (R Z6902 u10 10) u13 13) u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R (R Z7617 u41 41) u61 61),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3596⟩,⟨⟨Z980,Z5842,Z980,Z980⟩,⟨Z1834,(R Z7070 u13 13),Z1834,Z1834⟩,Z2663,Z3857⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4977,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1196 u119 119),Z6380,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u48 Z2041 48),(R (R (R Z7220 u10 10) u41 41) u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3046 u121 121)⟩,⟨⟨Z344,Z5357,Z344,Z344⟩,⟨(R u89 Z1497 89),(R (R Z6751 u10 10) u74 74),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2280 112),(R Z7459 u13 13),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3328⟩,⟨⟨(R u11 Z742 11),Z5584,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u96 Z1658 96),(R (R Z6939 u13 13) u41 41),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),Z7661,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3649⟩,⟨⟨Z1019,Z5996,Z1019,Z1019⟩,⟨Z1863,(R Z7094 u61 61),Z1863,Z1863⟩,(R u118 Z2776 118),Z4084⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5076,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1236 96),Z6460,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2079,(R (R (R Z7258 u10 10) u41 41) u74 74),Z2079,Z2079⟩,Z3094⟩,⟨⟨Z383,Z5397,Z383,Z383⟩,⟨(R u32 Z1523 32),Z6797,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2334,Z7504,Z2334,Z2334⟩,Z3394⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5706,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1756,Z6992,Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R Z7758 u61 61),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3760⟩,⟨⟨Z1041,(R Z6076 u41 41),Z1041,Z1041⟩,⟨(R Z1920 u117 117),Z7116,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u55 (R Z2810 u51 51) 55),Z4737⟩⟩,⟨⟨⟨Z277,Z5200,Z277,Z277⟩,⟨(R u89 Z1337 89),Z6592,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2183,(R Z7399 u13 13),Z2183,Z2183⟩,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨(R u11 Z522 11),Z5487,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨Z1572,Z6857,Z1572,Z1572⟩,⟨(R u112 Z2375 112),Z7576,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3498⟩,⟨⟨(R Z930 u81 81),Z5786,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1799,(R Z7035 u61 61),Z1799,Z1799⟩,⟨(R u113 Z2616 113),(R Z7807 u61 61),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3820⟩,⟨⟨Z1096,(R Z6144 u41 41),Z1096,Z1096⟩,⟨Z1959,(R Z7151 u61 61),Z1959,Z1959⟩,Z2962,Z4822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4921,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1160,(R Z6320 u13 13),Z1160,Z1160⟩,⟨Z2018,(R (R Z7202 u10 10) u74 74),Z2018,Z2018⟩,(R Z3021 u51 51)⟩,⟨⟨Z320,Z5328,Z320,Z320⟩,⟨(R u96 Z1444 96),(R Z6724 u41 41),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,(R Z7431 u13 13),Z2242,Z2242⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z670 u73 73),Z5564,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1642 32),(R (R Z6907 u10 10) u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),Z7643,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3617⟩,⟨⟨(R Z985 u81 81),Z5858,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1847,(R (R Z7075 u13 13) u41 41),Z1847,Z1847⟩,Z2674,Z3861⟩⟩,⟨⟨⟨Z179,Z5001,Z179,Z179⟩,⟨(R Z1200 u119 119),(R Z6400 u61 61),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u48 Z2048 48),(R (R Z7229 u10 10) u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3051 u121 121)⟩,⟨⟨Z349,Z5362,Z349,Z349⟩,⟨Z1502,(R (R Z6762 u10 10) u74 74),Z1502,Z1502⟩,⟨(R u112 Z2287 112),(R (R Z7472 u13 13) u41 41),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3337⟩,⟨⟨Z770,Z5649,Z770,Z770⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6945 u13 13) u61 61),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2477 112),(R Z7671 u41 41),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3661⟩,⟨⟨Z1025,Z6020,Z1025,Z1025⟩,⟨Z1868,Z7099,Z1868,Z1868⟩,(R u118 Z2780 118),Z4392⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5131,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1244 96),Z6484,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z7270 u10 10) u74 74),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3103⟩,⟨⟨Z391,Z5405,Z391,Z391⟩,⟨(R u32 Z1535 32),Z6810,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,(R Z7530 u61 61),Z2339,Z2339⟩,Z3433⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5760,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1762,Z6998,Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z7770,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3765⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6100 u61 61),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1925,Z7135,Z1925,Z1925⟩,(R u118 Z2878 118),Z4745⟩⟩,⟨⟨⟨Z287,Z5227,Z287,Z287⟩,⟨Z1348,Z6608,Z1348,Z1348⟩,⟨(R Z2187 u74 74),(R Z7405 u13 13),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u118 Z3192 118)⟩,⟨⟨(R Z591 u10 10),Z5513,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1579 32),(R Z6867 u41 41),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),Z7591,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3505⟩,⟨⟨(R Z934 u81 81),Z5813,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1809,(R (R Z7040 u10 10) u74 74),Z1809,Z1809⟩,⟨Z2645,(R (R Z7822 u41 41) u61 61),Z2645,Z2645⟩,Z3825⟩,⟨⟨Z1124,(R (R (R Z6176 u10 10) u13 13) u74 74),Z1124,Z1124⟩,⟨(R u118 Z1966 118),(R (R Z7157 u41 41) u61 61),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R Z2971 u50 50),Z4860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29782 ok29782)
