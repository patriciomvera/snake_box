import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440975) (lf 57349) (lf 57349)) (node (lf 26941055131661) (lf 981896879892283468) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523139655) (lf 141303753916466) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773255855) (lf 1099009158747635734) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 6715317487938654404632) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230546) (lf 7748380183268449107976) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1144050661371822262) (lf 115459861659686) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 14295670917) (lf 918823944650850332) (lf 14295670917) (lf 14295670917)) (node (lf 11585104751533025091626) (lf 9372080996614564446262) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 12765696389844770185290) (lf 1125976880844259340) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 140204578693311) (lf 1126030756914511922) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1319065) (lf 1116987276527599660) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 10804871190) (lf 1515697) (lf 1515697)) (node (lf 729121) (lf 135249460641806) (lf 729121) (lf 729121)) (lf 3473695))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060967) (lf 1117009266760155220) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532717255) (lf 1071965570347876385) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974481) (lf 909817289648717860) (lf 1974481) (lf 1974481))) (node (node (lf 25840603766799) (lf 900809545336029200) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772796967) (lf 9371657643955939688476) (lf 31339772796967) (lf 31339772796967)) (node (lf 47834326425623) (lf 111059801817096) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 9076897053841562697766) (lf 2056315) (lf 2056315))) (node (node (lf 84023517546408279781031942) (lf 774708756708950046) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685107373) (lf 1157502079175065608) (lf 12685107373) (lf 12685107373)) (node (lf 16846119115) (lf 9076897039547911536652) (lf 16846119115) (lf 16846119115)) (node (lf 2105593) (lf 135254024044626) (lf 2105593) (lf 2105593))) (node (node (lf 6641602578041397330052) (lf 1144009973803499566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118211393167559) (lf 11007172644) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 90163309215766) (lf 1712289) (lf 1712289)) (lf 3195179))) (node (node (node (lf 22541666164743) (lf 3457393) (lf 22541666164743) (lf 22541666164743)) (node (lf 1071953480082833550) (lf 1117024659922944112) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465229) (lf 639585915353808904) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 135250937036836) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113261375897743) (lf 734173610880778264) (lf 113261375897743) (lf 113261375897743)) (node (lf 135252279746726) (lf 9372080988917983051816) (lf 135252279746726) (lf 135252279746726)) (node (lf 1108004270019068102) (lf 639588115719241740) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204578660539) (lf 909835981346619434) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14631256220) (lf 1116982328389730334) (lf 14631256220) (lf 14631256220)) (node (lf 4228309023) (lf 10805673996) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 738668407570071566) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 9224471024023693590598) (lf 3547567) (lf 3547567))) (node (node (lf 95668787273890) (lf 918834390481076278) (lf 95668787273890) (lf 95668787273890)) (node (lf 14564270217) (lf 1071947978161569825) (lf 14564270217) (lf 14564270217)) (node (lf 16107765928) (lf 1125991174495322134) (lf 16107765928) (lf 16107765928)) (lf 3359035))) (node (node (node (lf 900812294652502148) (lf 3187075) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879702673) (lf 7600743184681767469072) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 909801896485765128) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 9224480012531250675748) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114908697043081) (lf 963877532842246168) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639129) (lf 9371927869829187059758) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 7453223273088327909388) (lf 16711885015) (lf 16711885015)) (node (lf 16980598973) (lf 16375513138) (lf 16980598973) (lf 16980598973))) (node (node (lf 10551816850933027094542) (lf 981877088682983464) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 516145) (lf 78073983025166) (lf 516145) (lf 516145)) (node (lf 8523604047) (lf 9529802766) (lf 8523604047) (lf 8523604047)) (lf 3277079)) (node (node (lf 11342766217) (lf 963872585778118714) (lf 11342766217) (lf 11342766217)) (node (lf 1679437) (lf 111061479538730) (lf 1679437) (lf 1679437)) (node (lf 131957100478636) (lf 135247849472022) (lf 131957100478636) (lf 131957100478636)) (lf 3342663)))) (node (node (node (node (lf 155655) (lf 3277139) (lf 155655) (lf 155655)) (node (lf 11068316686594672459788) (lf 1144026466477916236) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 52232104534031) (lf 13557309514) (lf 52232104534031) (lf 52232104534031)) (node (lf 1144046262788145326) (lf 1126035154961088534) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 81000834017446539126980612) (lf 734170311808974864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325524299827) (lf 9371765728147973521432) (lf 64325524299827) (lf 64325524299827)) (node (lf 134705007206611) (lf 9224119709167897591816) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 137450094542886) (lf 2039929) (lf 2039929))) (node (node (lf 116560313385092) (lf 963859940924637212) (lf 116560313385092) (lf 116560313385092)) (node (lf 1548349) (lf 9372026966613175435342) (lf 1548349) (lf 1548349)) (node (lf 138003542139083) (lf 130851279847436) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881521099734106334) (lf 115462009143366) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351717) (lf 837765199141748782) (lf 1351717) (lf 1351717)) (node (lf 2105521) (lf 108862456250390) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 9076689875064563744782) (lf 1827033) (lf 1827033)) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810447) (lf 981902379597906006) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717199) (lf 1071967772794011722) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 11006263332) (lf 16846332147) (lf 16846332147))) (node (node (lf 81604190059559036492267526) (lf 954852740864573456) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 30239992635415) (lf 9371765730346996776988) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 135249057988616) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243499579) (lf 115454224252970) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10330573028833030774792) (lf 819744752982736926) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685058205) (lf 945830694041690120) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 747675606019391502) (lf 6241869901) (lf 6241869901)) (node (lf 3219847) (lf 137454926381166) (lf 3219847) (lf 3219847))) (node (node (lf 810742502000967812) (lf 918833290969448500) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117661570228418) (lf 1107975676944629796) (lf 117661570228418) (lf 117661570228418)) (node (lf 1925283) (lf 1071946878649925654) (lf 1925283) (lf 1925283)) (lf 3326251))) (node (node (node (lf 40134926082057) (lf 3211639) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719405) (lf 1144046259834699888) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 639585917232857096) (lf 5436448841) (lf 5436448841)) (node (lf 7852433461) (lf 8781541981979301953572) (lf 7852433461) (lf 7852433461))) (node (node (lf 82208726765350394861289480) (lf 878296495538143256) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825655861) (lf 7600878309163263246382) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 9076437672385918910476) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501134010) (lf 945866977925742634) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1279072875734892573) (lf 783718705078321192) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 12819325111) (lf 1157540562351046668) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 9002749776382260445198) (lf 16980353229) (lf 16980353229)) (node (lf 3178765) (lf 9076743951245441122378) (lf 3178765) (lf 3178765))) (node (node (lf 26940786663461) (lf 963870386754863158) (lf 26940786663461) (lf 26940786663461)) (node (lf 50032947060747) (lf 1107976778603741222) (lf 50032947060747) (lf 50032947060747)) (node (lf 2056427) (lf 111055640805398) (lf 2056427) (lf 2056427)) (lf 3375425))) (node (node (node (lf 5033271307) (lf 3309947) (lf 5033271307) (lf 5033271307)) (node (lf 16174686381) (lf 6420169578360718196752) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 1125974681820774408) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1684415537923154006) (lf 909818389160345638) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7674638256168252850316) (lf 1134996726496591896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622837) (lf 9372080992216517935150) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 747674506776330252) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 945864778902454322) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550765582) (lf 1144006675268616232) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 466977) (lf 891790796242821134) (lf 466977) (lf 466977)) (node (lf 14967070927) (lf 1098956382188945422) (lf 14967070927) (lf 14967070927)) (lf 3424537)) (node (node (lf 12416524453) (lf 918844286085726280) (lf 12416524453) (lf 12416524453)) (node (lf 12249052440094493458444) (lf 130852689133610) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826572574799) (lf 15972810774) (lf 69826572574799) (lf 69826572574799)) (lf 3490121)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 1080977171206242382) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929432590) (lf 16375881844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657395039200722992) (lf 7305658340891777351716) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 112710479126669) (lf 878288798419763216) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416622757) (lf 6198817663272125448220) (lf 12416622757) (lf 12416622757)) (node (lf 16443482325) (lf 1071931485487185928) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710125068344) (lf 9076689888258703278118) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 47830836387863) (lf 1080953531236483100) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107771) (lf 9372081014206750490710) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 7453376395475658784780) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881518900173848766) (lf 137452242026566) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3557105701) (lf 927848737299611694) (lf 3557105701) (lf 3557105701)) (node (lf 1663171) (lf 141303619682326) (lf 1663171) (lf 1663171)) (node (lf 1810649) (lf 9076743918260092289038) (lf 1810649) (lf 1810649)) (lf 3309863))) (node (node (node (lf 1543626759) (lf 3244399) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221927) (lf 1135024764781297750) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491791) (lf 1157562559563251828) (lf 131406606491791) (lf 131406606491791)) (node (lf 16846315731) (lf 1071946878650040356) (lf 16846315731) (lf 16846315731))) (node (node (lf 96217938927759) (lf 981891930814890000) (lf 96217938927759) (lf 96217938927759)) (node (lf 65425170161703) (lf 9372026939125384740892) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804250415303) (lf 7748542312855034740744) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702429936633724986) (lf 137447141163050) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 972878685320454280) (lf 918823944785068062) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091037) (lf 725157614727577612) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 891790796242731022) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 8781560015069509140550) (lf 3293443) (lf 3293443))) (node (node (lf 30239321546759) (lf 963869287243235380) (lf 30239321546759) (lf 30239321546759)) (node (lf 12101460473106039095304) (lf 141298384650278) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 133056612024482) (lf 91262820859926) (lf 133056612024482) (lf 133056612024482)) (lf 3162419))) (node (node (node (lf 110510650499205) (lf 3342711) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288703017) (lf 1144052854756982908) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 8781289765007005958152) (lf 5436416017) (lf 5436416017)) (node (lf 136905641074869) (lf 7748542328248197529636) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907429036952849055752) (lf 819744752580083736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825639465) (lf 9297978763947629002798) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 9395421196) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227619420) (lf 1108000964973576234) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1548445) (lf 837761900606865448) (lf 1548445) (lf 1548445)) (node (lf 12819292335) (lf 88520215674894) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 91268994875406) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 9224480033421971603530) (lf 3244303) (lf 3244303))) (node (node (lf 10920724719606218129416) (lf 1116992774085738550) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1486237360290619402) (lf 8657453098) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16846250187) (lf 135247849406486) (lf 16846250187) (lf 16846250187)) (lf 3506497))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 7600842263873569800208) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1522266157712302098) (lf 90169080578056) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 140204444672243) (lf 11140481062) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5570224147) (lf 756694358065217564) (lf 5570224147) (lf 5570224147)) (node (lf 9150418326558640242840) (lf 9371783759039157452854) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9150562459341049888920) (lf 9076545758776975998988) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 115457138711704186634616894) (lf 945866977925742642) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 999903581619609742) (lf 837764099630121004) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564857) (lf 1071934784021995534) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 1071934784022134798) (lf 17114587351) (lf 17114587351)) (lf 3375389)) (node (node (lf 6789194545579406164104) (lf 963880282359513160) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912724082829) (lf 141304022384682) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740367253582) (lf 909835981346619414) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3260747)))) (node (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580074636) (lf 1144027565989544014) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967751) (lf 17249026170) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194321) (lf 9224119724561060380708) (lf 16175194321) (lf 16175194321))) (node (node (lf 918820095555379332) (lf 783715955024183312) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16443220149) (lf 7379409283991684235292) (lf 16443220149) (lf 16443220149)) (node (lf 65426915254343) (lf 1071931485487251464) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712114393) (lf 9076743931454231822374) (lf 16712114393) (lf 16712114393))) (node (node (lf 30238650327047) (lf 1135014318951071772) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094009373) (lf 9372063014101892137072) (lf 4094009373) (lf 4094009373)) (node (lf 16846151899) (lf 7748542315054057996300) (lf 16846151899) (lf 16846151899)) (node (lf 1056889) (lf 135253487173706) (lf 1056889) (lf 1056889))) (node (node (lf 3020201989) (lf 981880387217866798) (lf 3020201989) (lf 3020201989)) (node (lf 1468220762757857351) (lf 141304022384662) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 9224443971639603740686) (lf 1777873) (lf 1777873)) (lf 3457321))) (node (node (node (lf 4764917767) (lf 3342703) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 1080983770423492698) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 6124949611188743929864) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867093) (lf 111061680865316) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95668115996815) (lf 1135014318145765392) (lf 95668115996815) (lf 95668115996815)) (node (lf 135802505322663) (lf 9372080983420424912926) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 9224443968341068857352) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067229403) (lf 15972810794) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 14698373279) (lf 963859941058854942) (lf 14698373279) (lf 14698373279)) (node (lf 4228341807) (lf 88520081621004) (lf 4228341807) (lf 4228341807)) (node (lf 8389369885) (lf 1107963581577740302) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 9076743949046417866822) (lf 3416479) (lf 3416479))) (node (node (lf 1324087979945549830) (lf 1135006073083625524) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 114912455614601) (lf 891803990382395425) (lf 114912455614601) (lf 114912455614601)) (node (lf 16174882985) (lf 945847186716147734) (lf 16174882985) (lf 16174882985)) (lf 3309875))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703081) (lf 6346364587667236257808) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 74769609441288) (lf 16174948559) (lf 16174948559)) (node (lf 1117027414004367540) (lf 9076743930354720194596) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 97316511015049) (lf 918823944382414872) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639529) (lf 9371900848231422787630) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 1107962482066112524) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025498824769596) (lf 13288128562) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12684861581) (lf 927848736896958504) (lf 12684861581) (lf 12684861581)) (node (lf 17114325167) (lf 1157516373229092878) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 8781397854696597929998) (lf 6376087583) (lf 6376087583)) (node (lf 3440913) (lf 9224480056511715786868) (lf 3440913) (lf 3440913))) (node (node (lf 97318121824393) (lf 900822190994817082) (lf 97318121824393) (lf 97318121824393)) (node (lf 981897982156300482) (lf 1056810) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16174915757) (lf 111055640870934) (lf 16174915757) (lf 16174915757)) (lf 3211591))) (node (node (node (lf 24740152582149) (lf 3539325) (lf 24740152582149) (lf 24740152582149)) (node (lf 1378133375436881971) (lf 9371783738148436525072) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1089988771796639938) (lf 747672308289945608) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 136905775308983) (lf 1107976775717503014) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14295670937) (lf 819744752848519196) (lf 14295670937) (lf 14295670937)) (node (lf 67624193450027) (lf 9371900852629469298742) (lf 67624193450027) (lf 67624193450027)) (node (lf 52232909905995) (lf 1125976880844193804) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578889951) (lf 1098993765584617522) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 270361) (lf 954857689941966892) (lf 270361) (lf 270361)) (node (lf 1548473) (lf 1157559254183215118) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 111060204470286) (lf 17114587295) (lf 17114587295)) (lf 3490077)) (node (node (lf 1342104577746755594) (lf 1135017068199903304) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14027432077) (lf 141301337702450) (lf 14027432077) (lf 14027432077)) (node (lf 140203907735787) (lf 1126008766681628694) (lf 140203907735787) (lf 140203907735787)) (lf 3440973))))) (node (node (node (node (node (lf 90117) (lf 3457359) (lf 90117) (lf 90117)) (node (lf 33538124898341) (lf 1080976071694614604) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523139599) (lf 141304022384690) (lf 44535523139599) (lf 44535523139599)) (node (lf 1144046262788374734) (lf 1108016358136594454) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 42334217674757) (lf 3473791) (lf 42334217674757) (lf 42334217674757)) (node (lf 31339638579237) (lf 6420178589958019465240) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531287651155116117) (lf 8781397851398063046664) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1117028513516011702) (lf 130853024677926) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 98966516727940) (lf 927831143905607708) (lf 98966516727940) (lf 98966516727940)) (node (lf 16845873339) (lf 8855419042361449857082) (lf 16845873339) (lf 16845873339)) (node (lf 121510733439179) (lf 108861046964236) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204310388959) (lf 1108019656671526962) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1319057) (lf 1144008874291871788) (lf 1319057) (lf 1319057)) (node (lf 1515681) (lf 17247387670) (lf 1515681) (lf 1515681)) (node (lf 663585) (lf 137448483930126) (lf 663585) (lf 663585)) (lf 3490079))) (node (node (node (lf 1155205) (lf 3408225) (lf 1155205) (lf 1155205)) (node (lf 34637770743847) (lf 1135023665269669972) (lf 34637770743847) (lf 34637770743847)) (node (lf 113813078204559) (lf 1071965573770756166) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974449) (lf 1071946878649974820) (lf 1974449) (lf 1974449))) (node (node (lf 43432789811215) (lf 918823943845543952) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772698647) (lf 7600842270470639566876) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 115457848393736) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979483) (lf 9224480013630762303526) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1253401) (lf 878296495940796446) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 141296371154952) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 9224470992137856385036) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 137453047332946) (lf 2105585) (lf 2105585))) (node (node (lf 810742502202319010) (lf 819754099167117364) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 963883583378350274) (lf 11006910500) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 9445732885817342951584) (lf 11006148630) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3244331))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176731410574) (lf 1135039058432458864) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465225) (lf 6051171642093026263048) (lf 5436465225) (lf 5436465225)) (node (lf 8389566549) (lf 137449960325156) (lf 8389566549) (lf 8389566549))) (node (node (lf 1187857) (lf 878288798956634136) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311014) (lf 9371765739143089799212) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568621101254) (lf 78074720927756) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 138005018534075) (lf 945864778902454314) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 14631256222) (lf 1134996726899245086) (lf 14631256222) (lf 14631256222)) (node (lf 8523341879) (lf 891789696731193356) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 90169483231246) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 9224480031222948347974) (lf 3383707) (lf 3383707))) (node (node (lf 100066833784994) (lf 927841589735833654) (lf 100066833784994) (lf 100066833784994)) (node (lf 972891882211819656) (lf 1071947981584711718) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16644636840) (lf 3355787286) (lf 16644636840) (lf 16644636840)) (lf 3391803))) (node (node (node (lf 900812294652559497) (lf 3219847) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686383) (lf 8043465042451602014224) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 1071931485487022088) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511223) (lf 91262820892710) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114910844559497) (lf 981874339165716504) (lf 114910844559497) (lf 114910844559497)) (node (lf 16711622839) (lf 9150666020136072118318) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 8781388846397831544844) (lf 14564384921) (lf 14564384921)) (node (lf 16980549853) (lf 16509747250) (lf 16980549853) (lf 16980549853))) (node (node (lf 10551960966121102950414) (lf 1080956280485314600) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 499761) (lf 9529729038) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 909805195020812302) (lf 6375989279) (lf 6375989279)) (lf 3326231)) (node (node (lf 97318121808009) (lf 1080966176089964602) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921869) (lf 141300800765994) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554170245292) (lf 13288128534) (lf 138554170245292) (lf 138554170245292)) (lf 3408201)))) (node (node (node (node (lf 155659) (lf 3293523) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 1144026468625399884) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197556239) (lf 17248632906) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144045712696787118) (lf 747687700915863588) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 81000834017453136196747268) (lf 734172510832263184) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64324987412517) (lf 9372026936926361485336) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832804051) (lf 74770146476040) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710259515480) (lf 7453376409769309945894) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 116560313417860) (lf 963877533110681628) (lf 116560313417860) (lf 116560313417860)) (node (lf 4094124085) (lf 9372081009808703979598) (lf 4094124085) (lf 4094124085)) (node (lf 14832853195) (lf 134149814779916) (lf 14832853195) (lf 14832853195)) (node (lf 9445881521099734106302) (lf 130855172161606) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 29140078370853) (lf 900815593925050414) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105505) (lf 108860308766742) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 8781559984283183562766) (lf 1827025) (lf 1827025)) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 1080981569252753494) (lf 61026049777679) (lf 61026049777679)) (node (lf 131406606491847) (lf 1157555959674814538) (lf 131406606491847) (lf 131406606491847)) (node (lf 16443662547) (lf 891802890870865956) (lf 16443662547) (lf 16443662547))) (node (node (lf 81605370651179753903570950) (lf 963859940119330832) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 65424633258023) (lf 7822338307344378200092) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 137448081276936) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1702429936701104218) (lf 130849266090026) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 12416393353) (lf 837759151492251678) (lf 12416393353) (lf 12416393353)) (node (lf 16980091061) (lf 945830697196208136) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 78068144324622) (lf 8389369947) (lf 8389369947)) (node (lf 3227907) (lf 135256305746036) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 927840490224205876) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 91270269976614) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 1107975676205760534) (lf 1990851) (lf 1990851)) (lf 3391789))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719401) (lf 1135043456478969976) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 78074452492296) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028083) (lf 9002902910864219226148) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907356971112272592904) (lf 783715955561054232) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825655849) (lf 7822239238048180518958) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 9224011624975863758860) (lf 5973401673) (lf 5973401673)) (node (lf 9298289549712696230074) (lf 1071967769371164714) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164998020239958028) (lf 878297596123529256) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325103) (lf 1071945231396356108) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 9224110705267177717774) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 9224317903835385970762) (lf 3244301) (lf 3244301))) (node (node (lf 22542605918217) (lf 963877534855512118) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500821782538) (lf 1157560355305472038) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1925323) (lf 115454224187414) (lf 1925323) (lf 1925323)) (lf 3408193))) (node (node (node (lf 2885804043) (lf 3342715) (lf 2885804043) (lf 2885804043)) (node (lf 11879653521) (lf 7600761199080276983824) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 6125057697579801018376) (lf 1728595) (lf 1728595)) (node (lf 1684415537923153974) (lf 945847186716180518) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7674638256168252850312) (lf 1144003925751349272) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416524441) (lf 9371765743541136310324) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 91268860657676) (lf 16711885001) (lf 16711885001)) (node (lf 69827243729007) (lf 1071965570347876402) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 12819095695) (lf 783720904101576748) (lf 12819095695) (lf 12819095695)) (node (lf 401441) (lf 891801246435426318) (lf 401441) (lf 401441)) (node (lf 17114587355) (lf 9529868302) (lf 17114587355) (lf 17114587355)) (lf 3473689)) (node (node (lf 11342749833) (lf 918844288233209928) (lf 11342749833) (lf 11342749833)) (node (lf 12249052440094493458444) (lf 141303216980010) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826572574767) (lf 16375513110) (lf 69826572574767) (lf 69826572574767)) (lf 3539273)))) (node (node (node (node (lf 13020446852) (lf 3473749) (lf 13020446852) (lf 13020446852)) (node (lf 12684992677) (lf 1117005968225271886) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300615) (lf 17248977012) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323012656) (lf 7453232293481722200100) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 112711552868493) (lf 756694357259911184) (lf 112711552868493) (lf 112711552868493)) (node (lf 16443187381) (lf 6346391615862070296604) (lf 16443187381) (lf 16443187381)) (node (lf 1098999269854716114) (lf 1107960283043020808) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16712130805) (lf 9224263840848648126502) (lf 16712130805) (lf 16712130805))) (node (node (lf 47832447000599) (lf 1080971123422527516) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074925) (lf 9298239996915272777818) (lf 4094074925) (lf 4094074925)) (node (lf 14967070931) (lf 8781541968785162420236) (lf 14967070931) (lf 14967070931)) (node (lf 2105473) (lf 115462277578826) (lf 2105473) (lf 2105473))) (node (node (lf 2751766533) (lf 954858789453594670) (lf 2751766533) (lf 2751766533)) (node (lf 1728707) (lf 135247849332758) (lf 1728707) (lf 1728707)) (node (lf 1810641) (lf 9224317870850037137422) (lf 1810641) (lf 1810641)) (lf 3326247))) (node (node (node (lf 2617368583) (lf 3260783) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221903) (lf 1144031964036055126) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 1157562559697469558) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1126035163149394130) (lf 1107975676205875236) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 113810124972175) (lf 1080953530431176720) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424633159703) (lf 6862963501421172195358) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631495) (lf 9002920909869565952008) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140467) (lf 13288128554) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 12550660253) (lf 927831144039825438) (lf 12550660253) (lf 12550660253)) (node (lf 9298010295745849426076) (lf 88520081457164) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241820701) (lf 909805195020648462) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 9002920943954426413126) (lf 3318163) (lf 3318163))) (node (node (lf 10846928735012546469894) (lf 963877534721294388) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12101460473106039095304) (lf 11140382753) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 958501) (lf 11140382742) (lf 958501) (lf 958501)) (lf 3195187))) (node (node (node (lf 92919001391241) (lf 3375481) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288702993) (lf 1144052856904466556) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 9002650693891923230728) (lf 7583965201) (lf 7583965201)) (node (lf 139104664330421) (lf 8781559996377811468324) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 79724190736521) (lf 837759151089598488) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639449) (lf 7896134300734210031662) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 891789696731103244) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227619388) (lf 1108016358136594474) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1810589) (lf 900812295390167080) (lf 1810589) (lf 1810589)) (node (lf 12819292319) (lf 738668412871671822) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 7305658328797149446158) (lf 6376087639) (lf 6376087639)) (node (lf 3293455) (lf 9076870056433054236754) (lf 3293455) (lf 3293455))) (node (node (lf 101716168335525) (lf 1135007172595253302) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410416455883) (lf 17247387690) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772262573) (lf 137447141097494) (lf 15772262573) (lf 15772262573)) (lf 3522881))) (node (node (node (lf 15944059559947) (lf 3441021) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439284441139) (lf 7527091316375616405520) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522266157846519826) (lf 7305649318299359805448) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 136905775538359) (lf 891803990382493734) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5570453523) (lf 774708756574732316) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 9371846809433940754486) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 9395585036) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186097745982) (lf 1071967769371164722) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1318945) (lf 918828892922937388) (lf 1318945) (lf 1318945)) (node (lf 1564849) (lf 1071945231530573838) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 1098956382189010958) (lf 14967038111) (lf 14967038111)) (lf 3391773)) (node (node (lf 32438747504683) (lf 963880284506996808) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832738507) (lf 1318962) (lf 14832738507) (lf 14832738507)) (node (lf 1648386740367253550) (lf 945864778902454294) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3293515)))) (node (node (node (node (lf 2483134469) (lf 3473755) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 963886879429279828) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 909835987185123398) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194289) (lf 90163309264932) (lf 16175194289) (lf 16175194289))) (node (node (lf 918828891648401540) (lf 810737552788455440) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16443154597) (lf 7600770212876601507868) (lf 16443154597) (lf 16443154597)) (node (lf 65426915254295) (lf 1107960283043086344) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712114361) (lf 9003083055948826001446) (lf 16712114361) (lf 16712114361))) (node (node (lf 47832447049751) (lf 1144003926019784732) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 9372081028500401651824) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 9002920912068589207564) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056881) (lf 137452510462026) (lf 1056881) (lf 1056881))) (node (node (lf 3557072901) (lf 1080959579020197934) (lf 3557072901) (lf 3557072901)) (node (lf 1468216364308684806) (lf 90163309215777) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 2105561) (lf 9224480000436622770190) (lf 2105561) (lf 2105561)) (lf 3506473))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 131404458745999) (lf 1117012565295038554) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125265038) (lf 630578717978099720) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867061) (lf 115459727441956) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113260302041231) (lf 1144003925214478352) (lf 113260302041231) (lf 113260302041231)) (node (lf 104465954168998) (lf 9371765736944066543656) (lf 104465954168998) (lf 104465954168998)) (node (lf 9076798002144061571270) (lf 9076897037348888281096) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067163867) (lf 16375513130) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 12483543196) (lf 963877533244899358) (lf 12483543196) (lf 12483543196)) (node (lf 4228341791) (lf 88520081686540) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 1125977980355657742) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 9224317901636362715206) (lf 3449251) (lf 3449251))) (node (node (lf 1324087980348203014) (lf 1144013272338382900) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14564270279) (lf 891803996489564198) (lf 14564270279) (lf 14564270279)) (node (lf 16711753897) (lf 1071947978161569814) (lf 16711753897) (lf 16711753897)) (lf 3326259))) (node (node (node (lf 756688309946753156) (lf 3473785) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7583703057) (lf 6420151563962208682000) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 74770146312200) (lf 14027448465) (lf 14027448465)) (node (lf 1135041812513849524) (lf 9076870031144286797860) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 114908697059465) (lf 927831143637172248) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639513) (lf 8855419035764380090414) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 738667307521572876) (lf 8120901657) (lf 8120901657)) (node (lf 16980599029) (lf 13556596786) (lf 16980599029) (lf 16980599029))) (node (node (lf 14832345229) (lf 954855490918711336) (lf 14832345229) (lf 14832345229)) (node (lf 17114325151) (lf 88520215838734) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 9002758783581515202574) (lf 6376054863) (lf 6376054863)) (lf 3457297)) (node (node (lf 11879653543) (lf 918836589504331834) (lf 11879653543) (lf 11879653543)) (node (lf 1053955576194228418) (lf 2105386) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16980222125) (lf 115454224252950) (lf 16980222125) (lf 16980222125)) (lf 3227975))) (node (node (node (lf 42332338626565) (lf 3359103) (lf 42332338626565) (lf 42332338626565)) (node (lf 1378131176279400466) (lf 9372026932528314974224) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 1089990970819895490) (lf 91268592222216) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140204310421687) (lf 1125991174495420454) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12147990661) (lf 837759151358033948) (lf 12147990661) (lf 12147990661)) (node (lf 67623924949035) (lf 9371909859828724056118) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626072694859) (lf 9395650572) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578889919) (lf 1108000964973576242) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 270353) (lf 963864889196724268) (lf 270353) (lf 270353)) (node (lf 1548465) (lf 1107974028549603342) (lf 1548465) (lf 1548465)) (node (lf 9371950412022486253726) (lf 115458251046926) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3359007)) (node (node (lf 1342104577880973322) (lf 1144024267454660680) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14832738445) (lf 141303216980018) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735759) (lf 1107996566926999574) (lf 140203907735759) (lf 140203907735759)) (lf 3457357))))) (node (node (node (node (node (lf 155653) (lf 3195219) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 1117004868713644108) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 13288874054) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788374702) (lf 1126030756914511894) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864371) (lf 7600770210677578252312) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771155) (lf 9002758780282980319240) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050661371592886) (lf 134151559610406) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 116558702772356) (lf 927848736091652124) (lf 116558702772356) (lf 116558702772356)) (node (lf 16845889723) (lf 9372026963314640552008) (lf 16845889723) (lf 16845889723)) (node (lf 138003542139091) (lf 111060070252556) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204310388927) (lf 1126035154961088562) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1351843) (lf 810743601377476654) (lf 1351843) (lf 1351843)) (node (lf 2105529) (lf 1318934) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 7748524301755060109326) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 25841409253391) (lf 1144030864524427348) (lf 25841409253391) (lf 25841409253391)) (node (lf 131406606491851) (lf 1157555959406379078) (lf 131406606491851) (lf 131406606491851)) (node (lf 16174948529) (lf 1107975676205809700) (lf 16174948529) (lf 16174948529))) (node (node (lf 43433863553039) (lf 927831143100301328) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424767508519) (lf 9371729701549977747484) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907527) (lf 130851011411976) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827377979451) (lf 409642) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10330573028833030774806) (lf 783715955963707422) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980091067) (lf 74775448141832) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 9224479999337111142412) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 134156391448686) (lf 3162371) (lf 3162371))) (node (node (lf 774711505958748292) (lf 837768497676632116) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 113263121064130) (lf 17248321572) (lf 113263121064130) (lf 113263121064130)) (node (lf 1990891) (lf 891802890870751254) (lf 1990891) (lf 1990891)) (lf 3260715))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071961176664227982) (lf 1135039060579942512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965263) (lf 6124958618387998687240) (lf 7583965263) (lf 7583965263)) (node (lf 8389566517) (lf 7453376408669798318116) (lf 8389566517) (lf 8389566517))) (node (node (lf 9346855575561) (lf 756694357796782104) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252682399910) (lf 9371783753541599313964) (lf 135252682399910) (lf 135252682399910)) (node (lf 1108007568553951430) (lf 7453124193896525578252) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 138004481663163) (lf 1071965570347876394) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1286173) (lf 1144003926154002462) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 891801246301208588) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 7453223274187839537166) (lf 16980353237) (lf 16980353237)) (node (lf 3424519) (lf 8781596046065551425610) (lf 3424519) (lf 3424519))) (node (node (lf 100067236438178) (lf 927848737836482614) (lf 100067236438178) (lf 100067236438178)) (node (lf 1663051) (lf 1157555957258895398) (lf 1663051) (lf 1663051)) (node (lf 136355549610152) (lf 344086) (lf 136355549610152) (lf 136355549610152)) (lf 3506491))) (node (node (node (lf 1006739467) (lf 3244411) (lf 1006739467) (lf 1006739467)) (node (lf 11879686313) (lf 9297843639466133225488) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 1098953083653898248) (lf 14027399313) (lf 14027399313)) (node (lf 66528440148023) (lf 11140415526) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6493974569610265067656) (lf 1080953530968047640) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416622761) (lf 9298239972726016966702) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 9076536751577721241612) (lf 14564368585) (lf 14564368585)) (node (lf 16980549821) (lf 16778215474) (lf 16980549821) (lf 16980549821))) (node (node (lf 10551960982613844549654) (lf 1116985077504344104) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 499745) (lf 10805690382) (lf 499745) (lf 499745)) (node (lf 8523603999) (lf 945833992576647182) (lf 8523603999) (lf 8523603999)) (lf 3375385)) (node (node (lf 11879653541) (lf 1116994973108994106) (lf 11879653541) (lf 11879653541)) (node (lf 51132458688525) (lf 115459526115370) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554572898476) (lf 13556596758) (lf 138554572898476) (lf 138554572898476)) (lf 3424585)))) (node (node (node (node (lf 1161938600137375748) (lf 3342675) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11879686309) (lf 963883580894396494) (lf 11879686309) (lf 11879686309)) (node (lf 61028197523471) (lf 14094180434) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974385) (lf 747687701452734500) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787525) (lf 878287698908119056) (lf 112709673787525) (lf 112709673787525)) (node (lf 11363716799950966136882) (lf 9372062965723380514840) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443416787) (lf 9127149576) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445950812216) (lf 7748524314949199642662) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 17044108140563) (lf 981874339434151964) (lf 17044108140563) (lf 17044108140563)) (node (lf 4094124077) (lf 9372026969911710318676) (lf 4094124077) (lf 4094124077)) (node (lf 16846135515) (lf 135249326424076) (lf 16846135515) (lf 16846135515)) (node (lf 9445881521099733975230) (lf 134153707094086) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 24741763391493) (lf 918829992434565166) (lf 24741763391493) (lf 24741763391493)) (node (lf 9445588753034933305504) (lf 111061479538710) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 9076707889463073259534) (lf 2105567) (lf 2105567)) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 1080981571400237142) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609439662223) (lf 1157555960211685458) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846348531) (lf 909817289648783396) (lf 16846348531) (lf 16846348531))) (node (node (lf 81605370723237347941498886) (lf 963877532305375248) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65424633258007) (lf 9298077833243826683932) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 7453376393276635529224) (lf 119311441748167) (lf 119311441748167)) (node (lf 1702429936701104186) (lf 134148203626538) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 14563877001) (lf 878304192522305566) (lf 14563877001) (lf 14563877001)) (node (lf 12684992669) (lf 1157559253780561928) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 78068681195534) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 137455329034356) (lf 3252619) (lf 3252619))) (node (node (lf 30239724216359) (lf 927848737702264884) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 141298384584742) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990819) (lf 1125990074983677974) (lf 1990819) (lf 1990819)) (lf 3457325))) (node (node (node (lf 84122371432581) (lf 3277175) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288719377) (lf 1135043458626453624) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 7305550239107557474312) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028053) (lf 9076689887159191650340) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849072140) (lf 878297595049787416) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655833) (lf 8855256906177794457646) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 738667307118805004) (lf 8120901719) (lf 8120901719)) (node (lf 9372076526007534436538) (lf 1107996566926999594) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10478164998020239958028) (lf 810740302842593320) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325087) (lf 1157559254048997388) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 747675606287958030) (lf 16980353181) (lf 16980353181)) (node (lf 3293453) (lf 9076870052035007725642) (lf 3293453) (lf 3293453))) (node (node (lf 89462576903014139050622984) (lf 981884785264377910) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1486230763086635018) (lf 1157562554328760358) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16846282987) (lf 130849266024470) (lf 16846282987) (lf 16846282987)) (lf 3440961))) (node (node (node (lf 5033287691) (lf 3375485) (lf 5033287691) (lf 5033287691)) (node (lf 16174686377) (lf 7895909104260166680592) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 738665108498317320) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684412239320891446) (lf 1098969576328478758) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7674638256168252833928) (lf 734173611149213724) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622825) (lf 9372026952319524274228) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 7305658327697637818380) (lf 14564270233) (lf 14564270233)) (node (lf 69827243728991) (lf 1098987168514752562) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 14966579343) (lf 810742501865848876) (lf 14966579343) (lf 14966579343)) (node (lf 96718788214909369626001440) (lf 909815644944941070) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 891790796242960398) (lf 14967070879) (lf 14967070879)) (lf 3490073)) (node (node (lf 11879653513) (lf 927851485340483656) (lf 11879653513) (lf 11879653513)) (node (lf 1495245659191222284) (lf 141303619682346) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 62129856700463) (lf 16509747222) (lf 62129856700463) (lf 62129856700463)) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 11611185293) (lf 1135020366734786638) (lf 11611185293) (lf 11611185293)) (node (lf 131405666967755) (lf 16509747233) (lf 131405666967755) (lf 131405666967755)) (node (lf 1657395039200477232) (lf 8781397866791225835556) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 112711552966797) (lf 774708755769425936) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058213) (lf 6420178592157042720796) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 9127215112) (lf 1761367) (lf 1761367)) (node (lf 16712130777) (lf 8781559997477323096102) (lf 16712130777) (lf 16712130777))) (node (node (lf 30238650327059) (lf 1116982328255512604) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094074909) (lf 9372026973210245202010) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356811) (lf 9002902897670079692812) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056895) (lf 130855440597066) (lf 1056895) (lf 1056895))) (node (node (lf 29140078338053) (lf 963865988708352046) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630279) (lf 135248588226582) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 9003083042754686468110) (lf 2105565) (lf 2105565)) (lf 3408169))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 105015105872015) (lf 1144031966183538774) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 5239505895649074839560) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 1125990074983792676) (lf 2007157) (lf 2007157))) (node (node (lf 113811198713999) (lf 1116982327450206224) (lf 113811198713999) (lf 113811198713999)) (node (lf 93696104730989123407757334) (lf 7600842271570151194654) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068499) (lf 9002956938666584981512) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204713140443) (lf 13556596778) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14698143901) (lf 954852741804097566) (lf 14698143901) (lf 14698143901)) (node (lf 1564735) (lf 76974471168012) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 945833992576483342) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 9076707920249398837318) (lf 3326211) (lf 3326211))) (node (node (lf 1324087980348211239) (lf 1080962877555081268) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1477229061658451976) (lf 11141128230) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16712081609) (lf 891803990382395414) (lf 16712081609) (lf 16712081609)) (lf 3227955))) (node (node (node (lf 110511187435657) (lf 3408249) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703085) (lf 5829855753602429288464) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 738665108095549448) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863572) (lf 9076707901557701165092) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 97316511015053) (lf 878304192119652376) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639541) (lf 9150512897748741242926) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 909804095509020684) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 1108019656671526954) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12684861581) (lf 918826693899681832) (lf 12684861581) (lf 12684861581)) (node (lf 17114325175) (lf 1157515273717448718) (lf 17114325175) (lf 17114325175)) (node (lf 6376087631) (lf 7453232281387094294542) (lf 6376087631) (lf 6376087631)) (node (lf 3375377) (lf 9224480037820018114642) (lf 3375377) (lf 3375377))) (node (node (lf 92919941079177) (lf 1144014371850010678) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206509478091) (lf 344097) (lf 129206509478091) (lf 129206509478091)) (node (lf 16980517069) (lf 409622) (lf 16980517069) (lf 16980517069)) (lf 3547567))) (node (node (node (lf 24740152582155) (lf 3473789) (lf 24740152582155) (lf 24740152582155)) (node (lf 30240126951443) (lf 7896026197850478526480) (lf 30240126951443) (lf 30240126951443)) (node (lf 120410953392339) (lf 7453223270889304653832) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672215) (lf 1071947978161668134) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12147990681) (lf 783715955829489692) (lf 12147990681) (lf 12147990681)) (node (lf 67624059232299) (lf 9371864823832450269238) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398278219) (lf 909804095509184524) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138711701987074490430) (lf 1107996566926999602) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 270367) (lf 927836092177694764) (lf 270367) (lf 270367)) (node (lf 1564833) (lf 1157555955648282638) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 1107963581577969678) (lf 17114587343) (lf 17114587343)) (lf 3440925)) (node (node (lf 1342104577880981547) (lf 1080973872671359048) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 121509793849485) (lf 2105394) (lf 121509793849485) (lf 121509793849485)) (node (lf 1648379043718479918) (lf 1071965570347876374) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3342667)))) (node (node (node (node (lf 9463472261) (lf 3539291) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349415) (lf 981901277938794580) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967695) (lf 1157536168196784198) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194321) (lf 11006197796) (lf 16175194321) (lf 16175194321))) (node (node (lf 918828892453707908) (lf 819744752043212816) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1098981675520925860) (lf 7895918118056491204636) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52232641470535) (lf 1125974681821003784) (lf 52232641470535) (lf 52232641470535)) (node (lf 16711884985) (lf 9076870032243798425638) (lf 16711884985) (lf 16711884985))) (node (node (lf 84022336846697872777953286) (lf 1144021518205829148) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8389107741) (lf 9372081032898448162936) (lf 8389107741) (lf 8389107741)) (node (lf 14698569931) (lf 9076707888363561631756) (lf 14698569931) (lf 14698569931)) (node (lf 2105599) (lf 130855977467986) (lf 2105599) (lf 2105599))) (node (node (lf 10773132750418941878276) (lf 1116988376039227438) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1468220762355195910) (lf 90168610930724) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1777825) (lf 747687700647411734) (lf 1777825) (lf 1777825)) (lf 3522857))) (node (node (node (lf 79187223900077411688054791) (lf 3408241) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 855780697969049742) (lf 1135026963804553306) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781650092016033906830) (lf 76974940848136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121131093) (lf 130852890460196) (lf 8121131093) (lf 8121131093))) (node (node (lf 113261375783055) (lf 734172511369134104) (lf 113261375783055) (lf 113261375783055)) (node (lf 1107989974287311014) (lf 9372026945722454507560) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 999917878962176198) (lf 9224479997138087886856) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139105067032763) (lf 16509747242) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14631026844) (lf 981874339568369694) (lf 14631026844) (lf 14631026844)) (node (lf 8523341883) (lf 76974471397388) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 6125057700878335901710) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 9076870049835984470086) (lf 3482023) (lf 3482023))) (node (node (lf 100617059377319) (lf 837769597188259894) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490512009) (lf 909818394999078950) (lf 13490512009) (lf 13490512009)) (node (lf 16644964552) (lf 1098969576328445974) (lf 16644964552) (lf 16644964552)) (lf 3424565))) (node (node (node (lf 900803498022609028) (lf 3506553) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879702701) (lf 6641512492847125954576) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 9126985736) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982617780) (lf 9224443983734231646244) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 114910844559503) (lf 954852741401444376) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639157) (lf 9150566940944269787182) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 738667308058443788) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245789) (lf 14093533234) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14832607389) (lf 963862690173468712) (lf 14832607389) (lf 14832607389)) (node (lf 9371806279240076607646) (lf 141296773971982) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604055) (lf 9076545759876487626766) (lf 8523604055) (lf 8523604055)) (lf 3490065)) (node (node (lf 101716168335497) (lf 927843788759089210) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053962173263995074) (lf 108862456250410) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 138554573144268) (lf 130849266090006) (lf 138554573144268) (lf 138554573144268)) (lf 3260743))) (node (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (node (lf 1378133375302656018) (lf 9372080975723843518480) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 1089990970954113218) (lf 7305658325498614562824) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140204310192311) (lf 108862791794726) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14295474309) (lf 900809546141335580) (lf 14295474309) (lf 14295474309)) (node (lf 94905178124558541550665770) (lf 9372026953419035902006) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765570287955625001034) (lf 909804095509250060) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 140204578824415) (lf 1126015363751493682) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1319071) (lf 963877534184423468) (lf 1319071) (lf 1319071)) (node (lf 1548449) (lf 91270269943830) (lf 1548449) (lf 1548449)) (node (lf 778333) (lf 130851414065166) (lf 778333) (lf 778333)) (lf 3408159)) (node (node (lf 1417261) (lf 954875282128011340) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 141303619682354) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203907735727) (lf 1071972167417741334) (lf 140203907735727) (lf 140203907735727)) (lf 3490125))))) (node (node (node (node (node (lf 90119) (lf 3227987) (lf 90119) (lf 90119)) (node (lf 33538124898317) (lf 1135019267223158860) (lf 33538124898317) (lf 33538124898317)) (node (lf 43435743043599) (lf 17248600134) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080995317913600174) (lf 1108019656671526934) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538661834789) (lf 7600842268271616311320) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564368595) (lf 9076545756577952743432) (lf 14564368595) (lf 14564368595)) (node (lf 1144050111280234678) (lf 135251071254566) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 116560313417880) (lf 954852741669879836) (lf 116560313417880) (lf 116560313417880)) (node (lf 137451705696443) (lf 9298113888429124780108) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832853203) (lf 115458116829196) (lf 14832853203) (lf 14832853203)) (node (lf 140204310257855) (lf 111063962566726) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1368227) (lf 819750800632234030) (lf 1368227) (lf 1368227)) (node (lf 1450145) (lf 108856349040662) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 8781541969884674048014) (lf 1827037) (lf 1827037)) (lf 3178789))) (node (node (node (lf 1351813) (lf 3473761) (lf 1351813) (lf 1351813)) (node (lf 61026049810471) (lf 981902377450422358) (lf 61026049810471) (lf 61026049810471)) (node (lf 122609439694991) (lf 1126008766681628705) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577896691) (lf 1125990074983727140) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863667727) (lf 927848735286345744) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638307680295) (lf 7896026204447548293148) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641372183) (lf 134149546344456) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727731871803) (lf 111055640870954) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107210760) (lf 810737553727979550) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058221) (lf 909801896485855240) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 738668406630432782) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 135255903092846) (lf 3195139) (lf 3195139))) (node (node (lf 810740302977712260) (lf 900818892459933748) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 117661167575234) (lf 891802890870751265) (lf 117661167575234) (lf 117661167575234)) (node (lf 1925315) (lf 909817289648668694) (lf 1925315) (lf 1925315)) (lf 3309867))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450033) (lf 1144046257687216240) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 639585916695986184) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 7748524313849688014884) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26939175837705) (lf 774708756306296856) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 9371756733043346669614) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 8781289767206029213708) (lf 1777753) (lf 1777753)) (node (lf 9372081034555501134042) (lf 1107994367903711274) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1279072873855819788) (lf 774711505823563816) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 8523341855) (lf 945844441829752844) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 8781388847497343172622) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 9002956974950468698186) (lf 3211529) (lf 3211529))) (node (node (lf 1384489) (lf 954863187500105782) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 1157559255793827878) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958123) (lf 108856349114390) (lf 1958123) (lf 1958123)) (lf 3350935))) (node (node (node (lf 2885787659) (lf 3277179) (lf 2885787659) (lf 2885787659)) (node (lf 11879686289) (lf 5829873768000938803216) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 1107960283042856968) (lf 16174948497) (lf 16174948497)) (node (lf 69826975031351) (lf 891803990382428198) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674566190327676371080) (lf 1116982327987077144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416622745) (lf 9372062977818008420398) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 9224110704167666089996) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345000124) (lf 909835981346619442) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551960982613844549646) (lf 1134999476013858856) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 466993) (lf 17248141326) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 1071934784022069262) (lf 14967070935) (lf 14967070935)) (lf 3408153)) (node (node (lf 101716168319113) (lf 1144016570873266234) (lf 101716168319113) (lf 101716168319113)) (node (lf 1495245659191222346) (lf 141301337702442) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1957999) (lf 14093533206) (lf 1957999) (lf 1957999)) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 11879686285) (lf 963883583041880142) (lf 11879686285) (lf 11879686285)) (node (lf 100949364644900102929465358) (lf 17248927854) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657395039200723024) (lf 91270471270436) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 95118293082253) (lf 734173610343907344) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363716799950966136868) (lf 9372080980121890029592) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443449557) (lf 891787497708011528) (lf 16443449557) (lf 16443449557)) (node (lf 13872528070710259286072) (lf 8781541983078813581350) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 30238650343447) (lf 981891931620196380) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 9372081013107238862932) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 137448349712396) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099197104318) (lf 135253218738246) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3020234789) (lf 927837191689322542) (lf 3020234789) (lf 3020234789)) (node (lf 1630403) (lf 141301337702422) (lf 1630403) (lf 1630403)) (node (lf 1826977) (lf 8781596013080202592270) (lf 1826977) (lf 1826977)) (lf 3260711))) (node (node (node (lf 4764803079) (lf 3211631) (lf 4764803079) (lf 4764803079)) (node (lf 97318524477583) (lf 1117010366271782998) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 1108019657409740916) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 945846087204618276) (lf 16577880275) (lf 16577880275))) (node (node (lf 81605370723245044522893318) (lf 981874338628845584) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34638307581975) (lf 9298113862040845713436) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415315) (lf 9224263824355973709832) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702428837122097210) (lf 135247849472042) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14564139161) (lf 900809546275553310) (lf 14564139161) (lf 14564139161)) (node (lf 16980091053) (lf 639588115115261964) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 9529638926) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 137455463252086) (lf 3260675) (lf 3260675))) (node (node (lf 25841275035655) (lf 954862087988478004) (lf 25841275035655) (lf 25841275035655)) (node (lf 1477229061658452038) (lf 91270270042150) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1597603) (lf 91262283989014) (lf 1597603) (lf 1597603)) (lf 3457327))) (node (node (node (lf 92918464454789) (lf 3309943) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583703087) (lf 1144050655733727352) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 7453124191697502322696) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028021) (lf 9224263839749136498724) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907429036952849072136) (lf 810737553325326360) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639543) (lf 9150404811357684154414) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 76968632696844) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 1071972167417741354) (lf 2072701) (lf 2072701))) (node (node (lf 1286285) (lf 819747502097350696) (lf 1286285) (lf 1286285)) (node (lf 17114325179) (lf 1107974028415385612) (lf 17114325179) (lf 17114325179)) (node (lf 9298154428528259072156) (lf 747675606824828942) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3211535) (lf 9076897073632771997770) (lf 3211535) (lf 3211535))) (node (node (lf 10920724719606218145800) (lf 1080963977066709046) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1486237360156401674) (lf 10804936746) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16040943819) (lf 134148203560982) (lf 16040943819) (lf 16040943819)) (lf 3473729))) (node (node (node (lf 5033517067) (lf 3391869) (lf 5033517067) (lf 5033517067)) (node (lf 16174686353) (lf 6862963493724590800912) (lf 16174686353) (lf 16174686353)) (node (lf 1522263958689046546) (lf 738665109035188232) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1684415537855774774) (lf 1107976775717437478) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 3422740499) (lf 878288799225069596) (lf 3422740499) (lf 3422740499)) (node (lf 16711622809) (lf 9372080995515052818484) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 7453232280287582666764) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634747966) (lf 1107994367903711282) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14966841503) (lf 819749701120606252) (lf 14966841503) (lf 14966841503)) (node (lf 1564861) (lf 1157536164438687758) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 909805195020877838) (lf 14967038159) (lf 14967038159)) (lf 3522841)) (node (node (lf 12416524425) (lf 954873083104755784) (lf 12416524425) (lf 12416524425)) (node (lf 14027432139) (lf 141303753916458) (lf 14027432139) (lf 14027432139)) (node (lf 69826438094895) (lf 16778215446) (lf 69826438094895) (lf 69826438094895)) (lf 3244363)))) (node (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 12684992653) (lf 1135020368882270286) (lf 12684992653) (lf 12684992653)) (node (lf 114912858300559) (lf 17248993398) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974511) (lf 9076545771971115532324) (lf 1974511) (lf 1974511))) (node (node (lf 774704907479523460) (lf 878296495001272336) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 134702859460773) (lf 6715326497336932417564) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587207) (lf 891787497708077064) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130745) (lf 8781596026274342125606) (lf 16712130745) (lf 16712130745))) (node (node (lf 47830836371475) (lf 1134996726765027356) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107765) (lf 9372063002007264231514) (lf 8389107765) (lf 8389107765)) (node (lf 14967070923) (lf 9076689873965052117004) (lf 14967070923) (lf 14967070923)) (node (lf 1056893) (lf 134153975529546) (lf 1056893) (lf 1056893))) (node (node (lf 3557138469) (lf 963877534318641198) (lf 3557138469) (lf 3557138469)) (node (lf 47834058006599) (lf 141303753916438) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 9076870019049658892302) (lf 1810593) (lf 1810593)) (lf 3424553))) (node (node (node (lf 2617434119) (lf 3309935) (lf 2617434119) (lf 2617434119)) (node (lf 131404458746023) (lf 1080983768276009050) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781587041621250719886) (lf 630578716099051528) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389599349) (lf 108862657576996) (lf 8389599349) (lf 8389599349))) (node (node (lf 113811198828687) (lf 1134996725959720976) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802102669479) (lf 9372026940224896368670) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 9003083039456151584776) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204713140411) (lf 14093533226) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 14698373277) (lf 954870333990141982) (lf 14698373277) (lf 14698373277)) (node (lf 4228341815) (lf 747686058225090572) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 1071934784021905422) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 9224281872839343685702) (lf 3350935) (lf 3350935))) (node (node (lf 1324083581899038726) (lf 1116991674574110772) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 14027399367) (lf 17248337958) (lf 14027399367) (lf 14027399367)) (node (lf 16712081577) (lf 909818389160312854) (lf 16712081577) (lf 16712081577)) (lf 3277107))) (node (node (node (lf 110512261177481) (lf 3424633) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288670225) (lf 6198790635077291409424) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 747672307484508168) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982863540) (lf 9224281854147646013476) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 114908697059469) (lf 900809545872900120) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825541145) (lf 9298086850338686091310) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 1071933684510277644) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227422780) (lf 1126034055449444394) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14832345229) (lf 927833893154439208) (lf 14832345229) (lf 14832345229)) (node (lf 12819226783) (lf 747686058359308302) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 7748380186566983991310) (lf 8523604059) (lf 8523604059)) (node (lf 3408145) (lf 9076897093423981297774) (lf 3408145) (lf 3408145))) (node (node (lf 11342766245) (lf 1144021519950659638) (lf 11342766245) (lf 11342766245)) (node (lf 129207314800843) (lf 1318954) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517037) (lf 108856349179926) (lf 16980517037) (lf 16980517037)) (lf 3162439))) (node (node (node (lf 42333143932939) (lf 3506557) (lf 42333143932939) (lf 42333143932939)) (node (lf 32439284424723) (lf 9371765723749927010320) (lf 32439284424723) (lf 32439284424723)) (node (lf 981902380739748034) (lf 8781388844198808289288) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204444672183) (lf 1098969576328544294) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14295474329) (lf 810737553593761820) (lf 14295474329) (lf 14295474329)) (node (lf 34638576115755) (lf 8855392018564662329398) (lf 34638576115755) (lf 34638576115755)) (node (lf 67626206978123) (lf 1107962482066276364) (lf 67626206978123) (lf 67626206978123)) (node (lf 140204578889967) (lf 1071972167417741362) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 270365) (lf 927848737165393964) (lf 270365) (lf 270365)) (node (lf 2105535) (lf 1098956383061966862) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 108861181181966) (lf 14966972575) (lf 14966972575)) (lf 3473693)) (node (node (lf 1342097980676988938) (lf 1117002669690388552) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 13758980237) (lf 108862456250418) (lf 13758980237) (lf 13758980237)) (node (lf 1648386740299874350) (lf 1107994367903711254) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3391821)))) (node (node (node (node (lf 1122437) (lf 3318163) (lf 1122437) (lf 1122437)) (node (lf 26941189349391) (lf 1080980469741125716) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609439695047) (lf 945864778902454305) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175194289) (lf 891802890870800420) (lf 16175194289) (lf 16175194289))) (node (node (lf 1171471) (lf 837759150552727568) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 8855148809891132719132) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 108860778528776) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812229816) (lf 9224443984833743274022) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84023517546404981246148614) (lf 756694358199435294) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685107381) (lf 725156514947497992) (lf 12685107381) (lf 12685107381)) (node (lf 16846119123) (lf 9224281840953506480140) (lf 16846119123) (lf 16846119123)) (node (lf 2105597) (lf 134154512400466) (lf 2105597) (lf 2105597))) (node (node (lf 99517413531813) (lf 1135002774548742190) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757849094) (lf 11006148641) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 2105553) (lf 90162772344854) (lf 2105553) (lf 2105553)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410598) (lf 1144034163059310682) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1712209) (lf 7305541231908302716936) (lf 1712209) (lf 1712209)) (node (lf 8121131061) (lf 134151425392676) (lf 8121131061) (lf 8121131061))) (node (node (lf 927837191354318991) (lf 878287699444989976) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135252682408119) (lf 9372062974519473537064) (lf 135252682408119) (lf 135252682408119)) (node (lf 1108007568621101266) (lf 6051171644292049518604) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204578791643) (lf 16778215466) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 119859250970780) (lf 1080953531370700830) (lf 119859250970780) (lf 119859250970780)) (node (lf 4228309039) (lf 9395511308) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 738668407033200654) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 9224444002425929318470) (lf 3514795) (lf 3514795))) (node (node (lf 819750800968704162) (lf 900819991971561526) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 14027399305) (lf 1157540564095877158) (lf 14027399305) (lf 14027399305)) (node (lf 16644964520) (lf 1107976775717404694) (lf 16644964520) (lf 16644964520)) (lf 3359031))) (node (node (node (lf 900812294115631236) (lf 3539321) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879702697) (lf 6862873421732043227152) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 891787497707847688) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 9076897052742051069988) (lf 2023543) (lf 2023543))) (node (node (lf 97316510998665) (lf 963859940656201752) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639145) (lf 9298140893534214635566) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 90169349013516) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245757) (lf 15972810802) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1302559) (lf 963877533915988008) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 88520215904270) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 78068681359374) (lf 6376054815) (lf 6376054815)) (lf 3211543)) (node (node (lf 12416524455) (lf 954865386523361338) (lf 12416524455) (lf 12416524455)) (node (lf 1053962173398212802) (lf 108860308766762) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554573144236) (lf 134148203626518) (lf 138554573144236) (lf 138554573144236)) (lf 3293511))) (node (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (node (lf 1378133375436873746) (lf 5829873772398985314328) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1744981) (lf 7453232278088559411208) (lf 1744981) (lf 1744981)) (node (lf 1144050661371822294) (lf 111061815083046) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 14295670941) (lf 900827138327379996) (lf 14295670941) (lf 14295670941)) (node (lf 11585104751533025091634) (lf 9372062982216054931510) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12765696389844770185298) (lf 1107962482066341900) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 140204578824383) (lf 1108016358136594482) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1319069) (lf 1080958479508570156) (lf 1319069) (lf 1319069)) (node (lf 2105533) (lf 141298384551958) (lf 2105533) (lf 2105533)) (node (lf 761889) (lf 134149948997646) (lf 761889) (lf 761889)) (lf 3440927)) (node (node (lf 26941055131685) (lf 963882481382768716) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 135247849472033) (lf 1695823) (lf 1695823)) (node (lf 132507191861423) (lf 1108000964973576214) (lf 132507191861423) (lf 132507191861423)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p38069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0c2de4afd8e461c840f085be95f721543484af98536009c0d440578b3e0e2c1c4805701d92bce391872103ae16fa575c2bd15770aac1474aa98e461c8438f8657151316942ee4a778ee621c43b34a0b82ee14e418e86d910ee1cfc3bc814a90831cf442048578e3a215c5058a090025215e38f87230bca008c013838906fe08623f3c85b0f7b210c3f3479d8fca216441f43678e821e7216cc7230e4216f2147c71d0e422bfc38f859b0b2a16343de828f099a134c26d8afb15f22a2424980f90cae189c25f428f8f7a1c7c38e872115fe2c042cd8595051e18d431c849315f10a3e38e872115fe1c8c57e871f16021c4c2cf838b07120a3c55481770a720c7482a86d906ce0b6416d886f10ee2aec54487390e7e20f43bc8615029a113c229807115e629dc02c80ec851f1c8c38f828f0bba177c38e872115fe2bf438990670d22215442b885d0e721cec39f886f107e1db45758a8902f204a401f8c3114ee41a612d84530c292bae38f871d16021c4c07b80f515f22bac29883170db1419e16d82d5151203d45755055863a14e434886d910aa3e2e438886e9863167c1c58389012603b257ac63909a614c43488481101e21523dec7bd15e31c8439185be8f7b1ef44ebc62b1f151ef638e87230e3e0a3c2ef83850f7a402457547bd8e3a1c8457f871f160218ec60947ad8f7a2164439428f8e3a1c8457f871f1602275438989d70312009c3d68aeb035218ec18b82d50ba60a3c57a87bd0a6a1cec43986d88f5b275c61887ad0b92172c38e872115fe1c8c38f8b010b3e0dfc1bb830715e22fb431c8af9207217940cf85be9863169482a49d793ae172c561c7230e3e167c2ca838906fe08641fe85e493af008c38e89d513ae004a3d6c0230b9201c438e872115fe1c8c57e871f160227541bf83770312085456181a904aa0c6c10487ad060e1cf4578877717da18e457c80f901fe2a2455481790a7205325f6cc3117da0bec5fe50658a720c74831c1490ef21cfc43b86d8a0c301b41e6505f85f63e6e0798f9aa0bb1c8c38f85c70bb9416e1838142a0b311cc404c00d101220d4397505789f611c282ac7210e3e0a6c32b50538e3a15d42d1505184ca067c0f8504f899a1c64167833f0cca408a826d0210f990ea61c783a8a09711741e1501fa03e0532824ccf3044a33aa80dc5852036120a822c7150a4e1aa42c290450de1411e2c28fdb208b404c41048c39182230c009502386da408c3e6503385aa1c64819487b90f621f4436504389ca0422819c30b0d5240ca820c17f06460d241c64f5d87020dc47ae4a83814a028c541503f8c5216c281bc457206d40f63ec839ca07716342c7838ca073150c1fe5037a05a0f0a81ac3d308692a1654280a1150d1f2e3e5836ca0671bc480ad01506d940c60c2818703e140be0a78d0ca05b0e3c009502b8c5a19fa546c7150e322a32814c2fb04fd409e3a0882ca04b06f415d4abf8e2a1c6455f50238d1e408639d8856a03f16143b9887110451eae43887aaa03b07c40e2c1870389406e411880f90e2203a414c73f1052161272cce4d0942396280cc58908691ff641587fca02f0b24333836d1fb640563e4901390fa21ea3afc8630ebd40462e485e2a01f0994193819f043140360c08ff10b360e32805c62d0b6140260cf9007864e0a72802c2e50205400e1938265071940062e485b097a72f4c5e7838c9fff1bfc3024ffd97562eb41c641d3830a0a440e981a69ff711cc7d8cfb10ebd3fe61758ff49fef20d43d24ff589d23fc27bdc3cd1ef607e27f9c18109da04c27f8c18102611e2e7d8878a9fdf1fbc4034869903e21a27f6cfe30fb53fae00b8cf29fd33ecc2394fe7872234127f2c0af0f1a3f8e42587508e531f6439487ed07991f0643e87c09fc317342d84fdf8d261a0a7eec6f70d0d1cb63a8872d0f1a06da1d1c38f07451bd638a85610de93f6e38a86f49fb321c43b94fd78e36184c7eac36d1082210c3e74fd3900e219642588649fa320ec3ffc87d0ffd3f3e7bd8f7e9f9b07dc7e5cf810f411d8641a876096bb089c1158b5c8fbf207c3ef4fc987a23f1e7bd81fa9f8b01ac11281fa8f531f840fd87378e6e1ea27e1c7a70e670034398c7330e611e4e39b87929f831e4c1cf87370fc11d3e431874e9f273e4c0dd4fbf80761c8c39085bd0b7e0eac0e3839b036e1f7c40f87909f7b071c0dc4fbb804e004a7dcc4731f6f3ecc1cf4fb58e461c743014fb38fb23ec643188048fdf212c3f74faf98262e962d98ba49f5b0aac13f479f8f0e1e7a7d5c10100253ea6155849f1f353e9e31d86391f4b09f47d1cf9908e1202e40f880a9f4320d44044f9f807606e27cec22703ed3e6e239827f1f33202c40f87b89f2f00cc11581ba9f2b06e47c9c78b0e521ecc13f4f918f66218c01b878b037121861548b968f0f21843c34f8f87c217727c6c28b04f91d2643087489f171c8438f848d0ca93e2641a87b69f0f00343f78f8590961caa7c1c0d301793e067b381b69eff01bc1e74f7d9ef20f427bdc7a71ef3207c3f94f77880a3dd61e88f73873e3dbc3f64ae18e421c7425b867e95b71c8c38e8adb15c217a41e84f718f4e07ea7b7c8630fb11e8e42587a29edb00ec7b5c1bb1ed31e847b3c8630f153d96202839e9ec700ec0dd4f6181e603bc5c74f5f87120ddc7aec18704793d6e22782590c25) (ReplayFast.packedGroup 6 0x219a581cb13160630925d6cbad044a08ac5f54bada11a2eb2615c39f183b3dbc3d04b138816103460e4b03880e30aa07dc7230e3e03ec58986a516053dee1cf85f510621f6a5bfcb7f073d20c6425883098073e1c1e84bb183761cc600687310f212e6660182a917312c4601d8b1096ff1f6c3758b79909620c42fb4b55840a07e2590c4a100722cb2430cb2116fe21841568bb0969b1ac47e98472965b0e7c3ecc00d0fb2218c3934b2390c640f2590c86105560acc5c14b1d85563e4a575cbef07120ddc1c2837f1ffa2bac5e94b1b8dd617da58cc7ed0bee20be431882e962b0ffc1e84b119f8206ea587c495073d2c360378f7a96173f3c0fc47eb8bde17b407d4751815e00347c287508edf1fac3b74b098bea0f347bc8836960315ac3884aff8ae212ea57dcf6903e91dee09581088ee3119c13780ea86c7115481a414b82ce1dec43e87550ee203341b1814a95df117429e85a28c271c6c3094ae9830205c2560c46501d12ae632985450dcd2ade18e86d68afb15fc2be811114920594547d07b0ec92a2e26f856f08ae168a53ec5c70c1529ee2da85b700bd294e22483ec903b161483f8168876313441d8478582ca13fc40e87849493133c0888124834f009c0d3414d82f601fc29b814c8e7705dc18c807d02990e2e3158393091a11ea16cc053017104c653d8afb0e3a1c7c09883890e460dfc1bb85e50432417457982d88263167c1c4838b01da04c438f87230b2a0dfc1bb83fd0b962bfc21180bd1f6a08fc579873e85b308fc8428ae88263294c0988b55149216cc5bc413195160e2c2cd838505b20ef40988a531492166c2ca838506fe1cec249829d15dd1cee38f871d151e1c7438f859f07120e2c54582d9077a03ac53e858d070a0ddc0b88ab90142028c5748b0b07422c4455b81110e762c8c5808043058606f45604aef8e3a1c7c5778a8b05b20ef42cf8389071603ac53e8a490e422c745878641165a03145a68b0580460422529c71f0e3a294c5288fba956f18bc55b4ae18c5e2b823f5c7d50fd52bee38f871d14a2294c27e4af18b3e166c1e14aed908a1d76415875c957b096c22980cc956f1c8438e867e956307c45784a4994f62924545c71f0e3a2944529908e95133eac32a4a7b8e3a1c7c5288a5320e129de0bb906494932924544859f0b2a0ff42e590808e771c7c38e906b0e762c42524c38f07120dfc437c21910af06147dd477982f20b6c26d812521121a423b9c8770e8720ac3bc47418c4e16c239dc113172d1ce61c785b08e271d043c241019faa185207dc71d0e461ce439d909101f61c4c5a640fb8e3a1c8c0808ab1148e292400987210e3e03ec07e865c8e271c4c38e87230b3e0e241c5909101da29ec39d859502022ac4524859b165a03145bc87431516011458283fd0786172c21183df026a02ea3a1c59b070a3fc239dc71d0e460404558871f16361c8458c86390c76424a389c71d0e460e2484890a306fe291c5248013004e0862080d0910e3e1c743918b1b0e422c642cf838b07120e141bf83770e7603b48068a7b1516040442b807f1642010c55e8a89169a18ec576900f0bc9040638e87210e462c642cf909102021c7c58d87130c7240e458647138e3a1c843918b1907120ddc1bf83850e76403454582db09b61c7c58d871320a91cee38e8723007e1cec545871f163614e418e87211632136c3a1414982ee052239dc71f0e3a1c8c58d831d0a7205dc389906289031cec240474382ee0b6c0a4c12914ee0522080c71d0e46040439cca47149213f600f801282031c8c38e8743161a04043908b1907120ddc1bf8385201a2a2c16d84db09fa2c5428e85210e3e2c6c18e853902ee1c4c0a487730e722154348868f0c6a197c31947438e3a1c843918b1907120ddc1bf8385201a2a2c16d84db0e3e2c6c389863915f621ba080c71d0e46291c52480130e3a1c8c27e8b150a3a1c8438f859b0b2a124c080865689fb1c8c38e84fd0b1a155458483770716156455b817108462924523908e8e7f08642ef44fd878a1c7c38e872316360c7429c817702921dc43bc87430e7e205c43b84fd08d61c7c38e872316360c7429c872116321c4c2cd85950db218d431c84931619423e009801f15fd418e84790628903204424050a38e461c7c2f250a182ee0522437c71d0e4621bc38f8b1b063a14e43908b190e2618e436c509f863a14e484ec17702991e664218798a0f305e483c476990b21da284dc7cd06d92bee39c8afaa133171c30150978b8e1812826d04d06d942560bc812901a21da442c8758a1272c3407f8aeca123008c391871d148e2924009508f8e3e1c743918b1b0e422c6431c863b161a03e4576508d84522f123dfc87d0f7d422e16d868d0252422642e876d90561db2843c24f0c2942165ed8c0f044e2eda841c7230e421c7c32a85a50bbd4206391871f0bbd41fe83d88208eb7034c21a473d8e7a1d6a40ec741103941f641d907b90fa1dea83cc12914ee053283ac66f0f6621264318848951341d438f87210e462a2432a50758e461c7c83a85a70bb91eb62378f9904f50a363d6828ca0ef1c8438e8680a0eb1c8c38f8aa90bba16a47d550738f1e3e2413d50718046004a837c4fb20bd41b60c281a6a0d71c8438f871d163a199458850678cae30c607f865490c330044308bca95ff1c8c390859f0b36)) (q (ReplayFast.packedGroup 6 0x1c8c38e9096a2b31804388515789c216f28aac2410486097c0e14b6796ca2d9c2d151538c62147c23d51518fb20e6a8a7c3ab0b81453617082bca297030405d826101d94526344866ca28f00b401b8c5ea28b086c8285143880a0f327b5c0091ed545067da827aa27f069483681fd050243e289ec575086544ee0b582350181446e079911aa2730c4436a8f8b0f9544de7e181f8a26b147c1c55133892a44c628f90eaa25f06142d8512d855a03bc13f512b856634b2853c1fd214d44a61c98012a24f147c3665125853641b2891c32704ba0e325a4c02703492d1e5a48b4707193ffe2e682371ffd44860c28af8a23f3f0c0fb511d855606d288dc2ab04f51ede13d87b703ed4466140906ca22f20d43c75115a0421a42889c0370371433e07884a30566433a888c49f2171443e22c83a4a21b075c0e05015a02a1bca834c1fd20d1442e13780bca197432c3fa51098e6e20e2883cf890e5d44161a88242a2071b2c36483551601440600e8060a1ff0b8c34f50fd883243ee1db83a4a1f307e43db827c858b2724160c2c506e20b0287bc4f307c23dfa3c2c5590f0943d6245847aa1e70aac62d50f189e6125487550ef8b8216f4176869ea1db0ed43de88208a23141428885a2a1d718c423e50e981aa025a873c1df03812dbe0a7802315ea04f4082810b06060c140be8b6ea04b409423950e5871e438e0c390708e5310143948f64a1c30f4486fcfef08e1437611890db83b6070286cc0291a5d435e09e817f02ae168a86acfef07a1434e3a987a6a1a3202423750cf806e0482866c2b3006e06ea865c73703ed432616d87d2a18f08a40fb50c5805e315a1ccc4050731405e00c9016a1871d7c09050c1829e04ea85fc78306d942f68108880a177089401981ba85633dac0fb42a585620a943e950b980760e7285bc803104142d62e085bd05da42ce270869ea1631f0c3e550af85e604ea856c01918f542ae3d181f6a15308940fb50a7838e0692852c1d50341422e83f908a9ee700d42038f730799428e3b0872ea12700a439950918e661ee413d508f838a07040b5908d85be0afa83fc30320fd422e31485cd0d9a1b2c37f86df0719421e23080eaa0ff0c141c6506b89de0422834c2f303f1215642a8f8b0da941961a9817081130314044506380720e7282ec4f315e941560798e28a0a30a7c0e2504b87a2411624a903387fe0ea2812cfef1efd405e0158732a00708e40e04bcd8c521b74365474b8052031400b872b0e9602225b7c2e707192c8e14081fd03512c565918726950b00d45424af5829e0502334c6e90cd12ade30584f316292a16203839e950719bc23986e909e61b320a5c1770295294e1a190168f0b05d43c24a4982ee407a43ec33d208921c619e903290c71c6484548598bce2dba425c0391799210e38b8af4905b2a0c542477b803e1dea3bcc7190ef10ec622483b0905705e452448278a5e294a412c717156d208e38d9086903f0b9480147e985be4092348c7190d211a3e38c868e8d171c64345414782ee051a378c7150de11bce38a86f28ddf1c5437740c982f60322065c17b01951a3638c868c8da71c5c36940d182f60342066c17b0199184638d86108c1f1c6c30746158e361852094c179025104960bc8124824f05e409346d58e2e1b5236cc7170db11b4638b86d08daf1c5c36b47c790561fa23c1c82b0f051cd63e387348f771f1c3dd47638f8e1d8a3a6c81f0e99200e42188028ff7210c3fd47af90861eba01ec8590079205642c88149023216440847e590b21f9240cc87110311fde43887f68f8721c43e1481790fa205a3a5c84b0e951d1e43187468b0b20b42c24821904e16123e8c8250b091f3e41185848e8b20842c2436d8fa20db2392c7cf06d900f63a2803c801b1c9400647358e6a0032393c7270019058e0ba816282cb05d40b2416782ea059a0b0c17502c1033e0bd80ce82d305d40b44ae98ae62ba21b1c56906c52c0638e8b0095731c7c55c4ac183062b020d3c185034d2af60bd8abca07b1c6c834503989ca412a81ac2e520a14026172900883a7009c0e940ed830603b2073c18301cd03960c180e481d7060c07540e9830603a21edc39107b505c60be817088f30e4c23c4477872611da7adc71b1eb50e9e1c783a6874b0e3c1d2447b872611ea23ec39308f90f7e1c883de8383061c0e043d987220f621eec39107b9070e0c381c2837f061c0df47118e3a1c4234fc7210d3d06960c281a4834306140d041a3830a068a0d4c18503511c3e38e870e8e1b1c74386470b8e3a1c2a384c71d0e111b9e38f86e68ee3060c3b847cd839e0db43e6879790b21e5a813c27f0f6e07e23e9c36d0b0a409c3e947c98f920db23eac36d0faa1f4a7fbc27f03f61ede7fb87b6a01b10bc1d44fa988fe13cc2384e67893e13ec733800700123dd61e88fef08e5399e24f84fb1cce002c7dc4e67893e13ec7ba443d81e63ea221bc22b0452399a122c43d0b1610da120c24106e609127f2c62b0b613f56079846e95fb1c8c390859f0b3616f457e83c29f9f18c42d84869806a3dd23f9c6b110d21fca5b7cb03080a2dba397c72f00193eee06280ac9f6b3dbc3d94f85853e12545884beb9fca06ea3a9c81f0ea52f36254839e97332e645e6472b8e560032589c51d07bd2b6631c8ad8909b0e7c33687dd106b20d44264867906a) (q (ReplayFast.packedGroup 6 0x3ee2607c3070275302e2ef85e106561524373476382420e7c3b187e0980f1374600c56f0b452ff637b867e97f7146c1ee4bf9855203bc5fac73103712fc630180b50c092fbe33c90fe97db173481f4be78a7202145f1d09d0ee61b5a5edc2d50c761a320a3c07f028d2f2e2b883550cfa1c325e3c26f01d905660ac8bc58046040a5dfc617175a2ede1ac8602975b185c3034ba58a7a150c23d4b99813a026413380ea972f042c08282e71fe12e4630b85e0971f077c5c1c2b70385015e02b912296df015c5b74b7580ae422a5acc05721ad144602b8510969b015c83f4aef80ae2bba545c0571515207e02b881e962f015c82045a380ae168a1c6c05707192c0e01a839a95fb13cc1ff83de95ef202c23841f5a14e07d2579c0ff02752bae1a386f2952f15941a387d295032a5c0888a8095cf404c3794ae58a3e04f2571c5a90b5a2b8636381390d912b7e069805c95bb21dc56dc74321412b6684e8abd15af1cf43bb4ad584363fda42dc2db09b61a3c309884110b52b4615480371f252b3e43286ae959b00748944acb8c262bb40674ac981de0aa413d4ac385f63fda55dc14f01392aa603580ac9513008c0a7810a8e47057c10d80c08e431bac5a6471f8a3a0f7238ed0d3015d0dfe010837e8ba705dc18c8085203d161638985848b2b0aac588437786ee177a2c6c06f1f8e04c21c4c73d0f010dfe0ea81a486ef07f41f083cc80af015c10d838906ee0dfc57e823f0e3a0ffc57e8c071f7e2eda1bfc057071e16542c68af315122e94609871f0ba640fc1bf471f8e461c8402b8595071e1c7c2ef90830b4a3eac32b4a898b1a2bcc7d780570e3e1c8c2ee85a50e4216541c78a8915512ac60378fc893af03cc7d243cd80de0f3238ec7230e3a4262437c1c722311cfe2e385b0879b432c1e6458d80ae1c8c38e838906ee08fc11e85c70b191656391871d07120ddc2d481871ebe08fc2c6c42f0c050dfe1bf8377060e1cfc2ca858d1586275c2918af490b3108c8b0473f8b960e44391871f07120dfc84085dd07ee21ba2cfc2bf0385166e2e5842301f714841ef405781f6172c02b8859071e1c8c38f85b10bba0fdc39f4385845600cc0db40fb87120e142cd8abb15621c7438f805701f6172436486c70b1a04e42cd8ac315762dd442c838f212e1c8c2cf801d002617742ef8093017210e45ac898f158f26842f4899a957703ec2e4805710b21fae1c781870b6103ee07d8c188b3703ec42c838f00ae06142d885c9183103ee84b80fb181d0a3e81e8aed157903ee3508859051e03ec5e28aeb038a2bcc55d8ac281f70ddc1bf838507120a3c5e98be30d420c1c02b88590e421c7c38e85950b1a2b8483b867f0a462f9c14f849509f603cc07d8f9b08e620343dd827b0502166c58b87ea8b3717ac564428f8d4221642ca858d051e166c60b48619efa1e9a2cdcae10a46166c605428f90b2197c375886115862aec0e2828e95770e3c1c2837721c60af2430c65f070a0ddc4308af30579218632f86eb038a2aea3f5c65717d9166e02b885920ee1c74390867f092a0a7c57090970e461c7c037859b185a2fe417d8f611fee409c13f87eb03fa1ee42f28f790c6f0f84098459b80de13ec82f8bfb170603c423988070fde0f443f58ada826301bc1e640578c6e1c8c38f85a50bbe17742cf859500ae0ff410a8ba480af216443081c102622dd4391871f0b4a17742cf859b0b2a16341fb805716ce08a45ed48618262425c842463796ea304c31b862710c22aec60b46378c4e0e141bb82bf038904c631b8b75026221846098af317492186314862710c23062098c63703820714391871f0b4a177c1c28377057e1c8438e8ae70262189c8048ac7182518de42c87210e3a166c2ca863702622b9c5668ae10c4e2b2a566cc170c6e2aea565cc1309262b6255dcbb7070a0ddc15e8abb17e918de5ba87230e421c7c2cd8595070a0ddc31b86290c6218b415e8bb717ea305c2498c1305562b2c567863915a118de1c28377057618da564c6a515bd21863758c168c6f2dd438f87230b4a177442c87210e3a218457086270d0a2b2457b8b990c6e2b945718acd17e918de5cc87230e421c7c2f4863716062b5a31bc5e90e4216542c686a30c6e2b7456a8b5d87a6148a57bcbfd17220aa45e34acd8d462eb45c782a9177d2b263918721159a17a45818ac890c31c7c4308ad115ee1bac60c4af790c230cc6008bcb172e1a9401b80ef1f252b2e57b85eb15952b1e31d8ac6811301940444057884602f402b83a48e9701943a54b5987120e141bf837716ba2d647fe4bc597e21bac5f7428f90c20a3a58bc0f30e421c740988b170c7618e47d1827a975b03cc3528fa696eb425c6074b03874216f242cd15d10b24592578c4fb2049216642c909722ba309457e8bc516062dd439087230b7a167c2c684331f062bc2581cb03175921668ae885922c92eb65d68fbe96b308a41138b58a2cb1c8439185bf0b7a167c2cd83c303d62b0a42cc7210e4616fc2de915d0b3e425c2c6843315e207ac7c1916516ba2164603516595fa2eda42cc7210e4616fc1c4838503563efc0f88f8310b1458e42088828e7f1c8c38f838906fe06142d4873ea2c3172c1fb83daa2bf019c0fb515d8b961c8c390871f0b3e166c1c4837f0b7a177c2ee85bf07860fdc0f58218a2b7019c17d9026a12f) (ReplayFast.packedGroup 6 0x486e03781f8a433071c8b652178d2a19fa90ac28b1ad10fd61fa85a2a4272bbc1ef521184c608f27fac1031fea042a907c80908e143260bc90c8952f1c5454b51b782f246da5a7c0f3169d294e38a8a52820305ec080502382f2408a906c349057d45ee036917a8e3b01ac38e4bf9806e2fe23b1c0390ec5174e29b85d290fb155c43e48718aae21c2392c3370e4947a60bd91e8a2e305ec8b84af9830a2be27b9c06d1ee5218e0bc8862a3a3096c8e851f1849e47c2362c3210d892c2e0378b0a8113005c044520b8b9a402a0a3c537028d2f9e18d8be695bf007456f4a778e2e29da8f5c4db23d5462629c9188a34f17348d3516f89b645ba904c0231575481e2e38bac977f171c5df4bfb8ba22fea7eec62d1fb92ff63168bfca2db00ec0db4b1387262c4a412c53910491fa61a887e8968f0d6c5a34c1986b645b20eacc1903a92fbe2708bee978f119c5e350cb869e432a902c4f3092a11f2901c45b01d1480630b85be8f3716cc0e883b50f8e1e6a8ffc37307020aea8fec52f07d5474622980cd15da47428fdc4a9073947e629f86e6a3ef097411e51f5804a08540d251f3849e184a392c30b05921c928f8c5ed0c2547be12f8351037a08f28f6c56b0e1d1b163628306a3d70b6c34751e9861a094c3ea51e78ed2049a8f2c5390db1040612d84530201478e313873ea3c314ac36851df8b92185c2d891d70d6617728eec17d02fe04fa8edc6170c0547660188c02a3af171c8eac6170c09474e31784b708f92cce2148b32a3a3096c30951cf908218523b9c7732139432626d90c8a39b1bac33751cb8b960fdc1ee51c981de1cca56bcad701a1471e0f581a4a38b1a4c2de51c38d2616fa2cac49f0b29470611283cca37f102c11483cca0470b6c26d902295b72b6c1b651bd8f9e3f6485051bb9f161b5a575c56515d5215642a8690a3730db43b681248f7f1cf439242b58f921efc15a51b7821e0b3485f8168a36b465c01d87e107352f3629e8bcca15301ac8544a9982ee05ec0ba8a6700aa2a628d9c567097946c60bb817b00ce021a8d7c2290be946b600d83eca20303a488080eaa357099c07651a989d2124a8ccc0f320b1465e01d87349fa70e9c22b83a898270cbc12e8218980f18b42e486cc8e3b1c740fd4bbb87ba11541ef4b7b8b9218a436d86ca96bf00a42058c02969f1ed4403827d08e20a0423f810a968f15e43864b3b88aa18c45d2863121d6301c23d4b338b9e0f7a540c01d002529d62388fd30d5d29ce2b483dc80e701cc8ca43d783ae1702039cb5f00e60ffc5a3800b000e13cc6098b8480e70e4442b8b4700e629cc5408b3b030e2d7c1eb839108d616740be817f0b2e060400584f302760bcc5bd810708fe124c238880d0f761d0453a8b4f225a2cca5bdc17f02fa04ec1798b3b07060df40058281053a09f43dc880b08e61d0453a8b4f09462cca540caa716f529ce5af83d300ed01ce0398b5f07a60f5c8b38077233101ce5af83d300e601de0c1817f232d01ce5dd8b5f07a62d1c1c1818302fa05fc1ba818109e62d145fb813b05e60aec5c482a91f362a0403b807314e5469e37b860296f72f740338b4496cf0a04179827c94eb019453a4b5f830605f405d8b6696a3128c7cd4b1d8016001c58e4a7596be2dec235859d0b1e0e0c0c1817f06ea12fc5a882bf09460ab453a4b678b3a163c2d0859716ce01ac5eb51a5853a041a607c17d02fe0df41ba8c0ea3332d040329198a34712841548f9a96772cec0328b5ea3430eac8cfc1c70b85463e0c1817d01752a9e0c1817d084602ea53aca7500e62a9a5a3d195233e019c8c7838306fa0e1c1ba851d168d463e0c1817f07ee463c04c519fa32a14745f2519d87a602ea8cdd19b17c201ac5b6519b80da46662ce858f0b42165c5b35197804602628cacbd700de30228c9cae5181d46463498656a31f008c5a0518d8ed2426a8c5c565068e059a8c4c31d0da9461e84e8ad70199461634985c2963f441c13f4063830606040e3804300c62c7a8c1c2e10385434e22d90d2a3030b9416e81c2a2ff009410a81a8a2fb0ef41d2517b806a101c596517980c2016c26f84650b4545de12d84530c2513161ab85790bfa1c42260c4c50b1213028bac0a1068a05a28b9c38f0722115c21a5171889a14bc3e8516f85b61a328b6c57902e145ae27284dd074d0836109820d0719082e1058211071945a61aa85710cfa1c4255cc32b1571459e21183daa2cb0ea430386090b9a2f2a8aecf8b0f29456636d86c8a247173c21483daa23312842374eeb88ca17021bfc02507ee085404d41d583aa0084886906d06fe3b9e0e1835105ba015a6b7cd6f1dd6102c2068ee69dd73bcc2038eeaa1c318ec6ef4d6f9ae235b42028d6ea1af075c17181c2a1a7098405a80e8a19715ac360870c9f8f0d647e350a58aea425e1aa870ca1170e941d48aef8ace2bba842c4fb21c1420e0d482e50349079e01081e720d9420611c81c4a0ff0694193906ca0ef075c0e1504189f611ca80fc4550871402601090a49f9315d43874fc78aea45627dfc4fb1ee93ebe2b4856f08f93eae2b5870c9f4f146c8754fa583c20702577c4df15dd3e8e20583d09efb0ff42f04f6186a63d7e2b9817098670d340b84c2d8aee15e43054c2584ca0c841c64c198306060401081d500b52be657c8492982f01ac39a4c138942)))) (q (q (ReplayFast.packedGroup 6 0x203457e51b7868246da529c55d14a521a603688689ef700d47bd480981e62022080c71b02014dd60c3900aa6e7061c3a0451b8ba2146a923c01d248d282e38b8a0a959b061c56651f1888a47c25fdc5cf17f54dc600e80d300bd4dbe136936d85ca07c29b5c2e705394da6057936789e64d96179815f02854d8e2798142a6c308940358bb0a6a3047c9a8827aa6bf145c1ef535d85f63a4a964c39125914d6e1128ff695a3089456853598c5217243f553578db61b1a9aac3bd0b854d4e0eb91f49f230aa47c853518502048c084534fa2fa48741de81e10ade170c27084bea69b172c8b3534b8722061c2e8903ea69307840e1534784360ffc9035345871e13f295ac03725694d0e0c29000a6830044773533f8ade1a1a99ec1eb034d4cee13191c2a673061c99bc39100254cd621183a8a5fb4bf48a750118db64042999c2ab21754cc630b85bca65f16cc7564fb38db6177a1cec03b08de3ecc1ce514f80763dbc7b3839b229e45b2979c62925e549f62e8927c81f7174407d532d83c2170a995c6db0cad4ca615990baa4933bd48b08cfe8f83127c57d846f100a20347b387bb2492446a180c7c106014c9e33683ab0d12170a992c2a904f6492413f464b8c96177a991c03b044e07d2924c28104e641b40e38f9e95f7127c9248fac83eb2bec140827d0f661ed47b387a303ea06da57dd06d0352071c0fe8afb036d4c8626e8682a63f0ae411a81c4823b05d40bc811c8d5b1c5438b86aca4a713ec2029252a63b071c2e0531b8852481a98cc4f323954c5e2e78740a62b127c39051918c4e4642989c5cb0e814c4631386930ca92d461568b50a61f07ac8fa530d8b8e178a985c79107094c2636d85dc99fb01b40328cfc8f3f1e7c0ce530784d603aa973c5cb25cd3ec67d8846ea60b07f489b5273a4e61ac2819d0331635453e0e3914e9f2345fc8fa8281038e3e4413d530386b61c4232ec6e50cb94c0615684a30f594bfe2f092fd8c1a17d28b2c61722c94bee2e4903ea5f307f42f052f78e623e5a95ec6db257a2dea97ac06715854bce36d865aa5e3086c90352ef8f2e073a662c06719894bb607581e523e92c7e01b82a9163d4bae1758ff0a5d308a40fd52e78826107c2d183f30a160f72953c03705524a9a972c06f25c70bec58f52e18bde1ac2953c2fb254d4b7e27d92dd85f62ac296dc06f07a14ade01982fb00d64ada5afc4fb00da2d7a96ccc0b03514b5e0698c66a157089c85552d58ae21c3a7e7c5cd1f9d4b4e15482ad1d314b3e967872ea5a30eec34c85bc8a2b01ac28a52a3a54619fa437c86f22354b3e3b08120a59b20d48e64d4d80de01b46a652c78c4e4b1a965cfdb02d21c4e3898886a593174480552c78d2619627e6c29b224241b40fe81c71f99429e11381f7214e06da962c6930cfd4b0e24a900c9dcf44340eb906d1dce0692960c2b303714afe8c08056a57b1b1c95dc34f0e214596217823922ca42021f8c5d107e110862e78420a5731a2432b4bb1806e0aa45d8451580661452300c3590c023f228d2c1810b2e0df40bf83830b3a124c8d252b79f863f1295ac2a9212147a616591e88fcf1a3c3f383b287f70fe41fd52b3885a106c2d152b1885a0ea2957c521239549f629083dca4bf00ac62145158e6649f2284c0d301310fc692f85150a120fc288fc0310452447a956c70f0d01497e1ef925f07b94aae1a8823ca2cf2a9c8b352a985523e5a953c2271f254a960188c16a5471a0c1aa8fc8a5430ab48e65213877612c41d35167a2ce108c1d2921307514a7e137826d00bd21a62038868a53b2144336529b8b1205c294cc1e120054a5e17d81faa52b40848f54b0f87fe2c3a949c6f70d994a2e94586d6a52336a42148d26a51f09ac901528d80b62b04030528b90da205c280528980ca1cca943d07303714a163a780aaa50712a41568762a50300bc01c8c64a4eb00bc93a527f8f4e07e293ec7a721513dee114840d1ef5430e86187b2a4f7034c04b4fb79f6e11ba56ac29f15a949e615b81c49fd312847f49062a4ef127c1ce52758072316a83ac2ad20e949ce3dd886aa4d300e493452718b0e164c219526f84c20e32935c03724d549b62508039073d49ae113911ea4d312847db9118901300e44049118a0c712848315267893e0e7a932c5870b2212f2931c38d2076167425e43fb87f6168a86fd0df1efd49860a7810487e30fc42d1841307b5497e20f83f0a10f025c843809ca4bb0a741948104a4b70b9c92cc4e31fe1495e0bf8183012d49560789253894200e47dc51c980724722928c1df037d493e18f829ca49b0b9c0824a9782ea2a5a925c15b020949267cc846ea48f0fe4070809aa48b008c1fd815b0139490e58086c8846f0ae411b81c48b3f0dcc1c081db0b3d490600e81e101c248fe1df805ea47b0d6434043f586920e321f8c3f107e942360e2908d038148ee1a4923a98030f7c5dd8c00a4770d2c0e252398dee1b1a91bc61b0c0548d604c832d013548ce1ab8170a46306040bf8102a45f0984075522d895a0eec1d3485f8e26217a915c217041e0e3288cc0f122311086210908b87be422c1ed4d65844e3592914c49309d2040a913c53b0a860f72912c12b00c12b261458ac8a4470a2c88d52218ad6180a90fc56709852fee20a83f107b52bf61cf8afd08e5146e28d8bfb16760f7a90ec3bd074d) (q (ReplayFast.packedGroup 6 0x5f41be838706ea06041e68be91ffa2d6c5c0840b04563dcc543811115690f364878b7316ae089c20283cc921f101c8df83cd044a2f0a47fcbd716163022477c00300020ac244bd04b08e52246273906a911b009c0d38c25035121ee279838a8f8f13ac87f479589ce11e233ec1c304be0712304c5c92205160e0ec822f038115fe13580ec8a9335546ac84051aa513f60cf865a876713742a285a285870cac37341cd8d061c320dec6b7168d06862ae86a50de221ec36a417387fa15242ef411d878e14a43e788190a01013600f82c306a606f417093e3039a0ecc0bd81a102ee0a7c5ea857f02ee05cc026805300aa034c06c80b3071a004c1c7839311fe241483f811d072e242c2b984e3097904765c38bb916862e9c60f803700ce006c08e43b382f605dc0d081bd039a0b0c1d9835305c24f8c27e43b3911a014c05881c086d30e5c1d94365872e1042161c1a114fe225a0e6c1bd03422f542c1836b02ee05ec0ba803f06ca07345338a9900a64ee45488a9f05862a6c90190d304ce2a5454983690b031e5c41f861486d30dac1b481cf03a208941028b2e858705ec0ba817714ce160c2c0836b06d218245508355058647c47ad8a950bce098412142c386aa0b8442288470f8e0d9c1d981cf072e06ac54e867d058518262c1858106d617a44488612839b06f417081a102ee05ec1a993e3003e0734477857f911a004a0e6c1bd06a605c400f8f610aee0ea42c582e127c630641b281a117aa05dc0e68053277203a42bf82610c12243c3ca890500251e561cb8794921f242c009479582ee2da461087950bd22a920e6c3ab06a605c400f8f610aee0ea40d0817702f629b4535839700be2da40d08bd502ee05ec8f781e1039a29a2477c05511fe004a2bfc91300250d961b2857f06a615dc0b848bf8c2e170244bc17702ea23b4477801286cb0d940bb81a1037a15fc17083531ec24f8c485907086cb0d942bfc1a10afd1e5610d822503822ee22bfc17702ea23b44778a8086cb12541d481bd05c206840bb817302f60d4c9f18171183215b457a9071123a2234487890500aa037c47f838d169a0e5c1928c270d4624620e6c225177106f60bb8179034222f445f84fc834306841a981bd065205cc16e838d039a49bc1338bd50266225c9e941cd803e225c0d0832902f205ec5ea813306a605cc16e838d27ca4f3c9c241bd912e06842bf836b06d20d940bc817b007e2cfc9ec81ab27ce0c8c19881bd22ba297452c8a5f14ae29940c58135039a298c3ca86a7237545768ae93e706464f5a0ded3e706464f6459f889717aa05e40bd81bd27d145769f3833106460dec59f93d90356225c5ea817902f645748f793e9a70a013c466515d8342225c0a7857f06d60da41b2817902f600fc09a93e914ba296452f8a6314ae29940c586a722b94f660d0835327b20aea9ebcb3f112e06849eb8bd4a7d34ee407484610bc94f9e0d093d9167e225c1a98bd502f205cc099838d003e2354464826127cb097c02d53d9967e225c0a781a117aa0e0416f93d9003e4a329ecc13327b24f5e05893d382f2007c466c8d5119323244668012a70b296c52c81f314bd2cfe44b814f03420d4c0b9832d167e007c9e74b3f87024f5c10c489783420d4c0b982e10576225c196838d03b209749e9489783420d4c17082bb02e64f940bd8b3f112e402600f9384967f06840a780f506a60b8415d9009167e2f529f2c05305c20d4c0a8926f27a54f8e0c382ba919b231c0f988ca919323240f988cc91ab234c46a8012a7c300840d248c3865a08620d0c01f02ea05e40d088c2823b03c408e53db84ca0862448c8450f8e0ed20d0c1a1003e22420d0c0f5029e4f6c0d08bd4a4df0d4493753df88c20ff29eec267043145760e6915d0dad4f6e0ba801f01ea248c448832d04ce023c029906d043122460bd8175111e224400941a183fa013402981a1167d24de49b893500252cfe59f8205173d248e4908923002524b6495892d00254f6600f805aa7af0b740f353d588c217829e9c1c105754f4617082baa773119c9dc528980664a229e7c32d071a0994133805aa147128c237411da1460472244c489276d29fe0bc817702f605d453f804d14cd49661709258a79b0d140b343f585ba0fd29e5c227036d4f260cb827c90672c6c3758832a78f158c1b6878302c94f1624693b70c5611e49638567274e130a943c1a9034a0a040e3928683b714ec2b585a2837f08c40ed81be9803489c60048338d62219c41953c39b52396c2548e48a7831fb49dfc82f16353fee7fd8120a77b130425f84df07494eee18582d10f914ee613780e8a76f18ac23d53b586a2098c1c653b38bc2177419785450dcd300626e8c00a473173491c53b18a7613742b385a2a75f403c2e053ad88ae4eae22c85bca753003c08453a7a0d619622a7c15b0a9d4e9622f845d0b794e8e2e193a18b7a09b4818539f86a60af2355c4fb0d554e765dd905307bd4e6e16e82e30cad4e66183834d02794e5e33a84bea72b061c7325393829e04f29c8c5710d994e3e16f81f0a71b0b949c5c2e90b85443e1db910f0b794e2609d856d02814e1e75c822b1cc93a5e11282291d2d4e160c38012a707019497b5381844a08ac7554fbb9fc63eea9bfc2fb13ad068e0d981fd038e068a9bec14f210d4dee0328cdaa6f32a3c0b353778fc2) (ReplayFast.packedGroup 6 0x161c2928a77144622dc52184530e36050418386c709024e5c51844818aa611b426484810fa1238e4868917111623d44888baf08a6478443a8841104512fe2d481850a86151425f807117420c9c353c5dd04d2086225fc491030a03e429d8ba70a8e15142a185a9244e003c2f185dd064e401c1348371058e0ba416e8219013212fc5e18bbd11c623a484f874310ee209435086a7060e23525e1ca3b1496427c3a18877104a1a84353830713c92ef60bb85930b0e16b42d4871909b62ef45038a3d122a1a84363813d023a2ee450a4bbda13e1d0c43b88250d4224561838140917b072c4a844bf8b26161c29285ad0b52243448b8901117a245447c871702f2136c5d784bf10e61b5c18888fb060e04f4363811d12062ee605985fb087104762aa8441023912fe26d85910b0e40843b481250226242425f865f0d1d2ebe35086a7060e23ea5d5c1870bfe08fa5d3c5ad21e92e862a18545171b16a42f14b89899e1f3a5c3c25b019d2e161d48fd30ad2168a5c0c13d06460c1a5bec06f00ce33ba0eec40b27820f420ecc1d903ba0e325bac62d0b9a4a4a5b9c3930c6240025b6c3bd00bd232601982250e391de646488d50ef22792464cb6d119207cc3bc898096db232c3bc899c8f5b03cc0818105050211fc3d64b6b81e601b42038fbe96d33f048b649eb88ae118c8d349e993d227ac2d84b65801e00442d84b5b863e0e32031c063257d0ece03183b296af018c9da4b4d80c630025a5c0632739076e03181da968b018c9d843f580c60fd2446c06311192d0e03193ce9683018c9a043fb80c60fea59fc0631dcd2cee03192e69673018c8454b3780c64aca1f8c06307e1146e031851a8843018c2104b3180c648aa105c06304150836031820c965f018c8bc4aef80c62bba58dc06316752ad60318c2480af018c02b4aa780c62dd2288c0630a212a960318b4c9517018c5454a7180c6414a40fc063103d168e03185a2871b018c1c647d981e243343c5846e8e47433c39190cc8b43024c8d5459782da452a1e9c06d080e0e1e01a87d916050dd624f8f728307144c23e41818b924dd20bfc7330f7244b20bec40720c101de27d83ce80e722740d6889880c70e1c0398b4100ee0fdc0398b410046018c0399257168101ce0398c0d00ee16842cb807114e20ff2039c07302fa05fc09d82f3030101ce2cb85a100ee0dd403883fd170a03c40be817f002a04f403983d303062d940189059092a12841d48c0494cb08143a54183802a165c2d0807706ea01c41fe8b8501e2060c0be8aa7017630141ff8b2086eb0dd45a080630046495a0c0c17f030248c4082828108fe275c5f9437596820fdc03bcc0f24fa018c6048077168229945528bd700d2303c1ba901118210dd65f98c0f02fe06040818635170a03bc14083750a3e477417990f8954b2f5c6078205174240441ba83930c624d0a532c063004e2e84607901114c92a8e2508b2c954300848e34a9f8942416254ec4a320b12a6e3998f7095330ffc425438782fa05fc1c34a9787fe300a54acfbb0e552a4e80b927e951f08140fb4a87806a1cca538c17d02fe29c253fc3ff162529c628e813c94db2a3c0b04a6b8c5a1a0a534c4a126ed24761898a9691df00ec398916c821b04347e2472d8e5a02b2361c5d90b8116767c68019220d163e0e581b6870f13cc09e4383a20e09f21bac59d0b2e124c0bf8181020a009c8d2406380c61b0c48e86c30b1e168421a8375070623bc30b91a686eb0e1c1ba858f0b421b0c219918f048629a2487c62d268523fe205822916350e0e47f806307060dd44874a6991fe4434031490f857e41da1e6c62f0e7d0df6854810d9ed242ea031c6c3232a018c0fe810d11de2df45d780ef07060dd415d8bab02fa05fc1be838714da498c7ee8bc9055a0f32477ca6d14fd0436361810d17122f748ca81fd02fa05fc5fb80ef05520f368579026821b0434604818302fa05fc05c80bb04360ffc09e84f302fa05fc09d82f315622e0453682f309e62f948d18bce821b1b0c2c785a1086a0dd48fb920700c71b0c47f81fd0b1e0e0c0c1817f06fa16841c38375086608fc8c7821500c62f845f48ffd16b62ce4534822b154629c403f890e80c723fc10a858f0b421b0c219918f23360e1c1ba823f03fa060c0bf810d079a018c6118bc316e62d2c203822511dd018e1e6838706ea08fc0c1817f14d2018c5ab8b31044e23be551807f14e1018e1c38375047e060c0bf818114d607dc5518a8714e21e8403f8f6f1ece2cdc5a2916d00c60eac581410d8b1e1684219817d0302306c5de8c2916da10341158a87156a23bc0868b8c879b0f345b591bf1845243e1c38375047e163c2d08433121e2f82477c17d0302306c5de8b6d081a08ac28a8a87156a23bc0878b8c9523171c8974a7f8b1e0df42cb8375060e148c8ee46c394da0e3c47f858f02fa05fc2cb813d0a461b0c9a14a6d82fa05fc1be8375232529ae1c1837d070e0dd4114822b1ff929a6202840b16d5218643081f694cf07c42e048ff91fe0e1c1be8077043129962d98c1091ff07f41f0817d02fe04f409d84f305e623fa531c3912011297e316923894bb07c42e14a59844a45b252bc0ef256924762c7818302fa168405c80bb047210ca361c58f02fa05fc2cb85230d8604ea48cc1872059243e4878c2316d646fc5ee490f8706))) (q (ReplayFast.packedGroup 6 0x6b44654c0192de023c47c4bb985ee159417d871382ca1c4c37847a98e3609643e4471d8abe159451942d58c820b5434641839bda060c2b785770ad20ffc75e8187006e0b045dc87a9180a30046ba8eef028610ac17982410e3a265408d8986980b08941138d890856365a3d4cbb9030e0b042d681830ade15a423e85771d7a1ea41548c01139208942508d908f532ee42d681830ade15a423e857707fe3af40378d7502863bec11282f30f5249b25dcc5ad030615bc2b4847d0aee0ffc75e806f08622ee460281431df63bfc179926d044e1ea2602cbb9030610c40c382c10b5a15bc2b4847d0aee3af41548c011392089c5fbc4a11ea52ee60c184310b12056c59b85770ad23af47778f3d044e30020c1cbd702da30145fb83a917ae3af403785ad181a37dc5dc80f3030637fa606c18717ae0304160821b180a027c2a88ebd00de03bc15489291fee0cec17982fb02ce1e0c44286f113aa30262b58142980b2fdc1d48bd71d7a01bc0c28e331dde302460282f302da02ec6f08143181a03c42898efa981b00ec5118a3d19fe034c64d4c098b52086c11380c1185a3bfa602cbf707523bbc01d81851c662f5c75e806f03f61e847b3916d038e072c64d8de11d7a01bc0fd87a11ede061471985ad180a060c77d4c0581e2418c51183ab26e233fa600cebd00de03bc1548ff705e6050a5fbcbd70ae6030405d82610ae2159c2d681870b522fdc366834b23b608fa5fbc5730ace2fa60a18be786962e025ebc1870b522f5c2b385730ae22fa45f3824097d32f5c2b88ebd030e16a43058bf71aea365c1138be897ef16a45eb85710c163af40c38225131e102c77f8be99bda0b045f1c2a9130d2f5e5eb8ebd0b5a16a41d48d89044a2f8c4c7840b1e7a182c37e856b1e8611f44cc84fb1e712f8e75e8bd70752362411280331dde0614726806f030e16a412082c11bee03bc1548a231a2e2f8c2b5856d0c06098c11e8be5869643025f1ceef1d7a01bc2d685a908fa273479c84fb1fee3d0c17986fd0d992f5e2d6818717c609042f38be91b02101c5f28a0d08fa2f5c5f9c4a11bd92fa60c382410b52159c2b9857117cf180c131823d0696050a5ebcefb030e0b045eb8dfe97cb101c10d803b0aa23af4037818709e615ac2b68ab107a22864499833b0fda1fd438a8fdb05821d3c7b38737110e270c056916d23d242a25f1cebd0b5a16a45f18225044e35d46cb860b0dfa15c42b58d9b08fa34e417d8d9109f6468a5f1c5ad0b52263c20384051b2e182c37e85710ad6366c23e899909f636425f0c7131fb52ef62d68bbc97bb16b4243847897af0aa44e14bcf93920e5c4df4bcd84be08f25e4c4e126612f0e35a85dc977b139426f84788833056c1d383a50ade10642d14bb9830e36fc01d8dd1030a36ac06080bb0436288c51e92d719b12ebe2d98e06974f16b423c856708f528f60e5801911dd288e102801b1f86457a503c0450086269c2dd894c921b115404d47779496288c32089b88d4f003c09681048a9f13b417593a08a9b099481843eb94260e5c4fb43c782da04f4060813b0a320d2c0aec325060d056e2d4815b0a8615142a685e30b52056c91385470a8a150c29d815d0b26161c29285ad001e0c849cc85dd0d4e1a843638071013204f42a78bb907d6240c48b8901078e155418b928a87d7153c0ad85450a8605742928315213a1ddc3a187fb10ee20945038a15078e11041f5454f82b6151c2a2853b02ba149451e890d062e2f8a2a6c15b0a8e14ec0a043a18bf63f220adc3a1001e16a40ad415d8742003c2d4854f02b7042c0ad815d0a9615345d0c6a70bc5153e1d085a90a8615142a3853b11ee05042f183210a9d24560c2826512292e360c2891586420862474c2eb001e027404c826500a640c22a7c54f27311fe622083c7081d1b8e0c3825d047d1b7619081408a9f0e844d489b9063a1494350830317ce20944b688770d4e1d0c038909c897f03cc13e43a1897e16b42a786e30caa0ba436e85a90ff22f3418f853d0d8e0d3c1c683a10c46177a3fcc6dd0a7a1fe4408814091c7186c3034811863e4e623fcc54f0742152c5c646e38a9e0e842d486e30a96178a3e8c63910a91b8e0c284bf001e0414173829d063e1b7429e81408dbb16a41d085e30a9f12fc0078185065615342a7924d0539153e29f854d0a9e04f41a681408a9f14fc36e832b0a9a245225dc0592061120603e807f12e50e8624086e30741120619384bf001e0614803838105ce492c10c43a1864e12fc3fc84f30742153c35343a1864e16442c3818507420fec10c43a1897e1f443fc85d91022099412e826702ee16b4279847b0c6a14945058a23148622dc4cf871b08a6120451885c1148616442c391c3051e12ec05283a1142920462ec854b0ff213cc31a83270b22161c0c283fb27ba08641b9825d11c51fe640887f90a9614f448647f9864e16b425f86550c6a1f4429285a90d4e056c48389010bba16d43fc88fc902316b425f86550c6a1f4429285a911d228f4511853d140e17742da89f90ff31344413848310221fe2353c5a9030a1a9a474ca0b0fa30c9c2d4818500e24f7410c837307020974134829d0c6a1b8c2ee854b0a7a238c3e88a7714791f461938071030a4f7410c837304ba09a41c0829d0c6a1b8c2d485dd0a9614f44718177097e16b45d286550b22) (q (ReplayFast.packedGroup 6 0x15c42bc8c0f1aa62492503cc0511a1011e020840f02b60bb417182ef0d3a168c5658a0711a2236c444804711ae16d44728fbf1eba30147dd4fbf830e16a41c08371017a02ec11f85790c053eee0c385a91eba181c13a85ed014a3562503c04102b61a742d18acb140e103c34d81870b520b8c17780431846227445286970b6a22cc7dd85710ae60a2430188bb111e3d742f4810f04ea06b46dd4fbb808622742d68187030a0ea445581131b36199c45d856b0af211f405d8c0d1eba06b413a4f5389720ea2565c381008200fc0758acb02da18340c385a906f20e041b880c1047e180c37e8f438ad6416a565c381008200fc075818705de0dc456588e502da3d0c0604acb8d2e0e04020803f01d6281c207869b05da0b8c0248acb0b6a306c7a98113021e27c42b9892e9ea70e942d681871ea603044c585730ada06b44f8847d18193d4e0c3838106e23d0e30b823e9dcf17f411f4acb8b5a061c0c289cf05120ea451581131b36199c523856b08fa30340e582ab1b41281e01f8041081e056c17482e305de0e044678a070092226c4d380eb09d6168c56585b513692b2e2a889ab119e268c0c385a907020dc43068259088a0a244d881131596261430381ad0bda36ea565c09f030e08fc05885e7124e184c1a084f7a0fa05a2144c1870b520e041b885710ae6180c11f80c08083103c17482ef051201044678a070092226c23289a685130bb4565828908ce1702144c2ef05d20bb427b828915960b8c4d1840f030e0e041b88c6b196e08fa565c2ef05d20bb427b828905c6268c21f840f08ca118c44d89b504ae2b2c635c89b1356061c4c280bd035a02946224acb830e0e041b88f5d047e027c2f38aca89ef003c02d846500c1010620785a905da0b8c1778c6b008213dc7ae8ee708ca117423180bb0c061a5c7a181cb030a38a41558e409e87061c0c28f4304e606447064f439e86010c7a94f438b52003c7a188d49ea716a444f8f43837a1772773c04105da32de30e85c089ef309402042759196010c44c404185de0bb4207838106e2061c11f82e318d613dc9ca858b0d3616a40c286970e2232dc1d5846508ba0edc05e83db1dce222461488bb113201046b785490bde09cc13a806b1d36167470a4ee7830e010c46d8c85119532de0c385a90b820e94233845f184602f41ed88db11962224642c0a50a9131ae4688c1b0086119444e44f7980a06b402480431316119444c42898b16103c34d8187030a0dc43e684f70d2e1c4463581ad051113de1778c8505d2003c08485990b161a6c0ad83710d2e13dc3869131092532166428cb70513061c1c083710512268427b823e996f16642c583710cea3d0c3884c85830a061c34d87cd0b16103c1b8821b035a31ac33a8c250e2131ae171828913a930962d4861d0c0d1f3663c8c85051631aa144c7150d360614207818705c60bbc163838106e213dc11f8c99184a263c4e188db067e092c0d6817918f2321414487cc984b17bc2f48621133513de2d4861d0c05103e34d815b001e061c0c282ed05d20b8c177838106e2253427b86971f763b9c4ab8c250b16103c7a98b2f047e1c444a489690bde326663b8cb7193130961768ee70d2e1a6c7dd84f705de2314174894d05c6253c0ad8185058e0e042d18551184a16d47df895d1822133c6cd81270cce1d944b4907b0af2247c1a081649f7f258c4ab88c5129e061c2d481850ae215cc4b48603123e17a40878ddd1b760aac6cd4c258aa223144a7800f00c2254c61284d90ae215cc0948969123e365c3b28343021e440483d809f02d13b9e7dd82e905da253434d82e305de3dc47734fbb89ee0ba4176894d0d36003c17182ef09c213ac0308c249ee3115c7adc4590b8132de1458cb69b2f224c007805b12ae23144a7891f0176043c6a9c0a31881309646281851822315462d828b18c913de34b82ed05de231427b8d5312ae162c34e82e9129a0b8c4a7869b030e0e041b88f53047e1c444a489690bde365c2e0895308ce30926cbc94912ae061c2d4846508ba0edc44980bd07b602946b78d590556365a7a9c40f0b163d0e87e84c2881f255c2c5843f118a05e44a785a9030a0dc44ae8c110ab6133c6cd866712d21c442f3861d0c0e258c8778f5d0e36119422e809f1126255412d9177107621143ff875d1052103c1f280cc89ef1a7417482ed129a0bbc46282e3129e1a6c0ad85ad030e06142d18ee70d2e13dc1d4895d1822366c33389690ad611f460682ab1e73375c24f8dda89ef1a7434d869705da0bbc17182e9129a3b9c4ab815b0b461544462894f030e16a41c083710ae615c42b3891f12d22584087834109ee254c2da89630c0617a47018ddd10070aac6dd44f78e2a247c4ab803f02f2061c1d584d9008a110c2e088930ee2027c0608169047e1e0483d87830bce200c3a2888515d613dc2074ee782b6168c2d68a71267e23144a7815b030a168c53885770ade25a4607895d0cce366e6f08dab0516381a6a9c45b08ae33be4498c89808a254a643c2ad0552321a614c9ed08ca2292613c04711ad309602288929847010c02488a093df15c436344d589aa13644f74c21830e4e5417d8c88983f25240c5896a9837253c02489be9823253c089895c981f303c4e4810f1271303e0888113125123f647e8909072e240a606cdb51b7e127c6dc4c05918a) (ReplayFast.packedGroup 6 0x14bc29a8537155d4fee18186c8a7f30e3c1c880b308694fde0bd88288a8b19342a28492a08f1c54823464f8656193a8c3c71502ea41fa6cbc345230d33be0918cef1b2d41fe224852f20fd405638a9014904f14bc26888210ff6209a9facd430396312a9f9c227045634aa573c715067a2b9c9dd53f18e2a157433390468c9f0ba4327829ca7df0d1c3784bc989be2f229f6c58b0b3212f29f5c57127cd4fa622f85a2a7cf18a42e49356a7b31034934525381e2494a8fdc03923f54b563418681069e4b525e2c14f17891cee129873a8fb3128c3ec53d786e20de418353d388ae119405d53cf882e0f6a9e0c3bd19194ed62bb80b724654ec628e91caa73b15cc619539781ee23e225ac5130969433e14590909f6303c42518fb1219d4e162a185a2a45f152c2d1514188b648ba237c49f08dd213624a921c8ce719cc900464181e6127c426839f1f6e19048a052ab8b9a469c305826325554dc62798868a6a34c7c33e838ca6870d241a9813aa6832b2c1ab813aa67f0a541c6532187620422974c00500064b9e17d90f8a5c30e3c42b52d78ee24f5407552cb83ca06927f0c63107263f8258ccb191f4540662cc90189f4701b47d1528580ca00a406292850e4d4afe25b92b588fa11e41d48fd30ad214ec8b585a2a5671f0c17f4389819a0e2482952b18b3216441fe52a1859a044c092529386962ad25c4c17917110fd618f83f4a51715a422a85a2a4df13ac34f526381e21c9a92ec0ef0ec23e249a84b41830a2d042d8525b89ce4c8292bc36f06f608f2926c06b25d12c0e2038b029f6b212c7da912ca49718bc23d84790a0612bc2d14c1da18e103460e8b02a45f02d4917523984be07c41b8823ca463089c8af522b85ba0af41b7829ca24b009c89247538ea62aa2914c3bf00b9489e92e8108a40704f46198140a3df03f40a051e986f60e0414e51e581ae02628eed25b0209476e0a78096a3b3036c05d51c787523f4c53851bb8ad210d42c98522a357212c25487dd106a4a82590c0f11641412e2ae904a9aaf15746ab4ad784da0b7c1c642c3a3f20b0c198810a8e771cec03e8ad6a34b4d0c10c519b8dee173430251398e2e0cec89c519588a23eea8c9c0551fe50d962218364a31f02cc60c51878aca029c2f792ca9fa30bac0f844f7a3e2029c1a284f6882311142f691f11fa2104285ec6f1217a1a3a8bcc36f06f6090a8aec40b00da47628a5c3590e19304e2ee8c130bc144be8c5907d22ed3bb62d98eeca20f0aac84850f389be168a869c325071900461c980112452042a859c3930722427e2b5852295db45dc5768b869f0f04c40378f86a13b18ac2468478a12b0c748f2508b8e2a17ac2259046a0ff134480d4a4980fe292283ac6950b4541ae78882fb1d65418e34c85a2a0b74ac41e150538676059a825c6610de13f16326869e9f77028412680ce9ee3043c166812685ab134c16a43b185de13bc7f84361a2e21f941d8435f86c20d7c8c34f5b8a8611742d145a188c2168274dc4ef05de1a7a6abc6670de1354e225861286cb156c1b24c9982f2136c4144c878cea42ca352c71b067a17a4352856120292e1e2298b868223154c0888162984f138c2d14c238222049a25ac62f096a11f2600cd571d2e39aa565c31f06960e323e6c0f31f123e84433827d08e2191c35747998c2e42623cbd0fd245a168c259842b07510ac603782b08aff116c2bf476ba0ea44b234ec6b103f61ba410d8a7c8b0313ec07982fb210a11c440387a310ca4b840fd41d1851626c2020c1d10b121a6c02085ad0ade15a423e82ef05d23262207c4eb08ae168a144cf5b0b450746020815b05da1a747b885a280e7308c6138888808f3a6c1458e748083011c020840f001e0bb417482e305de0b1c1c0869700e60a242c085b500c203b43a188d1134626fc26c8103025205143b58c010f32062c12881d08e872b2c8798c668b03010403982ef05c60ba4176869b081e011c34e828902b6168c2d6800f0b520b1c1bc838106e2160430185711aa516060c3823f180a1d0c0d6899b04b211143cb858103a11e5e0d68985001e061460f8219011e040a3a1c1851346273c4c3825923e22114423874306ce07440c5896f0432024c0388c0113820c5429b909c8513011c207869b001e061c0c282ed05d20b8c17782c707020dc414489a313861f3403085b5139e096422281cf0f2e20fc30991f10bce08fc4c3428980e601040ad869d0b461a5c023869b001e0bb417482ef0702321c03085b51f763f142b382891ffb4e4c0744fdb931e28442f58a189aa715ac6a94fc582b6168c7e285131931233600788cc9933056c0078c989f8b056c2d6800f1aa53efe05385489f77056c2d6800f0ae615b46a9c47d1933124c0844c87830e31ac63c40738d2e011c34d800f030e061417682e905c60bbc02d807318f21f344d18c6b990e315a039c04102b61a742d18073189305b405d4acb830e321c1598c9a80e7103c1718f5d00e60b8c2078f5d180a0bbc1768a07001e016c020815b0d3a168c023869b030a0ba416383790702111c56585b518d6268c4c380a518a6310c1458c4898d7095c0c28c6b035a262c26c8129212a1dac03887990432307c0e84acb980a16a43038acb133606b44e74c05938606b44c74acb830a2b2c4d189870bda3262565c18518d606b464c85e91342))))) (q (q (q (ReplayFast.packedGroup 6 0xb020a6c5ad001e1a8432f86872056010450e8411104624e44a2855d0e2a053449a84c9102a1af4496833d0de2221434a856902b64a2c2d18931087e116c29793f7111d20562d685a9102905364118945127215742088a1d205601042d686870cbe16a440a84e70e2a0614327892702b6003c35086bd0ad24a2c49685a312620cf4185845908b61bc449f888f10fe221c12d817b1fb21f540a682d311da03dc4604823a05601042d6868710460d449f1495b830e105420b8240904740ac02085ad0d0e208c1b793e2904740ac02085ad0d0e282c50f902b143a10444f6871d02ea010432f815b0b5a16a40c286a10d9a15a420783a70d2a168c945843f08b2116c05c8245078a3e9c2a2895b0bc2099410c854d00e200fc56393ef10fe220c3fb873d1082208c8fe89931f7622a2411ca0310462632563ca4713f62824512871b104d29ce26486d113e114ce299852f1201256e38e817512a225a44ae894912a6256c4b189550676132c297908a943f104481580410b5a1a1c0ad81870b520aec1a486cd0ad2287c22c9074943f1044815815b0b5216b4343818700820aec1a486cd0ad2103c98e49ed8c2e466a208d02b008216b434385a90822205650586cc889f072c6ac4411830a40ac50e864f0b5a1a1c32f800f030e16a435086bd143e0cd41b983510c160304208892d127225144998927124a157437885ef11062104227891f04962b9c5ea8b71044a2f02227c5b723e224fa208c0410e3a2054818803f0b7616dc488841127de220444188850fca21043c18a73131e27b4508844f23e529ce53989951316132c221836894e72b1c8f889e288231c745198a19134227ec52380a70821205638e81750b52182c0c2864f102a279c50c89bb12d2268412580a714e64eec83d905294e706140c88b52902b05d40c381850e2a4fbc44290130f0629cc40a80a70bde2b1c6a38d591ae226944a8828703920a0c3e44815930a252440a825904a2266c2eb896a958f029c8294a7393ba26ac4ab898f04964eea50fd02b008216b49f18686902b26249dd8948895712ac40a877e943b40ac02085ad0d0e16a43648a0b86924f8a389c71d068e1c4a48bc45b00bd24467ed8903958e17bc2f68a46917348546af4873830a493a40fc5b31e491b4626884cb1435188e20e85a287f314d429b891686d71c6c38c8a40851f16a421d8a730489067e1ac834b0d91024e31486db0caa4bcc1748623064e2d6c04940958ae24aea049c6290b92067c2d886db0b92177431486550d32067c98883f915fe4bcc311809506d60c9c1748635030e473c2e0845d0b461544222910b240e024c05e9103051e285452188b713a6267c0528615835a17b46ac4093830a024c9ee44458d9615ac364428f8d420a3c43a8841088a229481e8a10888b1a841478875108221cc3b486150da2096422246d1922228ac4598a1f02ee111c45c461581ea2a940998247088a2394515893f05ae20aa222c4450c290a3e8f086d1212a287409b8906812b1a6436d85c90bba0ba43148635103e16c4807807101260fec04a87010d92442c90f8a0b11ea222c481828f1221487e50a8a43116e267c147c0a5051d0fe6314815b0e7e0fe257fc455251629c49f3436b8c521b6c32a8699262217241b591cf0e722bfc90f93e695ff454c57f51cf8db617242ee815b0b82117457793eb0b450dae0cf86290db6172431a86a10b62255c4ae896712b6258c222855b11721b441b591cf10e910461cb841087f3172431483f8a207440c9d7c3490579442e1a580569173132445c507f82be1254607811b11a1365e48d88f51b2e240a368c5310da122e638b85311171362638a8a458aca41fa489c717089214d445cc7cf0a973e2c368452582f6132c6c443f98b0e14f495e419f871e0e449798623064e18a436d865505d2172431a86a116b617741fc910b282a067c89293af26221a642e08b31071a0f0c1fe93dd048e00fc29285870a961c442f3920722e6027c45c86d114ee21d448988410c2122e65228aed1171067e193881f033e4ebaa0ac35900ad4ebe1b9834f06b6086404a813aa2170e442e486db0c521b249f383050a7a2cc41fe43f98db61724314865525e60ba4311832716b6177422e83f9275d2d6e2e486db0c5209a4552838d0d961b24380850d0c42418a530c2632215296e29e85670b45188e80885c90db6177c22f86290caa188c98886170d324af429e85a28c47172436d85df0c52195497982e90c4614649f38b7b0e022d6a52ac4a305662722416c82d14c229540538a5aa827061c74c8bd71e91504628c81370b4613bc082540f8a32168a8f5c255089e1852844d1eb09b6122e8448124874712dc1d142b98a0e122c23b42b785720adc1c651dda3ba11e2a06c01f225149ce939912c953b03c454e540b8cee425aa04d24d04524efe9df87a0a80f18bc23e4025804a0614009540580763da27e5c225215200cc7e55403805e005c39954018a3a1c7c1ec85a5083e104c23d847d240613742a385a29ed34f2c7b49230a7ff0aac0dc53fd88ba13ac1e143cd87260f32849c49f1f71411e00c90929ebf0d5c7af43e78a5e0f9a36cc5310db12d762c4859116b9362622887ce960f0e5c0518d8887cf11241f34aaf8c8e29da556c55d208d2aae5578aab0a6214cc5564aab955e2aac29c8b06955f) (ReplayFast.packedGroup 6 0x3f1490e864f1fe204220ffc1871bae0acc739418d874e13ac4f64075824a28cc0b1814d00ea06345198187058227243318a2f008207fc34f428d8c6a193432880f7146226c448482c9062e0a348c441ff9466198c51785ad0b52024c32685210d8d01d65198163024a053403a818d830e0b044e48663145e13bc46f810f1ba90456036806b1d4d01e60c3912b1a9d01d60c680751466058c092871d029a1a844ca8079068e061c6af8d4f044e2bac442878302d20acc1624079824a01d44ca8395014e28348eb824480eb058c092814d013e01d403c800914660d1c38e81870d420b044e48663022a28bc6ec816900821e0c34f888527ce1bcc0cac4f31eed01d604f812514660d1c0b1871d029a16b40c385a9030a1a848c5877d0f021e0c3e1873d110a1bcc2f38195058227243318a2f00ea08fc1a5819f13c2193c17f830b136101d6130825d04c622ac4bd8a2b00ea2af20cac12514660d1c38e86a1013e462c3c188850de61df440c815b0b5a16a406080b9132a116c2f585a3145615a43638a270baa27fc29483c90a0101e603c8187031a03041ff8b2d007600e46d8418d824a28cc1a3871502c61c740ba814d0b5a061c2d486a1058227243318a2f00821a7c31a86db01264f9c3648a31033e194409b89b112120b2418a909510da21e480987d50de6091c2f3823e80f3058c519812502b616b40c385a9030a00040ff85a305aa28341cf84310ad21f6c36386cd08fa289c3f78079132a112c51585d70db625ec346818d1c1a089c70d418d832a06344d8895d102b0b94439468d830a0664718444b830a1a842f58e311d563bcc77b8aeb026213d443f844b0fee46b203cc09f030e02d41a588ab0dc608fc4bd8263231601e451587810e7a2af216ac14d02c628cc0c383ff018202ec13082c11392198c51780410d3e16b40c385a90db61e640cf823e83ff28cc2d481ff07fe02ec2338bf1145617a476f41ff8002061c506839f08b61f8405c8793043637548668e708393119c3014163829a3b8c092814d03fe058c0e482f30b5a11e438e81870d420b0416a89d5138e2724077907f27de22143c1918b0d1a128423689cd158e3b1c3898e908d1b061c76887131d3107260a681c91bd912ae0c18dfa82c705342d681ff08f204941428163027612ac4f0811b1bd912ae1398ded021e046c46f80f513610a1607780f31bfd058e2d485ad0d9205340c2881502c6395436d85b31e9d058e0a681ff0b5216b4366868d110e13cc092871d00de24f450f813b02c61e443d387b904f609fc528818517520cec18582810b5216b436486cd0e3a003c08486db1cbe0a1425581f31ec63934563c3a709da27b2255c06f02ea145425581f694a31c742d485ad0d9a13cc03781630f7209fc19d827b06161e9c141828b029e024c0ba8c2f1a4208148af85150957087485f93cc82c7202c399847308e200dc019803b099212ac0b14a1f829a07fc0c381851c2e16cc0498ea0927b061409d8e41003640ba443c5ad08f23c8240ac5a90b5a1484366468d829a3af20ffc125029a07fc346881513aa27244de888720fe24d607b813a910f2ee46e8468d85e607fc092871d02ea05340c386a1058227544e48715068e4fbc44288870f060b5408b907f01f2268c8c5868d0e263af2440c0f702791c4e035935a8d1b027c0c38185272a385c1418287060a1f54123821f047a261a16ac18705821c4c4ea41ff824a05340c3834105aa28cc08d8dbf05421a34519871d02ca1df43bf8f8b2042220431a89350c9a07fc52749358b5a16a435086c714a204dc8c4891a910306145d78daa8d1b279c1398af313750b5635081c90e2507fe266868c8393061c1548e86824b05340c386a11272251416089290686355c4408769024a230426792a0824b05344a28125126a24f456389390d42061c16089290686355c44386670e2a061427480f9124e07241548a1f1c2e3a4414589ed27ce0b520e4c187058224a41648185172636fc6d582870faa374410e81ff03922494490891f05d64a4a50fc939030e0b044948667030a0aa42508e17143e0a2c24682d4958f24e40c382c11252199c6f08c0f118213a45638eef094244c450f4ac7830e39e40ad8fd30752168c0c1841f1de924f649c86a1128a05340c382c112520d0c6ab88870cce049449a87150b5a003c2d481850d9224b449e8c0f118203e4493830b059209cc5ff8e791d5e38cc3ea824703fe0724490891f0bae3f44029893f04b6223a4f6c15b170924f6007892d030e0b044948de104e62bcc4934125928a24e40a685ad030e11fc23c89ed024a24f423682c1143f24e40c389290cce3bec74c82a91bfd27b64a28939029a16b42d486a10d92250c4f68041143a24a41a186671aae21fc4408f8b0ed2287c31a864710e6249a50fca1d1252250c264847f0b5a0b5432d918911da03d495088c0943b061c9d749ed928611fc49c85ad0caa250431c866105ab3c0c0c38ea10582381c1548928824b24e42648945029a003c0c386a10d7a24b419e89ed12821984825888120421da416a8927143a23041608c0f05b6049250ec32b030a0b9c36d829c93db251449c814d030e27b433382c1125127b60c2864f124e003c35e892d0b5a11fc23c8939029a205449482731bc23bec60784a111823bbc411d21d076120560a68411830e)) (q (ReplayFast.packedGroup 6 0x14843e28dd90f0621a40b0428d93c228c418881870582272449c85ad021e237c74d8635062a0a3450d865b0a6203d436a8add12110c5649c81870582272408788df13c2087613989b101ea04ea0b1c1d1029a01d410e816304971ad40a141638d12061c16089c913c216b4518824b1362195c139863b02c5092e344824a843b1a240e8814d00ea050c35a8315049628c434485ad043a26c218ac187058227244f082731362092e09d821f8b5a06141948c310539074649c814d13c20cec0ba807506e20e041638041145e074446f821f13620b741728c0f12ba092c18a830d062225ec51882598bae16fa125c187049609644ca8ee714550c5626d87192371087e0e888df008228bc38c838106e224e40a689e1067601d40c3830b043e0b0416f865f0dee257411f89950496408a10fc28103a2237c0208a2f029a278403a85ad1392303c13981430d6a28c410ec65721c107460208a2f029a278403a85ad030e0b8417389c90d0626c413981430d6a28c432b863b1bbe058e73b82b31e05053603a86b71462053410e81d1181e237c10f804105ce058a10fc0750d6e28c410e86350d8216b423e815b10e626c4323863b143628bc2738492843b08740a6893900ea0d3c3608a270ab21adc518852b0d420c54517804127c62724607834111be12644d883170592087a24cc0f502790c5610e814d127201d41a786c1144e156435b8a310a561a8424c89c9181e0d0416788df0a96087c18b831d136203d4484421f8e2e05d40c386d510da21e483d87d502ce091c04f821f0629152e38b8175030e0b9c17589b112ba0c5c36a886d10f241ec3ea81670496094404f899523ee25ea24cc6b714621c5c1a78175030e0b048ff82bb05be197c37b83f5047e0b1c170895d1362265446f8317068a092c826916e843b053403a834f0d82289c35b8a310a56061c350821d093228bc28089c923fe0aec1fa82c705c226c446f831709b62152280d3950b5a0a7c15482b30d063aba24cd3950b5a01049f189c9181e0aa446f8ead027a112e07a80f70cb508769ca814d00ea0d3c35b8a3102b616b40e889c9181e0aa415988df1d5e0c0c34186f9008213bc1d8838d0b460efc0f686250b8107460c382c123fe19dc1fa8163945e18ec4d8414d80ea1b0435b8a310b5a11f41798185029a372c6e18d9f01e604f40e8863502c507462d681871b9e07444e482c10cee419a0e8cdcf1b864e542d6829f05563f7c6e8414d927201d43608a270d6e28c40e8814d139218d41a085590a561a840b2854b0ef9053603a893903a227240a681851b4216cc6ef41d18d82289c35b8a310a560d3c0ba85ad030e1a8416091ff057619dc37b83f5047e0b1c51789b10cae265431d8317068a12646de414d86820a7c3608a270d6e28c4295834f02ea0614350814d03a20a8410e844b1362366c18b86f70c8a126638b81870daa380443c82270faa2654123823e889721cc02082e7145e422446f421d8ab228c429582f30c6a08743c28165097e1df43da8f8b10321e8c36a85010636486a10ec63514621c5c0ba85ad030e0a0418b86570daa0104436887920f61f540b48247043a027c18ac38d24ae26520e8c5ad030e36fc34180410d2606140c38d9d1b7a21cc0e8414d868216b4360847d0d6e28c41798187030a0aac6ce8db901e605346de816385163e344d887b910e6202c0208fd50c7228ba0a6c1870b5a1b0423e8db9144e156435b8a310a560bcc0ad85a90d4218d40a68281062e196c32b86d508fe139c4368fd5238e2d2c83d88051b6a36dc0b48f6f1509053625f87b910163f54092c47f012501d60a6816300ea04940c382c113920ab41558db2824b05340c382c102490c0618087c8824b01d40b18315272a0aac092814d0b5a16a416a82c500821264273869f1f8a1b1c0c6849b213a112a24dc49f0946371a24cc5ad08f2271c225849f094611b46e3818d1399112e6e584a920fe208c761431580ea058c092814d030e0b0416a82c5089619843468281062a1b6c0c382c105aa0b1433086670d1a0a0418a863505e61c742d685a90d421b1c32d89d3031a139c18b849b0c6a427424c449b8efa3e2c36944998cce0d1c0c382c10d421d9c7c58499093e128c6f144998de6126c24c8df28ecf061c160918911f203dc83f8c0d021a05a2379c6670e2a05d43b386f30f9e14e447c80f711a20b4c41546f382b610fca07468d8cce1c5416a82c500821c740ba815b0b5a003c2d481850d42268c439864f0ca218d436389d3138e14c4264868d0f9e10fca08468d8a62152a330c18705820b5416280410b5a16a40c289d505560ab433089bb10e6193c32886c708f206346064661830a061c6ce85ad001e16a4140828b1b7a42744488c0d1046063408485450d8d112e0b1814d030e0b0416a82c50b5216b40c286c90c9e1b6c18ac041001e224434f41ff93ca07cc4ce407582c6053403a831503fd0f264dd8661136d0c5624f84a90b5a061c1608ddb05aa11e416284e70082427434f41ff80ea058c092814d0b5a061c2d482c103fe0e9c16a82c5008206349ab926e85ab198433289d4858b293c33389d083ff061c16085ad001e375c0ff84a320fe2754774866108f2274407c93c51d3501d60b1814d00ea28cc2d6800f030e16a40c282c11392198c0ff8a2f074e063402084eb0d8e) (q (ReplayFast.packedGroup 6 0x1640298549023626fc44e85bd08b22c1c4e145498a9224a44a0892f059e16f421f845912660e5c3f346fd8222162c37e80748e5b253c08d891e8de704442c580750de61bf69e986f906b21bf42fe85bc8de7044403a81870de60d6411e825f04411bce379816302223f4c07f8187030a1cb46e882c11bc236ac6fb8dbf1a721c040358987131224944ce8341059e09dc139855f099a28f44c2816502761dfc07a8769024e232a396c11100ea16b4330c6fb0cc11c060c38dd11b7e089469c46fd8b5a061c388823f23fe1a0a37cc0b908b60302379c11100ea16b41a781631bda198634193e305be08822c2c52d0a5224022a4c4cd099627da288c4570b79058e898816289370aac6ea42ff8b52115422c85dc82c7197c0c382c102223f4c07f80750b52061415083eb12520bfc0b1849f093614444e1854901760304230846701ae304a2a4c1871a6208940518987113a0d64130c261047914460c382c11f8e116c4c380b9044a34c20b1c18705420b046e58df302c626fc1cb89c31f8e116c4c380b9044a34d20b1c92927a6119422b81631a690bfe0888fd301fe29542548f0882c7227405189c28223044417f8163062b13bc096828c8543303418a8e9109423a620b1c2ff074e03fc03a815b0b5a061c2d485a314e21be42b587010dfa11f45a584f701820a846068163062b128c2548e8c82c7061c0b194128543056c03a8a710b461c0437e84f7018216a42b58b4b0b5a11f437c82ff074e03fc15084ab0306504c2508f34854316b403a815b0b4615ac23e8a7105fe0e9c15080ff07d624a418a89c287d70aac1598f38862b056c03a8a710b461c0437e84f7018216a42b58b4b0b5a11f417f83a7054203fc6b782ab137e261c2c28397014e29546c242ff82220a8407f807502b6061c2d484ed05fe471c2d18a710df215ac38086fd169613dc06083151252270c4c380a70a9216141a28a55095236121a2c1831b190c560c3868d023624cc6b782a9055a4b4c0b1c4a11d21044603a815b02220e9c1dd91c68223044403a82a1062e03fc17e86610b860d140b184cd0629058e1a281110cc216f403a82a1062e03fc17e81870a22058c60683eb1b69144608886610b7a01d4150831701fe0bf46f08dd71e720fae1f58fa70bf644f20b1c2ab02c637dc1f58fc70bf626741138e02862b071c0c38665059e37846e88dbf1bee1a3c153803b10a641ec84488c111ae157c1cb8169062a01ac112872c868b0d148758bdd0a210d1615088d10222274416d80ff099e24a42af8661137e170c2de826d00ea0c5c17e8187030a30342c285890de6270c7e385fb130e1c4421d834506e2027c80e8169007e479c3bf46f3872e378a2c2c15b0b4629c42c24661822201d4150831701fe0bf40ad86a105fe198435a86c10ad6168c26384e50d1a23444e889c713a626f416d83110a621f42346c187181a37541558dec8cc303fc15082fd030e01d418b82ff181a04440ad85a90d1a2d2c27286610da61d9c23686f314751d9e51086f38cca37b2330c66113991a360c38c0d02b606146f68f39055627343468a711f8e15d489e85fb086a13941e085bf01724ea4172826b20391b4e6ff82ab1bb51a360c38c0d02b616142d184e50cc3271c2368de68b0b270c49487010dfa13dc4c380c1014e4fcc69b44f7830e1612088c07505420c5c07f82fd0dd2056c2d681870b521a2431291c70b4629c42a8856b0e021bf423e8b4b181a12ac79c82ab125219ac4e189cd10a223443c98111137e16d44e784f7130e161611f824104c202ea088c1750556110c2658397171637cc6e38df1217613d42c281108c4b01042a5c00f030a12662738699244d0c5e0ad85ad0df241d4341431582d245d405188cb1f8e236a17fd0eb177a144217ed07f181e2302150c07502b6061c150804105be0b7417082c10df2168c00782d9a086170a150c07506aa4f8a146c54f0b8508862e184630b7d087610e8187051a353a10ec187044a08a473a41d185b24e520c6c187031a08fa0b0c187013e08a40a6c241132903fe49c807502b616b4350814d13c207440b086f90df61bdc9f189c90d0603fc08788df09de0ec42d1821d030e08849ca8e75054208fc4ca82291a9e0a8e06d80b88543061c73a939501c6063405c89950452353a110c939021e237c19d817505460a8411080e3031a02e44ca82d9a702357a110ceab17a2061c5e9823f0612265417e822121610a860c382a1047e26540d68225044e257416c8d708543038c0c6899501720894146c2271ae10636071800f030e090412f93d300bd03fe0e8807502c21bec9f189c90dee24e40a689e10676061c0c280ff1b8636846d88ddd044e265411f86e304be0984131897b12ba22ac51582030596040207fc1850b5a05840e880750df64f8c341814d13c2272413989b10c9e28c449c86a1031a03fc9ca418d829a27840c285ad02c2074403a86fb27c61a0c4e482731362193c51885a90d96063413b86f71272061c350828d01ff0a8409d8175030a0ca414e838d01fe18d41238a1b0a6244e2146c4f31b6a36ec89885211b7236dc239806f080a43520b0c1d1029a27840c38185058227240b08273136204ec194829d01fe024a0b1d395055637420b0c6a1029a058c517807502861ad414689e114620c440c689391bae13cc19d86a105fe) (ReplayFast.packedGroup 6 0x18842d493a5044216f41df82df105715342f047f98d6a1adc0a0408589020214479454588ca16f2269c4d30d6a1fe42d6847d030a030c341864f001e15140854481905601f4240482b911602044804821913a09cc44f411d82f6047240cc2451422273c4f189b504e635ba3ffc963129e25444a6871b0e491fe62d680c30d06134c35a847d0a8a0614327800f0ff204222a2c5990a891fe62d680c30d06010403a835b09a60cc41c686210b323fc41df81ed0b811f162d685a9026a1f12240c8a3010b120404288948fa309942e044d385fe134a3dfc48115b11e768f48ff48daf225402288c689a718842d484d308c21772309c187030a09ac02981f089a701d41ad80c30dee188426981bc86d3132c1b444d38b521b8c2ef44cd830e098c11f41bd817a3062061c0750b164c0c30e807506b6162c98180c300820e040c385a9037a027c3ce41bd818601040de8a410c260de41c0858b00ea4c0c2f385af0b5a13344c091a500e24742266c0c3008206f4520861300ea162c98185e7099a4e9450244cd810247420dec0c30c261b5c422875d037a1f4404f84d30b1601d49818437083a0f840bd804106d60de41c085e7087e13343fc8071157a28443df855b0a711fe61f085a90fab061460944d386f20e040c28a2b157a01c4040821912f513360c284cd09b6134c51588df14362af4038807f010203dc10c88f28fa301d41ad858b2606030c0208381030e16a43cec23d0a22181a0dec0c300ea0de41c085af0b5a16a43ce87d112e646942ee81bd0d6a2bd23e8c04127491e760618041274a1e723e2c1330d951b5e30980750b164c0c2f386d722ee28aa36bc61300ea162c98180c3099a1b5c2f3917700824e9450146d78c26030c020836b00ea162c98183790702179c36b83e122ee1efe2d48bc3146d1e762d492f88daf0f840bd843f0b52154c29488210ff64be4294843f0b5e16b48bb897f234a01c41f64613818601d41ad858b26061b5c1bc83810bce166421f85af0b5a16a445588b30c2622548d283fb0bba228c35a88af0aa614a43ce88450c1d1e7602088b506d610fc64c88890dbf0bac11046139166179c21f85a903fa09542f0861308aa117441d8607114a22843ff8f5d013e0d9236bc4670f7d058e089868c8187162c03a9303022218d41ad861d0f7e061c15e85e71fa616a435091310dae115422e86070b82097c1c68aa5154e08f418486df026a027c0b182a101860fac3ce46d78b1601d4981811106b618742d487c50fa21b5c1c647d184ba09946128457196d1f162c580750f8a4c0a088c61d0b3216a434f90ef0b7e044422b825f0c0d1f1630e87c38b5217823dfc5a908b61e0c05886068f3b23e407f89d28f07061c2d4845b04c2181a379c84122ed152615387be8a731fe429490b6886f10742d480bd08ce181a151c41d0466037405e418d9dde128477d4163945622ac5189177121220f47c59188822318740c381850b7e16f41df81f0818718d41848187030a17040f8803f0532030c07f8a4315da22da07fd1890a722b72061c8fb11ee23e447e82731ddd01d60c3807501fe04442cc8fd302c6152402080c305821a7c6f682fd076200fc15183bf0b82014c0f6843706b23f1c0c644378b521be421b86ff184a0e3422a86d78dbe1772253c987023624920c6c187030a097c0f891d90479030e2a4804102223f4c07f8075030e1bec37b8677031a129c36b80c30de61dbe12f823e8de711542d486f9048a2f0c5dd45ed830e1bca061c18709ee1be42f68933131e284438d824f0186229405086f39a5634a41138d368187270c4c7833f02ea0614061826b185240741c684cb007e014c18488db1ee20b348c645ed89ee1be421f81850de61d9c232826b203a0e3401f8053061217b405389871316232c26583690ede3dc22f6c929124a24fc460833f049e17b40bc82cd1fad1d9e3b38925014a223a379c1870b5234c46948d37072e10149f98d33131611741ed46d782223f4c2a480750df61bdc33b818d094e003c36b86f3247d1d9e05380a311311bce2a481111fa601d437b8677031a1bec2538eea8daf0ec477581870b5217049e9845708ba09041ed86f30dfa1d9c36b804304ea22942f688b28daf061c62b8c5f0dae31823b3c187140e20b469446fd830e06146dd8da90396318a379c1870482247c449896312ae25242f680a31a6d129e0c385a908b2117c233846309ee0f6c15183b10b6e129c0398c5718be318463186d7880a3012253ccef11890a8e233800f14f5063603a85490cee1bdc37d81111fa603fc17e83b1007e063415186f300b2014c2db84378dfa2494497888f127e132c21b89330bda0e5c0528d86886f1c6c126817b087e003c0c385a90d421154122893117761ad43608943125a14d418886d710ea21dc39e88411052033c6a984a7086d1bf621f85a902ea157c08d8987139e26fc44e871b099602848ca87550e7a1ffc41086fd1386115412289c1177614d435a89d28dfb17b41b246f3854600fc21f800f0e5a1984379811b130e273c37e805f137e116c26589c306d21e748f846fd88ca115c44e89c3014217b457646f3830e16a44948925035a1704232845708ba223c49983db19091986007846708c6017a2a4c11100ea16b433086fd0de6058c0888fd30b3203fc0c382c105fa08841758ff1007e)))) (q (q (ReplayFast.packedGroup 6 0x118c54585a90d1a0dcc0b888f30bc122be00781850ca2193c3e281048e2319d4388468d80ea15cc0ad84df0b461a341db84c28d8f01d42b985ad0b52306461991268d1b01d42b9815b09be168c54585ad0b5227ac26280bd183230cc366851f076e4fb2262c18706ae08fa245c0750ae6056c0c38f6106a647fc160848b1516137c2d189eb08ca08fc05e448b80ea061c160835305760b7c178c6790b8504764ab8abf02390a3620d83a484e32f742d1425985b6122c8b7416389ce0412061c9c3130e17bc4ea407580ea09c441d835b05e2058c196838d04ca1f142eb80c302b61b1c2d1825909d6170212cc07504e220ec1ad82f102c60cb41c6826504b21f12138c0c302b61b1c2d1800f051a22bc13843178b5227b4302427185e2030c1d380750b5a061c138816b05760c5c0b182f1051a003c2628075074e09c4059805d0a9a05ac36385c113da17ec388428d8186056c36385a309da0a320b1c0c302b61b1c2d1868d09da058a18bc3170d0d1a36346816284e3131436380c3086a1484901416382c61314061815b0d8e168c17885ad001e16a40c28103020a139c2478271053a21cc1b7832b02821b2458085fb0bbd1a360b180c302b61b1c2d1828d89de13a4353828c8a9f13bc146427185e216b40c3902b0df60aec3414163898a030c0ad86c70b460bc403a85ad030e20ec50f835b071a058c27782bb02e21a0c38885fb04e20c06096854e82c701d441d8c190186056c36385a314761394275807510760d6c1788a1f071a091c0998135098a44c42d681870d4202cc05b82bb0d061c4480685fb12a20dac32981630d1a237a0b1c2db14a2058c4bd89e1132a0c3419b81f3060129464e4896f137a261c4e789cd113a271c18683390aa6149c22990c88d1b16b434188d1119a1404346497392e60a82329c17b0ca528ee03a883b06b60bc43e284c50186056c36385a3030e061415d8a3b09e2290e32793a894770d6c2d684e724b61c444bfc5fb0b79194e0bc888884e302cc05b8270898b030c36382f100ea061c329816b057625fc262838d11c60c5c38844c58186056c36385a3098a139c00784ef00ea041450fc3310f8925fe00780c302b61b1c2d184c509ce13bc03a883b020923ce133825d017913162d6818700ea194c0b582f105761a0c1d491310186056c36385a3098e16a435084c5058a23cc4bf89ed0c061b8c4888f3d17ee380a4f6c5ad0b52175c1348aa50d9125fe1628a2f139228cc50682cf0686158485e48f3898a01d4329816b05e216a4479897f14c217824bfc653001e01d4262883b05e205ac47990e901f6030c0ad86c72562168a479c5ad0b522a941c687f98dc21b22262c5ad030e01d4329816b05e20aec34186c70b521c443fc88e3071a23cc19384c50bbd25ce1f5896199b20aa467f418d855206324a8c5ad0d06061c51789d1133a27944c082a103e60fac2808dd091e7131436380c302b6168c47984ed0b7923ce32980750d8e05ac2d6818705e20aec34187110ff21f1447944c580ea0bc4329816b0d8e16b40c382bb0d061c44262920691c716a447147f98b521fe4198838d11c708cc471465380ea3064329493f891e024a49ec48f09e124c611582292729194e03a883b0186056c36385a305e216b42d4818502e230cc1b786c9118e22cc4988653053924c603a883b11e7003c08148c789da0c5243fc187273d1b1e17880750b5a003c0c385a9030a16242bb856d0af223cc1ef86c7069a0c94099903b02da0aec34388c7058a21fc34f48c7830e16a446386030482244447e48c7801e09bc2eb8097118e175404248c7830e33c45eb8d1c85e3030c03a815b0b5a003c0c385a906e20e0402082f105c21a0c89888c709da168c2bb857902da0ea407d8ae310760b1411e8ded282630b447e89110bae1754095908725ae021468b8cc919ee12840b048fd830e3a745eb8f4c918f0bc41758894890301cc4498c8911890bc6061807502b623f417886db01262b8c27285790b450bc647e913102b60bc4272849285e30bc416e85ad00821a0c240837100ea003c082883b0af2480438842f191fa120402080c300ea056c00782f1118e410c2d1492f8baa16fa47ec0410b86120603a800f05ca120417280c300ea056c00785790b46410c47e4901885203ea47ec0750af20dc42d6804105be1a0c998871091e716b42d4856d0af21b32463c5ad030e15e445bc67f058122ce0078104915f139408248958082170a447c1871362268c443c3eb054121fe327864d0215030e31080c290eb06149b544819076040a16ac37b047d030e03a80c305aa01042cc85ad0b52120443a85df0db61a7c343835327c521d62d685a90bb62b82240c0c305aa01042cc85ad10ea1a1c43b869e810b1204042897290f315342e048778b524c2243ac07505aa0d4c02093e2907b193c081483b8b5a16a409a81330d991de619881028a23061c41e42d5818616a416a85110c050b5606180750b5a19fc3bc82d5058a3c9c288883b122121561029404907b02dc120483b8ede16fa16ac18706a64532162c2d5058a28ba3bcc545018601d400785bf2452162c0c385a9030a16f422b86030ede1de40b8837106e607c216ac2d51466198c4e4476f830e0d5c3b747798a2202f208ec965112623144aa896109b60472269c00f0ef1030e06184d30cee) (q (ReplayFast.packedGroup 6 0x10456084d7133a01c420586632491039606886a7089e0304007818504d20bcc139813b049647a41948875053a053c172928d01c909a606886a7089e03040238269124a263c4c483410606151412a84db09ae0b1c16488730495136e4b5831309b620541254255808e25ac123825104aa2a944a4899b03de1dc22a2c0d1131e262422780fb00ea056c0c2840d081615142228883074a1d9c722454581a2113c06086bd0d6e24449c993b889b725ac22780c1001e16a40c28319062623d412591e910ea4b5c0a7928c89af0344492856302ea01d40ad86a1202a26842b880950d6e1b0433a8883133e26644ce898b0e2e14ac22184d70fa509a606886a7089e03ec023807502b6061c0c286a112620cfc4788545126624841248269123e06b4165939517823a5470a84070812080c7479015074a25142b8888284d3011c0688921089e01d4350826b154a0b1c02082eb05ca2504460824b0e3205e426d83130f92426c809902104d2251404a86b70cbe2f6c4a1454592620344353844f0182011c053897511b624ac55280410b7e07bc2a280ea925724c42278187030a09ac8f48957049606b40c58e1491b7061c3b8826f154a01040f785c312ae01540d688db021e36ea478c8f11255251e0f7922691e3029c4ee488389be11942d1483d80ea16b42d485672721133627086812779092e4c289ab014e249a023c0d100ea056c023824b011e133426f84650b46159c09e482d85560ab46dd46a79252270c0538986899b011c12584cd01c2003c047807502b6061435385c10b7a014c27085a3107a1112353c04704961334070808f00ea056c2eb84450b46137435345af9ade07444c744cd8b5e20b42a6887906e2010499884cc905b011c12585af228220b406b807502b617042e185d709c211142d1482d830e20b412045af849616bc023824b01a201d40ad86f9018215bc2d184dd09c6220a449c4e312a9220e04788b28b5f1dc42d74879943e153243bc2271ac1092e03a800f0496137427084e309be218602e89469077061c6238227188920b62d681870b5247dc0cf86ff0bae180a3b3c5b31e651bce69f82271a7908766b482271ab5074610e81d086c313441b046ef80de21822edc03b16d1092e1258047001e176c361c14f0131188e05d84310c4509a657586ef1282198c494424b82b611142d18621088a011c2d483fb0bb9011e068815b0b5a061c2d480470bb2176c22282690d86092c2d182ff0176181c0cf91f68d87092c379468d8962168a222c0750b5a16a42b389ee84d3092c02385db04d21b0c0c280470bb6176403a85ad0b52245413284450d9208641b7868c8de7011c2ed815b0b5a16a41338461171a11142d145af90f216f2134c07502b616b42d4845d15de27bc2d1424b808e17641258074808f06140238269171a230c068813a808f061406880750b52177460988f10172011c2b785710c0e24446be844f8ece24cc45280a1131d0c5e05c8187030a1bf418b844f1a8d0c5e3b3882d1266043c4e1404780ea056c02385a30497138426f85bc808f061443b85ad0b5e16a42ee832f234a47a4132838101a2304c478807502b61a8412583170b822a2c48886f3077e056c54580b9030e06141108e3d17de113c3b389ab180a011a227c44f18a11bce488891f112625a44b18aeb0de6220a125c0d10d6e092a06ec8f10bb9034606880dd00ea15cc0ad8a510b4611941d2883b0a3e12f2528c83b00ea003c26e84e3147704d408249ed8baa16f206ec00f02b601d42b980d101ba116c4b3883b0b52148409a8439231e2b8c7af86050bae175404e49678b46138c4b3483b9076037460c483b8b5201d42b9815b0b5a1b3441d85a301a2119c23289ed154a287e02085bc93db119c232826b0b81259e07480e704d62cba130c18704c120ee41d800f01ba01d42d485ad0d9a0d34574895589ba04124a3c7c502110a36503828c91e3061419793dc915f003c271882589ba0422388cb2f0d8f0b9408440dd8d8e003c03a857301ba138c0ad8b2f09ba06140f78093244d1b1e068807501ba137c27184e109ba16f45e387c51609037606880750ae6056c2d1846508ce037406d88248d1b1c442de428d919a4e52068c28d00ea15cc0ad80d109c6168c34685bd0442116430e83a50ede12f405e86c6851b061403a80d10d1a138c1468ae30c9e003c1d8805f0082056c2d685a91076042c32681ed154a1b3428f8492851b15cc1ad828d0fa319d426140d181a222bc346800f00ba1f14068428d8ae6056c2d1828d02e11f169c693a281a34ea4068883b0f8a1a3403a857307661f444788041190d23c631085bc8fa31b6c3e24259918a09644b247c58f8a0346346800f01a2026404b85d90fa223c243cc04110f1096626d825891e3003c02e8825830e06142de804114cd1dce22c85498b4613842e1453580ba4e8a245c07502b616a436d80932022177c26e93e881a3003c06888af02050346346800f00ba122c35089ed143e034480293a081a3003c02e865312ca253c4a988c5112623c438c82db008a11440688535128d03460c3831904a601f40688c390a9230ea29ac5d70bb2259c4aa8535063a209403f8772943f1a348cf49ed8d1a16f229cc4db0aaa14e24a8c24f04b62262457c1850c9e010403a8ae3115e321a346c0750ae6056c26f85a308ba) (ReplayFast.packedGroup 6 0x4d424f5cfd51f32240a4dbc9ab0f5114fe0799300858714fc16149b586e64d024d5c58b20b51606037858092eb019c51146a586221a920d0c311034125b624793a692c703bc5d8495780664e0a4aac06b223d16be12285ae929b005c942494788162c620eec06d03b9165e2c585968e2f172438b461981e23fa218ec47f0c3103fe18e80fe82c3179c0b0493380d63072498c069151d24be2678c2292570e4498b492181de4a9a481c0f304f505a61a3816891e311fc539402587220092475cb5d0f5d236e2bb93f8918300dc96048838046476a43bc627258921d603590c6907b098c5d548258686355a3e9c06f03ed1f0631792be8f5f14f494547a989ca3d6a3c1c0ef26490d7e07987c082970d7c0a5478181de3e423b9c0f315f51d9e0778b1e8e2f18a495e432b8d26189c32a832b258d1bce34185710d010a5e14b86c18dca464235bc06f18051a6e0ef869b0b7d19d61568e868cc34fb45a2448b8d0e1a0493293ed0ae6106627085a28497003c02e84d70bfe16f2101c0d11182235c46e8a8d11d6291446c4175859a0b6c4e8411180ba1f12066c1870696484203ac56f0ae2182a023c0cd00ea011c2b393ea808f011c088411d8db6067a088c48b019903460ba817911810336088811d019a034403a85a90406092c0e486170c29080e03a8bc90199044608e80cd01a201d40ad800f0ae21bfc37b811107020bac1728418822301d406686f70ae2003c0c2811109ba080a30cc6190eee18e44db411182b604442d1441988320c6e41285a28393056c2d485a303920c6c323c1870c8d072620e81c90c45191e1a58bcc849720f40ad824b0b45118e23d93bc883316640ad81870b52118c20c84c288c72a2c26f88830b4602ec231823d0c0d0476066807502b6047454586470ae21e62323c15b00ea047426f85a30b522a2c23180cd13d603449e986071eba044230cc6470eed18562b785710c050c4e4b58313130911164b7818b13450ca6007805f0cc2036c3c1431b8c0a1164305424b819a011c2d486190c0611542f0411d917e033603a815b019a2fbc12582df0652047422285a3043b137c2e1411d8652092c1c0818706e208fc06682e105be01d45f7804701a2056c007811d043a170c54580c1157603a210ec187047e034403a821d018203a4880809115de04f210ec15b0635047612580cd05be01d45f7892f01a2092c1c0818706e208fc05c80cd05be0b84007805b065201d48b48bef02b61a842e18a8b09be113c2d18567023a185410e82748c2b061462184db8b66314a194c24b019a0b7c03a8bef0441092e03a80cd22d2061c8ff80cd008e01d40ad85ad001e16a40c2824b071a0d2441e86c90d9a0ca428f93ed0c2a0e9422a84da8c2b2bbc23185e08653168c1d9820282d315940b4424b81a2092c19283310275092e2d685a927f50336023807502b6003c0c280cd151615bc12583290136116c2d184dd09c61854582922723d20b9488046158652056c03a80cd151615bc00780470496026c22d85a309c62b7c27087c5019a003c023824b0652026c03a856f02b6116c2d184e309ba2c1226bc187016a090221cc77302b62a2c2e043298496056c03a80cd1516011c06885a90652135c2bf8545017210e49d085b70bc110e603a856f02b62a2c02085bd24fa116421c4545830e061412f81f106e208fa26bc32904960334023807502b6003c2d4818509ae136e22c85e089af15bc2d184dd09c6251a258c05f165e116c613432980ea03342b7815b15160ca4144c4e105110ca60ad8075019a0c6e54585c284ab15bc2d184b10865092e03a80cd0ade056c545800f030a11542d184dd09c6489c124d38d0211033602380d100ea056c2d6800f030e16a40c280cd048213dc05d837106960d6441e86cd01ca168c5a2820389c6489a072c46727a9033602380d1030a03040728203049625ac492898f130e22640ba83410ac6111c12981670f0241ec39e80cd00fa23d412a8249130a0c4c16487c916ee2d841458b5284ab261c49288cb04d2043c1028d2a8497039406880c10439092619488748407039407d80d1018201d40ad8203027620f444183a50b5e092410ec21d09ad09260ad8883030a261c4c48273130a0ca49c6829c845b21dc6be420381a20304072830304960b1c0208249045a21d41348203043b16cc10e420381a20304134804712d624944c7898704aa267446585630e32043c8db82031a5509a60c381851a7a350426b8be31a4d0926125804101a2030407281850492352426b863f13390926125804101ca03440608047049225ac492898f130e09544ce8c1f0626158c38c82eb236e232a124c1d105160872116c0d10182011c4c289ab124e268c4b689b709ae05d41a0856304921c649e6878120f61ebc3e4831b040626e411686b70bde26ea125c0e501a20304023818710e62a94135826f049609a410e84d7051626d44d589a30c2a253226bc187030a1bcc6a3421d830e08746ca426992d624944c78987130a25244cd81750682158c16483130f5241ec0b3424b830a35040e88c1f1309039607d80d10182011c03a815b089e1a9c07281d10b5e24944c783a50682220c2b88445107a3d4c192825509b609a44398aa5049609bc164890309ad09a606880c103a201d40ad844f110615c44d0883d124a0d044c78381058e))) (q (ReplayFast.packedGroup 6 0x22624bfc56f008e056c2d684e307623fc42d18b3709860dc420e92ac8fcf0b6c9ca804702b6061c3f384e30b0a2cdc4c4935d1ce51f9e16d93950ade011c0078187030a2e9456f88cb1a92249425c8e731b6a3a4c7088ced01de043c3dfc20522b512e6023815b030e16a48b384ad0a4626641b0cb911cfd0b6e25c803f06c2027c2b78047001e188c4c4898b0b0a232c5d284d91a922494270899d05b62f2421389a123161dfc3b481288efb011c9eb4585813e15bc023815b001e138c2d18d4908b2115422d816b027204cc4cd805f11320c1c4cc88f50b0a0bac55a83090f7d188e2b7815b001e061c2d48185016e02d402e805f09c6097c2d18623047e116422a834b2182304a25cc3610ade011c2d683e90972166420e84590836116c261877d0c02151434083b11aa6120464b477d808e16b44c4898b130e226496a8c970762011446544b987d215bc023815b0b52168c271877d0fce459c25684b90a4621844c588cb130e1d0c02480451292226413593d72061218602380b717cd1f9e0ad856f0b46137427184e106c21f9c4c480b510c11f9e2d6815b0ade168c26e877d098211ec007813711251df60ad856f0b4613841f48361008e16b43408601131225fc96a43e9808e061c1608679275a0fa41a4830706f24f8a1b0c18705e60d841608679275a0fa626a818723fe0b0433c8d65008e2f2c2b7815b0b46131c26e84af07d2135c0c382c10cbe262c4ce88cb11320b6c22880450fcd0fa604f804702b602d405980ed131626844928993028604ec03880912316148c4c6877d078a112429787f707d113560c382c10cf2359432f80471796027c0078ba500c201740a187e908b62d144ce88cb1342249426a82db2316217c3474d658ade056c27193ab0b450d8617984b90ade011c0ad85ad1ad2138c2d184bd0986116422a845b1aca261c4df89cf1382227430080b70e361a044ea814312520ec42b28475007e0d844e34d659ae235926b4c2f3097235942b7815b1ad2168c20e845908b6354c6b8c2a91db1354e007805d1aa6261a6b4c2f30972359427084dd1ad2135c4c34d6990c202d405988cb021e24926b2c0471bae371c17d8df890c3003c4304c97992e0aa462f44b98ade011c0ad800f030e16a48b38b37083612b425c852309c60b040a180b701662e944c588cb130e2264022874289770bac25d4cb788ca32da664c2a91991356e30985c28d1b11643464d57830e061470b8e5b044e38926aac0c106a213da6a9c5450b8135260ad80c10df215bc2d14d339d9a089c7a64cff85be16fa677c5ad0d2a1a0a607cc0f05fa237a664c03b1f823e7a600d1570b45235646a89d9008a227a046c1871802023264cc5ad1f5d248e007897b12de046c4914c899a56371c2038dc8990f011c70282fb1b99321602381871b0e36646c78d371ace356417d91a2979f2f3c4e141d18b520f6c9e7841503a11e563ca85a2988f198c73c44d7801e16f42e185ff0a8a135c02e4c45830e0a84160818307d6273261dc5a90c1616ba5a6c62f08f62d34a03467b8aea19ea5e8c18717a129d61148a9a8c8b03cc322864914e930c601a9266985f01bc0fd4c298c5e492c287847a884f0d3c3874417882e109a613cc27045608a47344c279aaa089c6b14c018bce30041158d648d1b119c05e43d98a3a1a341ec4c23808e3f82046ce971b1d013e1358461011a013c07648018fca200260fc29f269130766c78d930dd63642606c5a507bd2e96059805c87e70edc1f985a3174a0f62346c423280112e625c868c97ff089c3374bf7808e40fa5edcee50dd63b7a5b9c04716e52f5e31090b497a7086c7d24bd18c561cfa2acc5c715f6481c30b8bbf041a304a19dc03300da089415890bb021a2fac186879106763de439992db0262156429481650f0a1df407992b2979b03cc7ba4bc39832122a5d8cfd317620e9a530c4a110d119ee33d909687e7143c53043ef87e60fbc2d14ad185f603bc568466f8566433488b866e97832f0400d801718e12f0666f80191879018e03191f697773a946b582251ce12ec61dd85a2975f0f840444bab8d2e07bc9004ba9844e3db491848b9840a22e23bad0a1252a1dd25c9c49f15092e4674484fb1d012e2e01885f980da1cca242c62f08f211f41c9874110ee294434984850bf2076c1df85bc970b101c7334b7785560bec0864b7181e62d825b4c5290f092d8624f937696bb12549b84121894204825adc04724152d4e29081429697007499b4b2f80464df258fc34b21a5296e2308a5a9633132c9f8494b92962524009405385d6014c7f84b0785ca2b2a0b3c56302cd2c16173805680a3014423280ec9603137c25e4637a40e2bec1ff863695f7171c5c84af383b20702575c06b14ad2ba603582251f021c9a573c40b04522ac2571cb470276050c2a0909e884f109c2d14ad98032006c61d4ac795b200dc5634ad995b234a40168c4095b300cc0188ad895c3138c56f4add85d6460a56cc02918ad2b1e018802b18892afe7b39262957b006462e4abba0a240a233ac2a90ce92a3e17984f316e92a361a680b894e701bc94b422d94e608b46a84a73a70e08941148e8294cf47740854a618a06168a528c69310ee1a0c1aa91ec948b011c1c78bec8c3f187c2df4297852e07a40f2838c944713940ed45e98bd21bd24f7c22f056e) (q (ReplayFast.packedGroup 6 0x26fc46880451139044e329811311be222447388d3049a09c2089c5ad0d06044c022824d13e227dc4ec82718616413a089c8ab1042044c6f04257801e01744d189a7119e226c022828884ab02d417281ef178a15fa111c2232756013464c815b04e1088e05a804d001e16a402085b70836115422d805d105502d611180b504aa013412b85c30082106c9f183510df1095e05a818704ae0952111c0b505b6061c12a82230286095e0b588950575088e0268255030e02d416082db0292011c0ad85ad0a46105c2148695254502d6026825504ae02cc60780d1016a116c04f800f00c20e9c0c381850b860d0411183e9083610e41508a070da60fac16684cf172a37dc6f08dab093a0a9c0e58953123e0eb42be881c8873257446f804913e1106e0ad85ad19321e52111cc0f030e317c62b8223140d0d060ad85ad0d0e1a545384223830e315c62c828918ce253c4c389c91252129416b822326f224ba12bc255001e018402683ff008e16b424085c30b82095c05c8c0f043618043f385ff18b63164634868709e6318c17d883318cd095e22c804102b6003c0c2816d07cd09560c38255048217fc2e04255801e018412a8481009a011c0c385c108b20d042e1841b181e316c62c8c6918ae310417d8a07044a2ddc08682cd131622644a58c6709b2114412b879b0d26319220dc04102b6003c0c2857707cf12642d143418b8211640c3804d074e056c2d682c105b605242d1843b0bf6485a18dc5ad0d0e306460742f185b61a1a12ac04d074e011c0ad81870b52116c8a080eb0ee20dcc1bd91ff060e05242d1843b0c0a33bc38641498ad215dc0a1404d82b615bc21c804d0ade056c0a484e30b46116412a85bd0587115422c8185058605440a793db0f850b0e00781850216193c17f425582b615bc27185a3008e03dc9018475097a104c2914149801e15bc0ad85a90292168c22c845508b6017443c85e0829301342b7815b001e166427084dd24c204244b382e500ba4e82093c13b06ba0d02039c98b1196011444c404d808e003c0c3818500e6086c09382c123fe2f2c33c82db0cbe35940a482df03e200fc0268ba51a92050c26384dd095e23ac91386350406218c527894113ee28846c48a048293061c09382f10581049e2b7815b001e0c6c258831b007e052432f812700e6086c04f856f008e056c2d6800f030a0b0c34685b70b461a0426384e309ba12bc2fd8ba504aa4b541e2814311d6489c31a841b11ae234447388dd059e1a3c42e88d90ffa0f9a20dc86312820abc4e841ff919a218c0ff8980858715bc0ad8c010636052409380730436011c20e841b27da1be40b58fc90b5a1a0422a85a903da1a4c1c6815105862ad42f042c3808e003c0a0847505860bfa18dc1270ade056c2d4831b09c2168c22c84551056170218dc12727450526093856f02b60c6c2d184e102924e8a1f4cc1b11a10a260c38743051231e21a0c155071905260ad856f0636168c27184e100e6086c023800f174a16f40a4834106ba0db62fd87088683056c2d184e109c616f40078061007e1374263809f0b5a0d3c1a088150c6a19542ea820302ea04a43b2876d20f621743488a4f231625021a0c15b115e168a0a4c15b0ade0c6c2d184e3001e018409381ed15be2e9401f84dd09c2131c04f80470e1a0e3418483e9063e0c94191813d068211ac28e83fd1556052446e831d040505260ba836d02920abc47c43e982b615bc18d85a309c6003c023870d174a01cc10d81430682218428e91d708650db60078941126e210c4a14341808e056c2d484c122ce148a093c073043615bc0ad800f06e201043be812706820c6c2d184e309ba1b1c03043418ade011c0ad85ad001e1a047e484370852168c27184af174a148c0a141278082049c2e1431b8ade166420d84c28513061c3a18c6a824f0fa40208073043615bc0ad800f05ca16f4346831a80e7011c2d6818700e6262c093828907d2232c1a0898709aa0db41b8804105ca1df44ce85bd130a26241d0827313421a0462344d58ade056c21c436d808e061c0c2901d06e60dec1358307113226240228c2118f10d060c38185058247fc33c938f0b850b6e3be8a0a851301cc4c5809f001e061c01f8289174a0184465892509b20abc4c384d506920b7c15d42af8682043c5368f70851300fc039809f0ade056c27185850b46262426a845908aa116c4c3899b131a226438d825b170e05ec3ab873d1fb21c940a3898501ea23d2093c2db0ade12541ff815b001e176c0e384b1092a0ffc16d85db038e2c44039898b0ade056c1f488cb024e116c2a44127809213640bc82cb013e011c05c889902d6114412b80cf0eb21d743b4812705520abc64e8c8b164a0db418482f5060e2622039c2db0ade12541ff804702b616b40078601016a135c58885db053e071c02f83e900e61d0c144868089af1f9c27980b505b612541ff8047030e4e5431183e90972120463c8c2118ae2ac401c80ef18fe14747dc8c808973061c0c2825f09ae01040f843e9a4b225fa16dc4b90c460b6c25c87e7132610a42d49167016a061c1f4897f18fa1514240499389e64e542b783ff008e056c0c3852310c239cc74992dd1d1521862568b368fcf02dc430814289730b6c2b7815b13161f9c1f4898712fe232c4c984b9166d264e0c38db518fa043c02289250166) (ReplayFast.packedGroup 6 0x1ebc2bb8c99027a2f9c07a80f70172475c0e8825304ca22744e68929130e271c050846d183909960c382a10cce25840c681851bee37446d588551c05094e0c382a113aa25144d083eb02361c020e8c9f1115627245198a1b1362289c4bd893908a21b44164852704a624720bbc15b02ee11540a385a30f5e15dc9c94147808a051c0894177808a0744089407f808a044c0bb807f03a3053c474417782920114089815b08aa168c0a3c4ef060101fe03985ad009a088c343804502260bac30983a7030e099403f847f11e211e415081470a5e09b40e888a1113a11243338343182a05da136c187054227541f58ee304b70aa46f641d1830e16b434383a708fe11e415088f104b626f44ec834303a1096e0bd88f1089a14bc38a855d105222140c385ad0d0e0e9c23f847905420cf40e889bf0cce209413682fb055237420e8c55d0e2a45c43f2844d02f614bc2d6868703a20b140bbc1771dc507461d8803f076905de38a855d1052221455686f11bda248475e4147830e01cc2d6804d04461a1c1d3847f08f20a844788149008a044c1758613008e056c2d489e91382228c4ed8a0908a2199c0bd887d062a28042d18523082e256c4c687010552074203fc26500e616b402682230d0e011403f89c113b627f4504866701f226a41398ee280ff0994022811305d6184c039807f114222ec44f88a90996112438a855d01f203dc44d888b061605dc29b91bc80ff0524111804500e6056c0bd814713aa28944f384e901f203dc19b85a31376246c22c827305920c2c03f8537148e2cf412d414784ca01cc2d6804d04461a1c0228047028e14dc138828f11f60fe4483826d157209cc47b428f81ea03dc4ef89af04e609b2138d397138d051e132855d0e2a088c0228271137e271c29280f71fb2051c47c427184ca1574226817b029201cc2d6804d04461a1c022811302b6199c1a183150b46116413889d913c6277c2658b1901ee422c2f3813b0a222622138c26d04e609c407a80f7135d09c61758ff1007e113413880f9201e25e439d890684e3157438a844d134e23dc265830f149109b63338ee284cb052403985ad009a088c343804502260bac309815b1156272451989ff13c205ec38a834304ca286c27480f90b4626c407b845905920c2c4848a2b0a6e096e12d8ada84cb22ac4f8845113fe0614478852f04da25ec132900f0432230c19789b112122abc518426d8e2a05ec02381870102094c1868d0d19d6343c37682a48447011408982eb00e60134023815b0b5a061c16082db057619fc0a4836f09de16dc8e285a30dce0bfa089c04502b6003c093822305b60b840a481128447170c03985ad009a1a1c0228127074e011c0ad800f030e0ec474d805f0b8218d484e845b253e168c2a885690aee05245f39393027a03a45c680f7082e10c49ef822304aa0a841f589bf13aa271c4e09187125109564f88a33143624e48c389fe8447061c0c2824b124602449ca8cf1040a385a048c1831dea34cc5f14073808a01cc048812789de170a048c04d008a15d4039809106e2056c00781138b46245c7f84091808e16b43878091039a02d617093e28123056c27783b10652168a039c575008a0134023815b0b5a061c175807314e213bc04882bb039902462ba80470b5a0d54341836d0b7901ce03985a9030a116422a809106e60d6c09d90c111861782048c04505d601cc02386010aea01342d6818705760734387843702e224d41614073808a0bac02385a9069e2ad41d08307064a177a022c04d008a01cc22d8127012215d41a781128123049c16d8185030e02d4022807304d607c4026815b0b5a16a434382230b1215dc607809115be105c48a824b058a16dc9ef85e08497061c1254091824e0b6c02682230aee303c023856917ce04f42d6868700e6116c05a83a7030e16a4947809107ba0a3c30285b7058a092e2558dbe8447049c02680b500e6116c1d3815b0b52168c111843b0c8e4752111c12705b616b4026868705e6061c02280b5030a01cc13581f104460e9c0078adf174a303c2a582c51bee37446df8de11b5637fc66c803b00ce081400d80f3226d049e0c38045016a0614039826b03e2116c111804d008e056c00785a90292168c12a826d0582092c1c68127174a050c09d88eb16860cc42f14127829209ac0c38171251e08f4093426d8b5a485a125c36f04aa056c039845b0292168c0c38045016a061413581f1009a0b04136824b0b7a13c41ae816b2772123c0c2829d178909b60ad807308b605242d180450a9509560ad807308b605242d18045030a0134023800f02260d54677836d093216f2089c0470b5a061c15d81cd06821c32039c045044602d402683a7008e16b4007818700ba12e481893a106e60dec8ff8307029201cc34383410e1e10dc20a81712376050a039c045016a003c02e903106e6011c1bd83070292061c8ff826d048e4e842a684b9044601342d481850e1a01cc12b864f0bbd01ce007805d02260a2403988d5001e0174144865304e60c2c12a86d703e64e547548eaf14aa370a12ac9fb13e227d42f58a528227194c4c389bf11a226f44ea889d139e11441698339061617ac7eb4045816a013402385ad001e0dc402082df0efa0b9434181490e1a0b1450f883d04aa017412b80450512326c65e89bd05f6324a022c0730226)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61c02a81c904aa15cc2bc887f02de4264183838d0482206412385af1222184447e8845108e2104447875d06ce20840bd8453019e1ffc16881cf05563014052898684ab07241328041008a011c0ad81870b52061454483fd04da304c1b986070b5e113c18382bd0e1620644888aed1042226a126c14b0d260932129c9111af909360ad824d09de168c132814b0c9a2e9c2a8800f008a0e9402381a10c6a06143278041030e094c147805f0b8222fc13785d70baa0e340b7827115124ee46aa84c104aa0a8416182cd07d62f3c4ea82a50dd6393a166c1870542130413281850496060c4918e591d9a081468e42c3830e0a84132818527860a941f581831e990a96222894e84e3011c138428f82b613bc2d182650b6e07b4544826c84e30d3c571426d82b616a40c282191ef9099602285a926bd094e1d8824d829619340c28a42844701141d28289179e317a0e8c693029507260228c488343052c0ad8331064a04ec0a0856d20c5052e0c2864f008e056c00786e706620c9409d81410ada22442d14081863a02044d7414985be4e820a3cb810285046e1b9837b060d0286023808d863e0c1a040c31d0eee18ec5104059808e3c0c7ac82fb1da901364d889a5135e26141e489bb13720c7419c8531034101160ad804d030e0b042d6804515160b6c0a4840f0cfe0d549f18047254617ec67f404d82b6011454585ad009a1a1c3418575081d0136022815b1516011c02c81c7010201342c484eb058a0db42df404d81020134022845702b62a2c02385a914e2168c16285690aee32640a480410b6a2f9c30280a10952128c17e84a71fe6015441180b9011a3b0a050c15b008a115c53885a91516020416285b50b4605242bb80470ad22f9c3028c9900b2013405089cf13aa261c2f586fd1bfa487424f8df4814305242bb80470ad22f9c64c81870cce268451f81ad054237046dc8dbb083e10b427d8c2681030164026804508ae056c54580470b52020420785b5083615a42bb857502922f9c3028ded008e04f4191830706e62f9c17e84a701ea208c6ab939302262e34222408180b201340ad8045151602040508589177a052c059c3c102990286022845702b62a2c2d185770166056c02284570b46052402385770ad204f4191830706e62f9c040804d0b5a061407a939301ee19645c680a1094e366c4c240a180b201340ad80451516061c0c28ded035a046c4918e170316249a040c04d008a115c023815b010207242d185690aee32640a48147139a04f45f3892900aa05144c380b9113a09c4050846d1b2107261e08044810301644e8804d008a115c0ad8a8b008e020446881470b4613945de89c7029a0bf45a389d502ee26f40c689cd11d604d429988f9061e1dd20c6c6a908da3d520bbc00f026604120a6c187030a36fc6d581cb18cd051e0ad8045151615dc059cc0f1bd90206022845702b613b47f985a30efa052202cc04508ae056c5458081129e16ec0a382c51bda02cc2d185770292303c3be80591fe502ce0ad8045151602044a785bb028e0b146f689d5009a27442c484ed00e6234417e8171016602dc44e8987049a16e44e785eb08a6216a0a3c457008e056c2ba8a7100e61c32040c04d008a115c0ad8a8b008e02042bb8b470b46051c6f68bbd02b6052e5d88113830e06341504081809a056c0228a8b008e02042b48575029204f4191830706e6044c6f68147858a199c2dd89688227303c25d872c81030134022845702b62a2c023840f0b4613b417e8ded058a1994386896500e7061c0c2837106e60202026c04508ae056c54580470b5a061c0c2804d146615d4538840f0d0607341b6837106e601cc4ae8081878207c2039c1c70b7d01360ad80451516272402381870b521ba4026807312ba0204162840f0b6a15dc0a48a2b17ce265430281ad0bd636ec1568e748103056c0228a8b00e6257402685ad0dd21a1c4e48457008e061c040807f09da168c0a485770efa2f9c49c9193132a22ac05c81ad01423572040ca27008e06140a08811273226c4190832512f628c40c586a31cc101ce026815b008a2a2c37480730b760b1403f84ed00b24baa03fca270b5a1ba434389c9008e061c03f89e10d523c1475182a91c1101fe51385570b5a1ba434389c90686011c0c38133181e2f9c49c8dd11b7e05944ca822717c101ce22b804702b6061c0c28141273204f43be837b0aee07c41e085a2809b056c0228a8b0dd2115c0078569081e168c16284ed09ca04142d686e90d0e04dc09a89e1181e24e46e88bb91bc101160c3804d008a01cc08982eb0c26088c03f8177122a051c0e889f1115628cc4ff897b089a1c5404082530ad204e409b893912121c7429b85d30296131c04f80a103920532129c2eb0c2622ac4ff80810e2a11340bd8a270aae14a44138a1b1ff203dc01f873b1211074648a85ad0d0e0bac30983a7030e07444ea8a0913f622ec4c1844909960204129847d12e5094e09c8137128a246c2af811b166a174a0e8c9150b5a1a1c1758613074e061c0e88667062a094c09b808512c233c2129c667122a071c2d681870b5211f41ee82a104ca258404281330392063412541d18aba1c544df889d138225bc265844902f602042e9882704e1051e089807f02ee245403985ad009a088c343804505d6184c0e383a7008e056c22a81470b46) (ReplayFast.packedGroup 6 0x1fe03c814302b616b4067807f0cfe1a042b993e30b460b7c10e407f80f2050c0678073029e0544021804502b6061c16080d10b4605c408883a917ba0b1403f80ed11e6041412383810226087c46889d1137a27544e689a302f221c2076c187058206141c6821901da041472c8113137a16cc02c4111808a16b426e8462820b011c0c28e091ba237846d58cd905f608144b840d1830e0b040a185a9008a0f7c2b982c50342092a067c073029e010c0ad800f06e20dcc0b7816b043e168c074810909ca14d203cc073029e054402280470b5a061c2d48185026604dc1838be706e60d3c1a480c10c16086434080e9089e09a40a680791aea35741548d3880e7011c0ad800f020601cc2d19389014220441a7816f0ace02ca039c00f020a11fc0818589112645ac272848f090e01cc9c68185030e48ac14080470b5a0a74439836f0282073427982c51d7a033c7048de126fe37fa067c045030e3b8c7878675179d01ce2728589008e16b433f925b06aa4cc43874043808e056c00780cf0086034403985a30e1a04440a58103157204120a5c5ad030e138c9e886828223033c0ad804301a201cc2d180470e1e0444067815b0086034403985a3008e1c3419886e70e1e16b432c8bc90b5a061c34182dd05750446272933081db16b4007829312d901ce2bc856b00e50346067815b01a203b40a581110ae6168c27180450ae616b4340800f277a28ec23d4111829616b406780ed0d020344021811108f20b140ba816704ca0684255416781da033c162814b0b5a11e402283a90d0203440218111008e056c2d188c7116604d46f6807f022626f44ea89c7031a273203fc07f1465052e07680cf01a2052c16285ad0d0237b407680cf01a2052c1628047157216b434080430222056c00781a10b46059c27487790dcd068602385ad04ca15b40b6847d02ea0d140c18ef51d9a2b447a84175808a0ea40238187272a0a8473c8ea305f627820b3c15b0b5a003c4b685a282bb061c6fb8e9105523bba076c0d10086033c2d6818727c603b445b814b8ae60eca076c04702b616b41bc82dd0cb21b9a068c0430222033c023815b0b5a04ec19886e70296168c0ae83b30cb2034416e93e281a3056c023811102760cc437385ad0cb2057427184df092a131c31a80450b52133458980d102ea073c0d080ed1426198c50c40ed808a061c2d48167013e029c076823d246e09020d0c9410cc625120b3c33702ce217c0d041cf93ca198c4f341a18342239c157803f0f890686167869082eb056c023811102760cc43738635008a270c46889d1137a2754494856102ea068482991150efd068649480451386027c05186a704c22272068c5ad0d02056c023811102760cc437380d1008a18d403984f3039e06844e188d113a226f44ea89c7137e158438c916f067a110c429885d1052404c29785e9138217544e741cf830e3a1a0d0c045074a096c6f08eef1d5e3bd401b806f1eee4cc477f415d8c6a011402385ad001e061c33f8411058a231c6078e091ba237846df82fb13ca234c4f089bd125a27748b7855b054e217c0b2414b82b6011c021811102760cc43738073019e16b42b380b301ea03dc32c4111808e0572039c047027a050c19883068087033c022815b0b5a061c0c2836f06e20dcc0a5804300e6168c132812902220864059856702862c7c1a480c114fa1bcc074844f04d2053403c83451ab901e60768079055a17b20a6c045018625bc66382051acd02ce2d681870cfe0b0405941298ad60d3c0a141118b5a061c08883490286159c45b41118166159c9c940ed934226743318986816716b43798265181e0b14125407382b6011c1b786e7091e131c021814b02b6011c1b786e70c6a0dcc06785ad001e19649308073016603a408840b38296003c1b780cf02b6011c3739261008618d41b98335008a027c05d80c101da0d441ac803f13da080c0ba81290eca1db483d885d0d22284c0b3894080e701142d68bbd09be01cc0a680c106a20d643438c0f058a02cc12c414d808a0ea41b980470b5a003c0c380e9251a05341ac8355069e113c6078683028634ec6988d291a7234ac69a8d2d09e60bec21e414d8b5a061c33f82c1181e0b140a682588087052c0ad8373001e05bc0b585a300860684272807324c24a320d0c0cf0342056c023836f02de168c0a5893d0dcd0686021815b02de168c0b5814b06e6003c26f83b300ba4984074404382b6011c1b7804506b60d5c53e816f0b460d4c067834d02d6052c373837306e2061c0c281f101d608740c2818703e2131c2d686810c6a011400783a9058a170c2728bbd020a4984461828d1bda30440d082750086355c45581cb054106860ff8c928297056c1b880cf029605bc2d184ed025a4e84093414b82b6033c0a5812d0b46073c132815b008e0dbc373837306e201142d6800f030e03dc24683c7027604f41798b1f069206820e7c26502b6011c1b786e706e60dc402285ad001e061c32c8ba701ea26d41e3813b027a0bcc1fa81a1869e13cc2b38683058a29f41d4941311fa092c2d78b4f0186140404887a3249a35720a5c37306e2056c0c3818503e2052c2d184ed024d052e1b885891fe1033e00781850c9e052c3269321049a07440c2864f029619340d085b5001e042402083bd007e16ec0ad84eb0b4609945d38045008e)) (q (ReplayFast.packedGroup 6 0x182c0528b1704ca16b402a92d514f64e4c5c683fd0f8501fe0ad807309c6168c2b38573110101560228055074a056c03984e30b46159c2d6847b098101d60ad807309c6168c02985670ae6050c0528ffc80ab0154039815b09c6168c2b985670286029425d877d027a16b400780f71fe2464c23d8b6d098101560ad807309c6168c2b9856702861df409e80450b5215c40238be70c16029458b80530b5a4b548c9844f0b6a094a029c073008a011c0ad805309c6168c2b9856717d20302029c073008a056c02984ed0b4605b40e480550b2e3fc43be90c080a701cc021815b0b5a01d4029804109de168c9c4816d028615ac03f844b1d3501fe02280c10b5a061c34383510575014e03985ad030e014c341867f05c20d5415d4053808a01fc029816b0181014e03f835106b2014a03fc07500f21044029c2c500a501e60238b4718121c32029c043010a01d403985ad00a62784517807901f2195450d863900b101e651785ad0cae01fa029c075008a0ea4039815b030a0c542d18265271205b40e4824b00f203d40a180530a261cb408984451cb1021602283a9142a28c44fc89d30142292a03ac08f00ea0212050c3970cca0572047c77d00e601140ad80c1017a05b430981270b45021605280450696131427b407580ea02943be807300860114023815b0b5a003c2d482db0d06023c30582c506962b2c183865706460c84050813902da02c41ef85a3012e13a49588081010a3482050c04500ea1df40398d5b0175023e0228047168e432c5f380c080eb01cc022815b09de168c087816d01820d2c27b85fd008a1e62039c15b001e06140398041019e01d42db808f021e0f9a047c185030e01cc0208075019e02940f8800f0b7601740ad808f09c203b407485a30ae64e4a047c07500e616ec0508045075201cc03a85b70b52033c3238607011e056c1a7834d069204444888c0f0b461a6470040a1819e02940078185030e01cc020807503e201740748047060e02840ac40a5808e046a03ac0cf00e601140ad80750b46139c0bb80d901821a5405240d982ee011c5f3813711650296039815b00ea168c27080cf00822874273800f01b201846198c0f0446120493080e680eb003c06c8061008a0e940678073008216a40a48a1d0b82052c066877109020a244e1889d130e029441d8c4d18a201d45e7414b819e01cc0208149143a099400780d900c201141d2804702b6061c0b680c117ce03b42898c0f0446092c21c888707d10526067807300820114023815b0b5a02cc0a480c1021e0d2c5f384f70bfa03b4178414980e60104059800f01b20184067808f008a052406687710902113c3498c52829303642e0410f808a011c2d4816d017603041a58be709ee15ac5f840d9821e01cc27580d90785044606780450b520d3c1a6834b0c1624440a4857a821f01cc06c85b502b613ac2d180cf008a011c0c385a907523d4c2b985670ae218541608be7027a24440608323060e0dcc075844f062e34dc48f894f021e231206cc00f00b6056c03984eb0b46033c0228047030e16a48be85b5022205b406080d906962f9c910823e822301cc2da815b09d6168c0678045008e16a4088830706e60d3c1a6834906962b0430189112726052613285af00e601140ad85ad030e13cc0768513190a1a1c60786a7100623f2088c0430b520c842ef40cf80e60104021804502b6003c2d480cf07be050c08886250b4605bc0b685790ae602cc9f183a9029201842da814a829301cc06781110c4a01040a1815b0b4605b40b78141001e16ec0f6805d071a05540744111819e01140398041022216ec2db90310a9a097c13580bd008a16a430383df074a16bc1b98143008e16b40c391ff183205c44888573016623f423e882d13aa27344de89c9179e052435484a31e75044606781430b5201141ef80730082010c023815b0222168c0b7816d0af215cc05993e30752052c2da877109020a244ea89cd137a2f3c3548cae829701140c385a90c06090461d891111fa20b44e188d113a627544de894f139e261c0bc82d7049e1a92088c62500e5033e0678135001e01cc0ad856d02c6168a067c15b00e60104067826502210416021815b0b5204120a4c0451386261c4de896f03e63222088c13b0086056c2d490c102a204161fe8ba081db159c20c40cf8a96168a047c0730082056c31a808f09ce168c34f84b5092502ce25a80451ea616b40b7816d27c62f0a047c63500e601040078185244d01fe4d8863b00b101e60c2832d011e4f72039c043008e056c2d6800f030a01cc0a8814f00f201fc09a80cf01661954084922723d20b741b8821901da303c34181051f560b12076c56721e502ce067807300fe04d40ad84e5168a288c05985a2819f170c039807f026a01e40a78151008601142d6800f030a033c13593dd01d203040768b450caa0424172922681db011c2d687e9181e1a0c08282c50ad6452a067c07300fe04d403c814f02a201142d6800f030e061405d805d029248e49d0844f07020b9410c8109168a303c3418d2d1a4e34ac269828b04ad01fe03c814300fe15e41ad8171008e01fc03c81430af20d6c387815b0b462d1c022807302a216b400788e3071a033c341925b09be0922067c07302a20114023807f00f2050c2bc835b0e1e238c1c6815b0b46003c16f82dd05b1) (q (ReplayFast.packedGroup 6 0x3968eb867b240d038e23f925d0fb9037623f925c81b3071c90040d185f601ac2ce40cf801e4bea066d2cd0fb9030e15b838d247a071205ac1e1077a22fa059c1fd15f5029645f87c72401028600b87348123128415489ea811f103411585da810b0de47fa407f801e1ce203ec00f0b6101e60078393090a1d0435f887680eb00ec7b78f67217246840dc407380664bda02cc8610749015614881e680a7003c1c89312809b4cc43cc86890cd1011e0078b4a808b01bc00a86b70087411482c404188aa4e12007c5a9001e0114021843f0b161664020803f00a6117422f8461074a017c023809f017a02ec3b785e70c0601f499840478082003c021805308ba118402f845f009a01542c580450b5201641b9825f02e2266c3038899008e113c8e840598086162c029859907f60164020845d001e118402e805f05d6117c02a8045030e16a40c2838d04324e9419a8bbf0bbe0904327899b008e2614189807e80b3014c0c3836f24ae01ca023c0551336254444c8045131e0134021858b087e011c4888079084e249422789890ac60e22029c0a1008a16a40208043077e01d4234404d808601343108058809b010402183bf009a023c01f85990b1610fc02285a908be11849d28053013e02f405d84c50bce180c03ec7d1010a2bb445088a500fa22aa042c04100860efc01f843f008a27d45088a2b00fb0d94400836880a7010c22f8041009a01140c385a900a6010402183bf001e118402e93a508be013403880550b16011402385a9030a266c44c860700e60cd41b7821912d601f447a80f5130a0c4c03f891100f21c24a05844f238a22e4134407f80aa22640bd8951008200fc021858b087e01145768fd7089e0b24832898680e70114021845f0b52181c23080551132266c020803f0b16011c0b8870f089e2444576405980b201c402a85a9030a304c4c6405980e2010402a80430b16011402381870b5206141f083db00b201cc23485dd18260ee419780bd0c0e16bc10c8373014a47fc0b8870f1312261c2278911190e0aa46ac405987c21f0a029c241176e08f2020c04300b2187402c85e70086162c21f8045008e003c0c385a9030a181c301914b0cbe014c91c825f010a027c8188041274a16f423293d30ca601fc0388099026a0244059860f23a220fc4449295116902ce1b58043087e01144728a11148214e451b409194064744451407f808616a49d287d480a701640218cb7030e01142d480590c06181c1ac807f23ee014c021407f8086170422e804300b20a8c02285a90c0e180c1ac800f0b7e01041c692350ab101660218045030e16a405080590b82119422e807f048202ec0b586e30bc101fe02285a90086028402c85c108ba0f6c2328221010a023c02a85990b16011c4a480bd04ea16bc03f891100f21c243e8940b089e0c6c620405981420214021854500b21194048405980aa266c021858b008a011c02c8899017a05c43878925089e244489789a0814318840214079808a06f4488405580aa010c10d8045017a1a3403c40918086119c13585bd008240c2047c043008a43ea02ac0450436010c6128054810b010c2cc8ff107621b7a040c2fb1f2901fe023818718a2320c6488cb915a2318a03cc5a9008611940c381850b8216f4135804103e201d607080e500e7010c23085a901b90166021800f06e20dcc914903080ab061c11640538b8211742f0404d8086038c00781ed247d010e02c805300e601140ad81870b5204ac09685a3009a090492b80430af20d5c30182630719010e0c38053009a495c120815b00b201cc09685a304ca01d402a8043008a16b42d480790d0e15ec3018513019a4e2407a80f70cb63a6c162808102ea060c7a7404d82b60164039812d0b46099403a804500aa0ea402985ad030e16a40268085027a15ac28986870c1601fc1508a0d132a3efc49c407f80ea16b402a815b00b201cc09685a3009a021409e856b0d0e01142d4860b0a2601fc74d863504ca0ea40298c3b011e29dc02288f911da0aac1548d96810b056c02c8073025a168c026938904ca04ac03a804500aa0ea402980470b5a061c2d481390af202cc616847d273230ec184807f1d3618d404282a10122023c05086a30a5603fc36a88f910da404c41240a1830e011402a83a90b5a11f4150826500ea273462282ab055237ea047c07500a6010c4e9808f133d024603a805313aa2684047c2ab05521c02042c055008628c44848a33144e1a8c07f407f84ca01d402280550752014c0c382c511fa092c0618091022614040b08d5c809b056c02c8073025a168c09580430b5a03d40a880f70cb601340998579016615b474d80d0809b01142d480790c16013203cc04702523d0a026c0430b5a196c02a847904ca01d40398045030a1a1c2bd8e9b026e013416281750122366a03ac05500e6056c2d6818705c201d416082db27c619fc1b7835309de168c8608265020901d603a807280b3015403985ad00b20ec433f868300eb0d5405a405980e6056c02c84e90b4613a407b8ff10efa4e2202cc07300b23fc47f9854e80b316b40218073076219540c382c100aa06141b8877d05ce0bac03c8081058a32ec72f8059117a3a8202ac07302b6138c2d185730ace050c3be8ff1001e01fc03a815b00e6138c2d185730ace050c3be813d008a16a42b8804717ce) (ReplayFast.packedGroup 6 0x10f41bb44378b921b6c43b93e7238a2bbc2ee4377811610e421d86170b9206ac76c838f00fe112c11283770c0e2efc21b437787fe0ddc21b830506ae11340fe93630ddd113630b85c90bbe1ae40a143778c2e17248eb81750d660dda225ca45265d10ee21d8d6a888b16cc6b9443b88760e54122844516e63b72222c4451dbe17240bc8407035608ac1208990888b01b42038445044a112c77f8b93093e1f6c2ed87a3031e07da225c28d093e3b8a222ceab035608ac1e6840704823abc24f886915a613cc04acb7b012a4f9a21dc43b079910fe30691ae88771724314843a887b18b421dc07f1db104762e48629023910e60458eda886f185c2e691f7047a3ecc12f83810c3e49bc45f442788aa10d2212c40b20c1107e0ae831c84971014125441b85320e3220cc38b16ba42721c2cc231dbd023e1c2808f0f2212547bc847d09e63e8a20ac5b31bd510460b08de882231c9c7b382ab02224ffa111c6310445103e3c588c087f31a4c43b8f850d010fae0cc81931f950fa60c18c9487cf0e3c5ad43cd8b663b821e4cf07030632821dfc4071ede0efc1e3c3ab16050efe1ca88bf2662185c176869f229e4064978438787560e1c58a83ff092a469c2da8bfc877b16cc7a343b9871e058a1d9c29f1f2d0e861c780ce86d335dc1c785c906d10c762d98f168117146c18e808b1c750e760779282863b022c29080fb24fa2c6c18e833081174abc045432981e22a8a147c49f0739022e1c8808b059a2f02045c08b07420ca4147890101f60ffc71480f30ba20e4435083b319c6089c2ca817919c90ece1ff803b00ce46d48cb87270e662cb441c8f670f4e12841ff809f2522089c91885f70bea3d8c412916323d5038e93680e324d10eb61b68da287430ca404580fb084638da194c08b19be0a3c04580fb0a4238a4079806707fe0e5c1948d42872f00540bd4329844a00cc54d936506cd0a3e70e808b81160e4407d890107fe0ca401d82cd07420eb41cb80f3192a0a3c76f43ad8b660c7468543a187220b341ff8ea5191a072c6e284a119910e5e00d803b040a019c3998b2d0f4e12849188de8871312843b14329811603ec2118d03011603ec211890107220b3476c8eb31e16327c0798227005a25d218ec5d105af0e445fb408b81160ca40798cfa81170ca407880f30016001416b83891ad605dc93e83e101f60ffc29082051bc2127c618831d0fae37743a4842501160514901438986520dee0798ea4865303ec1ff832905ae33ec0d58cc3209233441b6c2a909422c42194c0fb05ae0ca4033836b80ca3582194c3ff003600ec596849f0652006c17e85d1072205e46c0432980360ffc01d8b2d093e17441c8832885af06ac1b580f306da1084116837b07120b5c6618d2f00ce258a1c4c18317810b5e035803326c21ccc6688de90f4e0b5a1bdc2a51b8a3ae46b08cf30552255a1b6cd031aee378c00d93611d650dae7528d6b1db233ec6ea806b0842006c10280f124d63b7a1b4c5b317ee35fa1b3c06b006608943a8436580d629d21aac2f316e90d361c88b5a869318b40ad43459c3e1084711434190161f7c24f8afc867b0f040968ade86730ffc2799092866f2b2475d43318b663c7a196cebd24463aea194c1791d790c8e6118d7c863b00ec2068c2b24610c6e477818f0a290c5e2d98eba81ef0aac07b4315806e00cc69743138b66329a187c5b31a150c362d98d7e8617323475c82bd1ac10c260168c4c8603008c0bd42ff8036340a17ec2050a290bc601b8de285b700dc54e42d98f76240a16bc20524610b4e3d393cb031e3e72168c0330a2a063c57442cf80662ba2166c01f00250b162d98f0c858716cc77c42bd8396411c98542af8036341a152c01b19e50a8e11581dc832b0e2c0ca909c839f01bc27d8405044e00ec1e886ef039e1fb2146c227080a01bc01d828c851f072c08d428d9eca176c3ed818f21550a260378275844e258a127c2fb049d065624a819484af03bc17d801904ad09c6251904084db13ec6014269845e436a132c02900da010e0218c02849f00a400c824e84c34114820425b95f605d412cc1fd04361f4a12bc02b049d095617d824e84a712542799406849f01bc9729145153509369a48ad51f49092e59690f1180509262028f6521e24b6a111c50521e901361ff83ab009908860369046843f07849aa421d8c5601fa101c2ad25c907fe3f992da80b3168c1db805883e300e454f41cd8c5e07320f3cf671ede1bdc2e6803b1f3e45b414f821b1fba2c3c30541d184fa275c3da8643159d073e7b3818f2795073625b8a5123a507260118184801f003c7e741bd801e3f920d0c00f07990636007940c830f003c4954185801e40b20c1c00f268905ee007933682f3003c8054177801e4b220bac00f23bd059e00791e282c7003c5404161801e1cfa0aec00f17d9056e0079000829b003c894414b801e1d020a4c00f20e104e600790368027003c0094129844e1014094413780de1bdc30b879923ae0ffc10d914f0f421fb46178a8f07a104ce20282271f3a1e84094c82f25f9049e07890a2823708147b44113880a399a03ac84900e904460c89090821f1bac5ff4105a40e42948eb40f983fa18da07bcf631f3e03d610d81c723ae480437486890cd501d68a4807480b301641d340b387c202ca076c0330bf103a688d818b2239)))) (q (q (ReplayFast.packedGroup 6 0xf32146c4952139096667d81631929088e4588aed147107ce39387331ece0b4a0f3c01f03de4892074c4050b290246074808b012244c424a9135063a07cc111831700de09640e5801903ce2fe46118de884b344d40c683128447454c89884dd0446016489a82c483e7022c07480912262454c26e818d226a0c741118059092a3bb47528c950396079c1c24059896601620f3c227080a176a07bc019039603cc07b4137839600645fc413397f2064452b40f7947a1ccc3c487910f4e1ee47cf81f3032e09cc0fc409181ee00640f38133051a328c2d9819b194e024c62e847f012104ce07b801b01d204cc19e8d06826703a419e808b01d203dc0f3825906160e1c00d80030b66066c0cc8d0b012611fc0998d09026e334429f8d0c870f006c19e8d04861703a407b81830036119212cc33d0549079e07b8019192a03dc00d845901d103de074808b0616079c12c81cb01ee3c4c75b806f06d32fe46f340f7839600b407983b906d203dc0378a3d17f20444113846881ef16cc07b8d05029e008c1d083fb1e2d0da607981cb005a107c03787330f224ffc9e583290b660da41c781c91a16057468443699e163c3c6818f0d0c5a1bdc0a78023070d0ca6016806f0e661e9c3c881cb040a0ca41b481f8883f072c0168f07071e0724682811b083e3c521dcceb5077233cc0a78023074216cc75d83fb8126123c24883fb23ca168a1dcc1cb00d22fe46e243878d2621dc3408495053e49643d642599946323465080f300de096464f803b0e4e044465481370252329212cc38f0b66033c65341e786163b740458c951db60964752806f087a0f34049847f039600b451e872721a2089c24f8edf03ce3b8a12cc1cb005a3a9476c838f039233ec08d82591dbd07ce0ce81f3097d0dde0678eba82eb0f840ba430b81d2060c2298f0906160e1c1dc837708c703bc6f34377807601bc088837688a70c2c1c380e9077201bc00f80f308c600ec08887270e5e04a422984699bd204dc6f64465867a340a231c30b070e03a41dc806f0306378c01b82a924c6295c7b3819103710c2e074830b08b30cf467d430b81d23b741c383b9061610f60788dd48617081403881831db200ec03791970e661c9c4ba87e10fea0c2c6ea87910f4e1d7c10d926d03f20ffc1798723087a3b8a1dcceb71d4a11640348cf3067b053c19e83b908a111660c18eb3007603cc00f872f1b8a114e25082a901ba2022228c01f029e1422227c405044e2c421c3c0e9003e0b3404583871e263ad476d80f301ee3f9c0a7833d01a602641dcc3fb074314640b6813c81ef00ec0338205232e1ccc39388510f221e9c9188f1501ee185c78c91a723360ffc10d914e870f060c0458f0686ef1c9c0948f21026e3c721b4c27303710cee27993e6866f3c2c1d08f24865308140d6c73321221e244ba81ad03390c8e0fe8882863706541e6430b9d4a33ec6ea8edf040a49aa146c015030a327a12cc15d079901fe314807e8367127c5f9412384660e3208fd20704b22bea074c37701d206cc146801918960ee46bb83291af6053c00a8005000234bc15484a10f5a048c08f87610f1e064c7cf428d836603a413bc01b198506ce07481b307d6006c67983291d6d06ce07483eb011603a40d983771d6a101c6e284a1032633220d9c0e907d603a47598019054a0ee464640e986ee022c07481b31af209dc1858d7b226212541858d7b051a0c8a185c03b00de03cc8cb87270b6620346bf80930db611fc23784711b0213cc52f81291af90bf611382a7880a264213bc0e906d106ce6b080e986ee022c35082fd06160cdc074822500d6101c18d896306760a9c0d982770b1a2ac45b488c8836700cc35b836716d23e1a074c2fd0616022c1bb833701d206cc07783291bcd06ce112806b006603b428a8a9b0f2206cc9998aeb070d03a611280f326c203b428a87910f7203a41c3c3871bc60e3c1dc834919510e1e01981cb15d10cde19b80f306523c4a19bc22500d600cc0d587330f224ccc78c862d0b9201fc0ad8f07066e23bc78a81c7070e22fa19bc3950bce1034120824513210ca60a7844e8617022c1bb82fd1d6a053c185844f1d6d0c2e036803301e603b43dc830b1d66101c194430b871e0ee41858dc502ba0cda227c51f22622b949ce8af48897008c57a90c1089613cc1ab8471160a11fc930444b95123ea457a43e596f63ea4049432d82be4d8a17ec32d044a01ac1bb82fd12c6334218dc22500d603cc18d41b3831609cc0d942fd865a0894035803306ee1a8417e820501e603bc22587d30f421e9c3a78f671ef24ccc227840702fa3d8c96d80af07ca0a9c3c2444f889e44c46f184b71bd9113e7908f09089b18b41c7815a88970ddc077808b1bc911163a68bae865b33cc1bb832d01e63adc89a8316865b022c1bb8eb525121ee40198065065a3acc203917b092a44c475b832986523712196c38f0b922dcc0678179065a3ada21ec5cd0dee2adc5ba443b951246a45e244398b9240447d983e10c1a2c2221bcb7b21ee40421dfcabf21990dde21c808b08760efc1bb40b3880e01b430b8225229e1e843f680b2877f185c1df86f7086e0f321dfcd6b0c2e01b4203843d077e1e843f68ea5044a02ce0fb80b3026110f620385c90db63ecc2ee81fd07c247047524377811610e421d83771ada291422243778b92) (q (ReplayFast.packedGroup 6 0x7d2295c2ab0a5514e6707801b19d514ae00a8005000214ac1be4537957a368a29ac0171a1114ce7218019195514c6813852b83fa4a1a292cfeb1919144e63d801719d5144671480191929141e8568e0e84ef09dc6a14505989600646a145018a02006400d8c348a03310c00b8cbe89ef325400b8cfa897332ac00b8d0e896f0854215d2091106118497643bb800a00041558193033641cc9ff43b39c8607365688e1c816b02d400a814c822f18349d940b5822e02d469740f58f221e9c85340b58f822dcc05a8117039a03d46b583b3035608b44b140f5871e0734548862b016a045c07a80ef1ad503d607a806f1abe0ece3c084d481eb00dc39980f5006e1ccc1dd40f581ea35d2115c38f121d045e5b984b9022e10ac31784b7016a37a411591d309e63e8c4a387ed0dd23d9c1d98686897307341c7842b0c5e2a42215c42b022e3752215c117016a37bc6f68b771b89045e3e0811683472fe40e3906d0502295a08bc0b50856045c05a803301de17e43c8806d14ae0a041548073039a068c75c442b871e13dc0e680b508563b8c0e68501016a10ac15985c7006606ac7528bbb0971140605a81cd085601b401981ab1d4a2eec19e442b80da00cc07782a90bf21e4452b82810856068c75e442b806610aa27bc62f15220732278c737215112e61588617004e12e226fc291034d068e019822503461452215c5f901eb213c3c880f4839b2dcc0e642a3804605320e6c2a30856137c0e642a3854635ac05a82a309be045e0368ee31baa3b7c5ed82b3081608ac3378073022e12aa275c38f0909135e0348cbe85470a8c26f80b51a5e35f46c1846992423582151c42b09be0a8c05a806d08d20aa426b44699b5211a46cf44d781de258c03984d6854701b405a82a31bda3c9c1158962854701b4019811101de37a46f7887b0545137e1c784850857136c21581a1016a1364036841517f2258c52b81910456135e1128e228857105426d842b016a136415480ef006e01b426b807317161e4499481111c4510ae2158415882a368a215c42b09b70f3471440f58566433407a88c0885710ac26cc30d1a8510ae07780b500da2e2c1ddc791055200dc5fc81bb038e086c45f920123ae481c1dd869f08560dc438644d7806e01b40398eff1eae396c07790ce89ab01a4036806f1981134e1c6823115e5133e036806f1ac1133699f81a8898b00ac12a446b88d6390a25dc2fb15cd12e60fe92d8816b4b8405a44b5804e2cfa258ce890cea4b92256c38f0042004a05acb730169034601480d0895700cc5f544a78dee4aaa1dfc037077d01e603c9406894b0d2c18341f181e207c2240c371136911e62c489aa854b0a9470e447589ca26da22dc39317a1107e1c981bc876f17247d943a388ea19821c3c25f160d0e1622d88da81230624048433d804e3f32145c62b067a4ad402cc4ad00b102d605a841f1aa201b405a841f051612dc90e8ac7280e13cc289838509022a5c1d1428b88f202d420f83b7070e0a2a244c3b91c1d0a2e03683931b5e39bc7058031055a42441458e6d090b18ac0b043b7816a107c7384385876e0eec1c24479816a107c3e08478890336bc0778e6288f335447078e7100da3a1c6d98e83055a00c4077909122ba0a2c279838b1d0911ae2d98f2c883f107c3cb833d08cb0c5c70e441f9c3a35843e0830b1d7e107c3158316883f4ad424a806d0f823a9475e8eb91b8a323415691cd01de405c427420384363e2455d41dd8b82170c171917916ad02d60ee8203083e1f0405a85e7061611a407784650062497a234cdad1b56349c17d840b2811119603787350e661cac12a87f50f4e3f8c6a583fb9f464934205822926d102d61fd84651a4e36a401480b518a91196018802b1a8e02d462143fba45a11941fd8da888cb48b407782551cba0fee3cb90fd0b0e0fea20fc06f1a7a38646ce82fb01de00c49528a9b0e6629d43fa821b0f4e385415cc0f903f1080e0ee82030572179c3e0830b083e116623680310056312a20fc41f1bde48b43e082fb08ca18ac19e92b50966168c1db84590749119617d922d0f82114c88783fb09660ea422cc3ff1bda502469743fb87f6168a229c69f21fe077c0e1441fa45a179c3e0806f078a03bc39982550f72107c315833d256a12cc2d183b7221e18841d283ff203e1adc27993b70c9a17940fe89551b050ae622c921d057211a423642b988a60ae423244598f821164004846908d602d4236d0d918b911ae1858d3718c6093c70244698f8200c40158469016a1e5c19e84da88d30c2c628445988a6116419e84658f2e37a222cc4b30f8211641fdc50707f51166259922d0b460edc5eb44538f8201bc07787330f72095420f833d0f2e3ca220fc41f05163cb220fc0ef04f616cc1568f2a840707741018453243a4ad4563862f083d114e25b8db3083e00c46a8441f9b663a2417d806f01de29d497282ad1ab9080e0ee8203256a18ac1dc4203896e107c6dd8e9f1ab23a7407780310405107e25984ad21fa168c283848907710fee0a99202877316cc7424385870a168a1c3c0ef1b650e1628384770a8e480a19ec507091107760ee8e2885a70ffc34e41dd85a61f040ee839321c635ac7718ee519f608a447f91091261077673c8d4f1cf608a40ee84f30b660e2c73b430b8b3e4d248828fa485a73b7c3cb85070912) (ReplayFast.packedGroup 6 0x542dc85ed8046337a2dcc0670b7117ae82a8e3a8ae7005492e44c38746130c2b9813c8bd312a4159844e8bb713ec57345d7805e1ada2eace5716ee39522e9c017152916ee0338ce08b73500c2dac7a70b5f0bec0fd820384061cba2d6d40324fd15f63748b7888db089c7b1410f8952043a20bc02f007231521f7c40d18610f6e2e5841707de0f6a018cc4b006211b2283c20521f112ce1f08a64866f03cc4ba91452121093e0ba80910b5203cc0c1838f049e0cdc6548f2f005a13ec02180690b5d0cde0c185a901e605d4127833688d3052468743d58292330a19bc0910b5203cc1c78337005a04440a4842e866f0aac07981831956323427d806f0b3a12cc82f8c4b25863292127c001000600640888ca882eb045c73283c50306141c0ba83d51b6505d62be81178b5a045c1c785b302ea05242d480f300320cdc87e90dd078a01041c7824f02c2185c8b285c70c66360c661817305f613ec102821916161b947c7424f871e093c0148d0f02c225d41d3c21b01cb03940e243379d7e459427d84cf1ac200a402141758b5203cc1c7815d06ee45946bf81750292342a0bac029040a25d43a5821b02e9045e2d68019078a060c1ca85b3022e0cdc0ffc3a71bd1045e2d680190b660f140c181171d7a3cac9ac84691bd9045e2d685a90032045c2da85a903fe00641c781491a1e08146f7806f01e600ac15684a3259e010c9b3902683ff03cc17d81fe8b6b03cc75f84fb071e052421780430056371208bc5a90b6603cc1c7837700de0e3c0a493591a1616c418681170f4e405c6f54117840a01bc00c893103f2086c17990e7038a045c2798043005637aa2d8c229005225d22d7c1491a1916b60c18ca90b5232342d98ca726b232ac17d84fb16a231720ffc4fb0dd61c8482281fe877700a42fc4111877604420b9c61702e62bea2d4c0410b3e38ea2d2c21b053e2b0a2cfc5a50ae2167c00c806f00823a040998de68b4b167c2b880410b663c7c9ac8f2304ae379a1fdc06f07f5167e0c18041194515c60208eb68a9b15c42a6459d80661cc4999452b81e614aa06ec0f3055a128c018872f01ba434229fc0330a7d161617d853085630aa4158452b80664ccc29587308afb0e3c06783b8868b1e9c3dc834514e515ee27d80428ae348749a48679043d14c615480370a6115be2798af6884b10940198f7901e9142629e85410a11157e3dd879310de4ffa2aed2d30da636e22a6c041269d151e6d980911b4512ce113847880831f0402044b180de01a467b447780de01a4674445396fa39a2217c06f00d233ca1f9ceb5016b108475c4059802a004a020c04100b23b8a020c0591baa2dcc05a83f3008210bc02c8b7317b63b9476f8227219a19bc3c68495106240ca217c0591d490fce217900d09660a2a020c059008239c202cc0b500b24034259842f16e60a2e903914b0f31016602c8ded00b211dc1f982a91d7a2dcc0a6801508a5016623b83f3055601641458b731bca12c41138de8896337bc23cc06f05f629cc7b58ff68517371402cc47705560fcc01b828b029a005402c845388a63c6c4908f1488a700dc077828908a50a2e145838f1d7616cc42b8e1c80b302d40a680ef2262454c232849500b2151c1798ae5225a057c861447780823a1c0208db307e6010423b8b73029a00547418e8907aa0bec42683d887e702d4916842322ce4cd41d285a509660fca23bc0411cc90ac60778037250e07f415844658a3e47bc8a944539e2a4b9479443d581de39fc63d802b0961078e0f193e0808302d48b280411dbe01046f483d5245a01041458453043e05345b98015074f03bc78a8eb9194a1314794404180820e3c14588570829045e15f816b02850106020828b071e215c26d404196e60e3c916828b08a6087c42b846501de0f5405a814d002a11a4156846b0dd60bec81483d924e61ecc24a84f3105e0ea41d392b508f211dc1ff80410b4a045c2f8428b851602d2275c06f00ce3472234c0ef1e5e3c642628ca887ab02d48b385a507a90f66375876a87932b747f84095a262147c04a40b5a5c202d21a2c21b1575087620990fa816b087421080b51c7202d410e842109d60c7210ec345043a157a1a2c21d016a3b6a10ec34507b202d46c5821d1a8d0d161ec83c90f8200542348e5b1b5202d4729851b1cba0e540bf834488d30f64234821d8b660874792446987b202d478a43d987b2153428d855d035611a22aec54d07b2136431585711aa115361ec80b51af10f661e483d90a9a15742b745718b961faa2b7c54d016a369a2a6c54d01de00c428d8e43002a158e2a48e1c8a9b02d471c43d98a9a0f642ae454d8a9a0f661e485630ade15ec2b843d587b2147495a87eb08f612cc1ea87a9074915ee00a80ef006215242d9821d1d7515c62d9821d1e5915be1e48563006203bc00a80b50ade152475a456f816a3c6a2b1c631256a12cc8a9851f01fa480a2b0c5cb00f9157e26d821d8b9608722aec5cb043a10522acd2b71c49155e317807c88d3360c6a884691a5d154628e838a8a9f49bc2df417f81de0bec035817e879305ec48c8b73016a0f247168d451c26395c6d38ad11c410f2605a8edb0a9a24645b980b5072a0f240778f1b1cfe35e495b8eb4879300641e4417f806205fa2a6c0b51bc9152e07780310a930bec1b245459a0a006c71c453f844a))) (q (ReplayFast.packedGroup 6 0x7fa028c10307120b342d5822f00a21a942f38fa50cce086c8d98a510b660b1418e846b1d76101496f410387120b342d5822f0b06007c98f85e7028e05b4387848b056e05440a0831f06420c94081810b025a12f42d5867f003e3e9443b80b1002229ec2a185e4871308bc98f80510d4a0e243358023029e19e604293890a46164429d83c924c119ae2f3931f0b2e1c3c5e080f306560e662d982c5063a11ac94082551d750e26117931f07122bd4011814f01090e2611780510d4a0e2410d8b8f13de05440a0831f064a46441628bc10bce16cc079831d0cf23aea1c4d31f028e057c13481c5053e49e41c6815102820bcc18f832523220b14079827f0f661d7c2d9928102421052117c0510bce0e24117801f0c420e64330c0d30a12181605d84b182da148a1ccc22f0bce01441c486210cc6086c89d84f301e64d2414f82bf0c0a46041d5877b08fe11c44028807101a3dbc3f787bb04fe198483584b1073118869388620845f19ac1b9822f211919ae1c480510d4a19ac011814f06a608d4347c08521824e2405885230d1b14f404c4085860e0c7c0424353838a439c846920d06a64302335cbc10cca086c11a85970a4616440a9853b0792041c1409181057e0e340e18299038e16cc18e8ebb0d1e342a2cbc5690b2d19960e2908d06a607021c4c3890cbb007c32e464783b2191a32ed34903c23e9411a8147057e02c456e805a87130144352838915ea053c91d813d211a0c1c058832111050e26134851702be05ac1c484eb9d663c1c7888de304ae327a1c4d08d0436179c1c4865d053e070c0ef838d02a2050417984eb1d6a3af40898ebe8cbb03cc335865b0d190e26846821b0bce03cc1c4829f0386077c1c6815102820bcc2758eb509f63afa275cbc101e613ac33c86648713198427d8405071237ba28bc147046a0702028c6a507220b3402c80510cba179c98f85170e1e0cac16283910292178a195c32b074621da32ec0510d4a4c7c1c882cd00b205241348b8f071a05440a0831f064a46442f182c48cab071424580b71819178e07985b3082a4a0475d8d0b0b9612849bb80670e690146028816b02da4ce484680b707be142c09a908d045e15fe2e583db16ca18cc34c857f0526106a2bfc48f020e1974097838c80a30e440a482cd038208d40a393390afe014409d830706420c941c881490b96177c2f18bc7233917d60d98f9a80a309a41c88149038208d410d80f302a20e340ef81c3053e0b8c13f87b3105e170c2df80510c1a02ec1ff85f48aff09a41c88149059a070411a933905e6050c09d8151071a077c0e182e320d613cc07985c30756014430c80bb07fe19546f641c1818202e42bf81c08963127c20284b107a11a962f386a381fa38da195d31f04d22e3c195838c8d3b3c4c2d48edc8a0f019c283469180ce0814549468f840a1e7c498468d9b9237446e981131b991a260178c5c8cf301bc33c806f1bde1a24794467989f619e2344c405164119ee069801d00b519e696f825503e210140178c6289d700e415684eb15351996630866519a919be017803918d119ae335866f1db63b8c0898ede8cdf0bec82f8ff7093e01bc78c466b9e363cbc7728f29080a01bc24f8bcc8cd3019c5aa45c189524c9c8fd454f8a9e1702027c4290472013c89146679f4a08d49a481e1078218142e18695057d199601789748cc7423c06046619e363ad468292f51db5196e01c84a11ff51956849802f24ea31a462c82fb2629013e05e804f0381178610685e08ca7050c58b813c8b7701bc2dd464f89f600ac02143a98752165c9de464d80520d9210fc21f243a4d2c5f793488c8f016c56e838c8c874d6426c463b805a00dc62a4639a6b2136a31bc5a91ca118966388cdf0c4700a422746218ad2148a30fc4fb04c915062a085228c3b39147108e2d1a8a395c0c18549005231d230ac1950829184e273867e8c230e4c80440db81b610ca307c06904a72cb41298c0289af01b426b45d38a3a2d32066c0cd1ec915ce25482b3019a212a2a3c01719c1130e2c885890a45113e03285d2865b3ed417980ef24aa0cb49414397880a09b207ece3d1c3a0e5c2b9818d01fa130c2a38e291c1e0aa4899844e8ac303bc20a44c39b4638a472189211c1d03f61c98395098618c40a6851f030203f2261c39300b2105c6d18e291c8603bc12a4487832a136a23ec03909522dfa1ecc4a907b111ee1c9856081fb11ec23e80fd090e130a2ffc067049916be39985b4872f15cc71c8da3072638a42d78e0f00b20e5a2d7c9210116390a1cbc3971c5200e40238cdf00ce47243d385ff01de16ba1cbce290a36390c4908e0f072e38a4077860f00ce4ec466f460f98e200bc39987a70b5e17fe28d8e428ae715cc71e45b9880e08944c845739c7638742b98da31c52383c25082a91242113c721808b1c7115ce2dc85ff00de15ca303d38920c915ce2028da31c5200e42508b2124da49a43ee847f183e15ca2ffc5ff0b7118169a482e32659180617d824c8bff38e42fdc01f02f516e671e85b91c3917b61ff84f307bf172c1ef45b98b72105c03784051c76368c2508b2124da3ddc3948bc10fb613cc1f087a3241241a457a45b99c7217ac2dc43d985f60f622dcc4171c7631c46d184a10b72022c2e88e0f26ee4ce400a873500ce17b22dccda31c52390c4908e0f2672) (q (ReplayFast.packedGroup 6 0x4d2c162404f8032328a00fc10b020e007c02783308217007c71d41078216007c0838331064a0142085c01f020e0cdc19840b196522cac3a2401f803e02c426d804f8472439c8018051009e0b3405c826b06a62a9a058c01f09b601441928336803f014400f8389009f08e4873900321021724316931f23361bdc058401f803e013c0288f0702163acc71b82c5263e09a45c78aa507320e32085c051003e38dc11a82c4803f01442e4832d0c5a4c7c00f82392102400c8cd86f721ce02c630d8ad7154a1fe200fc051065a02c4085862d263e17241348b8f003e2a941c686e10d960ea418b84f301e6024c349919108fe0e8c140847114d6203414f82d8875318b42e486e10d9613cc07983990b66207c65384050032175a1ccc62d0b921b8436584f301e6024c8c8847f064e11c47f78436865b014419683898472420480182cd21ce02e4135865306a717248eb86171f4a1ad42ef85a10bb90cb6058810b066e16cc40f8f2b080a0cb46f5433780a208d636d86290b9209a419b81c5038608d40ef8aa524862dea19bc6db0c524e6c552860886571b849fd40b18162042c027832a803f160c98f8b8f154a007c1c6432b80a20c74192c6db263e09a45c7841b232102c6085804f01e6014418e8f190c52024c36d849f08fe11bc402880d10921eec05882ad1bc902c6481866d05024ae200fc1e11f4a007c0a886670742050409d850d016248fc2d142cd8472423a085c0fd0472439c02885cd04d2475c30b8fa50dee1bfc1c686e10bbe085c332404fa672013c085810700a20afe9a583308573127c541410b8216014415c8391019e0b1215cc05105720e4406784da85730ae49578050857301440859339002a007c1c880cf0bc508be5c7838c838301bc15c41179e36045c772419d9e9616a477e410584720414840418b85f619a20bac0671f8619a2089c04f2671042e99c804f0d450146028810b02261a7209ac5a91e25048631b8e2e82274d34085c0511dba044c08580511d6e3c4c6f38f2305f601bc077824c8227014476e810b00a2044c75b8f131bce3c8c12b8ca28227014471d410b80a23b740289339009e041c1c882cd02923c2475b8de71e46328c683806701de0bec10285ac820f03f4723405180a2060c0c28113020e3a947728dd5192a3b6c078802b09f60112083c0510226060c1c780590392042c079916503fe048409a810719e637146468eb500d2193a083d31f01e60bec0a9842f0b0209a49098b8f08fe0f241c68151020e0a0413e85070f7230f480b8cd082a737946828691194104d60798121263e0e3c78d8def08d23afc655842f005609a45c78337071a11ac14086c0824338e47218da318e2131470e410b822601440c181c9075219941ff842d043608d405b814709e6148c0858153215d044e9a68050820738a46ea8c950056040a085d1650356042c0ba8f151e3220cc78d410b9c7a39044198e4280a3014408582cd0722044c76c845107c20e447528ee51baa3b6c07884a115e1044e76c8e291d4a3b946ea8cfb1db603c425080390036019c27d90588217042c98f81130292008c0a783910cf20e22089c05102263b642888edf047242040e0829f24ea057c7528dd519f603c42508067259d044e0288ed900a214447528ee51baa33ec033925303e22c842f68eda82170144085811306a63b7a089c10b02920e440288ed91dca3b8c0898eda8217014476c822f01fa49d4332821b02073a946ea8cfb01e225d2028c103059a007c1c8810b00a2034c228850911d61812028c10b09e6040c090931f0b06014494c8f0b01fa2e3c9a4838d053e05441cc410b82424c7c0818583003e042c0698af511060c84323410b82424c7c0a3816d02060b342c185ab003e014494c80f30e1e122c14f82b702a20504179831f04fe042c3dc847f1016145c07980fd22320c92090c103059a160c1c8801f00a24a6426081350cba13cc310913b0cc2048209acf3d1bea3b1479f8f3109460ab4837412181fa03cc9a481e1053e0afc16e83250732128446189b312fa062c4af410380a20484081931f026a0524011814f072219e209ac4f31782165c19582392102400c0e0829f038e057c09a84170502240c3d8878707be38dc0ce8d03040a3aca1efcbc101e6196c1ef8def1b8a1efc66844178472439c7fa804f0a46164429d83c9020d0f7e6cf8dad199a105c03392e286574c7c3878f0b01fa0cac40f439981e60c94250865b1f36057c857432599ae37343df8e0482070484081814907220c94310835384720d4a192c1490722053c011913b0d1e198a081c05101e608bc0818ec51c923cfc6898f3d0f7e0ab46fa4103845e0484028810309e6165c99c850b045e09a43328235064a070c0ef838d02a215fa192c29f0bea3ae417d8f28845f08e4332412181e60e245e083df024213ac7278e1f18e636942628e4482430f7c1c4822f02424c7c1c48bc101e609a45c7838d02a2050418f832523220e62090d31f028e057c1c48bc101e603f420b9081053e048413f82f30282054486e82b682431ecc3dc875f0e6604842dd8d9e87bf0e24117931f028e05b402880f316661c3c32a829f07be145e7628e491e7e1efc68943df966603f413482b702a205041fa83252322207a1c4c023029e2bd491d8084845f01443328517047202dc1ef81039782) (ReplayFast.packedGroup 6 0x3c42018c0311ad643940188045007a0224020869d07d23b9421e802903062b64035857b1db50116018804500823b72022c03d00620c04210854d020500f67528031806200f40208d7a807b02d40188045007a060c6bc8c4b04ae34ba061c06f198900f605a8031008a0c042a6821d084203cc28080e719860bec0d582050f7e062c0ba8507053e1e9c3d28283050e071433e91550e9a219c8bc8219066a48ec1ac835723621ab45598ac514de04640b4877f20f600f406387c8808b00c40448d828063010406180310d39010e30b8c12806302d404480c30086040403580f30062006401490470b6900c605a80890186010c080818301e60e3c65084fb006201140094101871e16cc7948f2d02ce045a021c0c3030602d40208089020204d417d924d0f4e01ac07990470085040604480b50186060c020819d01e60e3c02185b108d1030e05a80890186108402081df020203cc78e410185f61534210806b03860a7c0e2821b03f604043d341df88423ca20e1c2fb00d609fc3dc8101a08e3292061c54d00d6010411782fb249a1e9c0618ca31bce03bc82340c3845e0bec92687a51f121e8441787a70a9a0874114842100d603cc25f827f208e3e341418287053e07140e1867d22aa45e40ef9307066a48ec1ac8101194e1a4c31380c2820332a437585f3020229e2117c0411e461534079822900d632ac82385b10f4e20dc687887507ee45842e581fd07fe4bfa05acd61016a060c02080890d3a03cc64680191d7e187c75a404381e63284655824f00da102c27d9213210a00c41e4847f008600549308bc0816b15342b88089016a08bc1808cf2845f3afc64680f300ca16cc8238ebb106e172c0298ebd0dd62ce41ff8b3b0be21834968408981123b649ac808909b5040e76f82290205076e049847f0b9a185c86e869b26122a9c1f084f321bd054e2e4840b045201ac21c81fd10ea46fc3d083e1105e10fc9844107846208ba052c1e1014a4d22044c107011238da083c0891aee022416182bf02a601ac07982370c52041c92081e1049a0bcc0b185a701261b6c5bd86c91446076c34c85c2820f08dc15f81070112054c783831b065f185c7ff869b16620eda18dc31b01e601ac64f8029208e1cac3d38fe30fde0fec785432d9226285a11bc089058902560c0809483b308dc19581d91706134a195c5c906550c9618184d2857f0afc04482c396e63c2215fc153020e022468182c501e601ac783809308fe0afc64f8fa5049a086c179893116f615bc3d342bf8b9208143a585b107c23c2c30b9308820f022471b8089020d087e54484e9178902263218153043e0224020869c8113054c15f821f03060e3c1618149005203cc0358bc1001a1d2471c83250b9238f466f861721ba43f40b981fd04320cbc7c78088864b03cc114840b0c490b0e0c18c70857f054c10f8183057e4d641c785b31e4a3c5c5ad824e857f4d642d9838f029203cc1c78ca70b620b0c68d421f843e0afc0208e3a857f087c02082be843f0c9410f84211c7a0c0411480f301f60ffc3124325843e03cc0358325003200a42d9832d07e216442c48bb1092a4c6482c432da696108440f85b11a150c969a5831281530314014806b089e07dc0548201278d0c6e00c8c9e82a7054c70e42cd8a8e31d2161c181049d0a6607780f31be509a629080fb027a15dc9014159853205620a9ceb3071e16cc1bb411380a2007c16181531d4a007c02881a104d2044c00f81531baa00e476f806f0635044e0a982cd02263b6a166c153059a3b6a16ccf651d71054e00f805102a60b0e1c9818082a7007c02881a102a505d600d817482a7054c0c6801e84a7006c6874153803e054c004800b01de094c30a8de884a7007c028815301de0b0c6f2415380a2054c16c8eb900a2054c202801f0726016416c8149064a00e42178252864b3164667802f0c1d0b6600f839305b2016412a80390d110b6600f83930cde01640378253080a3ca20a9c2cd1d6a0b341348f1b05f6007c1c9814902a50b36028801f058718bc98f85cb169a140c28783db0e1e16642578613185109a607e80510342007a066c01b19f5014600f8b7300a2007c066810580823b62066c105058603f40288269003e0b34003806f1d5e3aac6e18405095211f48a280cc859b3b7c0c6927506350b0e7728051820a01420ffc0411d65014613481ff00a2007c1e28041031a13aa0ffc1ff1d7209a42028ebf1d7a46ac6e241ff80a216cc134801f072605240c68665043607fc796881f1e5629cc20293be83ff06340a6801500de0f141c584f305860bec558840503fd0b0e6558f29005e0652028c10500a109ae0208e3684d3007c5b982691db604141348eb504d2007c0208f1b1e323c1c78a83d91bc909a600f8b7304d216cc13485cb003e09ac0dec393037a0f32135c01f04d2172c1358393037a3caa135c01f0226172c0208393162601f41ff862b103e0b146f591ab1e5909a60898051803e0104351401f80a2007c2cd826902424d641de85a9058509a6028801f071e0d241358051003e09a4127863884d709a400f805126b2166c18e4269803e01441c781811c3a38a4079801f00a24d64134818300de061400a8e4118e238fc6d182ad094600ac848864921a109a6028801f0b3638e211cc01b003230fa11ac2932655042e9a58316820f))))) (q (q (q (ReplayFast.packedGroup 6 0x40621e8edc812b021c0148395009e35bc01a8edb1dba3b7c0368c0309f6136c04a8ee4810f0034308808681a34d240f0920105c622fc86e8fa5014a034433b8799276a45cc2b48652810f05a4080813f08b6021c006413f8202013c014800d027e0f4c1d581e1269207747d2413f872600d478a8eb50a920c740678f1a8203013c0068029020200d40cb85b3027e3c4c75b8f1f080e3e1c35b825507c213cc0bf8f22827f065c54385b3006a1cd43fa87e10f4e00fc09f8407172606f41e98c0302fa45ec265844909e613d41da87e30fee0fb4038819d028906f675e8f2b1f0e1adc12a83e109e605fc797413f832e16cc78b813f1e3206760f08693240104fe01a87350fc22a1c427813e828b051475d4101801a00a408081e126923e941a8830b2676090a0cbc06b00da3ad2080c81f062e040c19840d182c207849a486730149021e0d080a4809f298c006404b959a33f2006c00d0a0a0034288800d003200540278bc1029e012c189404f801a00645e0804f01a2328404381010b660cbc6534101805214cc5b584a10a6d021e014800d0032013c5e08005194a021c29b40d186022f02043c40d27b24954936847f09e61f745448af51f122d9a006c00d1ad6003404385c7037a0342043c029010e0034068806d006a039e2438ede81a300a40068087080e01b476e80b19642375204ac1531d49021e043800d1db602262e581bc810f00a40068087192a171c76d8edd1d4a375403580f103e213cc8e583dd096633ea043c00d005200d476d8edf1dba0e442e5840d079a4d2c9b98ee51dc6127c5bf82291d4901963f08851027d011615b9251071900360148101001a0114625802f00ca35ec22d8d7d099e0652032c0651b0603cc6b0806f01a101965b183c50c6a0e5435080650db6024c0678d7b08fe358426780f303b61c9c39590d1048a35f47b787ef092e1274202839b065a450a026c849009901961c9845b012901160068101008a15446bc4045801a040431a8029008a35e46bd8c4b072203cc01785cb01ce019c1ea40459ac200360808029001a1064080800d0c56011423d845b16e63c5478d854b1bc90116080800d0c5611ec75a400d820200a40328089032e118c203806b006a00347c386b7018e0f4c8bd874909e614a417982fb099611242a984ff1036205c3fd80b107da0814062894d010e057c0224197880e00d40798103182e1adc3f084fb1726065c1e983ab1e523cbc3499330832f00d407984070d6e13cc7c383e100d605fe5bd901105e64c12044c16900ca01ac0148035020202240bf80c705f63c8a0bfd34b1e25022601a8c17101a01ac31a80c705e60bec1f28f1b0b960222032c06502d303bc0798de680cb00a401a81010c6a2f54032806d080e0f4c8bd87270e56300c26585531ede1fbc83084490a523adc5ec8c3109f620a475e8ebf1226217434983770db61a2c52640659d6e00a401a81011d6a014c2e58ebd16e21cd40328cf322c20ce48e5413f806a127c618804d24ed042e0328cf482030c34085802902fe0c5c5b9856100da00d42fc810105f611aa085c30d027e00a40858168828b05146858f2b06aa05d20bfc10b063905a618e803500da1c9c7b78407066249b420a410b8216136428e91cb062e146c2d98ca71a1605142e582050f4e111438f410b89b216cc09f8ebb00d6042c0148a87022e3cb20a2cf2d0316342a09fc0f30661042e2d9927d07c200a408592af027e03cc78f413f806a305c09f8a651a1504fe2e88391196a2dc49ba8cba826b3b745c98ee282332bec2ee821723f1045e17d8100820700d4079806b0e4e1d3c60b88390fc21034114836507de2c842fb8bb9015d039e1c887351afe4dcc6bd8b711b0102261c88f2d1e464dcc5b88f2e80630bec0358118805300c471b80310082039c7179055006201040738e2f011238d40148e2d09f635040c18c6f0a220992014c54d0062039c0208e2f1a8231bc70d9055084238c4114830119ba00a40b4844e81cf43940c180410062040c08b8421024203cc0a2813f026a000c166801701ce0d1466d4135805203cc30f8ce1026a388208bc041006217ac08b416987fe172c59c4117820601040188089022e04840a2813f02d2338c72980170c3d04fe69f813f1a8905a60b482cd002e13ec25d8cda82d32d7c30e414598ea31b409fc4d701ce0d1208bc17b002a045c6a38c7719c6388c014813580ca16ba08cc2031535045e6a1817b002a045c0148562822f05ec00a8c6d0a963152081c0310112390a073c4fb1ef2202c13083d0808b051409f403d804649849b58a88806300c476c80311aee00f41c99009008a00c404480e701de378a073c0e700da327c7888eb305f60884080c7a70f7209f40cb81f8809718ac2468a66807b00c414c80450062012c01e8f0700da1804759404b8062011404480e7007a3c242d98c9f003200a427d806d07761cd43938c0323321e9c40687f50e8e100c2049057079e132429784831026203c3de87fb075e0fb4062818b00962f7c5c440e79e6e32b47608019005201ac068c2fb018f1ccc89b87b9279101161808044816b0e043ce40458062011405a8551053102d601882c4808b0e44804803d0062011417d80b502ea00a464f40b5847230fc01480d10a9234546898cd3030e05fc68b404580623aca01ec0310112) (ReplayFast.packedGroup 6 0x390c05280731c3607346cf4073806601ac11292b71536145416787330e562e745cd8e3105ea0be412887910f4e3f8c0398183059631bc02987cb1c661eac86680a90411029630e8e5280db02bc0c180a520aa01b2052c5111c86387417d80b480db01b401987350fea029427d8fa31c464adc71840a59c4e39740528e34816b390c71e85db1c3902be1c7809502ba02bc0c18da307661442057c421020e0254057905501c902be1c78166814b102c112806d00660d9414480ed0b3a0d9c41b8bb90bed02560278e37012a022c71c80af012a060c0368bc1014a113407240af815e060c82a8023029e02d484381fd01a214446d182a901b9034607685150f22388c6cf92a91c3502be068818300da2f0405780a501cb390470e859d1c51034603680af0046060c0a780b5210e07f406885111c820aac06ec37d1c39034682a85151b3e389406e8e1a815f0f9c04a40a581e21052031c06325b5025626d8e43039a1052027c00f009e38ea032c22514e5013e0018e0f012a013c03280a5015e03f40598e1a815f101c01a80f3012611fc7db849f01a1029604a804f00ca03f404a86f706761bdc434849510ed019603280af00ca01b420380fd1c6a13ec1e887ed0d263dbc1e3933080cb101c7218e1d044a4b7a027c04f011638b4027808b012a388431480fd0b9a03cc0328e5505564ccc38987910f1e0bcc405883505710196027808b0006025471082250c5203f437b869307f21a041ff84a6809f0254072804f1c5a03f41c885cf00fa386c719861700ca1e4c39b8a592152071c0fe864b2401013e05280f3006a013c8e5916109e60ffc8498e40809f03cc01a80fd009e03fc39a80650ab2398207fce431c822ddc15240e59c7203f40c38095810e0254045800301c9034606880fc812b003c71d80031c1e000c0728e2901e603f400783910b9e390c0b080950c66013c07f82a515a2368a083c06b00da388207fc035150e1e4407f83ff0f32481c338821b2432480207fc7270c2e45441d5914f2662086c33891d681cf0aac32040e581fa383c70e80b31c7103460598e24815f38d45c28e32815b0e4c2e78556814b175471040958c2e0fdc08c91ca801f003c70e40878006383a007c0410d46000c0d08393001e171c20f84db1c1e390c5bb8e4080c71fb43a78aa8809f01ac9bd404b80de0652023c39302c101160208de28087037c44140318b962d82014c06b006a08a47bd80ad015e17dc81e8565068e41f40b2400d81e209c2002c56d02e1000e0028e29000600146a14003800a003401880030052390c1c980fd1c72387420382fb0292171c03e804507c2171c02180e4808b0e9c2c6403180520014001804501fa173c70e82fb00610116002800d1c8500c66d180310ba63902018ca7f1f69000e002800d0052390c2f58e3b000638e45b580158942368a001c029000a003401880150006390c07e8e1d05f609345e08bfb029e0fdc5cc4031806a390c0188e1c801b00a400280fd1846001471d8029000a03f400686f70c5a185c8eb832b1ffe041a006c00d1c7203f40228e1d080e03cc2e680351c82127c1ba8fb707c2185c0ed847f0bba0294370803d1781011671c840700da03cc01a80fd0bf21cd43d387b90fc22e4c7208e1d0d6e13cc08a8b7505e60c14617827f04360a7c0df8044801b4d2c01a80fd0bd638ec71f80fb0a420ffc70e806b069a390424f86411f6e2cb414f847f269206fc5b78bc0800b00140278d6a800b013c025800d0052001400180471b0618046b0404784ee011c04a811c808f1a840238d7904ee006c1ca82451afa10141ea814f120a16cc18680ff0db6285a023c04704ed013e025800d00c6033456680631dba00a4031804f1db6021c77284fb14c23752043c04b00c60334043832f09b5021e0318ea5009e3b6c76f81530799018e0068063159a003402580630726039c00d82a5010e0342073c01b0b6644d46854063809e012c0028003001a00a403180e71e46180475b40e78036001400180e7080e04945b584fb09420f443f88f8926920a7c8148dc4824b343c75f814f1f4a093417990c1271248ca073c00500063c6c3008eb480c70034031813100520034025804f01ce018c08ec32f0149018e0278029072a09142e4800d0096039c092813f0052101c027804b001a0e541228163033606645e989ad12ee26448c08063023a401a09fcf15081a064c9ba81e112b10496185800c812b053c9a48b8f012a181c86040e780360abc0928d0901ce3434098c62d0dee0762073c545080e006c002800101cd049600d8545054a054c18740e7893e16cc7db81251a1503460028003049a0a92043c2fb08d1012e0258d6b00520034025808701a2039c6c18d791ac201bc5668cc303161e9c8e48d2e81cf012c0438551061903465b98086812b0c141924087809600346b58d7b01e602546b080871b060bec5318d79099e0932043cd7b010e35e46b080f30b66076c6bf40958052012c0278d7d1af210146bd84cf164234ba043d34b09b1012e04a800d0096116c068404b810e00a40068035012a298c76d804b01cd02560438edd012a021c21e411586062dd204ac0871dba02540068087005204fc01a81150e6a1fd476d8ea5080e4b6c09884f309f60f84772817f01a104fe2e380351d4a305c5b08ee300a60f3204ac095010e)) (q (ReplayFast.packedGroup 6 0x107407181731e321c1410640bd80ce360c6bc80bd1af5019603e80f501e63c8c78980b300ca3c7409487a081eb089403e80270a7e0bec78d82b11bdd03a603e8eb51d6e3afc0748d611d6a3adc03e8ebf1b8a13ec92992551d72039e1ff80e7240d03a627d8a611b8902f6079808389f60bec32287cd21f21fc43978083022501f605e851b017a308c08a807d017a010476c8f071e1602f402080e880fb02f403e83930b9205e408a80bd004e046476d8edf00de03d208cc0bd22621254013811900de03d40c68de9194a1e0429a81a282333c5478b8f19044e0aac7b1878f1f1220d46f2866d01de18fc13d40f5807603d43ef8f790491045605e80411d6602f4013803b1d4a03948988495073e1f743f08f890f261e0c6e240e59d6a101475c407d8c620e4c246838b2242449427e86bb00f902f607280bd1db9042e1c68aa502d64302083c8bf24de4802072d2e101ca02f47528ed9020e00ec037802702a63b7c20280f50fbe49b46ea4107817a3b6401d80e51d4a01bc1e28027035635ac2e480b31dbe090412280f505fa1f7c0bc813481e33b6c2108ede81cb039405e80f10b363b6a078c0e5017a06ac1158ee31d4a3b6c5dd8d6b00d612b408384f701e1041e25691f522c20dfc0f2841301d503c61df8dd481cb02f407281070b923a9476c8ee31db600ec24f8dd501e20acc9bb87931ec611b410d931b1dbd041e05e80e503563a9476c8ee31db62eec01280bd1ad600ec0838aa11baa07f4159837c820f33ec24f8c95018a03ec1ff839f1fda2aa2072c62d1db60e442e8807c81a332342928ebd005a1c9c15591071ece034205ed2e10179036e06d806b00ce330a06dc36b19e503461408fbd034d028601680a0819f089c20286ee818703cc23840bd810e03443149121224a0a6c0f580c30b921b6c049820d0cae123c248819f0b6e03942d08aff0179030e068912503d6071c89081fd053618a40438027020e172436d8093042a083432b919108fe123c248819f0b6e033c072839107c20ff457f811d0b161c5c27980c31d660a6408a81211f96361a061c391224a071c01380db018606ac116833c81b70e440d581310216036c8a183cb1ace3b3c76981191b99036e3f687f11ece3e249ff87831ba1034606d815301b6173404380270356051406d8087004e06ac08e80d102ba2efc1a8901902c640645ba91b31fb9058e34f9201266207ac22b83c2828b0e4403e8617028a475c068815d06ae2d4a0aec20d259608f20a9c087004e04fc37f820d034a06a40f2933e828b173437f86b3041a177a08ec6170b9a475c08e92070dfe10d422a85e0827f039c8eb40d1810e009c1a580d1070e442c0d240e7810e009c11d8233041a1332071c03b01cd036e06d80e3004e3c2c074817b1e0d03a611380270562378a071ceb301b7038c06d803b01d23c747908227055606ec3c887df027e3c4c07d8a991bcd04fe2f48de681d300ec01380e9027e3c940a28f26827f009c113810d080a0ac42ca8dec81d303cc01d80270ba206cc9bb87930f76157c3c18dec81b703a40718177004e036c7898f1d044e0ac46f340db82ee18b42e4803b010e009c079813f1e2a01bc6f482a9056214c43c081a3250e086c1798d09041a005c37d816b194a1b3406080b90a32036a09fc0f302ee00ec013822726460bcc0868129080a01bc3d087ed25b6429c279878d0afa301a086c0f3004e00ec6f282a90f024a1c68281fd1751038e01380e30b9200ec75b8ebd1d723aec07982ab0abe19042028b611d69038e0bb8eb71d723ad407182a91b89038e202803b004e038c6e240e981d20e442e88179021a35dc759806b02b904362e8839102f2009c09f810d007635fc6bd8d81028b0aac1af849f0abe18f494e410d8ba20e440bc806b044a051478e8f21081a0aac08684ab05e6057c5a941458076174401381450abe2dc20a2c2251e4e10341b68dec827f358475c840d02a503a60d58241048a04fc0748eb3028a35dc037815d9e1214ac78741458b9205e46bb8225132204962058f0a81d304fc12286a1028a057409281ab045a35f46bd80e91b01049601382250562101c037803b024a3c7479080f5084a0aac7bc810d09564b6c17b8b68824b009c112840700de00ec07985950a7e3c9c179810301ea10940928f7900f64b6c82e8d0c82bb17240d5824102f216e4120822d054e35f20a2c13f048a05146b0840702a706ac75b8ebd045a16520a2c5c902f235840d58241080e08b44c8413f848a3c1c2e4813f02f23ad46bc82251e2a3c4c78c840d0b2904fe0d58241026235e41128991081a3c52098c2411ac63b2c2068c271321049611280f508161d4a090c06f044e03d4158873319a6005c62f40e38942038a08ed2070aea475a083c033020d04667d880a70fb104566f88d111e6200dc7b4410b89aa042c6b1411389f63dfa083c03b061103fe314823481ef010409040ed84a6390a072c5c92611037623b845281a3021c44640c380d6030a05ac189049d02be1c988568153007428440a58046498204ac0fd1c91000e089800280a30144001408783d2137a00fc01f000501ce29e817b0a4501b600d8328809f00bc07b400f9a86013c0078e3a809f021c0278e3700da02bc04a808b1c7a38e40a98e1c80db390c03681830a2207346d1406d812a02bc036804f20aa) (q (ReplayFast.packedGroup 6 0x2441c985ab071e00745e18083013a0e3406f8147025304a40ab868c82530e4c2d58391025102761c985ab0722055409d813d0642027429e81298a4642cc2b3868681070e4c2d5838f17860244090839106de020c1a786810d0e13848d980c482430e4c09485eb012201f61c98139071e0e4403e80d3024101f61c9813900f904a61c981390252059c03ed257094a010e1c98139048201f411e91f7008501f61c985ab071e0d44382835700fa0512094c39302720e3c1c880d302fa04860948187024205ac05d8621028504860698120830f0d2c16a830682530e4c1c8801d046608ec094838d02ff055436e927a82fb0e4c09c85ab071e02440be80fd0dee08cc11d838d154a0aec0aa848b027505f6069821b071e0e447158e1f1c8a369403782a91fee0bcc0be87a7064607da0bec38f0726391c405844b110505ee17082df0cf505de069831f02ee2b2c546838c82ef0b9c172867a82e739fc5868e64824f1cbc7d08127055a19248484171a67a2a8414081fd027d059e0318091001d05960358d4d1cd105463708213052a0544199414d85ce0bac83640e980c6022a056c0ad1666143c0744107968218b4083413983aa007a083cb4103ae18a490090d7020d04d628d8e80815302a45ac411f8122033a08dc0631c8504060318e3701223c42078c03914d103661d586191b89033e0318e1c8167108c210917d1949003602581c900960fa409a8cfb00ce012c02080911dba3b941c7802d0396046c07883cd029a00346ea408f9b32046c665404d8076127c237828f1f6e0134402408980761cd43f08617238a470c1d581c707364d1c477404b80c6012c0078d6b011e03340448100811f012c6b58063001e02447728ed91db602cc0b28edf011e073c76e408f8c56023c09c818f09e103361f582d08097012c09a8edd1db203341e680531dc610f42e58391007602441a0879101b23b7c11393cb12ea072c12c40cd9dba10f40318edd01223b9476d84fb00de00ec0668edf03e6066406740cd9dba3b9476d84fb013e179c30b811f0a22006400d80cd04b204a40698222823f01bc08f413580c638a2006c4fb001a064c16d411f84da1cd439983ff0fea1e9c08f83e100ed04a605481350a450486598888281c701bc090404b80960e4c0b2862b1db2018c71480911dca3b8c0b080e280970594025838b213a143c28184af07b5012e0c681290342048c76d8ed900963b7a094c18d03420e4c0a4812882cb018c26d412982ca0344091806302ce1a8c102811b1f3a072c3d08ca10252327a0b3c063103e02520b2c0631a1616cc66f416399563174652892119190576182811c829b3b7c0b38ee2828b0d4491e413f80de4b9a09cc4070fc21fd4542920525b504d60698431189104c601d802d191d049601d82f0824700ec8a3412180ce344208ec38d041a078a08cc2fb022b0e0c5919136821f03442178eb481b30e440b0842916664c6c3cc821b0ad6452c33880d9036d043639987a70e6a21ac17d84fb05a609b207ac23b024503a6214828a81cf014c69240e39baa043c76f40d180de019c6824063804e05340314087806e021a061c4070249021e1548f9481070d740a1813b0e0e150203ec68702861a548d9406380c6009c0bd406380c6448410a807d1dba018c03e808301c601bc89281c70536341c99e8ca3002e0da2041ceb700fb018c14d912103fa038c061807d010e44940e38fcb004e35ac0c280831db1021e27d806f0c6a0bec0798b0b03f2409c3d387a505563de4405886725b6410482b86ad0882156c23f852f09924b1c60a901a80fb018c89281c701c6030c89081fd00de0a6c99e808700fa03446808c9d005a3da419e8f010436475c106834f0e0a2b8a068c07d00c60a6c99e84b901c6030c0378027034601f46f740c39d4a038c031829b267a039c27d80f305364cf46798c8d085e0284068880d01864b1a073d125038e01f467c8eb1097201a45fc8dd281c7018c89081fd00fa3ad40718d191de23d2c03382fb03f21e847b39125038e44840fe829b004e4cf4658802d1ed24ffc7a28f490c4e1a4c14b896d266204e45df40e39d6a018c89081fd053601f499e8d051db63c6c650806705f603cc0168017226d030e23f80c2818b053c9cc8af4817b009c14a82110351018e043806322fe0a548fa81e5071a0854550807d004e02f4922814f02d604f4291858909262e5a032c21500ca45fa05ecaa108550036207800c80cb171c30b8c0a80c7009c0318065030a3b62032c063004e01940c28f0c80cb009c03280bd030a340a05ec027017a061478440bd80ce009c07980bd05f6031427d87cd0f4a07e40fe81a905020742062c027030a3c1a05ec07d004e06147884065804e0614759406380fa018c7968ee11e3e3aec78b84fb05f6468c6f5406380fa019467d8ee51db63b7427d806301073b6c76e807d1dca13ec6ea925324aa039c76f40639d4a00ec0d58d6b1776101c377806303fa03145508c9480cb01f401380651a0a341c6798d0f085e03cc2c28cd080cb03a4033806508c601f479180270b0a379a032c07d0076019405e806701e6038c041807d01c603cc01d8def010e01f401381a305620aa425c8227250e07ac794820d117e480409f870524dd038e079807d0076009c78d810d05f63c540fa821b0b8e021c09f920707fe) (ReplayFast.packedGroup 6 0x15e02b836f00ba2bd418280c480bb015c02e856d21820bcc2b3856b0b1213cc1808097029e4d0c1b882a3004606140418099178a026e0088ff0813311fc0fe801f0502401c3288685013639fc04c800d13ae3c4a04dc01f013a026c75289d71d6d027600f80728137003490d89d70f4a15747c4827881333a9c7648ec10ee63b3202ec05d0b2214ec041c011029e008c5cb405d8602015c1b7805d060a1724860835b00be18a48ac405f86e20dbc04b82a3053a10ea02bc14f00ae0014190830704d2053c02b80230546025c00f81fd000a0bcc190830702ce020c1f08e7f1aa2059402f84f3240616242c3813d0af2083c9f3849316dd020e0418057029e008c0088b988107015c1518097003e053c0028321060e059c6a882f303fa008c2c5920309e61b1435e85211cfe059402f83e10132119c2ee405f879e2c2c3f78e63169e39aa02ec2a30a46031202bc14f00ba04f401180112182021428683a10546025c00f809b00ae168c02f893f01220ee202bc0110046166406b8b970132124c22a829300ae02fa02fc0110546025c00f809b206a072459882e924021a8a02ec2a3012e007c008809b206a0c9c0e4814f0046017c2c8859300fa01741c683c32715017e0b682a3012e007c008809b206a07240a78023013a017c2d180d70926026432890390105027604e82a3012e007c008809b206a0c9c598893f05d200f427285c28093012483c409d82da0a8c04d8327018a0c04291409b8022053c0118a89178a087c04e84911fea0ec41bc80ff060e430404d816d07b5027600882a3029e008c04e807d08750276011814f0132035c5e2801107622a247fc821f03920f0c2e14097829e008c04e8097027a05ac051820b052205345e240a3812e2bd4011814f013a04f40b58011010a0c0c151920921d2448403e838d052210ea04bc0110546053c01180970b1208540539208812f028c04e809701aa009400882a3004614f42d08523017a420c0854097829e008c10a8096814f01f457c8b9681470854904409da61e12da04dc2a315ea430429d84b08107117c2e2407d8b22150c5cb40739d02275c738406191061184904405f804600445cb405d829e008c04c82672411016e01e814f15120dbc18f800480873de44058896803b07ac89f4011803a004400940058282001409d4011a61e004402f805d072604e4039809f0b4e016c305860304c608f41a5804280bf016c2d38011175a016c02e87030e0a01cc04f83930272007411e825f04ba018406f805f012e026c276845d245d01ce04183930272354402d80111f0608ec06980bb00ba0e4c09c85ab071e048415d848b0dee01f202ec01100b6179c041839302720e3c038803f00ba027c0698f831b66130416082a1141e272c456844701961d548098073146a17f45768a2c80e70d0c37a82ad1ce101861c98139003a0d6411e80df27c9017602e8083072604e46a88011071e13041508c19141e24ec05380a3132e22b41ac80df047901761c981390022016c2d3860b0c06098c11e834b028900460088061070a0172030c01100c202e40b5888302522cc2030c01100b60e3c2d38391003a053c02e8099185a109a02ec14f071e0e4400e93930ad20174070875a80bb0e3c04c80b906c5004602d839302720074030809d08621074119814f08a243049c9805d00e605dc3d7893f0021027600e8393027201845f2823d01be0e4c09c91f7110501861c7839106ae0e1405b857723ee243421a405d8b2202a202dc083072604e402e80d300c2016c1ff80bb06ae08fc12e888280b70274041805b072604e402e806101a6027c0958071007e02ec4538357047e0aec123825f138a03244ac82cb25de1d6204ec3930272020c02d805d025a02743d78450813b020c1c9813900ba01849da939280c3034c1c783911f0602e42bb843308aa114202dc083072604e402d80d300bb09041c78391048a354473f822d0186264202dc01d0d86007402d805d03da018404e80a501060e4c09c838f07220f843d48543092605641c68bc5029e220c0b78481271207f405c82f31cfe05cc0618d50813b007404e83c100b902761e08391072604e406980831aa20594030809d071e16f430680a5091e2f14803920907c239fc1168e8301862c2204ec01d0931018604e801d02120b941e080608213027400e810909ca079a04ec09d03ce0eac0418393027235441c78bc5014a0a4c249924503fa39f473289331d0505161ab90c0825304ac04ec1ef0cf5020e041801d013a04a417082dd178904a634b83930b560e3c34186f324ca12f427184dd0e2104861c985ab071e04840bd86830de612f45808ae082430bb4177867a813b0e4c09c838f09820b04090809d02420e4c09c82c11bce0e4c1c784c1025104866f6839302720b041c784c1028a0e4c7904083872604e41c7808309820b040908ded1e420e3c0a2cf0f0942272c1548ee282430e4c041813905820e3c260809d024204a66f1849f0936272a090c3931bcd02761c9838f0566272c25484a31e11020e1c981390b560e3c1c881210106003c0698f83017205ac15d848b013a1bdc89e8b31248d02761c981390576034c00e809c810704841c98139003a024404180d3017205ac15d809d825205fc00e80d3072604e415d81290189020e1c9813901060aec0a793428107)))) (q (q (ReplayFast.packedGroup 6 0x12603782fb00924b9202ec05d1cfe013c03f848900cb31ec0b8806880bb011402380391cfe01bc04e404f808a00e4027805d008e01940378099013b0654741409980c604dc07e40658072399415480cf0396444c3c887df051a0b6202ec04f008a01740318e65008a013c02e8063008a00e40328099002e017a04cc06f00c601fc04c8e8904963a0a032c06f00c600fc022803900fe308c744809900c601942894099804e046202ec4890132033c03780fd055201fc611808d00ba40a417d821b0f72409c7bc80f881330064099806f062d013e0278e7f01320c7471c4099808a011c03dceb500f6014478a404581323794022809d0006009c99c409d9b66018c2a884148137146c74440998132018c6d98dc5013201bc03f8393012e37bc318815a81333714022800300fe36cc037803b1b4602446f782fb018e06640cd813e812f41dc2d2910c80ff02bc03f40938a3602b203fc09701de002c004807f013a367a03fc0ef008201fc049822701de10541c9862b0821024e0c6809301de3172049c0930006399404980010131024e0058009013601b4048878d0f46027404981fa813b16cc75d809d1d7215440ca8eb4813b16cc1c984851d75026e0778da28133025c00180ef1b3a025c005809303f61e847b7800900060e4c2d98e850c560e2c84e851d092a39fc7b281611d05025e0778044812703bc17d8dee811b018c235408b800a03b2042c00d1ce1020e0028bc080ff378c0018db280fb39947528dc5021e04ca03dce3901223c6a023c62b008d01d60088d1a80e70104783407180821544162406d805a163a034c0011d1101860028c3880bf0014675405d88f2003202dc06327e9015e13a800c80ab018c31d405192420032027c0631cfd0136036800c8097013c00640498332409a014c03b02210006014805100963a14024800101f60ffc2e4839102f2013402a8e871b6600e433a864080971724014804900a20b5c000404980aa0e5402685c9009601249a9805703aa041c27b8edf1db633ec202806901610156014805b00a239c2026cb731dba013425a805480af075c0ea927d00ae17645a4405580520152026c0290092013402ac13500010136024804b9ce200a601480630096308c0488e3a8097018c048808b005203dc351403580c6012c70d40298046059c04880630d4238a463880f30306040407e80350052390201ac6170c5a1bdc8cd8bab065603d2011c09100c61724350802d1c52008c08080fd0c2e00d4720919b234e086c1ff83ac806b018c04886a10b9200b47148023020203f407980298556127c026807508fe1ecc049911b0c9238fa011c0630116024471c811f00de0e3c03f81791c7e390402c80f300c6049c6d14001800a33ac02e80dd1cfe016c0008d51006a101c038815f005213cc28f83d10fda1d3c0558023180601ec7328e8100be4092014c05b080e009c02a8029006a01ca02ac15f00b6144c02a806102a204741ad8db3180e0e7474340719cfe00046a8805d01ba01c403e851300aa01840a1407d80b600d4013802900e73a0407987350fc22e4c7328e87020604541aa8e828053016c2038035072644c424a8b2d073e3dcc07787db07c23f8c3d188311cca00a412d8e8280e339fc02d80011aa2101c06e84f30a3e3a045e6805f894236ca011c0ef01e636e2000c05d01ba39fc011805b00be000428980551b6612840308151023a05ac0a184f3179a3ddc1ff8e8304760302030c30302b9017e02d81531d0610145908db28047016c1ca8e81031a36cc289802301de092c6118e8280bb33ac73f8e0f077214e489a809308fe01a402d8e81101236ca02dc5c900b60e3c0bc805b00ba00140c1806101f64d3421083ff1aa236cc077805f19d5018602d805d1cfe02d402d805d25c2383a02fcc7b045a188a02ec04125c2007a02dc0511cf9015e0eb83d727fa16fa028c4b50093007c1c9818100a100f60e9854e8047048c01c90c4800b00f402b8bc5000a0dc404d400580ae00440a78049000a4304011808480af00f4002805700c2482402d853d0b4615b486093d70136001402d805700c200f4904853d0b4615b4860808d06e6025c9eb831f053a220c52d82a3003e0294328805d002211d452e405d800a015c01e920900b6018429e85a30ada4304046837300222cba01ec21f007a016e0028af5063e031201ec2a300ae001490483f70985001604b82a3003e015c0309209007a14f428c85a3043e00140088023029e43a49b6805b0f52139c2e1405b8546025c00f805700c2482401e853d0a32168c011814f000a43a400880a509da13bc7e885c2800b015c90482a3012e007c01e816709e6018429e85190b46087c140814f127e016c02f847f00e60bcc002403d804606140a7813d007a012602b80612412220c5448bc5043e150c00885a302da03ac1c08ff0807b2bd4181809700920174049803c80bb2bd41828303029e04f402b8883012e01741c6829d04de0eda02ec0572412150c15182932536124a024c05d15ea0c14181814f00ae018490482a3012e007c011807100220e84874807d0292168c1c68b6f07ea16ac263889309ca0b1c09782e524b60a84514897d1216257c47089f30a5a0c64024405d95ea0c14181814f00ae0184904802302ce00441d090e900fa168c1c68b6f043e139427382e50b85) (q (ReplayFast.packedGroup 6 0x4c00680f30336031a012c015004700ec01b802d006a060c61b40218032004c006801500de03cc0268021003600ec01b80350306317200dc0130032003400a801b01e6031c139819117e9008600680130032005400080f300de0134102813f003a00ec01a801f830632aa00ec01300320054006801b040a03cc0d64019808e005601e80190019003e0028d0c801b003c25a800c801f004c00680850006018c00a802522fe0a0474080f3001e09f43da80010026000c73f806f1d120d8400e40158006004c0318e81002a39fc00f803f1ce203cc032401f8026018c00f800f0109007e001801300c631ec2898ceb00ce3a040138e7101e604540158db2803b000c0098e810f461fbc43281f903f6044c1e886b10d5e07f41f085ef0d9e4c3474140158006004c0318ceb00ce2ed45d98e810b9639c4079800f002a00d400e851318f600bca018735153644dc1c187b901e2081c100827f16e20cfc16482b4803b000c00980631ce2003c74080f319d6019c010801c802b000c0318e71001e3a0407985cb0026018c2108e83095a459c2898060801f0124009400d8006003400f8e0e801b000c71d800f002a38e42e591670026003400a8e3901d2390c17d803500ba13cc8d18da2802b004c011800d01e631c40c180350076015400a801300de2e8c5cf9059165a434458a84f509f2100426890ec80ab004c0118c71030600d400680151b460aa483780010115008e009802d007e008c037800d01e6020c000810d1c85008e009800d01fa00d40c1805505f6015c63b80230235015e009800d00aa0bec07e8035071e01640378057000236b202ac01301fa00d41c7818300b201bc02a822700bd0156009800d01e6015454d405f8026003407e8035071e016403787671b51013e68680458296342a021c00302d100e60318bc08053060c01a4013802600f40678e648027000c5ec8013000a00e40878189003e00640228029191a00b4048837b1d7e3ad427d920f20b213245ea826d0ab633cc05087f500ee14bc1f187cf1f161ccc3c883ff10d601b42d9821b240e3ae42f786ab0d620c4436c40398006010c01a80290312007c00c813100260dec64681cb062e00e42e58ebd06821e449ff8ea480870f140218003013e00a4009837b000a062400f8019191a0fcc06d82bc80874d346b040299d4a001401485fb021d00a601f80430006004c1bd8189003e006418b80531d7a04440148033006a358421193c10749010e00180130312007c1bd8019000a01140488183006a00ec0148ebd062e3afc75a8089072e3ae201cc0030312007c00c8c8d01223afc313869300a63ad427d803908fe196406c8003003e46149b791c48073000c0c4801f0032072c01d839506f6415c4028f6f1ece06e414f86830de61254580933105b1006673280850072006473f806f009e03cc000805f1d12010c08b40199ce2012402780f3007200640ba85cb0306459c22c401980721084675818300322164741806198f619346a8405f9cfe13ec0344039806a013c042806901e60bec01c817500bd00e601c8db280a306640cd90f8809f000c740401980320182024c2fb00d100d60018035003e39f402480351c6d012608080051a063acc006804f01e60bec0928174806b013c01a8048809f000c784403580023b640798eb3009e0144071803480a3018c9a98e7c809f000c784802500923b640798eb31a06000403380348093018c73e404580c60a92020c49f00761f7c4059111073e11bc23984d10886155429390ec807b000c25a801e80273adc001c0130006041201ac0971e21000e0098045009200d40018edf08b6075c30b81a1007900d602080351ce101260228041006a39c402285e7096a03f2022c0450026011e0068ea4808b062400180131ce1005e033806f1a3d004e0238013015e000a009c04916e607fc0338013008e011403f8041009e0bec04b824d18e600ac00b85ae809f010478840138082013c179906b07261194009404f808e07fc022807f009205d401585ff0082327a024c0410546340a023c045008e0124027807101d2018c0208e1f001e393c0288093012901760078b3301f9013e0248047008a172c02783f70e3d013e0748063009e01742a885b3062e019c685405d80ba018c03981330336066497482a480e703a4031804e80bb03a4031805d00e616cc03a85511a4501d603385511dad01ce713806719cd017603180e901da04cc027c00f015a03f2024ce65008a013c02385cb01360bec2e98b1307fe3ed47434047808e0124027c0411cf9011e0278049008a0aa401b804700ba01d4020810100fe4b940394075808200640088c9e80bb018c024826a808f011401b82a900c6013c024807f0082038c02e873300ae1ee48148047159209aa023c063008201d40488e4b008e025203ac0411e82011c79f405d80c6010417f826a809f07fc024c0491cca0114027804900ba011c08f80cf1d72039475f8c8d0ae63af403c8495199200440c9807c80bb0c5c0674049809e011402e807b00c6012407e8c231c86018c02480fd055200e403f82fb20523e4c04387b30f721ed410d81c71ede21247bc87a30b8207040d08e5480930aa401c807f0b6602643df804900ea32ca04cc091011901ee031804701fa024402282a9007201fc0b1807b00de0124099801101d9) (ReplayFast.packedGroup 4 0xaac01381cb003600440378cb1164e008c0208034801f004c00b8067001d006e0098017001a005400c8011000a019c0058007187a34340e582ab004d004600980110bf60342002c0130002019c0028d0e802f008400a800d0032005c01d80350b3e006a010c001001a004c00c8003000a005c7918d0705f605d400ec0430031005e01080170037005401d80350306005401d8035006600b401b8025269a318200bc021002e004400680130b66006c033801c803700342d9801b003b3f9c68285cb0089005e00680150032004c07980210cbe001401c8017003a072c0c88a5700ce30f200ec00d0032005415485b317f2009c0154017803200540068013007203cc00b82fb018e034400c8013001a03cc17d81750b66197c2e58391009d005e00c8015001a004c00080f3019a197c0178035007a072c01f80171a3e006e00d801c807f0004009800d002a10849a6808e807b0004634402f8026003400a80011956012c033801701ce0232015c0130002019c00b80e71a45009e00c801301020052012c00d0b6635fc0298c4e8047004c00c800d002a03cc066800d002a072c650885900b5008600280150042008c00c8013001a009403780f3004e0bec09f8199018d009e00080211a1d009600c8013000200840378025004e0bec68740278032))) (q (ReplayFast.packedGroup 3 0x6400a8017000e0aac0168ca8800f005c00a801900260034003803b006a02d401680090f663d9c0da82270016003c0598ca0801f0c5400a400b802a00ec0144009800200640098015007600d401680092052007a003c015001a00140098019001206c40d7818f03221eda002c013002a006400b800b000a01ac003800f0022009c1558d808023004c00a800f002201ac02d400f8032003400a80030022002c0028007001e0aac01381cb19460064009800d002a001417d800f163a089c00580070556009c0e5801b016600d47d687bb0061006e00680130032000c00a800505f6002c0078fad0f6a219435687b9000e) (q (ReplayFast.packedGroup 1 0x3400c8005000e000400e81108003005c001801900020a1400c8005002600340038051018d000600980190002005c17d8f2e800f005401d80350306) (ReplayFast.packedGroup 0 0x2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38069 : (runProg 6 (evenMask 217) (s38069,get4 s38069 0) p38069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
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
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h67 h69 h74 h75 h77 h85 h89 h98 h115 h116 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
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
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s38069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3683,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1098,Z4602,Z1098,Z1098⟩,⟨Z1978,(R Z6528 u89 89),Z1978,Z1978⟩,⟨Z2833,(R Z7392 u75 75),Z2833,Z2833⟩⟩,⟨⟨Z263,Z3883,Z263,Z263⟩,⟨Z1307,Z4909,Z1307,Z1307⟩,⟨(R Z2159 u10 10),Z6811,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3047 u115 115),(R (R Z7590 u34 34) u98 98),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u74 Z505 74),Z4154,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R Z1490 u13 13),Z5707,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R Z2319 u13 13),(R Z6991 u89 89),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3253,(R Z7729 u89 89),Z3253,Z3253⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4358,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),(R (R Z6246 u75 75) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2467 48),(R (R Z7135 u34 34) u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1155,Z4662,Z1155,Z1155⟩,⟨Z2015,Z6585,Z2015,Z2015⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z7504 u85 85),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z308,Z4010,Z308,Z308⟩,⟨Z1362,Z5072,Z1362,Z1362⟩,⟨Z2204,(R (R Z6840 u34 34) u98 98),Z2204,Z2204⟩,⟨Z3105,Z7630,Z3105,Z3105⟩⟩,⟨⟨Z538,Z4194,Z538,Z538⟩,⟨(R u96 Z1547 96),Z5956,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u77 Z2341 77),Z7034,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7752 u34 34) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z930,Z4418,Z930,Z930⟩,⟨Z1796,(R (R Z6362 u34 34) u98 98),Z1796,Z1796⟩,⟨(R u112 Z2485 112),(R (R Z7309 u75 75) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3519⟩⟩,⟨⟨⟨Z149,Z3829,Z149,Z149⟩,⟨(R Z1197 u85 85),Z4710,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2032 48),(R Z6732 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2962,(R (R Z7529 u34 34) u98 98),Z2962,Z2962⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4054,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5417,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R Z2239 u75 75),(R Z6889 u85 85),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3147,(R Z7652 u85 85),Z3147,Z3147⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4242,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u32 Z1578 32),(R (R Z6062 u34 34) u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),(R Z7084 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3339,Z7795,Z3339,Z3339⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4478,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u116 Z1864 116),Z6433,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7331 u75 75),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3589⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3866,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1235 96),Z4743,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),(R Z6771 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,Z7566,Z3005,Z3005⟩⟩,⟨⟨Z392,Z4100,Z392,Z392⟩,⟨(R u96 Z1445 96),Z5580,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),Z6951,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u118 Z3193 118),(R (R (R Z7694 u34 34) u89 89) u98 98),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z745 u13 13),Z4294,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u32 Z1629 32),(R Z6127 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z7108 u34 34) u85 85) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3427⟩,⟨⟨(R u116 Z1025 116),Z4530,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1924,(R Z6462 u85 85),Z1924,Z1924⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z7351 u75 75) u89 89),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1121 u54 54),Z4618,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1992,(R (R Z6538 u34 34) u98 98),Z1992,Z1992⟩,⟨(R Z2838 u115 115),(R Z7397 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z270,Z3974,Z270,Z270⟩,⟨Z1314,Z5001,Z1314,Z1314⟩,⟨Z2168,Z6817,Z2168,Z2168⟩,⟨Z3052,(R (R Z7596 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4166,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1519,Z5834,Z1519,Z1519⟩,⟨Z2329,(R (R Z6997 u34 34) u98 98),Z2329,Z2329⟩,⟨Z3258,(R (R Z7734 u34 34) u98 98),Z3258,Z3258⟩⟩,⟨⟨Z883,Z4378,Z883,Z883⟩,⟨(R u96 Z1656 96),(R Z6258 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),Z7143,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1164,Z4676,Z1164,Z1164⟩,⟨Z2019,Z6614,Z2019,Z2019⟩,⟨(R u113 Z2924 113),(R (R (R Z7512 u34 34) u89 89) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z321,Z4022,Z321,Z321⟩,⟨Z1374,Z5137,Z1374,Z1374⟩,⟨Z2209,(R (R Z6846 u34 34) u98 98),Z2209,Z2209⟩,⟨Z3121,(R (R Z7636 u85 85) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R Z591 u10 10),Z4206,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1557 96),Z6001,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),(R Z7055 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3320,(R (R Z7765 u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R Z934 u114 114),Z4434,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6395,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2517 113),(R Z7316 u75 75),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3525⟩⟩,⟨⟨⟨Z161,Z3852,Z161,Z161⟩,⟨(R u32 Z1203 32),Z4720,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2041 48),(R Z6737 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u50 Z2966 50),Z7535,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z374,Z4064,Z374,Z374⟩,⟨(R u32 Z1414 32),Z5524,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),Z6899,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3153,(R Z7660 u85 85),Z3153,Z3153⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4258,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1599 96),Z6076,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),Z7092,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3372,Z7801,Z3372,Z3372⟩⟩,⟨⟨Z990,Z4490,Z990,Z990⟩,⟨Z1880,Z6442,Z1880,Z1880⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7335 u75 75) u85 85),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3871,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1242 96),Z4754,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2079,(R Z6778 u75 75),Z2079,Z2079⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7570 u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z403,Z4114,Z403,Z403⟩,⟨(R u96 Z1452 96),Z5586,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),(R Z6959 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3211,(R Z7698 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z749,Z4310,Z749,Z749⟩,⟨(R u32 Z1637 32),Z6133,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2429 112),(R Z7115 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3434⟩,⟨⟨(R u116 Z1030 116),Z4554,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1946 u34 34),(R Z6478 u85 85),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2795,(R (R (R Z7358 u34 34) u75 75) u98 98),Z2795,Z2795⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1138,Z4634,Z1138,Z1138⟩,⟨Z2002,(R (R Z6558 u34 34) u98 98),Z2002,Z2002⟩,⟨(R (R Z2862 u52 52) u54 54),Z7492,(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨Z288,Z3984,Z288,Z288⟩,⟨(R u74 Z1347 74),Z5057,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2181 74),(R Z6825 u85 85),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3078 u52 52),Z7603,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z519,Z4174,Z519,Z519⟩,⟨(R u32 Z1523 32),Z5862,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,Z7001,Z2333,Z2333⟩,⟨Z3262,(R (R Z7740 u34 34) u98 98),Z3262,Z3262⟩⟩,⟨⟨(R u50 Z898 50),Z4392,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6284 u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2477 112),Z7156,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3821,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1181,Z4686,Z1181,Z1181⟩,⟨Z2023,Z6708,Z2023,Z2023⟩,⟨(R u113 Z2936 113),(R Z7518 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z334,Z4032,Z334,Z334⟩,⟨Z1378,Z5189,Z1378,Z1378⟩,⟨Z2223,Z6856,Z2223,Z2223⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7642 u85 85) u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z616 u75 75),Z4218,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1561 96),Z6030,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),(R Z7059 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3325,Z7772,Z3325,Z3325⟩⟩,⟨⟨Z944,Z4446,Z944,Z944⟩,⟨(R Z1840 u34 34),(R Z6408 u89 89),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R Z7321 u75 75) u89 89),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3553⟩⟩,⟨⟨⟨Z180,Z3857,Z180,Z180⟩,⟨(R u32 Z1212 32),Z4730,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),Z6744,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2988,Z7539,Z2988,Z2988⟩⟩,⟨⟨Z379,Z4074,Z379,Z379⟩,⟨(R u32 Z1424 32),Z5530,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2253 48),(R (R (R Z6922 u34 34) u75 75) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3179 u54 54),(R Z7671 u85 85),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z4270,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u96 Z1603 96),(R Z6106 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,(R (R Z7097 u34 34) u98 98),Z2401,Z2401⟩,⟨Z3385,Z7817,Z3385,Z3385⟩⟩,⟨⟨(R Z1015 u52 52),Z4502,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6451 u85 85) u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2724 113),(R (R Z7341 u75 75) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3618⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1250,Z4818,Z1250,Z1250⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R Z6796 u34 34) u98 98),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3026,(R (R (R Z7578 u34 34) u89 89) u98 98),Z3026,Z3026⟩⟩,⟨⟨(R u1 Z421 1),Z4126,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1463,Z5662,Z1463,Z1463⟩,⟨Z2292,Z6969,Z2292,Z2292⟩,⟨Z3234,(R Z7705 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R Z775 u75 75),Z4326,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1644 96),Z6153,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),(R Z7124 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3451⟩,⟨⟨Z1036,Z4566,Z1036,Z1036⟩,⟨Z1954,(R Z6492 u85 85),Z1954,Z1954⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7362 u75 75),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1142 u85 85),Z4646,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2009,(R (R Z6568 u34 34) u98 98),Z2009,Z2009⟩,⟨(R u118 Z2869 118),Z7500,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R Z295 u69 69),Z3994,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u74 Z1352 74),Z5063,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2197,(R Z6835 u89 89),Z2197,Z2197⟩,⟨(R u116 Z3092 116),Z7616,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z529,Z4184,Z529,Z529⟩,⟨(R u32 Z1533 32),Z5870,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u77 Z2337 77),Z7009,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7746 u34 34) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u50 Z902 50),Z4402,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6292 u75 75),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z7169,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1193,Z4696,Z1193,Z1193⟩,⟨Z2027,Z6718,Z2027,Z2027⟩,⟨Z2958,(R (R Z7523 u34 34) u98 98),Z2958,Z2958⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4044,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1404,Z5312,Z1404,Z1404⟩,⟨Z2232,Z6880,Z2232,Z2232⟩,⟨Z3137,(R (R (R Z7648 u34 34) u85 85) u98 98),Z3137,Z3137⟩⟩,⟨⟨(R u77 Z660 77),Z4230,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1574 32),(R Z6054 u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2364 48),(R Z7066 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,Z7780,Z3331,Z3331⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4462,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1851,Z6413,Z1851,Z1851⟩,⟨(R u116 Z2673 116),(R Z7325 u75 75),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3560⟩⟩,⟨⟨⟨Z187,Z3861,Z187,Z187⟩,⟨(R u32 Z1219 32),Z4736,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),(R (R Z6767 u75 75) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2996 u114 114),Z7550,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z385,Z4086,Z385,Z385⟩,⟨(R u32 Z1431 32),Z5571,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),(R Z6930 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3184 u54 54),(R (R (R Z7688 u34 34) u89 89) u98 98),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u74 Z714 74),Z4284,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1607 96),Z6120,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),Z7103,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3394,Z7852,Z3394,Z3394⟩⟩,⟨⟨Z1021,Z4514,Z1021,Z1021⟩,⟨(R Z1919 u69 69),(R (R (R Z6455 u34 34) u85 85) u98 98),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u118 Z2776 118),(R (R Z7345 u75 75) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3644⟩⟩,⟨⟨⟨Z259,Z3879,Z259,Z259⟩,⟨(R (R Z1276 u17 17) u57 57),Z4858,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R Z2133 u73 73),(R Z6807 u89 89),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3035,(R Z7586 u89 89),Z3035,Z3035⟩⟩,⟨⟨(R u74 Z501 74),Z4142,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1481,Z5692,Z1481,Z1481⟩,⟨Z2306,(R Z6981 u85 85),Z2306,Z2306⟩,⟨Z3249,(R Z7715 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4342,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1648 96),Z6160,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),(R (R Z7129 u34 34) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3456⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z4582,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u118 Z1966 118),(R Z6508 u89 89),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2815,(R Z7369 u75 75),Z2815,Z2815⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1100,Z4606,Z1100,Z1100⟩,⟨Z1981,(R Z6532 u89 89),Z1981,Z1981⟩,⟨(R Z2834 u115 115),(R Z7393 u75 75),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z266,Z3884,Z266,Z266⟩,⟨Z1309,Z4923,Z1309,Z1309⟩,⟨(R (R Z2162 u10 10) u34 34),Z6814,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R Z3049 u115 115),(R (R Z7593 u34 34) u98 98),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4158,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u77 Z1502 77),Z5743,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2326,(R (R Z6992 u34 34) u98 98),Z2326,Z2326⟩,⟨Z3254,(R Z7730 u89 89),Z3254,Z3254⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4366,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),(R (R Z6252 u75 75) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2469 48),(R (R Z7136 u34 34) u98 98),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3465⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3759,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1159,Z4666,Z1159,Z1159⟩,⟨Z2016,Z6586,Z2016,Z2016⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z7508 u85 85),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z309,Z4014,Z309,Z309⟩,⟨Z1368,Z5107,Z1368,Z1368⟩,⟨Z2205,(R (R Z6841 u34 34) u98 98),Z2205,Z2205⟩,⟨Z3108,Z7632,Z3108,Z3108⟩⟩,⟨⟨Z565,Z4196,Z565,Z565⟩,⟨(R u96 Z1548 96),(R Z5968 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2342,Z7035,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7753 u34 34) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z931 u114 114),Z4422,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R Z1812 u115 115),(R (R Z6363 u34 34) u98 98),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2487 112),(R (R (R Z7310 u34 34) u75 75) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3521⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,⟨(R Z1198 u85 85),Z4714,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2035 48),Z6734,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u50 Z2963 50),(R (R Z7530 u34 34) u98 98),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z353,Z4056,Z353,Z353⟩,⟨(R Z1411 u75 75),Z5453,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2240 u75 75),(R (R Z6891 u34 34) u98 98),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3150,(R Z7653 u85 85),Z3150,Z3150⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4246,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u32 Z1579 32),Z6065,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),(R (R Z7085 u34 34) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3341,Z7796,Z3341,Z3341⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4482,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1866 u98 98),Z6434,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R (R Z7332 u75 75) u85 85) u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3591⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3868,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1236 96),Z4746,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),(R Z6775 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3006,(R (R Z7567 u85 85) u89 89),Z3006,Z3006⟩⟩,⟨⟨Z398,Z4102,Z398,Z398⟩,⟨(R u96 Z1446 96),Z5581,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),Z6955,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u118 Z3201 118),(R (R (R Z7695 u34 34) u89 89) u98 98),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z746 u13 13),Z4298,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u32 Z1633 32),(R (R Z6129 u34 34) u98 98),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),(R Z7110 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3430⟩,⟨⟨Z1027,Z4538,Z1027,Z1027⟩,⟨Z1928,(R Z6464 u85 85),Z1928,Z1928⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R (R Z7353 u34 34) u75 75) u98 98),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3704,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1133,Z4620,Z1133,Z1133⟩,⟨Z1993,(R (R Z6540 u34 34) u98 98),Z1993,Z1993⟩,⟨(R Z2839 u115 115),(R Z7489 u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z272,Z3978,Z272,Z272⟩,⟨Z1316,Z5053,Z1316,Z1316⟩,⟨(R u74 Z2169 74),(R (R Z6818 u85 85) u89 89),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3073 u52 52),Z7597,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4168,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1520 32),Z5837,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u77 Z2330 77),(R (R Z6998 u34 34) u98 98),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3259,(R (R Z7737 u34 34) u98 98),Z3259,Z3259⟩⟩,⟨⟨Z894,Z4382,Z894,Z894⟩,⟨(R u96 Z1657 96),(R Z6259 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),Z7148,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z4678,Z1167,Z1167⟩,⟨Z2020,Z6616,Z2020,Z2020⟩,⟨(R u113 Z2927 113),(R Z7513 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z322,Z4026,Z322,Z322⟩,⟨Z1375,Z5158,Z1375,Z1375⟩,⟨Z2214,(R (R Z6847 u34 34) u98 98),Z2214,Z2214⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7639 u85 85) u89 89),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4210,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1558 96),Z6003,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R (R Z7056 u75 75) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3321,(R (R Z7766 u34 34) u98 98),Z3321,Z3321⟩⟩,⟨⟨Z936,Z4438,Z936,Z936⟩,⟨Z1818,(R Z6402 u85 85),Z1818,Z1818⟩,⟨(R u113 Z2518 113),(R Z7318 u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3528⟩⟩,⟨⟨⟨Z163,Z3854,Z163,Z163⟩,⟨(R u32 Z1206 32),Z4722,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),(R (R Z6738 u34 34) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2973,Z7536,Z2973,Z2973⟩⟩,⟨⟨Z375,Z4066,Z375,Z375⟩,⟨(R u32 Z1418 32),Z5525,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2247 48),Z6900,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3156,(R Z7663 u85 85),Z3156,Z3156⟩⟩,⟨⟨(R Z695 u13 13),Z4260,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1600 96),Z6086,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),Z7094,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3375,Z7802,Z3375,Z3375⟩⟩,⟨⟨Z992,Z4492,Z992,Z992⟩,⟨(R Z1893 u33 33),Z6444,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7336 u75 75) u85 85),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3872,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1244 96),Z4760,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z6793,Z2083,Z2083⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7571 u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z404,Z4118,Z404,Z404⟩,⟨(R u96 Z1456 96),Z5597,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),(R (R Z6961 u34 34) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3222,(R Z7701 u89 89),Z3222,Z3222⟩⟩,⟨⟨(R u77 Z764 77),Z4314,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u32 Z1639 32),Z6134,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z7118 u34 34) u89 89) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3436⟩,⟨⟨(R u116 Z1031 116),Z4556,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1948 u54 54),(R Z6480 u85 85),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2796,(R (R (R Z7359 u34 34) u75 75) u98 98),Z2796,Z2796⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3712,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨(R u118 Z1139 118),Z4638,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2004,(R (R Z6560 u34 34) u98 98),Z2004,Z2004⟩,⟨(R Z2865 u52 52),Z7493,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z289,Z3986,Z289,Z289⟩,⟨(R u74 Z1349 74),Z5058,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2183 u98 98),(R Z6827 u85 85),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u116 Z3080 116),Z7604,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z522,Z4176,Z522,Z522⟩,⟨(R u32 Z1530 32),Z5864,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u77 Z2334 77),Z7005,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3264,(R (R Z7741 u34 34) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u50 Z899 50),Z4394,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6285 u75 75),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2478 112),Z7157,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3822,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1184,Z4690,Z1184,Z1184⟩,⟨Z2024,Z6712,Z2024,Z2024⟩,⟨(R Z2942 u89 89),(R Z7520 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z335,Z4034,Z335,Z335⟩,⟨Z1380,Z5211,Z1380,Z1380⟩,⟨Z2226,Z6860,Z2226,Z2226⟩,⟨Z3132,(R (R (R Z7643 u34 34) u85 85) u98 98),Z3132,Z3132⟩⟩,⟨⟨(R u77 Z647 77),Z4222,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1570,(R Z6038 u75 75),Z1570,Z1570⟩,⟨(R u48 Z2361 48),(R Z7060 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3326,Z7773,Z3326,Z3326⟩⟩,⟨⟨(R Z957 u17 17),Z4448,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1843 u52 52),(R (R Z6409 u34 34) u98 98),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R (R Z7322 u34 34) u75 75) u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3555⟩⟩,⟨⟨⟨Z184,Z3858,Z184,Z184⟩,⟨(R u32 Z1215 32),Z4732,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z6745,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2991,Z7542,Z2991,Z2991⟩⟩,⟨⟨Z380,Z4078,Z380,Z380⟩,⟨(R u32 Z1425 32),Z5560,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),(R Z6923 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3180 u54 54),(R Z7683 u85 85),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z4274,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u96 Z1604 96),Z6115,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),Z7098,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3388,Z7828,Z3388,Z3388⟩⟩,⟨⟨Z1017,Z4506,Z1017,Z1017⟩,⟨Z1899,(R (R Z6452 u85 85) u89 89),Z1899,Z1899⟩,⟨(R u118 Z2770 118),(R (R Z7342 u75 75) u85 85),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3619⟩⟩,⟨⟨⟨Z249,Z3876,Z249,Z249⟩,⟨Z1255,Z4840,Z1255,Z1255⟩,⟨(R (R Z2109 u33 33) u57 57),Z6797,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3029,(R Z7579 u89 89),Z3029,Z3029⟩⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1466,Z5671,Z1466,Z1466⟩,⟨Z2295,(R (R (R Z6972 u34 34) u85 85) u98 98),Z2295,Z2295⟩,⟨Z3235,(R Z7708 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z777,Z4334,Z777,Z777⟩,⟨(R u96 Z1645 96),Z6154,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R Z7125 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3452⟩,⟨⟨Z1044,Z4568,Z1044,Z1044⟩,⟨(R u118 Z1958 118),(R (R (R Z6494 u34 34) u89 89) u98 98),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7363 u75 75),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,Z4650,Z1148,Z1148⟩,⟨Z2010,Z6570,Z2010,Z2010⟩,⟨(R u118 Z2870 118),(R (R Z7501 u85 85) u89 89),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R Z296 u69 69),Z3998,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u74 Z1353 74),Z5065,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2199,(R Z6837 u89 89),Z2199,Z2199⟩,⟨(R u116 Z3093 116),Z7627,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z531,Z4186,Z531,Z531⟩,⟨(R u32 Z1534 32),Z5871,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,Z7013,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7747 u34 34) u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u50 Z903 50),Z4406,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6357 u89 89),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z7172,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1194,Z4698,Z1194,Z1194⟩,⟨Z2028,(R Z6720 u89 89),Z2028,Z2028⟩,⟨Z2959,(R (R Z7524 u34 34) u98 98),Z2959,Z2959⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4046,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5362,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2236,Z6881,Z2236,Z2236⟩,⟨Z3139,(R (R (R Z7649 u34 34) u85 85) u98 98),Z3139,Z3139⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4232,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u32 Z1575 32),(R Z6058 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),(R Z7067 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,Z7781,Z3333,Z3333⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4466,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u116 Z1852 116),Z6414,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2674 116),(R Z7328 u75 75),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3561⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3862,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1221 32),Z4737,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),(R (R Z6768 u75 75) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2997 u114 114),Z7562,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z386,Z4090,Z386,Z386⟩,⟨(R u32 Z1432 32),Z5577,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),(R Z6947 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u118 Z3189 118),(R (R (R Z7689 u34 34) u89 89) u98 98),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u74 Z715 74),Z4286,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1608 96),(R Z6122 u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2406 48),Z7104,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3395⟩,⟨⟨(R u116 Z1022 116),Z4518,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1920 u69 69),(R (R (R Z6456 u34 34) u85 85) u98 98),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u118 Z2780 118),(R (R Z7346 u75 75) u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3645⟩⟩,⟨⟨⟨Z260,Z3880,Z260,Z260⟩,⟨(R (R Z1278 u17 17) u57 57),Z4900,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R Z2134 u73 73),(R (R Z6808 u34 34) u98 98),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3038,(R Z7587 u89 89),Z3038,Z3038⟩⟩,⟨⟨(R u74 Z502 74),Z4146,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1484,Z5697,Z1484,Z1484⟩,⟨Z2312,(R (R (R Z6982 u34 34) u89 89) u98 98),Z2312,Z2312⟩,⟨Z3250,(R Z7716 u89 89),Z3250,Z3250⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4346,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1649 96),Z6162,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2453,(R (R Z7130 u34 34) u98 98),Z2453,Z2453⟩,Z3460⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z4586,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u118 Z1970 118),(R Z6520 u89 89),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2821,(R Z7375 u75 75),Z2821,Z2821⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3699,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1101,Z4610,Z1101,Z1101⟩,⟨Z1989,(R (R Z6534 u34 34) u98 98),Z1989,Z1989⟩,⟨(R Z2835 u115 115),(R Z7394 u75 75),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨Z1311,Z4929,Z1311,Z1311⟩,⟨Z2165,Z6815,Z2165,Z2165⟩,⟨(R Z3050 u115 115),(R (R Z7594 u34 34) u98 98),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4160,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u77 Z1508 77),Z5785,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2327,(R (R Z6993 u34 34) u98 98),Z2327,Z2327⟩,⟨Z3255,(R Z7732 u89 89),Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4370,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1654 96),(R (R (R Z6254 u34 34) u75 75) u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),Z7138,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1160,Z4670,Z1160,Z1160⟩,⟨Z2017,Z6588,Z2017,Z2017⟩,⟨(R u116 Z2885 116),(R Z7510 u85 85),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z310,Z4018,Z310,Z310⟩,⟨Z1369,Z5114,Z1369,Z1369⟩,⟨Z2206,(R (R Z6844 u34 34) u98 98),Z2206,Z2206⟩,⟨Z3109,(R (R (R (R Z7633 u34 34) u85 85) u89 89) u98 98),Z3109,Z3109⟩⟩,⟨⟨(R Z588 u10 10),Z4198,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1549 96),(R Z5987 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2348,Z7036,Z2348,Z2348⟩,⟨Z3317,(R (R Z7763 u34 34) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R Z932 u114 114),Z4426,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6364 u34 34) u98 98),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2515 113),(R Z7311 u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3522⟩⟩,⟨⟨⟨Z159,Z3831,Z159,Z159⟩,⟨(R Z1200 u85 85),Z4716,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2038 48),Z6735,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u50 Z2964 50),Z7531,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z354,Z4058,Z354,Z354⟩,⟨(R (R Z1412 u75 75) u89 89),Z5463,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R Z2241 u75 75),Z6893,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3151,(R Z7656 u85 85),Z3151,Z3151⟩⟩,⟨⟨Z671,Z4250,Z671,Z671⟩,⟨(R u32 Z1580 32),Z6066,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),Z7087,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3343,Z7799,Z3343,Z3343⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4484,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1871,Z6436,Z1871,Z1871⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R (R (R Z7333 u34 34) u75 75) u85 85) u98 98),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3869,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1238 96),Z4749,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),(R Z6776 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3009,(R (R (R Z7568 u34 34) u85 85) u98 98),Z3009,Z3009⟩⟩,⟨⟨Z400,Z4106,Z400,Z400⟩,⟨(R u96 Z1450 96),Z5582,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),Z6957,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u118 Z3202 118),(R (R (R Z7696 u34 34) u89 89) u98 98),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z747 u13 13),Z4302,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u32 Z1634 32),(R (R Z6130 u34 34) u98 98),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2411 48),(R Z7111 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3432⟩,⟨⟨(R u116 Z1028 116),Z4542,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1933,(R Z6466 u85 85),Z1933,Z1933⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R (R Z7354 u34 34) u75 75) u98 98),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3706,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u118 Z1134 118),Z4626,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1996,(R (R Z6542 u34 34) u98 98),Z1996,Z1996⟩,⟨Z2840,(R Z7490 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z286,Z3980,Z286,Z286⟩,⟨(R Z1330 u10 10),Z5055,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2172 74),(R (R (R Z6819 u34 34) u85 85) u98 98),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3075,Z7598,Z3075,Z3075⟩⟩,⟨⟨Z513,Z4170,Z513,Z513⟩,⟨(R u32 Z1521 32),Z5849,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u77 Z2331 77),(R (R Z6999 u34 34) u98 98),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3260,(R (R Z7738 u34 34) u98 98),Z3260,Z3260⟩⟩,⟨⟨Z895,Z4386,Z895,Z895⟩,⟨(R u96 Z1658 96),(R Z6262 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),Z7150,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1172,Z4680,Z1172,Z1172⟩,⟨Z2021,Z6640,Z2021,Z2021⟩,⟨(R u113 Z2930 113),(R Z7514 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z323,Z4028,Z323,Z323⟩,⟨Z1376,Z5163,Z1376,Z1376⟩,⟨Z2217,Z6848,Z2217,Z2217⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7640 u85 85) u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z606 74),Z4212,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1559 96),Z6020,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),(R (R Z7057 u75 75) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3322,(R (R Z7767 u34 34) u98 98),Z3322,Z3322⟩⟩,⟨⟨Z941,Z4440,Z941,Z941⟩,⟨Z1825,(R Z6404 u85 85),Z1825,Z1825⟩,⟨(R u113 Z2519 113),(R Z7319 u75 75),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3531⟩⟩,⟨⟨⟨Z178,Z3855,Z178,Z178⟩,⟨(R u32 Z1209 32),Z4724,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z6739,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2984,Z7537,Z2984,Z2984⟩⟩,⟨⟨Z377,Z4068,Z377,Z377⟩,⟨(R u32 Z1419 32),Z5528,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),(R Z6918 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3157,(R Z7665 u85 85),Z3157,Z3157⟩⟩,⟨⟨(R Z697 u10 10),Z4262,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1601 96),Z6092,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R Z7095 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3378,Z7813,Z3378,Z3378⟩⟩,⟨⟨Z1010,Z4494,Z1010,Z1010⟩,⟨(R (R Z1894 u33 33) u53 53),Z6448,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2718 113),(R (R Z7339 u75 75) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3873,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1245 96),Z4762,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,(R Z6794 u85 85),Z2084,Z2084⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7575 u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z405,Z4122,Z405,Z405⟩,⟨(R u96 Z1457 96),Z5649,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),Z6962,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3223,(R Z7702 u89 89),Z3223,Z3223⟩⟩,⟨⟨(R u77 Z765 77),Z4318,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1642 32),Z6138,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),(R Z7119 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3437⟩,⟨⟨(R u116 Z1034 116),Z4558,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z6484 u85 85),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2797,(R (R (R Z7360 u34 34) u75 75) u98 98),Z2797,Z2797⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨(R u118 Z1140 118),Z4642,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2006,(R (R Z6561 u34 34) u98 98),Z2006,Z2006⟩,⟨(R (R Z2866 u52 52) u54 54),Z7497,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z293,Z3990,Z293,Z293⟩,⟨(R u74 Z1350 74),Z5059,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2189,(R (R (R Z6829 u34 34) u89 89) u98 98),Z2189,Z2189⟩,⟨(R u116 Z3086 116),Z7608,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z524,Z4178,Z524,Z524⟩,⟨(R u32 Z1531 32),Z5865,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2335,Z7006,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7744 u34 34) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z900,Z4398,Z900,Z900⟩,⟨Z1765,(R Z6287 u75 75),Z1765,Z1765⟩,⟨(R u112 Z2479 112),Z7167,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1191,Z4692,Z1191,Z1191⟩,⟨Z2025,Z6713,Z2025,Z2025⟩,⟨Z2946,(R Z7521 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z336,Z4038,Z336,Z336⟩,⟨Z1385,Z5227,Z1385,Z1385⟩,⟨Z2227,Z6866,Z2227,Z2227⟩,⟨Z3134,(R (R (R Z7644 u34 34) u85 85) u98 98),Z3134,Z3134⟩⟩,⟨⟨(R u77 Z648 77),Z4226,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1572,(R Z6039 u75 75),Z1572,Z1572⟩,⟨(R u48 Z2362 48),(R Z7061 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3327,Z7774,Z3327,Z3327⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4454,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z6411 u34 34) u98 98),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u116 Z2671 116),(R Z7323 u75 75),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3557⟩⟩,⟨⟨⟨Z185,Z3859,Z185,Z185⟩,⟨(R u32 Z1216 32),Z4734,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),(R Z6765 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2993 u114 114),Z7544,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z382,Z4080,Z382,Z382⟩,⟨(R u32 Z1426 32),Z5563,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),(R Z6924 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3181,(R Z7685 u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u77 Z705 77),Z4278,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1605 96),Z6116,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2403 48),Z7099,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3392,Z7832,Z3392,Z3392⟩⟩,⟨⟨Z1018,Z4510,Z1018,Z1018⟩,⟨Z1900,(R (R (R Z6453 u34 34) u85 85) u98 98),Z1900,Z1900⟩,⟨(R u118 Z2774 118),(R (R (R (R Z7343 u34 34) u75 75) u89 89) u98 98),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3620⟩⟩,⟨⟨⟨Z250,Z3877,Z250,Z250⟩,⟨Z1257,Z4843,Z1257,Z1257⟩,⟨Z2110,Z6798,Z2110,Z2110⟩,⟨Z3031,(R Z7584 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R u74 Z497 74),Z4134,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1475,Z5679,Z1475,Z1475⟩,⟨Z2300,(R Z6974 u85 85),Z2300,Z2300⟩,⟨Z3236,(R Z7710 u89 89),Z3236,Z3236⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4338,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),Z6156,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),(R Z7126 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3454⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4574,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1959,(R (R (R Z6496 u34 34) u89 89) u98 98),Z1959,Z1959⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7366 u75 75),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1149,Z4654,Z1149,Z1149⟩,⟨Z2013,Z6572,Z2013,Z2013⟩,⟨(R u116 Z2872 116),(R (R (R Z7502 u34 34) u85 85) u98 98),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R Z298 u69 69),Z4002,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1355 u89 89),Z5067,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2200,(R Z6838 u89 89),Z2200,Z2200⟩,⟨(R u116 Z3098 116),Z7628,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z533,Z4188,Z533,Z533⟩,⟨(R u32 Z1535 32),Z5872,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u77 Z2339 77),Z7014,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7750 u34 34) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z904 u17 17),Z4410,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6359 u89 89),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z7307 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3515⟩⟩,⟨⟨⟨Z113,Z3827,Z113,Z113⟩,⟨(R Z1195 u85 85),Z4702,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2029,(R (R Z6721 u34 34) u98 98),Z2029,Z2029⟩,⟨(R u50 Z2960 50),(R (R Z7527 u34 34) u98 98),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4050,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1408 u89 89),Z5414,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2237 u75 75),Z6883,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3141,(R (R (R Z7650 u34 34) u85 85) u98 98),Z3141,Z3141⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4234,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u32 Z1576 32),(R Z6059 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),Z7082,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,Z7792,Z3335,Z3335⟩⟩,⟨⟨Z967,Z4470,Z967,Z967⟩,⟨(R u116 Z1854 116),Z6418,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7329 u75 75),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3566⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3863,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1229 96),Z4738,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),(R (R (R Z6769 u34 34) u75 75) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2998 u114 114),Z7563,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z389,Z4094,Z389,Z389⟩,⟨(R u96 Z1440 96),Z5578,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),(R Z6948 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3190,(R (R (R Z7690 u34 34) u89 89) u98 98),Z3190,Z3190⟩⟩,⟨⟨(R u74 Z716 74),Z4290,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1624,(R Z6124 u85 85),Z1624,Z1624⟩,⟨(R u48 Z2407 48),Z7105,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3397⟩,⟨⟨Z1023,Z4522,Z1023,Z1023⟩,⟨(R Z1922 u69 69),(R Z6458 u85 85),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R Z7349 u75 75) u89 89),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3647⟩⟩,⟨⟨⟨Z261,Z3881,Z261,Z261⟩,⟨(R (R Z1279 u17 17) u57 57),Z4903,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R Z2135 u73 73),Z6809,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3044,(R (R Z7588 u34 34) u98 98),Z3044,Z3044⟩⟩,⟨⟨(R u74 Z503 74),Z4150,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1488,Z5704,Z1488,Z1488⟩,⟨(R Z2317 u13 13),(R Z6984 u89 89),(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3251,(R Z7717 u89 89),Z3251,Z3251⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4348,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1650 96),(R Z6242 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2456 48),(R (R Z7133 u34 34) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3462⟩,⟨⟨Z1095,Z4594,Z1095,Z1095⟩,⟨(R Z1972 u98 98),(R Z6524 u89 89),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2822,(R Z7379 u75 75),Z2822,Z2822⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3701,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1103,Z4614,Z1103,Z1103⟩,⟨Z1990,(R (R Z6536 u34 34) u98 98),Z1990,Z1990⟩,⟨(R Z2836 u115 115),(R Z7395 u75 75),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z268,Z3886,Z268,Z268⟩,⟨Z1312,Z4971,Z1312,Z1312⟩,⟨(R u74 Z2166 74),Z6816,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3051 u115 115),(R (R Z7595 u34 34) u98 98),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4162,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5800,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u77 Z2328 77),(R (R Z6994 u34 34) u98 98),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3256,(R (R Z7733 u34 34) u98 98),Z3256,Z3256⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4374,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1655 96),(R Z6257 u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),Z7141,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3761,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1161,Z4674,Z1161,Z1161⟩,⟨Z2018,Z6597,Z2018,Z2018⟩,⟨(R u113 Z2921 113),(R Z7511 u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z320,Z4020,Z320,Z320⟩,⟨Z1371,Z5132,Z1371,Z1371⟩,⟨Z2207,(R (R Z6845 u34 34) u98 98),Z2207,Z2207⟩,⟨Z3115,(R (R Z7635 u85 85) u89 89),Z3115,Z3115⟩⟩,⟨⟨Z590,Z4202,Z590,Z590⟩,⟨(R u96 Z1556 96),Z5997,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),(R Z7054 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3319,(R (R Z7764 u34 34) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R Z933 u114 114),Z4430,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6365,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2516 113),(R Z7312 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3524⟩⟩,⟨⟨⟨Z160,Z3832,Z160,Z160⟩,⟨Z1201,Z4718,Z1201,Z1201⟩,⟨(R u48 Z2039 48),(R Z6736 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2965,Z7532,Z2965,Z2965⟩⟩,⟨⟨Z365,Z4062,Z365,Z365⟩,⟨Z1413,Z5520,Z1413,Z1413⟩,⟨Z2242,Z6897,Z2242,Z2242⟩,⟨Z3152,(R Z7658 u85 85),Z3152,Z3152⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4254,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R u32 Z1582 32),Z6074,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),Z7091,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3352,Z7800,Z3352,Z3352⟩⟩,⟨⟨Z989,Z4486,Z989,Z989⟩,⟨Z1873,Z6440,Z1873,Z1873⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7334 u75 75) u85 85),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3870,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1241 96),Z4751,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),(R Z6777 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3018,(R Z7569 u85 85),Z3018,Z3018⟩⟩,⟨⟨Z401,Z4110,Z401,Z401⟩,⟨(R u96 Z1451 96),Z5585,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),Z6958,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3207,(R Z7697 u89 89),Z3207,Z3207⟩⟩,⟨⟨(R Z748 u13 13),Z4306,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u32 Z1636 32),(R (R Z6132 u34 34) u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),(R Z7114 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3433⟩,⟨⟨Z1029,Z4550,Z1029,Z1029⟩,⟨(R (R Z1945 u34 34) u54 54),(R Z6468 u85 85),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨Z2787,(R (R (R Z7355 u34 34) u75 75) u98 98),Z2787,Z2787⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u118 Z1137 118),Z4628,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2001,(R (R Z6556 u34 34) u98 98),Z2001,Z2001⟩,⟨(R (R Z2861 u52 52) u54 54),(R (R Z7491 u34 34) u98 98),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨Z287,Z3982,Z287,Z287⟩,⟨(R Z1333 u10 10),Z5056,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2178 74),(R Z6820 u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3077 u52 52),Z7601,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z518,Z4172,Z518,Z518⟩,⟨(R u32 Z1522 32),Z5852,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,(R (R Z7000 u34 34) u98 98),Z2332,Z2332⟩,⟨Z3261,(R (R Z7739 u34 34) u98 98),Z3261,Z3261⟩⟩,⟨⟨(R u50 Z896 50),Z4390,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6268 u75 75),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2476 112),Z7154,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3820,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1180,Z4682,Z1180,Z1180⟩,⟨Z2022,Z6703,Z2022,Z2022⟩,⟨(R u113 Z2933 113),(R Z7515 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z326,Z4030,Z326,Z326⟩,⟨Z1377,Z5176,Z1377,Z1377⟩,⟨Z2218,Z6855,Z2218,Z2218⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7641 u85 85) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z607 74),Z4214,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1560 96),Z6029,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z7058 u34 34) u75 75) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3323,(R (R Z7768 u34 34) u98 98),Z3323,Z3323⟩⟩,⟨⟨Z942,Z4442,Z942,Z942⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z6406 u89 89),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u113 Z2520 113),(R (R Z7320 u75 75) u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3540⟩⟩,⟨⟨⟨Z179,Z3856,Z179,Z179⟩,⟨(R u32 Z1210 32),Z4726,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),Z6740,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2985,Z7538,Z2985,Z2985⟩⟩,⟨⟨Z378,Z4070,Z378,Z378⟩,⟨(R u32 Z1420 32),Z5529,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),(R (R Z6920 u75 75) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R Z7669 u85 85),Z3158,Z3158⟩⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z4266,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨(R u96 Z1602 96),Z6094,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2399,(R Z7096 u89 89),Z2399,Z2399⟩,⟨Z3384,Z7815,Z3384,Z3384⟩⟩,⟨⟨(R Z1014 u52 52),Z4498,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6450 u85 85) u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2719 113),(R (R Z7340 u75 75) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3874,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1247 96),Z4802,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6795 u89 89),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7576 u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u1 Z420 1),Z4124,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1458 96),Z5652,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),Z6963,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3233,(R Z7703 u89 89),Z3233,Z3233⟩⟩,⟨⟨(R u77 Z766 77),Z4322,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1643 96),Z6140,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),(R Z7120 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3439⟩,⟨⟨(R u116 Z1035 116),Z4562,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u118 Z1953 118),(R Z6488 u85 85),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2807,(R (R (R Z7361 u34 34) u75 75) u98 98),Z2807,Z2807⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u118 Z1141 118),Z4644,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2007,(R (R Z6564 u34 34) u98 98),Z2007,Z2007⟩,⟨(R u118 (R u116 Z2867 116) 118),Z7499,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨(R Z294 u69 69),Z3992,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1351,Z5061,Z1351,Z1351⟩,⟨Z2191,(R Z6830 u89 89),Z2191,Z2191⟩,⟨(R u116 Z3087 116),Z7614,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z525,Z4182,Z525,Z525⟩,⟨(R u32 Z1532 32),Z5867,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u77 Z2336 77),Z7007,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7745 u34 34) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u50 Z901 50),Z4400,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1770,(R Z6288 u75 75),Z1770,Z1770⟩,⟨(R u112 Z2480 112),Z7168,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3824,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1192,Z4694,Z1192,Z1192⟩,⟨Z2026,(R Z6715 u75 75),Z2026,Z2026⟩,⟨(R u50 Z2957 50),(R (R Z7522 u34 34) u98 98),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z346,Z4042,Z346,Z346⟩,⟨Z1395,Z5309,Z1395,Z1395⟩,⟨Z2229,Z6878,Z2229,Z2229⟩,⟨Z3135,(R (R (R Z7645 u34 34) u85 85) u98 98),Z3135,Z3135⟩⟩,⟨⟨(R u77 Z654 77),Z4228,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1573 32),Z6050,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),(R Z7064 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3328,Z7775,Z3328,Z3328⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4458,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u116 Z1850 116),(R (R Z6412 u34 34) u98 98),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2672 116),(R Z7324 u75 75),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3559⟩⟩,⟨⟨⟨Z186,Z3860,Z186,Z186⟩,⟨(R u32 Z1218 32),Z4735,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R Z6766 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2994 u114 114),Z7545,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z383,Z4082,Z383,Z383⟩,⟨(R u32 Z1430 32),Z5564,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),(R Z6928 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3182 u54 54),(R Z7686 u85 85),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u77 Z706 77),Z4282,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1606 96),Z6118,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),Z7100,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3393,Z7849,Z3393,Z3393⟩⟩,⟨⟨(R u116 Z1019 116),Z4512,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1911,(R (R (R Z6454 u34 34) u85 85) u98 98),Z1911,Z1911⟩,⟨(R u118 Z2775 118),(R (R Z7344 u75 75) u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3642⟩⟩,⟨⟨⟨Z256,Z3878,Z256,Z256⟩,⟨Z1266,Z4848,Z1266,Z1266⟩,⟨(R Z2131 u73 73),Z6802,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3032,(R Z7585 u89 89),Z3032,Z3032⟩⟩,⟨⟨(R u74 Z498 74),Z4138,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1477,Z5689,Z1477,Z1477⟩,⟨Z2303,(R Z6980 u85 85),Z2303,Z2303⟩,⟨Z3248,(R Z7714 u89 89),Z3248,Z3248⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4340,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1647 96),Z6159,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),(R (R Z7128 u34 34) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3455⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z4578,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u118 Z1960 118),(R Z6498 u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7368 u75 75),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3756,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1151,Z4658,Z1151,Z1151⟩,⟨Z2014,Z6573,Z2014,Z2014⟩,⟨(R u116 Z2873 116),(R Z7503 u85 85),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z300,Z4006,Z300,Z300⟩,⟨Z1360,Z5069,Z1360,Z1360⟩,⟨Z2203,(R (R Z6839 u34 34) u98 98),Z2203,Z2203⟩,⟨Z3101,Z7629,Z3101,Z3101⟩⟩,⟨⟨Z536,Z4190,Z536,Z536⟩,⟨(R u96 Z1546 96),Z5954,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u77 Z2340 77),Z7015,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7751 u34 34) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z920,Z4414,Z920,Z920⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z6361 u34 34) u98 98),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R (R Z7308 u75 75) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨(R Z1196 u85 85),Z4706,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2030,Z6722,Z2030,Z2030⟩,⟨(R u50 Z2961 50),(R (R Z7528 u34 34) u98 98),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R Z350 u69 69),Z4052,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5416,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2238 u75 75),Z6887,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3145,(R (R (R Z7651 u34 34) u85 85) u98 98),Z3145,Z3145⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4238,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1577 32),(R (R Z6061 u34 34) u98 98),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),(R Z7083 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3337,Z7793,Z3337,Z3337⟩⟩,⟨⟨(R Z984 u115 115),Z4474,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u116 Z1863 116),Z6424,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7330 u75 75),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3572⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3864,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1232 96),Z4740,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),(R Z6770 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2999,Z7564,Z2999,Z2999⟩⟩,⟨⟨Z391,Z4098,Z391,Z391⟩,⟨(R u96 Z1444 96),Z5579,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),(R (R Z6949 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3191,(R (R (R Z7693 u34 34) u89 89) u98 98),Z3191,Z3191⟩⟩,⟨⟨Z724,Z4292,Z724,Z724⟩,⟨(R u32 Z1627 32),(R Z6126 u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2408 48),(R (R Z7107 u85 85) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3424⟩,⟨⟨(R u116 Z1024 116),Z4526,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1923 u69 69),(R Z6459 u85 85),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z7350 u75 75) u89 89),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3649⟩⟩,⟨⟨⟨Z262,Z3882,Z262,Z262⟩,⟨(R (R Z1280 u17 17) u57 57),Z4904,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2136,Z6810,Z2136,Z2136⟩,⟨(R Z3046 u115 115),(R (R Z7589 u34 34) u98 98),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u74 Z504 74),Z4152,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1489 u13 13),Z5706,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R Z2318 u13 13),(R Z6990 u89 89),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3252,(R Z7728 u89 89),Z3252,Z3252⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4354,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),(R Z6244 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2464 48),(R (R Z7134 u34 34) u98 98),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3463⟩,⟨⟨Z1096,Z4598,Z1096,Z1096⟩,⟨Z1977,(R Z6525 u89 89),Z1977,Z1977⟩,⟨Z2823,(R Z7381 u75 75),Z2823,Z2823⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38069 ok38069)
