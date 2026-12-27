import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s21642 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7822131139562495524888) (lf 548869) (lf 548869)) (node (lf 9002857885867424759972) (lf 801730902282879012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038163) (lf 111063828348966) (lf 14967038163) (lf 14967038163)) (lf 3277079)) (node (node (lf 1237139) (lf 9150422815860589019164) (lf 1237139) (lf 1237139)) (node (lf 8389107741) (lf 141301337997394) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 1062964973934575698) (lf 16980353181) (lf 16980353181)) (lf 3342667)) (node (node (lf 6375596047) (lf 9372080983420424912926) (lf 6375596047) (lf 6375596047)) (node (lf 1761487) (lf 7748308128972945932302) (lf 1761487) (lf 1761487)) (lf 138554371571884) (lf 3277179)) (node (node (lf 7315365933) (lf 9150566947541339553850) (lf 7315365933) (lf 7315365933)) (node (lf 14966972559) (lf 882803393566228502) (lf 14966972559) (lf 14966972559)) (lf 139654890217690) (lf 837769590745808950))) (node (node (node (lf 110512261177481) (lf 7895990173451506008088) (lf 110512261177481) (lf 110512261177481)) (node (lf 101167352135830) (lf 141300800765990) (lf 101167352135830) (lf 101167352135830)) (node (lf 16711885015) (lf 1098993765584617510) (lf 16711885015) (lf 16711885015)) (lf 3473693)) (node (node (lf 98966516727954) (lf 7379454321087469649950) (lf 98966516727954) (lf 98966516727954)) (node (lf 8523341879) (lf 141304022384750) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 137452107808886) (lf 14967038111) (lf 14967038111)) (lf 3539285)) (node (node (lf 270365) (lf 9372026947921477763116) (lf 270365) (lf 270365)) (node (lf 1486237360156401730) (lf 78072305205262) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 111225898279994892218925104) (lf 783705504496336912)) (node (node (lf 7449600047) (lf 9372026971011221946454) (lf 7449600047) (lf 7449600047)) (node (lf 14027432137) (lf 909809596020375574) (lf 14027432137) (lf 14027432137)) (lf 9445872513899808129212) (lf 1080973869248479299))) (node (node (node (lf 13758603409) (lf 8855401009271242670104) (lf 13758603409) (lf 13758603409)) (node (lf 12416639129) (lf 97863917256737) (lf 12416639129) (lf 12416639129)) (node (lf 6107586635) (lf 107764085866546) (lf 6107586635) (lf 6107586635)) (lf 3309867)) (node (node (lf 118207768879251) (lf 8043591150937750011934) (lf 118207768879251) (lf 118207768879251)) (node (lf 499761) (lf 7748371176069194350600) (lf 499761) (lf 499761)) (node (lf 1810593) (lf 1062964968028962898) (lf 1810593) (lf 1810593)) (lf 3309923)) (node (node (lf 11544101029) (lf 9371873826633658515502) (lf 11544101029) (lf 11544101029)) (node (lf 12249124504285802504266) (lf 1126007668512604174) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 139104664330421) (lf 927828389891956766)) (node (node (lf 11879702697) (lf 88519813742600) (lf 11879702697) (lf 11879702697)) (node (lf 119860996235410) (lf 7748434241857140441124) (lf 119860996235410) (lf 119860996235410)) (lf 1056881) (lf 1135043453861691459))) (node (node (node (lf 87420906365067) (lf 9371657643955939688476) (lf 87420906365067) (lf 87420906365067)) (node (lf 138001394393267) (lf 17248583790) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869909) (lf 97863917699122) (lf 6241869909) (lf 6241869909)) (lf 3408193)) (node (node (lf 3959676957) (lf 8043681222930297585694) (lf 3959676957) (lf 3959676957)) (node (lf 2105529) (lf 107761267179528) (lf 2105529) (lf 2105529)) (lf 1941613) (lf 3457393)) (node (node (lf 101716168319113) (lf 9371864823832450269238) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898132676) (lf 1125977980356378638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 66528440295481) (lf 1080958476085649452)) (node (node (lf 100067639189650) (lf 1157562552718147598) (lf 100067639189650) (lf 100067639189650)) (node (lf 134705007206597) (lf 9224281854147646013476) (lf 134705007206597) (lf 134705007206597)) (lf 3449251) (lf 9372026932528314974224)))) (node (node (node (node (lf 2483101701) (lf 9150296712871999160344) (lf 2483101701) (lf 2483101701)) (node (lf 65424767508503) (lf 141300398850084) (lf 65424767508503) (lf 65424767508503)) (node (lf 999917878962176150) (lf 13154238502) (lf 999917878962176150) (lf 999917878962176150)) (lf 3408153)) (node (node (lf 14161207443) (lf 9371864809538799108124) (lf 14161207443) (lf 14161207443)) (node (lf 16980091067) (lf 17247879272) (lf 16980091067) (lf 16980091067)) (node (lf 6376087583) (lf 1126015368717877330) (lf 6376087583) (lf 6376087583)) (lf 3539277)) (node (node (lf 52231030431767) (lf 7379535391378320605224) (lf 52231030431767) (lf 52231030431767)) (node (lf 1477229061658451976) (lf 738668406764765198) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 62129856700463) (lf 3391869)) (node (node (lf 15906250925) (lf 9372080998813587701818) (lf 15906250925) (lf 15906250925)) (node (lf 5436465225) (lf 8707664925995200561174) (lf 5436465225) (lf 5436465225)) (lf 139654822838458) (lf 1080963973643788342))) (node (node (node (lf 109962438246537) (lf 6863008534118911098904) (lf 109962438246537) (lf 109962438246537)) (node (lf 3825655861) (lf 141303082745894) (lf 3825655861) (lf 3825655861)) (node (lf 14564368537) (lf 7919697958) (lf 14564368537) (lf 14564368537)) (lf 3326245)) (node (node (lf 116560313417880) (lf 9150341752166807830558) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819325111) (lf 882783601417109512) (lf 12819325111) (lf 12819325111)) (node (lf 761937) (lf 9002956974950468698186) (lf 761937) (lf 761937)) (lf 3318163)) (node (node (lf 1319069) (lf 7896026214343152943150) (lf 1319069) (lf 1319069)) (node (lf 120410282221707) (lf 7453286324582622838798) (lf 120410282221707) (lf 120410282221707)) (lf 1153054011597390000) (lf 1080943082922860560)) (node (node (lf 12752126127) (lf 9372063014101892137072) (lf 12752126127) (lf 12752126127)) (node (lf 16174948497) (lf 9002956946363166375958) (lf 16174948497) (lf 16174948497)) (lf 69826975227999) (lf 1135019264605519939))) (node (node (node (lf 112160656195722) (lf 6198817663272125448220) (lf 112160656195722) (lf 112160656195722)) (node (lf 16711622837) (lf 1157562555134066738) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139091) (lf 8707773027779420438578) (lf 138003542139091) (lf 138003542139091)) (lf 3506477)) (node (node (lf 963857191877664914) (lf 9371765731446508404766) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 96718788214909369626001440) (lf 107761266638856) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105553) (lf 1062964968163213394) (lf 2105553) (lf 2105553)) (lf 3342697)) (node (node (lf 1324087980348211239) (lf 9150666020136072118318) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027432139) (lf 909805197436993550) (lf 14027432139) (lf 14027432139)) (lf 138554908508340) (lf 1080950779504255006)) (node (node (lf 16174686381) (lf 738678859104550926) (lf 16174686381) (lf 16174686381)) (node (lf 1531287651155116117) (lf 801730901544681508) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 2105585) (lf 6862891436130552741904))) (node (node (node (lf 927837190414786698) (lf 9297933718055750565916) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 137451705696443) (lf 137452107866234) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241820749) (lf 9224434984231558283314) (lf 6241820749) (lf 6241820749)) (lf 3522881)) (node (node (lf 155035032076316) (lf 9371864810638310735902) (lf 155035032076316) (lf 155035032076316)) (node (lf 9445588753034933305504) (lf 7748542312855034740744) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68726792233005) (lf 3277173)) (node (node (lf 101166412497032) (lf 9371909859828724056118) (lf 101166412497032) (lf 101166412497032)) (node (lf 61028197556239) (lf 7453223278585886048278) (lf 61028197556239) (lf 61028197556239)) (lf 1153058410180837560) (lf 837765192699297838)) (node (node (lf 64324987412517) (lf 1157522970835828758) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 9224317882944665042980) (lf 1761367) (lf 1761367)) (lf 3547567) (lf 6862891440528599253016)))) (node (node (node (node (lf 22541129293829) (lf 6862945483724127797272) (lf 22541129293829) (lf 22541129293829)) (node (lf 65425170161703) (lf 90170758905892) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973385289) (lf 945866977925742630) (lf 5973385289) (lf 5973385289)) (lf 3522841)) (node (node (lf 14295441555) (lf 9298140883638609985564) (lf 14295441555) (lf 14295441555)) (node (lf 16980091053) (lf 141304022384744) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 129755526316140) (lf 6375989279) (lf 6375989279)) (lf 3490127)) (node (node (lf 122606218043535) (lf 9372026945722454507560) (lf 122606218043535) (lf 122606218043535)) (node (lf 14564270277) (lf 7748371179367729233934) (lf 14564270277) (lf 14564270277)) (lf 1648386740299874350) (lf 3539325)) (node (node (lf 15906349229) (lf 9371900864724097204300) (lf 15906349229) (lf 15906349229)) (node (lf 7583965261) (lf 107762206703638) (lf 7583965261) (lf 7583965261)) (lf 114852675792889672658419772) (lf 918836583665786938))) (node (node (node (lf 13624270987) (lf 9150404799263056248856) (lf 13624270987) (lf 13624270987)) (node (lf 3825639465) (lf 17247944742) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 7919747110) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 47832447000599) (lf 6715398556030482104350) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 9002650693891923230728) (lf 12819292335) (lf 12819292335)) (node (lf 1827037) (lf 111058057232458) (lf 1827037) (lf 1827037)) (lf 3473761)) (node (node (lf 24741763391493) (lf 7600896323561772761134) (lf 24741763391493) (lf 24741763391493)) (node (lf 113263389532298) (lf 801718806916775950) (lf 113263389532298) (lf 113263389532298)) (lf 66528305913909) (lf 711654507528044572)) (node (node (lf 12752117902) (lf 141303082745889) (lf 12752117902) (lf 12752117902)) (node (lf 1522263958689046594) (lf 107763145687076) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 115457138711701987074490430) (lf 1144030862041055299))) (node (node (node (lf 1171471) (lf 7379409283991684235292) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 115461875310674) (lf 1531963) (lf 1531963)) (node (lf 138003676356811) (lf 9224281861844227407922) (lf 138003676356811) (lf 138003676356811)) (lf 3309875)) (node (node (lf 10330573028833030774806) (lf 8043618172535514284062) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564833) (lf 1062924286098194440) (lf 1564833) (lf 1564833)) (node (lf 66528037642313) (lf 7919747176) (lf 66528037642313) (lf 66528037642313)) (lf 3211631)) (node (node (lf 1384489) (lf 9371765743541136310324) (lf 1384489) (lf 1384489)) (node (lf 130306960629963) (lf 945833994053369870) (lf 130306960629963) (lf 130306960629963)) (lf 66528440148023) (lf 819747495654899752)) (node (node (lf 1466419) (lf 801729253887852558) (lf 1466419) (lf 1466419)) (node (lf 134705007206611) (lf 107763146227748) (lf 134705007206611) (lf 134705007206611)) (lf 3252619) (lf 7600842263873569800208))) (node (node (node (lf 44531361898505) (lf 6863008536317934354460) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094124077) (lf 111061479833674) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 945866985576218698) (lf 6241755165) (lf 6241755165)) (lf 3424585)) (node (node (lf 1279072875734892573) (lf 8043735266125826129950) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 116561924391109) (lf 9002920909869565952008) (lf 116561924391109) (lf 116561924391109)) (lf 1639378441399271468) (lf 3342711)) (node (node (lf 163831125229612) (lf 9372080996614564446262) (lf 163831125229612) (lf 163831125229612)) (node (lf 12322920488879407095822) (lf 738672810179985430) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 69827377979451) (lf 954858784151855150)) (node (node (lf 12416622771) (lf 88520753266710) (lf 12416622771) (lf 12416622771)) (node (lf 52232641470487) (lf 1125990074984284196) (lf 52232641470487) (lf 52232641470487)) (lf 3244303) (lf 6346391613663047041048)))) (node (node (node (node (lf 40134926016521) (lf 6715398552731947221016) (lf 40134926016521) (lf 40134926016521)) (node (lf 93696104730989123407757334) (lf 13153648673) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 111058593857574) (lf 5973286937) (lf 5973286937)) (lf 3293467)) (node (node (lf 12147990681) (lf 6346436652957855711262) (lf 12147990681) (lf 12147990681)) (node (lf 4228341807) (lf 1126029660020228204) (lf 4228341807) (lf 4228341807)) (node (lf 17114587355) (lf 134153572876398) (lf 17114587355) (lf 17114587355)) (lf 3277139)) (node (node (lf 999903581619609742) (lf 9371765739143089799212) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 972891882211803272) (lf 801718802353274894) (lf 972891882211803272) (lf 972891882211803272)) (lf 62129722695761) (lf 3506559)) (node (node (lf 7449485359) (lf 9372081008709192351820) (lf 7449485359) (lf 7449485359)) (node (lf 7583965201) (lf 1126007669049475094) (lf 7583965201) (lf 7583965201)) (lf 139105067245805) (lf 1080966172667043898))) (node (node (node (lf 11611119755) (lf 7600959361861928157208) (lf 11611119755) (lf 11611119755)) (node (lf 8120639529) (lf 1157540564901183538) (lf 8120639529) (lf 8120639529)) (node (lf 8255152219) (lf 107764085751858) (lf 8255152219) (lf 8255152219)) (lf 3162411)) (node (node (lf 1252047979033067543) (lf 7895990176750040891422) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 17114325167) (lf 675614718815289352) (lf 17114325167) (lf 17114325167)) (node (lf 1826977) (lf 1098989367538335818) (lf 1826977) (lf 1826977)) (lf 3162467)) (node (node (lf 1315075283132653572) (lf 9371783754641110941742) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 59928820162635) (lf 107761669832718) (lf 59928820162635) (lf 59928820162635)) (lf 1675405039931916340) (lf 783713201077731358)) (node (node (lf 7583703085) (lf 107762945163272) (lf 7583703085) (lf 7583703085)) (node (lf 120410953375891) (lf 90167335764004) (lf 120410953375891) (lf 120410953375891)) (lf 2105473) (lf 1144034160575987779))) (node (node (node (lf 43433863667727) (lf 8043492070646436053020) (lf 43433863667727) (lf 43433863667727)) (node (lf 483379) (lf 129755526299681) (lf 483379) (lf 483379)) (node (lf 1126021967399051466) (lf 9002956961756329164850) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3359031)) (node (node (lf 12416393367) (lf 9371783745845017919518) (lf 12416393367) (lf 12416393367)) (node (lf 1548449) (lf 801715507442368520) (lf 1548449) (lf 1548449)) (lf 1621361844068098120) (lf 3342703)) (node (node (lf 57727112224777) (lf 9372080995515052818484) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432133) (lf 9224317870850037137422) (lf 14027432133) (lf 14027432133)) (lf 1684415537855774774) (lf 1116985074618228776)) (node (node (lf 168229171806259) (lf 88520216395790) (lf 168229171806259) (lf 168229171806259)) (node (lf 16443416787) (lf 7748542328248197529636) (lf 16443416787) (lf 16443416787)) (lf 3318163) (lf 9371765723749927010320))) (node (node (node (lf 9731956873) (lf 7527109337371195686940) (lf 9731956873) (lf 9731956873)) (node (lf 4094074909) (lf 1157562556744679498) (lf 4094074909) (lf 4094074909)) (node (lf 16980353243) (lf 1098989372907094090) (lf 16980353243) (lf 16980353243)) (lf 3195211)) (node (node (lf 2080563215) (lf 9150566932148176764958) (lf 2080563215) (lf 2080563215)) (node (lf 14228750533) (lf 74774173515784) (lf 14228750533) (lf 14228750533)) (lf 139104127393965) (lf 3539321)) (node (node (lf 19998916654) (lf 8043708259921224646714) (lf 19998916654) (lf 19998916654)) (node (lf 14027448463) (lf 945838390623125526) (lf 14027448463) (lf 14027448463)) (lf 1702429936633724986) (lf 1116988373153112110)) (node (node (lf 16443154611) (lf 141297311465494) (lf 16443154611) (lf 16443154611)) (node (lf 103367511432038939215151126) (lf 97863514603558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3457297) (lf 6862900447727854010392))))) (node (node (node (node (node (lf 17314627588) (lf 7895918115857467949080) (lf 17314627588) (lf 17314627588)) (node (lf 1499191) (lf 107763145670689) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 115461874925606) (lf 122609976631447) (lf 122609976631447)) (lf 3293463)) (node (node (lf 1466515) (lf 9297996768450533867548) (lf 1466515) (lf 1466515)) (node (lf 12685107381) (lf 1126015366369067090) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 115461875155026) (lf 1826911) (lf 1826911)) (lf 3391821)) (node (node (lf 6375858207) (lf 7600842277067709333544) (lf 6375858207) (lf 6375858207)) (node (lf 14362984648) (lf 675618016410648590) (lf 14362984648) (lf 14362984648)) (lf 1135039063399170220) (lf 3309947)) (node (node (lf 11068532865974057410596) (lf 9298140900131284402234) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 999913480378728590) (lf 7453286328980669349910) (lf 999913480378728590) (lf 999913480378728590)) (lf 139654890217658) (lf 900819985864613942))) (node (node (node (lf 110512261243017) (lf 8043564126041450856472) (lf 110512261243017) (lf 110512261243017)) (node (lf 104465954168982) (lf 115459526115366) (lf 104465954168982) (lf 104465954168982)) (node (lf 14564384921) (lf 115456640434214) (lf 14564384921) (lf 14564384921)) (lf 3490077)) (node (node (lf 116558702772370) (lf 7527028273677414498334) (lf 116558702772370) (lf 116558702772370)) (node (lf 4228243487) (lf 141304022384758) (lf 4228243487) (lf 4228243487)) (node (lf 17114587343) (lf 945866979402203210) (lf 17114587343) (lf 17114587343)) (lf 3359063)) (node (node (lf 270361) (lf 9372080991117006307372) (lf 270361) (lf 270361)) (node (lf 1486237360290619458) (lf 78073244729358) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 140753663525072) (lf 819734301515366416)) (node (node (lf 7449468943) (lf 9372081014206750490710) (lf 7449468943) (lf 7449468943)) (node (lf 16174948557) (lf 9224281846451064619030) (lf 16174948557) (lf 16174948557)) (lf 9445872510601273245884) (lf 1117002666804314179))) (node (node (node (lf 13758734481) (lf 9371909843336049639448) (lf 13758734481) (lf 13758734481)) (node (lf 16711622839) (lf 97867340300338) (lf 16711622839) (lf 16711622839)) (node (lf 8255135827) (lf 1126007670928523314) (lf 8255135827) (lf 8255135827)) (lf 3326251)) (node (node (lf 118209782161559) (lf 6863008537417445982238) (lf 118209782161559) (lf 118209782161559)) (node (lf 1056829) (lf 738665113061720072) (lf 1056829) (lf 1056829)) (node (lf 1777873) (lf 115456103743570) (lf 1777873) (lf 1777873)) (lf 3342691)) (node (node (lf 12080971941) (lf 8855401021365870575662) (lf 12080971941) (lf 12080971941)) (node (lf 1495254456089575501) (lf 7748542316153569624078) (lf 1495254456089575501) (lf 1495254456089575501)) (lf 138555110105300) (lf 954849988058832926)) (node (node (lf 11879702673) (lf 1157559253780561928) (lf 11879702673) (lf 11879702673)) (node (lf 119861130453138) (lf 801730900605157412) (lf 119861130453138) (lf 119861130453138)) (lf 2105599) (lf 1144050653250650179))) (node (node (node (lf 96217938927759) (lf 8043537106642709839900) (lf 96217938927759) (lf 96217938927759)) (node (lf 138001528610995) (lf 134153573245044) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241869901) (lf 97864454570034) (lf 6241869901) (lf 6241869901)) (lf 3440961)) (node (node (lf 6107160605) (lf 9150485867354883948574) (lf 6107160605) (lf 6107160605)) (node (lf 1450145) (lf 1062957273326649352) (lf 1450145) (lf 1450145)) (lf 68727060930637) (lf 3482023)) (node (node (lf 828759099802157192) (lf 9371900852629469298742) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1695823) (lf 738672804811276310) (lf 1695823) (lf 1695823)) (lf 113643749955258445950812216) (lf 1135001672419401772)) (node (node (lf 102266662445202) (lf 88520752676886) (lf 102266662445202) (lf 102266662445202)) (node (lf 14832804037) (lf 945846088681275428) (lf 14832804037) (lf 14832804037)) (lf 3482023) (lf 9372080975723843518480)))) (node (node (node (node (lf 142938927595525) (lf 9297870665461944008728) (lf 142938927595525) (lf 142938927595525)) (node (lf 30239992635415) (lf 90166933094433) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 134153572876326) (lf 1777753) (lf 1777753)) (lf 3424537)) (node (node (lf 14161436819) (lf 8043708243428550230044) (lf 14161436819) (lf 14161436819)) (node (lf 12685058221) (lf 141303619682408) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 13154238568) (lf 6376054863) (lf 6376054863)) (lf 3359055)) (node (node (lf 52231030431759) (lf 8043618178033072422952) (lf 52231030431759) (lf 52231030431759)) (node (lf 1477237857751474184) (lf 6567779558648170446862) (lf 1477237857751474184) (lf 1477237857751474184)) (lf 69826438094895) (lf 3416479)) (node (node (lf 12684992677) (lf 9371864833728054919240) (lf 12684992677) (lf 12684992677)) (node (lf 7583965263) (lf 801723204426416150) (lf 7583965263) (lf 7583965263)) (lf 2072701) (lf 1116992771199623222))) (node (node (node (lf 109962438312073) (lf 7600878297068635340824) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825655849) (lf 10805428262) (lf 3825655849) (lf 3825655849)) (node (lf 16711885001) (lf 137447141605414) (lf 16711885001) (lf 16711885001)) (lf 3162407)) (node (node (lf 1237015) (lf 6862963501421172195358) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 7453124191697502322696) (lf 12819325103) (lf 12819325103)) (node (lf 1056861) (lf 945866980341727306) (lf 1056861) (lf 1056861)) (lf 3375457)) (node (node (lf 1319065) (lf 8855256906177794457646) (lf 1319065) (lf 1319065)) (node (lf 120410416439435) (lf 7748434229762512535566) (lf 120410416439435) (lf 120410416439435)) (lf 2007157) (lf 1143993478645571600)) (node (node (lf 11812593806) (lf 9372081028500401651824) (lf 11812593806) (lf 11812593806)) (node (lf 8855378520966094717072) (lf 9224317875248083648534) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 69826975227967) (lf 1144026463994478659))) (node (node (node (lf 112161729937546) (lf 6346391615862070296604) (lf 112161729937546) (lf 112161729937546)) (node (lf 12416524441) (lf 111063829061706) (lf 12416524441) (lf 12416524441)) (node (lf 138003542139083) (lf 909824988646293554) (lf 138003542139083) (lf 138003542139083)) (lf 3195187)) (node (node (lf 963870386017198226) (lf 7379535385880762466334) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564861) (lf 909801896485896200) (lf 1564861) (lf 1564861)) (node (lf 1712289) (lf 9224435001823744327762) (lf 1712289) (lf 1712289)) (lf 3178861)) (node (node (lf 161631296618535) (lf 9298239972726016966702) (lf 161631296618535) (lf 161631296618535)) (node (lf 121509793849541) (lf 9002920913168100835342) (lf 121509793849541) (lf 121509793849541)) (lf 1135043461982617780) (lf 1116979577060089886)) (node (node (lf 11879653521) (lf 1157515273717448718) (lf 11879653521) (lf 11879653521)) (node (lf 119311307530437) (lf 9224173767756588924964) (lf 119311307530437) (lf 119311307530437)) (lf 3187075) (lf 8043483056850111528976))) (node (node (node (lf 927837191354310794) (lf 8043564128240474112028) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 137451571470514) (lf 1157540566511796298) (lf 137451571470514) (lf 137451571470514)) (node (lf 8389369941) (lf 1098976173398802482) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 155037179559964) (lf 8043708244528061857822) (lf 155037179559964) (lf 155037179559964)) (node (lf 614467) (lf 909801898499457032) (lf 614467) (lf 614467)) (lf 1639378441600868428) (lf 3211639)) (node (node (lf 101166882300040) (lf 9371927874227233570870) (lf 101166882300040) (lf 101166882300040)) (node (lf 61029271330831) (lf 7748371183765775745046) (lf 61029271330831) (lf 61029271330831)) (lf 140754200232120) (lf 900815587818102830)) (node (node (lf 11363464596172608782372) (lf 107762945277974) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 65426915254355) (lf 90167336304676) (lf 65426915254355) (lf 65426915254355)) (lf 3383707) (lf 7600761203478323494936)))) (node (node (node (node (lf 40133315338245) (lf 8043537104443686584344) (lf 40133315338245) (lf 40133315338245)) (node (lf 65425170161687) (lf 90168611422244) (lf 65425170161687) (lf 65425170161687)) (node (lf 8120901717) (lf 111057654333478) (lf 8120901717) (lf 8120901717)) (lf 3195163)) (node (node (lf 12147990675) (lf 9371927859933582409756) (lf 12147990675) (lf 12147990675)) (node (lf 16980091037) (lf 141303082762348) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 1099008064604766316) (lf 8523603999) (lf 8523603999)) (lf 3539279)) (node (node (lf 855771900802154638) (lf 9372080988917983051816) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13490495625) (lf 738668411596603406) (lf 13490495625) (lf 13490495625)) (lf 1974385) (lf 3359103)) (node (node (lf 1062952877965025444) (lf 9371927886321861476428) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436448785) (lf 1062957274266173462) (lf 5436448785) (lf 5436448785)) (lf 114852675792889672658288700) (lf 927843783054745658))) (node (node (node (lf 10537279627) (lf 9371765728147973521432) (lf 10537279627) (lf 10537279627)) (node (lf 3825639449) (lf 141304022384678) (lf 3825639449) (lf 3825639449)) (node (lf 51133398278219) (lf 137447141720102) (lf 51133398278219) (lf 51133398278219)) (lf 3309863)) (node (node (lf 47832447049751) (lf 6862972508620426952734) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 639585921796259848) (lf 12819292319) (lf 12819292319)) (node (lf 1827033) (lf 1126010965705162826) (lf 1827033) (lf 1827033)) (lf 3490145)) (node (node (lf 29139809902597) (lf 8043618181331607306286) (lf 29139809902597) (lf 29139809902597)) (node (lf 119860459298954) (lf 9224173755661961019406) (lf 119860459298954) (lf 119860459298954)) (lf 68727329169461) (lf 783712101566103580)) (node (node (lf 3288719377) (lf 141303619682337) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157712302146) (lf 909817289648685092) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 140754603163870) (lf 1080981565829988419))) (node (node (node (lf 25840603766799) (lf 7526983236581629083676) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124083) (lf 141301338636370) (lf 4094124083) (lf 4094124083)) (node (lf 138003407855819) (lf 945853785262669874) (lf 138003407855819) (lf 138003407855819)) (lf 3326259)) (node (node (lf 84628054252200188107210760) (lf 8855274911780210950174) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105535) (lf 882803392626704392) (lf 2105535) (lf 2105535)) (node (lf 66528037642281) (lf 1099008059236008044) (lf 66528037642281) (lf 66528037642281)) (lf 3244399)) (node (node (lf 22542605918217) (lf 8043618184630142189620) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738507) (lf 8707809036785230168078) (lf 14832738507) (lf 14832738507)) (lf 69826975031351) (lf 900812289283219496)) (node (node (lf 32439284441139) (lf 107762945212430) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832804051) (lf 107763146276900) (lf 14832804051) (lf 14832804051)) (lf 3260675) (lf 8043564121643404345360))) (node (node (node (lf 10035389090458612408334) (lf 8043600157037493141532) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 4094124061) (lf 141300801060938) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 111063828594762) (lf 8389369885) (lf 8389369885)) (lf 3457353)) (node (node (lf 1548445) (lf 8855401012569777553438) (lf 1548445) (lf 1548445)) (node (lf 116561924391109) (lf 909801899438981128) (lf 116561924391109) (lf 116561924391109)) (lf 139104396091597) (lf 3408249)) (node (node (lf 163831125229612) (lf 8043681238323460374586) (lf 163831125229612) (lf 163831125229612)) (node (lf 12322920488879339945998) (lf 9224110709665224228886) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 68727731871803) (lf 963865983540813870)) (node (node (lf 103915996995749) (lf 141297311399958) (lf 103915996995749) (lf 103915996995749)) (node (lf 65426781003799) (lf 107764085309478) (lf 65426781003799) (lf 65426781003799)) (lf 3293455) (lf 6420178589958019465240)))) (node (node (node (node (lf 9740205152083120300036) (lf 6862972505321892069400) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 855785096552530070) (lf 13154656294) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8120901657) (lf 115455700910118) (lf 8120901657) (lf 8120901657)) (lf 3326235)) (node (node (lf 14295474329) (lf 6641584558137745408030) (lf 14295474329) (lf 14295474329)) (node (lf 4228341791) (lf 1157562559026380908) (lf 4228341791) (lf 4228341791)) (node (lf 14967070879) (lf 13154304110) (lf 14967070879) (lf 14967070879)) (lf 3293523)) (node (node (lf 8191210140627843072142) (lf 8043618180232095678508) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663051) (lf 107761669292046) (lf 1663051) (lf 1663051)) (lf 62129722695729) (lf 3539327)) (node (node (lf 3154436111) (lf 9372081009808703979598) (lf 3154436111) (lf 3154436111)) (node (lf 14027448525) (lf 7748542320551616135190) (lf 14027448525) (lf 14027448525)) (lf 139105067180221) (lf 1116994970222878778))) (node (node (node (lf 13758603403) (lf 9371864807339775852568) (lf 13758603403) (lf 13758603403)) (node (lf 8120639513) (lf 97867340251186) (lf 8120639513) (lf 8120639513)) (node (lf 52232909905995) (lf 1062957276145221682) (lf 52232909905995) (lf 52232909905995)) (lf 3195179)) (node (node (lf 1252047979033116695) (lf 8043564129339985739806) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325151) (lf 6567779555349635563528) (lf 17114325151) (lf 17114325151)) (node (lf 1810649) (lf 111058594152522) (lf 1810649) (lf 1810649)) (lf 3195235)) (node (node (lf 1315079681179164676) (lf 8043708253324154880046) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 59929625469003) (lf 1062957273729302542) (lf 59929625469003) (lf 59929625469003)) (lf 139104933028053) (lf 819741998096760862)) (node (node (lf 3288670225) (lf 88519813693448) (lf 3288670225) (lf 3288670225)) (node (lf 119861130461395) (lf 90167872634916) (lf 119861130461395) (lf 119861130461395)) (lf 1056895) (lf 1117024657037197379))) (node (node (node (lf 1215997190170869775) (lf 8855148809891132719132) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8254873651) (lf 129755526733932) (lf 8254873651) (lf 8254873651)) (node (lf 1126020867820241098) (lf 945853786202193970) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3522871)) (node (node (lf 119307280507017) (lf 7527172388865490616350) (lf 119307280507017) (lf 119307280507017)) (node (lf 2105533) (lf 8707664918298619166728) (lf 2105533) (lf 2105533)) (lf 1621361844068098088) (lf 3375473)) (node (node (lf 57728185999369) (lf 8043618185729653817398) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960629957) (lf 78072708399118) (lf 130306960629957) (lf 130306960629957)) (lf 2039929) (lf 1144006672785104936)) (node (node (lf 102816619602099) (lf 141296774529038) (lf 102816619602099) (lf 102816619602099)) (node (lf 134704738771141) (lf 909817291662245924) (lf 134704738771141) (lf 134704738771141)) (lf 3326211) (lf 8043618164838932889616))) (node (node (node (lf 11879456911) (lf 7822257242551085383708) (lf 11879456911) (lf 11879456911)) (node (lf 8389107765) (lf 141301337882706) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 111063828709450) (lf 14832804045) (lf 14832804045)) (lf 3244363)) (node (node (lf 4228112407) (lf 9298140884738121613342) (lf 4228112407) (lf 4228112407)) (node (lf 14430101705) (lf 675618011981463566) (lf 14430101705) (lf 14430101705)) (lf 138554573168844) (lf 3187075)) (node (node (lf 1417261) (lf 9371873833230728282170) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 82470351716374) (lf 14966972619) (lf 14966972619)) (lf 140204713140443) (lf 1135002771931029550)) (node (node (lf 12416622757) (lf 90162503909409) (lf 12416622757) (lf 12416622757)) (node (lf 12618104422856315822102) (lf 1062947375842476070) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3490065) (lf 7379409281792660979736))))) (node (node (node (node (node (lf 1204363) (lf 8043492068447412797464) (lf 1204363) (lf 1204363)) (node (lf 31339772796951) (lf 107763146694692) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134423) (lf 13154189350) (lf 14430134423) (lf 14430134423)) (lf 3326231)) (node (node (lf 1728659) (lf 9371783744745506291740) (lf 1728659) (lf 1728659)) (node (lf 12685107373) (lf 141303082745960) (lf 12685107373) (lf 12685107373)) (node (lf 6376087631) (lf 1098993770953605202) (lf 6376087631) (lf 6376087631)) (lf 3457357)) (node (node (lf 34636696838159) (lf 7896026211044618059816) (lf 34636696838159) (lf 34636696838159)) (node (lf 1646665) (lf 675618017350172686) (lf 1646665) (lf 1646665)) (lf 69826572574799) (lf 3342715)) (node (node (lf 11879686309) (lf 9371927876426256826426) (lf 11879686309) (lf 11879686309)) (node (lf 1712209) (lf 7748434234160559046678) (lf 1712209) (lf 1712209)) (lf 1144052860663316666) (lf 927841584031490102))) (node (node (node (lf 92369178460297) (lf 9371729699350954491928) (lf 92369178460297) (lf 92369178460297)) (node (lf 104465887019158) (lf 6979633185) (lf 104465887019158) (lf 104465887019158)) (node (lf 14564368585) (lf 1126015363751493670) (lf 14564368585) (lf 14564368585)) (lf 3359007)) (node (node (lf 116560313385106) (lf 7822176178857304195102) (lf 116560313385106) (lf 116560313385106)) (node (lf 8523341871) (lf 639585916427550728) (lf 8523341871) (lf 8523341871)) (node (lf 14966972575) (lf 8707809069770579001418) (lf 14966972575) (lf 14966972575)) (lf 3424599)) (node (node (lf 270353) (lf 6863008546213539004462) (lf 270353) (lf 270353)) (node (lf 120410416455883) (lf 1125977980355788814) (lf 120410416455883) (lf 120410416455883)) (lf 140753663525040) (lf 900799095143686160)) (node (node (lf 61026049777679) (lf 9372026973210245202010) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432081) (lf 945838392099880982) (lf 14027432081) (lf 14027432081)) (lf 2089087) (lf 1144024264971190339))) (node (node (node (lf 13758734493) (lf 9372026936926361485336) (lf 13758734493) (lf 13758734493)) (node (lf 12416622761) (lf 97865192816690) (lf 12416622761) (lf 12416622761)) (node (lf 8255135819) (lf 7748542335944778924082) (lf 8255135819) (lf 8255135819)) (lf 3391789)) (node (node (lf 118209782210711) (lf 8855256897381701435422) (lf 118209782210711) (lf 118209782210711)) (node (lf 466993) (lf 9224110701968642834440) (lf 466993) (lf 466993)) (node (lf 2105561) (lf 1098993765584797778) (lf 2105561) (lf 2105561)) (lf 3178857)) (node (node (lf 12081004709) (lf 8855419035764380090414) (lf 12081004709) (lf 12081004709)) (node (lf 114912724082885) (lf 909805197034340366) (lf 114912724082885) (lf 114912724082885)) (lf 138555110105268) (lf 963857187447791646)) (node (node (lf 16174686383) (lf 141296371941384) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 8707664933691781955620) (lf 1744981) (lf 1744981)) (lf 2105597) (lf 1144052852273938499))) (node (node (node (lf 783713206245908618) (lf 6862963500321660567580) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 104466222637234) (lf 137452107808801) (lf 104466222637234) (lf 104466222637234)) (node (lf 8389369947) (lf 1062947375977168946) (lf 8389369947) (lf 8389369947)) (lf 3473729)) (node (node (lf 6107389981) (lf 9298059819944828796958) (lf 6107389981) (lf 6107389981)) (node (lf 2105521) (lf 107761267228680) (lf 2105521) (lf 2105521)) (lf 68727060930605) (lf 3506545)) (node (node (lf 101166882300068) (lf 8855401025763917086774) (lf 101166882300068) (lf 101166882300068)) (node (lf 61028331806795) (lf 6567779563046216957974) (lf 61028331806795) (lf 61028331806795)) (lf 113643749955257345633878072) (lf 1144008871808360492)) (node (node (lf 102266796662930) (lf 141297310810134) (lf 102266796662930) (lf 102266796662930)) (node (lf 16443416773) (lf 945846089083928612) (lf 16443416773) (lf 16443416773)) (lf 3514795) (lf 5829873772398985314328)))) (node (node (node (node (lf 1122313) (lf 9371657641756916432920) (lf 1122313) (lf 1122313)) (node (lf 65424633258023) (lf 141298250874916) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401685) (lf 13154304038) (lf 5973401685) (lf 5973401685)) (lf 3473689)) (node (node (lf 10537345171) (lf 8855419025868775440412) (lf 10537345171) (lf 10537345171)) (node (lf 12685058205) (lf 10805493864) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 13154304104) (lf 8523604055) (lf 8523604055)) (lf 3440975)) (node (node (lf 86441664369572614550765582) (lf 9298059825442386935848) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12101532535098593320968) (lf 882795696447848462) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1648386740367253550) (lf 3441021)) (node (node (lf 130304812884133) (lf 9372026963314640552008) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465169) (lf 909834886935298070) (lf 5436465169) (lf 5436465169)) (lf 68727732084845) (lf 1135007169977540662))) (node (node (node (lf 1171595) (lf 7896026202248525037592) (lf 1171595) (lf 1171595)) (node (lf 3825655833) (lf 17247879206) (lf 3825655833) (lf 3825655833)) (node (lf 14564270233) (lf 129750291808294) (lf 14564270233) (lf 14564270233)) (lf 3211559)) (node (node (lf 30238650343447) (lf 7379472335485979164702) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325087) (lf 7748272096877392019464) (lf 12819325087) (lf 12819325087)) (node (lf 729169) (lf 9224317903835385970762) (lf 729169) (lf 729169)) (lf 3408225)) (node (node (lf 1319057) (lf 9371765740242601426990) (lf 1319057) (lf 1319057)) (node (lf 119860593524939) (lf 801718805977251854) (lf 119860593524939) (lf 119860593524939)) (lf 68727597867093) (lf 783709902542848024)) (node (node (lf 104465417232526) (lf 9372081032898448162936) (lf 104465417232526) (lf 104465417232526)) (node (lf 1728595) (lf 82470754910230) (lf 1728595) (lf 1728595)) (lf 115457138711704186634616894) (lf 1080977167783411779))) (node (node (node (lf 112161730035850) (lf 6715326497336932417564) (lf 112161730035850) (lf 112161730035850)) (node (lf 16711622825) (lf 115461874925601) (lf 16711622825) (lf 16711622825)) (node (lf 122610245066955) (lf 9002920932959310135346) (lf 122610245066955) (lf 122610245066955)) (lf 3227955)) (node (node (lf 963870386419851410) (lf 7527109338470707314718) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564857) (lf 945830694041731080) (lf 1564857) (lf 1564857)) (node (lf 9445732885817342951584) (lf 1098993765584846930) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3244397)) (node (node (lf 161631833489447) (lf 9372026949020989390894) (lf 161631833489447) (lf 161631833489447)) (node (lf 130305886871749) (lf 909805197973864462) (lf 130305886871749) (lf 130305886871749)) (lf 69827109511255) (lf 1144001175226966046)) (node (node (lf 16174686377) (lf 88520215805966) (lf 16174686377) (lf 16174686377)) (node (lf 14564368595) (lf 909834887874822180) (lf 14564368595) (lf 14564368595)) (lf 3219847) (lf 6862900443329807499280))) (node (node (node (lf 1187857) (lf 8855220867485170778140) (lf 1187857) (lf 1187857)) (node (lf 137451705688242) (lf 141300801011786) (lf 137451705688242) (lf 137451705688242)) (node (lf 6241820701) (lf 97864454619186) (lf 6241820701) (lf 6241820701)) (lf 3375433)) (node (node (lf 155037179789342) (lf 8855364983772758523934) (lf 155037179789342) (lf 155037179789342)) (node (lf 680003) (lf 8707773004689676255240) (lf 680003) (lf 680003)) (lf 1639378441600868396) (lf 3252619)) (node (node (lf 828759099802157192) (lf 9372026953419035902006) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12322920488879407095882) (lf 738672809240461334) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 2056315) (lf 918829986596020270)) (node (node (lf 11363716799950966136868) (lf 909815645481811990) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48934106587159) (lf 1125990074984235044) (lf 48934106587159) (lf 48934106587159)) (lf 3178761) (lf 8043483061248158040088)))) (node (node (node (node (lf 22541666230281) (lf 9297915701458217795608) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424633159703) (lf 141298250924068) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 1062960569982205990) (lf 5973385241) (lf 5973385241)) (lf 3244315)) (node (node (lf 14295474323) (lf 9372026939125384740892) (lf 14295474323) (lf 14295474323)) (node (lf 1564735) (lf 1157559260491448428) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 129755526381676) (lf 14967070935) (lf 14967070935)) (lf 3195219)) (node (node (lf 999887088878010510) (lf 8855220876281263800364) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14027399305) (lf 738668412133474318) (lf 14027399305) (lf 14027399305)) (lf 62129856946281) (lf 3383707)) (node (node (lf 1433647) (lf 9372026965513663807564) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 107762206752790) (lf 7583965257) (lf 7583965257)) (lf 114852675792889672121417788) (lf 954865381221621818))) (node (node (node (lf 11611021451) (lf 7600896311467144855576) (lf 11611021451) (lf 11611021451)) (node (lf 8120639541) (lf 107764086218802) (lf 8120639541) (lf 8120639541)) (node (lf 6241869907) (lf 909834888814346290) (lf 6241869907) (lf 6241869907)) (lf 3326247)) (node (node (lf 1252030385236410391) (lf 7379481342685233922078) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 17114325175) (lf 6567716504954852261896) (lf 17114325175) (lf 17114325175)) (node (lf 1827025) (lf 1062960570116702282) (lf 1827025) (lf 1827025)) (lf 3514795)) (node (node (lf 29140078338053) (lf 8855274920576303972398) (lf 29140078338053) (lf 29140078338053)) (node (lf 119860593516682) (lf 909834886398427150) (lf 119860593516682) (lf 119860593516682)) (lf 1675407239156768852) (lf 837755297094647836)) (node (node (lf 3288703017) (lf 725157614459142152) (lf 3288703017) (lf 3288703017)) (node (lf 1522266157846519874) (lf 945846087204519972) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 1153061709118423230) (lf 1144031961552699459))) (node (node (node (lf 43432789811215) (lf 7600770212876601507868) (lf 43432789811215) (lf 43432789811215)) (node (lf 499771) (lf 13154656360) (lf 499771) (lf 499771)) (node (lf 999920078253867210) (lf 8707809056576439468082) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391797)) (node (node (lf 10330573028833030774792) (lf 9150422816960100646942) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548473) (lf 7453286321284087955464) (lf 1548473) (lf 1548473)) (lf 62129453998121) (lf 3285391)) (node (node (lf 57727112241189) (lf 9371864822732938641460) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906480331) (lf 945833994456023054) (lf 15906480331) (lf 15906480331)) (lf 1684415537923154006) (lf 927833887450095656)) (node (node (lf 168228903354419) (lf 1157536164438687758) (lf 168228903354419) (lf 168228903354419)) (node (lf 134704470319301) (lf 107763146342436) (lf 134704470319301) (lf 134704470319301)) (lf 3285391) (lf 8855220860888101011472))) (node (node (node (lf 82209907429036952849072136) (lf 9371765730346996776988) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107771) (lf 111061479899210) (lf 8389107771) (lf 8389107771)) (node (lf 14832853205) (lf 1062960575888064586) (lf 14832853205) (lf 14832853205)) (lf 3490121)) (node (node (lf 1810589) (lf 9371909846634584522782) (lf 1810589) (lf 1810589)) (node (lf 13691846853) (lf 945830695921139720) (lf 13691846853) (lf 13691846853)) (lf 139104396091565) (lf 3424633)) (node (node (lf 19998818348) (lf 8043699252721969889338) (lf 19998818348) (lf 19998818348)) (node (lf 14027448523) (lf 107762206162966) (lf 14027448523) (lf 14027448523)) (lf 69827243499579) (lf 981880382318731310)) (node (node (lf 12148170917) (lf 1157559254720086038) (lf 12148170917) (lf 12148170917)) (node (lf 65427317907479) (lf 909824986230177830) (lf 65427317907479) (lf 65427317907479)) (lf 3408145) (lf 6641539518842936737816)))) (node (node (node (node (lf 92919001391241) (lf 7379481339386699038744) (lf 92919001391241) (lf 92919001391241)) (node (lf 104465954169010) (lf 13154394150) (lf 104465954169010) (lf 104465954169010)) (node (lf 14564384981) (lf 1062964968028782630) (lf 14564384981) (lf 14564384981)) (lf 3391773)) (node (node (lf 14295670937) (lf 6715371534432717832222) (lf 14295670937) (lf 14295670937)) (node (lf 8523341883) (lf 10805493870) (lf 8523341883) (lf 8523341883)) (node (lf 14967038159) (lf 137452107808878) (lf 14967038159) (lf 14967038159)) (lf 3391829)) (node (node (lf 1318945) (lf 9371864818334892130348) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 909805195020779534) (lf 50033081294923) (lf 50033081294923)) (lf 111225898279995991998988336) (lf 711647910458277904)) (node (node (lf 7449468967) (lf 9372026969911710318676) (lf 7449468967) (lf 7449468967)) (node (lf 14027448521) (lf 909809595080851478) (lf 14027448521) (lf 14027448521)) (lf 9445872513900345131228) (lf 1144016568389754938))) (node (node (node (lf 13758734475) (lf 8043708241229526974488) (lf 13758734475) (lf 13758734475)) (node (lf 12416639157) (lf 141299190399026) (lf 12416639157) (lf 12416639157)) (node (lf 8255168603) (lf 107764085801010) (lf 8255168603) (lf 8255168603)) (lf 3244331)) (node (node (lf 87421443301523) (lf 8855220868584682405918) (lf 87421443301523) (lf 87421443301523)) (node (lf 9371806279240076607646) (lf 882795696045195272) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810641) (lf 9224471026222716846154) (lf 1810641) (lf 1810641)) (lf 3228003)) (node (node (lf 1315079681447600132) (lf 8855364992568851546158) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12249124504285802504266) (lf 107761669881870) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 139104933028021) (lf 837756396606275614)) (node (node (lf 7583703081) (lf 141296371826696) (lf 7583703081) (lf 7583703081)) (node (lf 981902380739747986) (lf 882803394505752612) (lf 981902380739747986) (lf 981902380739747986)) (lf 1056893) (lf 1135039055815114819))) (node (node (node (lf 1216014783430656015) (lf 9150296715071022415900) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8254873651) (lf 141303083466860) (lf 8254873651) (lf 8254873651)) (node (lf 1126021967331868874) (lf 9224317890641246437426) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3350935)) (node (node (lf 12416393353) (lf 7822320294045380313118) (lf 12416393353) (lf 12416393353)) (node (lf 1515697) (lf 909834885995773960) (lf 1515697) (lf 1515697)) (lf 1621357445551554600) (lf 3408241)) (node (node (lf 89464347826477860678565896) (lf 8855274924974350483510) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14832738501) (lf 1098956382189502478) (lf 14832738501) (lf 14832738501)) (lf 66528440393833) (lf 783720897659125804)) (node (node (lf 837769598330101906) (lf 1157559254183215118) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14564368581) (lf 909817292064899108) (lf 14564368581) (lf 14564368581)) (lf 3350935) (lf 9371864802941729341456))) (node (node (node (lf 14026940553) (lf 8043618171436002656284) (lf 14026940553) (lf 14026940553)) (node (lf 4094009373) (lf 1157554860700041298) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 1126010970671366218) (lf 16980353237) (lf 16980353237)) (lf 3260747)) (node (node (lf 6375596055) (lf 9371927861033094037534) (lf 6375596055) (lf 6375596055)) (node (lf 1695945) (lf 6567716508253387145230) (lf 1695945) (lf 1695945)) (lf 138554573168812) (lf 3219847)) (node (node (lf 7315267629) (lf 8043735281518988918842) (lf 7315267629) (lf 7315267629)) (node (lf 13893197967) (lf 82471291240470) (lf 13893197967) (lf 13893197967)) (lf 140204713140411) (lf 1144009971319988270)) (node (node (lf 12685058213) (lf 90168610832420) (lf 12685058213) (lf 12685058213)) (node (lf 14564384979) (lf 97863917256742) (lf 14564384979) (lf 14564384979)) (lf 3522833) (lf 7526983234382605828120))))) (node (node (node (node (node (lf 1196170) (lf 8855148807692109463576) (lf 1196170) (lf 1196170)) (node (lf 65424767508519) (lf 107763146432548) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967038103) (lf 129755526299686) (lf 14967038103) (lf 14967038103)) (lf 3375385)) (node (node (lf 12013723795) (lf 8043699236229295472668) (lf 12013723795) (lf 12013723795)) (node (lf 12685107357) (lf 10805428328) (lf 12685107357) (lf 12685107357)) (node (lf 8523604059) (lf 115461875220562) (lf 8523604059) (lf 8523604059)) (lf 3490125)) (node (node (lf 52228882882575) (lf 9371765736944066543656) (lf 52228882882575) (lf 52228882882575)) (node (lf 1477237858288402505) (lf 9224047654872394416142) (lf 1477237858288402505) (lf 1477237858288402505)) (lf 69826572574767) (lf 3375485)) (node (node (lf 130304007577765) (lf 9372026955618059157562) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465229) (lf 801723204023762966) (lf 5436465229) (lf 5436465229)) (lf 138555311210682) (lf 954863182198366262))) (node (node (node (lf 109961364504713) (lf 7600869289869380583448) (lf 109961364504713) (lf 109961364504713)) (node (lf 1515577) (lf 17247830054) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 7382827046) (lf 16711885013) (lf 16711885013)) (lf 3178789)) (node (node (lf 116560313417874) (lf 8043537107742221467678) (lf 116560313417874) (lf 116560313417874)) (node (lf 8523341855) (lf 6567680476157833232392) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 945866979804856394) (lf 17114587295) (lf 17114587295)) (lf 3473751)) (node (node (lf 1319071) (lf 7600878309163263246382) (lf 1319071) (lf 1319071)) (node (lf 113813212455051) (lf 882803393029357582) (lf 113813212455051) (lf 113813212455051)) (lf 140753663295664) (lf 927820693310562320)) (node (node (lf 104465417232526) (lf 9372081016405773746266) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948553) (lf 8707809041183276679190) (lf 16174948553) (lf 16174948553)) (lf 69827243729007) (lf 1080976068271767619))) (node (node (node (lf 94568470151306) (lf 9372080980121890029592) (lf 94568470151306) (lf 94568470151306)) (node (lf 12416622745) (lf 141299190513714) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439179) (lf 909824988243640370) (lf 121510733439179) (lf 121510733439179)) (lf 3440941)) (node (node (lf 819742003801809042) (lf 9150404802561591132190) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1056825) (lf 801715503818391560) (lf 1056825) (lf 1056825)) (node (lf 1777825) (lf 1126015363751673938) (lf 1777825) (lf 1777825)) (lf 3211625)) (node (node (lf 30239724216359) (lf 9371927869829187059758) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323595) (lf 8707773007988211138574) (lf 130306155323595) (lf 130306155323595)) (lf 136355885252788) (lf 981871586225709086)) (node (node (lf 11879686313) (lf 725162012908371982) (lf 11879686313) (lf 11879686313)) (node (lf 1531274456747122770) (lf 801730901007810596) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 2105593) (lf 5829873768000938803216))) (node (node (node (lf 927828394321764490) (lf 8043555121041219354652) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1126004373065261234) (lf 137452108128378) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241869853) (lf 1062947376514039858) (lf 6241869853) (lf 6241869853)) (lf 3506497)) (node (node (lf 6107389983) (lf 8043699237328807100446) (lf 6107389983) (lf 6107389983)) (node (lf 2105505) (lf 107761267294216) (lf 2105505) (lf 2105505)) (lf 62129722466349) (lf 3178869)) (node (node (lf 96768365985928) (lf 9150548930943806783542) (lf 96768365985928) (lf 96768365985928)) (node (lf 61029271330891) (lf 882795696984719382) (lf 61029271330891) (lf 61029271330891)) (lf 140754200461528) (lf 819750794189783086)) (node (node (lf 1482805) (lf 801729254424723478) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 945846089620799524) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522821) (lf 6420169582758764707864)))) (node (node (node (node (lf 13745036271621) (lf 6715371531134182948888) (lf 13745036271621) (lf 13745036271621)) (node (lf 65424633258007) (lf 90167335747617) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901719) (lf 137452107808806) (lf 8120901719) (lf 8120901719)) (lf 3490073)) (node (node (lf 12147957907) (lf 9150566931048665137180) (lf 12147957907) (lf 12147957907)) (node (lf 16980091061) (lf 137449758998632) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 137452107808872) (lf 6376054815) (lf 6376054815)) (lf 3457359)) (node (node (lf 105014031999119) (lf 9371864816135868874792) (lf 105014031999119) (lf 105014031999119)) (node (lf 14027399365) (lf 7453223274187839537166) (lf 14027399365) (lf 14027399365)) (lf 1648379043718479918) (lf 3506557)) (node (node (lf 15906218149) (lf 9372081006510169096264) (lf 15906218149) (lf 15906218149)) (node (lf 5436448841) (lf 945863683954327574) (lf 5436448841) (lf 5436448841)) (lf 68727329366109) (lf 1144014369366499382))) (node (node (node (lf 1663115) (lf 8855256894083166552088) (lf 1663115) (lf 1663115)) (node (lf 8120639543) (lf 141303619682342) (lf 8120639543) (lf 8120639543)) (node (lf 16711884953) (lf 134148204118054) (lf 16711884953) (lf 16711884953)) (lf 3227943)) (node (node (lf 47830836387863) (lf 8043555122140730982430) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325179) (lf 639585920856735752) (lf 17114325179) (lf 17114325179)) (node (lf 106390194915959185433296928) (lf 1062960569982451786) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440993)) (node (node (lf 1351717) (lf 7527109347266800336942) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 801718806379905038) (lf 981897982156300426) (lf 981897982156300426)) (lf 68727597867061) (lf 837753098071392280)) (node (node (lf 104465417232526) (lf 17247830049) (lf 104465417232526) (lf 104465417232526)) (node (lf 50033618231379) (lf 801730896981180452) (lf 50033618231379) (lf 50033618231379)) (lf 115457138711704186097745982) (lf 1144027563506122819))) (node (node (node (lf 112161730035856) (lf 6862900449926877265948) (lf 112161730035856) (lf 112161730035856)) (node (lf 16711622809) (lf 115461875572818) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356819) (lf 909824989183164466) (lf 138003676356819) (lf 138003676356819)) (lf 3277107)) (node (node (lf 1253401) (lf 7600896314765679738910) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 74773770321928) (lf 1564849) (lf 1564849)) (node (lf 2900034) (lf 129749754937448) (lf 2900034) (lf 2900034)) (lf 3162479)) (node (node (lf 161631833538599) (lf 9372080992216517935150) (lf 161631833538599) (lf 161631833538599)) (node (lf 13758980293) (lf 9224281842053018107918) (lf 13758980293) (lf 13758980293)) (lf 69827109511223) (lf 783718698635870248)) (node (node (lf 16174686353) (lf 141296773939214) (lf 16174686353) (lf 16174686353)) (node (lf 121510330785989) (lf 945863684893851684) (lf 121510330785989) (lf 121510330785989)) (lf 3227907) (lf 8043492064049366286352))) (node (node (node (lf 26939175854089) (lf 9371729701549977747484) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124085) (lf 1157554860163170378) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 1125997771565744178) (lf 8389369933) (lf 8389369933)) (lf 3408201)) (node (node (lf 1286173) (lf 9371873817837565493278) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 909801898902110216) (lf 117111747322053) (lf 117111747322053)) (lf 1639371844329504812) (lf 3277175)) (node (node (lf 3959808045) (lf 9372062982216054931510) (lf 3959808045) (lf 3959808045)) (node (lf 12322848423588720623630) (lf 738672809643114518) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 69827377979483) (lf 927837185984978990)) (node (node (lf 101716973740197) (lf 141297311350806) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317907539) (lf 90167873224740) (lf 65427317907539) (lf 65427317907539)) (lf 3211535) (lf 6198817661073102192664)))) (node (node (node (node (lf 40133852274697) (lf 6641611576436974796824) (lf 40133852274697) (lf 40133852274697)) (node (lf 93694038668630720082395158) (lf 141299189956646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120901705) (lf 1098989367538040870) (lf 8120901705) (lf 8120901705)) (lf 3277083)) (node (node (lf 14295670931) (lf 9372080982320913285148) (lf 14295670931) (lf 14295670931)) (node (lf 4228341815) (lf 141303082827884) (lf 4228341815) (lf 4228341815)) (node (lf 14967070927) (lf 1126029662369038444) (lf 14967070927) (lf 14967070927)) (lf 3227987)) (node (node (lf 999903581619609750) (lf 9297942734051098345516) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 14564270217) (lf 9224110705267177717774) (lf 14564270217) (lf 14564270217)) (lf 62129856946257) (lf 3408255)) (node (node (lf 3288719399) (lf 9372062994310682837068) (lf 3288719399) (lf 3288719399)) (node (lf 5436416017) (lf 107762206818326) (lf 5436416017) (lf 5436416017)) (lf 114852675792886373586534460) (lf 963872580610580538))) (node (node (node (lf 13758505099) (lf 8043618169236979400728) (lf 13758505099) (lf 13758505099)) (node (lf 3825541145) (lf 945853789087875122) (lf 3825541145) (lf 3825541145)) (node (lf 6241869899) (lf 945863685833375794) (lf 6241869899) (lf 6241869899)) (lf 3457321)) (node (node (lf 1252047977422454807) (lf 7600842271570151194654) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819226783) (lf 675614718278418440) (lf 12819226783) (lf 12819226783)) (node (lf 2105567) (lf 9224434997425697816650) (lf 2105567) (lf 2105567)) (lf 3539297)) (node (node (lf 1315079681447624741) (lf 9297996778346138517550) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1679437) (lf 945863683417456654) (lf 1679437) (lf 1679437)) (lf 1675407239156768820) (lf 981870486714081308)) (node (node (lf 3288702993) (lf 74769341095944) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 90166933110820) (lf 120410953392339) (lf 120410953392339)) (lf 140754602934462) (lf 1080983764853276739))) (node (node (node (lf 43433863553039) (lf 7895918118056491204636) (lf 43433863553039) (lf 43433863553039)) (node (lf 516155) (lf 17248583784) (lf 516155) (lf 516155)) (node (lf 1126021967399051474) (lf 945853785665323058) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3424565)) (node (node (lf 10268893321) (lf 9297996769550045495326) (lf 10268893321) (lf 10268893321)) (node (lf 1548465) (lf 7748434226463977652232) (lf 1548465) (lf 1548465)) (lf 66527500509225) (lf 3309935)) (node (node (lf 57727112241161) (lf 9372026952319524274228) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323589) (lf 9002956941965119864846) (lf 130306155323589) (lf 130306155323589)) (lf 1684412239320891446) (lf 1080956277062393896)) (node (node (lf 168229171789875) (lf 141296774479886) (lf 168229171789875) (lf 168229171789875)) (node (lf 14295916741) (lf 1126007669988999204) (lf 14295916741) (lf 14295916741)) (lf 3293443) (lf 6863008529720864587792))) (node (node (node (lf 10035389090458612408328) (lf 7379535384781250838556) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 4094074925) (lf 141300801126474) (lf 4094074925) (lf 4094074925)) (node (lf 14832853197) (lf 111063828643914) (lf 14832853197) (lf 14832853197)) (lf 3162443)) (node (node (lf 1302559) (lf 8855419026968287068190) (lf 1302559) (lf 1302559)) (node (lf 14228717765) (lf 945830696458010632) (lf 14228717765) (lf 14228717765)) (lf 132507057627309) (lf 3449251)) (node (node (lf 19998916652) (lf 9371864826031473524794) (lf 19998916652) (lf 19998916652)) (node (lf 114912858300559) (lf 909809593067290646) (lf 114912858300559) (lf 114912858300559)) (lf 1702428837122097210) (lf 1080959575597277230)) (node (node (lf 134702322573477) (lf 88520753332246) (lf 134702322573477) (lf 134702322573477)) (node (lf 12617996333166656897046) (lf 945853783786012710) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3440913) (lf 6715326495137909162008)))) (node (node (node (node (lf 110511187435657) (lf 7600842268271616311320) (lf 110511187435657) (lf 110511187435657)) (node (lf 855785096552530070) (lf 111061479538726) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14564384969) (lf 115456103563302) (lf 14564384969) (lf 14564384969)) (lf 3440925)) (node (node (lf 14295670941) (lf 6862945487022662680606) (lf 14295670941) (lf 14295670941)) (node (lf 4228309023) (lf 137449758998638) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 1126034060415549556) (lf 17114587351) (lf 17114587351)) (lf 3424597)) (node (node (lf 270367) (lf 9298140892434703007788) (lf 270367) (lf 270367)) (node (lf 1486230763086635074) (lf 945833992576614414) (lf 1486230763086635074) (lf 1486230763086635074)) (lf 111225898279995991730552880) (lf 756683906732064784)) (node (node (lf 4228243471) (lf 9372081013107238862932) (lf 4228243471) (lf 4228243471)) (node (lf 16174948559) (lf 909809595483504662) (lf 16174948559) (lf 16174948559)) (lf 9445872513900345000124) (lf 927851479636181059))) (node (node (node (lf 11611119761) (lf 9371873814539030609944) (lf 11611119761) (lf 11611119761)) (node (lf 12416639145) (lf 1157554858552557618) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 1098986073164251186) (lf 67626072694859) (lf 67626072694859)) (lf 3260715)) (node (node (lf 100615582834835) (lf 7379508364282998194206) (lf 100615582834835) (lf 100615582834835)) (node (lf 499769) (lf 7453223270889304653832) (lf 499769) (lf 499769)) (node (lf 2105565) (lf 1126010965705277514) (lf 2105565) (lf 2105565)) (lf 3260771)) (node (node (lf 99517413531813) (lf 9150512897748741242926) (lf 99517413531813) (lf 99517413531813)) (node (lf 1495245659191222346) (lf 107761669947406) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 136905641074869) (lf 918821190502998046)) (node (node (lf 7583703057) (lf 1157554855733985288) (lf 7583703057) (lf 7583703057)) (node (lf 117661972979858) (lf 7453286336677250744356) (lf 117661972979858) (lf 117661972979858)) (lf 1056889) (lf 1144046255204073539))) (node (node (node (lf 1216014783430770703) (lf 9297870667660967264284) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1007675) (lf 13154656366) (lf 1007675) (lf 1007675)) (node (lf 1810525) (lf 1062947375842918450) (lf 1810525) (lf 1810525)) (lf 3375425)) (node (node (lf 7969822190145161576584) (lf 7896107270340352737310) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515681) (lf 945863683014803464) (lf 1515681) (lf 1515681)) (lf 1621361843598065704) (lf 3441009)) (node (node (lf 97318121808009) (lf 9371846809433940754486) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906480325) (lf 78073245319182) (lf 15906480325) (lf 15906480325)) (lf 66528440295513) (lf 918828887084392492)) (node (node (lf 102266796671155) (lf 141296774594574) (lf 102266796671155) (lf 102266796671155)) (node (lf 16443449557) (lf 909817292601770020) (lf 16443449557) (lf 16443449557)) (lf 3416479) (lf 8043708236831480463376))) (node (node (node (lf 7674638256168252850312) (lf 8855274910680699322396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107757) (lf 141301337931858) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 115461875105874) (lf 16980353229) (lf 16980353229)) (lf 3293515)) (node (node (lf 4228112399) (lf 9372026940224896368670) (lf 4228112399) (lf 4228112399)) (node (lf 1761481) (lf 7453160223793056235534) (lf 1761481) (lf 1761481)) (lf 131957301805228) (lf 3244411)) (node (node (lf 7315234853) (lf 8855419042361449857082) (lf 7315234853) (lf 7315234853)) (node (lf 122609439694991) (lf 1125982378402299926) (lf 122609439694991) (lf 122609439694991)) (lf 139105067032763) (lf 819754092724666420)) (node (node (lf 16443154597) (lf 801730896981164065) (lf 16443154597) (lf 16443154597)) (node (lf 14564384919) (lf 1125997771565187110) (lf 14564384919) (lf 14564384919)) (lf 3211543) (lf 7600770210677578252312))))))
set_option maxRecDepth 524288 in
private def p21642 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x365c21183bf096612ec216845511c1206e1688051022a0adc259849b094a365c411805710791b2e4098cf70d96205605187fb05de3622409c127022507f60558cf703fa03e402885cb0d8a24240558cf703fa172c167816a902310941d086dd85de0c62365c09d1b2e108c1df84b3097610b422a82f711be237447083af18051b161688051022a0ab415b84b3094a365c41a80571035172e13285cb022619de3fc8d991195176644f824b0ff1172e093812b0ff106166c1831b031605c46b480ef01f2004c007801100a200340c2803d064202ac077881101ca33dc09f8d8905f20f8c04e83d710261fbc24d8454830b03bc0c2832183f602841258142830b01b40778049066e00340288011001e004c05580f902e2062c40880e504e6360c0c2818f02f601bc0388125000233dc0ff813f1b260a54169890d102a16f42398d7d01e2187431183210bbe179433b86790cfe1b7438785cb0b9a17642ca86c50d9617fc32080b502ea13bc11781a309be147a486c47f0b45205640a8d991219364e6c9811305d21fbc2628d969b27049c09587ee9b07062c0b88d6901de03e40558013001e0044028800d1022001c0178d829b1309645f94d8384b22fd2408cd8310220b3416f81fb02260284125889e9b0709946c782cd19ee04fc484c8a11b321fba408ccf7027e20446cc890899ef02846c980a6916b22d46cc87f282e3020c0b84a5394a617fa33ec6170bab1b5431f417199ee03bc07c800f0002360c0b880571b1105c6007806d000205c410180b50bfe173431d86791b2a05ec0ba417180da00040f2825101da185c2ea863f0cfa05c46cac04f066e0c820b8c25102e1360e6b480091b06001c0178bb29b0733dc07c800f1b06080c05a85ff0b9a184c076825103ea078a67bc08319ed364e2148d9699ef33dc22084311ad200246c98bb1001235d45da4d9381f203bc0728d9300ae33dc007806d0002360c10180b50bfe173431d867902ee0c7c0bd8337009d36460fa80a099ef03946b480f90012366c0178d9119ee2eca6c8c00f001205ec6ca8d909b3735a4077806d001201246cd8bb1069e2eca6cdc0ef00da011c0bd80e501f2003c6c18d95840602d42ff85cd0c7605da6c9c08301ca03e40078d951b26110407284311ad203e400780091b0605e431d85cd0bfe02dc1f483c317693666095842d01bd365e09580de9b27039407c8d93001e365610180b50bfe173431d817882e305ec0b84d93800e00bc6b480091b23360c5d94d8f824e0ab408945ef8bde1bf433c4d8d94a618b26c5c67b0d2d1c0e35487029b130c8c6b9867904a217340f285ff040602d26c3c05f1b0b18bc2d8c6ed0be10fc62dd848d0b610fb61f883ed095d360e0fa81e09b030c7419f4d7f8b7616c26bec5bd08e60b2407886611af71c2c30e4d7985921b8437186649aef16f42e084ec9aeb0f5c1e04d73800203b430b85d50cfa0c8a6b8c70b0db935be37686fe8db71b6c38a868a9adb1bec3654d6b83fe05126b4c011033600046b3cd470295359635d84ce8957195432b85df0bc2198430f82c9095603c2300c6310daa18026b1c4bf096e0b9c16984570112045a687cd0f0645173e2e780029ac3066c0bc4d5f9a4a18aa6aec0311ab7020c00345dd8bba190a6acc6411a87000c697c5d90bad34261918d0902f118d62ee86349a0b1bf42f74a7f880a033253ecd31029d29861068d2f1a51294e37e86948cf71bb433d49178b8a170c48b85808c5317743144917897e12dc48b84550b8a170c17282d30b0609440d48a6114fe067466b863d0ba21af45298d4314fa341453d4d438b9217146a14a618b8a170c2c184bf096e245c53084549aaf0bb41d94ce79a4a18e2530c2ed0862339c6a083c51aaa2982673c2ed04a2339a6aac34f05f1354e2e285c31a793546176852f0a5a075c69c83b29a9f1aa434d46998daa1a626a6c2591a65352e0ce81749a93096468c4d47899e18b437e86ba9a8b02040034d43869a13ea6a0c3b31a7f1a642ea8d269a7b0b6c16982650b0534ee17683b503b234e634d86a90ca134de0d2814e922f17142e18453122e160a69ac155029934ce1068d19899e34640ec4d318c5a173432581d89a5f053c696ccd90c9534ae32585cd0c5a05324fcc20b13f134a610681d89a4f1afc2674d258df6189a691cd211a32133a690c1e903ad347e1758d029a3b171c2e283d90a85346e26781d71a331afc68bc6d50c9d344e1908d0f800619ec37685ce922f10c448b8d0f1a25345601680689a272984688c3d705f1343e5398d0d85d60cdc681491784a2245a685c2eb0641245e48b86bd0ba218f466b4d058a2a341248bc2d305ca06a426782eb033a245a4a5ccff064524562e485c512962452684c6411a0f1aa433f4d058b921ddc2674d0399fe0c82680c63b0b9a18b40a54cff99da19ea67ec203029d33ee016807900d1252e2e485c509ce13a44a549178b8e170c17082d314ee133c3be877919f6153411184050ee5245648b84e3122933ee2e385c30ece1df42a7877899f30bac2674cf783ea051267ac1f90a8933ce016800699e3133c672817899df1bb431e4ced8ba233ae35e84ce99d310141e14ce799ae133c672c63d19c71bb435e4ce1833a337e66b8cdd829e336e31d8cd98dfa18b24f9c19d13e5335e0ce817899ab0e540de84d50a3d) (ReplayFast.packedGroup 6 0x494038806f0022004c077817102261f9405a8093090503ae0498342816b0034004812500e201bc008800f002603e40778171022603cc3fa82cf0fde02d40a2816c816b03e40078113001a0024092807100de004400980ef02e20fb440087fb015603cc14988b500ae1ffc1ce82d30fca04a407a80450ffa11a419f822904a2172c40682bd0b76080c05a85ff0b9a184c0758487075e200c20f849d09990ebe20683af0c2b12bc1e386ad0bd71c2c34e45cb873a0b4c14a82b509461fdc26681eb085616fc4044229852a1fe407482a9055e184c3fb880d0b9a08a42dd85ff059202dc333840d091a12062f286b3095d0a4e15582930ff10cfe23480f3052a044c0068009024a01c40378011001e004c07c80ef02e202ac161826f0ff203a415482af0556184c3fb880d116a173402b85ff016e10342468553095e1aac35685eb0bbe1c4c34185ad067e11146b943ed81f2003c0068009024a01c40378011002603bc0b881130fca02541a1c039000d0a4e14a82b105721fdc40685bb03d50a3613f834281e703e4007800d00120494038806f0022004c077817102261f94079828d02521fbc0288093013e200414987f107da0ba40e68807090215f424187fc8afb11a42738320890700ec0034481801a003c00980ab00221fbc3f2828d02520ba40e088b5039a201c004809f05261fc4400809304e209fc3fc80e91016184c24085cd0bfe02dc1f485cb03f207d42cf83bf0afe15f4402880d075e141c5f243ed8b8a171c2e4880b1012201c235827f0a5a104c27283c903061a7c37b864685270a340e3813f008a0be41f640f381f2003c0068009024a01c40378011002603bc0b881130fca03cc149434388de13a4190c1830686192435a868685270494037800f01f203bc006800900e20044009817102261fd414987e502521fec3f780ab00da0ba40e381cd03821fc440388b500ae1ffc241812901ea0c82241c5c104ee120c251849d101a200c15285070c2a02d42ff85cd0c2605bc07446158452154c1648d7f085f197c1fac7150e250c861ce87f5099a102c20f842b084a200c40480a5100208d400280850a62067c0258461100a0c9422a4293801216e42e185c50b8e2034405880904f614bc11a81ed0caa177c33082c9053a0a8407480b50c260a0e37e85fe82270034004812500e201bc008800f002603e40778171015601440938113022a0acc15b82bb0d8a0a5425984b5094a0a4c1fa842f0b7607ac1908283103a015c41c44ab97d211045f04283813e024c0068319000e00ec17c41eb84de08a40e982c9050607aa217c82500ae20fa1fac81900ae20aa190c81700ae209a149c7e700ae1faa0b8c0ab00a204ac6cb840b09661314214842d085e108c08a88a111be237447188510b7e026445f8531046a05c40cf846908d6236c472829305d20a5402288ad04ee07b416482838caa1c2c330419f8b7e0f2434e85df0d5a1bcc25783f50ac505c60e381c1115a22d413b81ed0caa177c330819f059103be07c80ab001e0044037812500a200240b8856d01de089c16682d510260a0c3f78245047e1fd43fb84ab04d21762141c2d5059a092c33b8269113d07f6215856a831703b434b81858dda1852077c00d001e02ac40a80f900260024036812500e200440b881850ff61fbc0c582cf059603bc0b6856d03ea09ac0fe40ef81de028400288350091062e006800f102a03bc0c58321050607f2190c56d06410fb65048a0505d1062e00780130ff600443f7806d0012062c05080a9000a020c0238049038e0bbc5048a05177a0ba412e82850ff1062e2b6814503160c8613481fd84be1fe20c2c0ef0156365c4118429085a061405388a105960b3c0b6856d03ea09ac12f88ca830b03bc0558d970642102c214842d085e108c45688df11ba238c13e846d0b7e03c430e861f0bbe1784356869f07da0f1a0b8c0f90156004c007801100de04940288009001a05c40c2881b03f912ae13c84aa83fb01b407780050092011c0928051102a07f441187ef0ff60b3c07789089047365c411808f085a09e445f490d8256365c26282e883fb03bc0fe827310461fbc3fd81c7121320d441ec13f02d920d61d080a9084a1b72411cd97011e0244216842f117e2374471823508da14c432bc0f103da187c37b8656902b014409388150225206e11382cd05aa204c13285d904e619dc3f78245047e1fd425587f6902b1b14072881a851704fc1458200830b05c407780f90156003c008806f024a01440048185059a0b5440982650bb219dc3f78245014119de1398227048e092c120889b113a12ae0e98297095607aa0c2c18502e235a407780f90156004c007801100da0144004800d0cee013c023802f10460b2c40a80a3014208041f283d9177a2f345e7825908821b143fc8d730556015c45a481585a20b3c0558814904703bc409882301461fec1778bb09047204c0778d97085210b4053882301ca172c14188ca8cef014433b82cb059e0b4440a80a3014208041f28bb0902b365c259842d022a05b4450467790260c843f781c702d90c860958d97098a10a421680a711420a2c0e382e883fb204c2e582850ced06160b88d6901de004c0078011001a061419081fc8d9707ec0a241fd81de01b4023802f009e03bc07c80ab00a233dc0fe80e50d96206c40a8823813a)) (q (ReplayFast.packedGroup 6 0x27c068810910e90c1e2e185c912da171c4b7834312be134415e85c512e20c1c4b084e315090c1e2e185c712de104c419823b02460d0c4af84170b9225b41ca8529008a010c43a87d9037e0c1c2fb85f90bc2178c30586650d62042406945298b86104c419834312be005c29444138516170c2e3896f0c26104c04e809b12a221d411a85ca88270a2c2e185c712de171420989708c27173414585c30b9225b42e3896f057a17144b8891909ca2a54209c52f0825172e2e185c912da171c4b7834312be134420b85c512e216e42e5864709c61f6402189608b9b14ac14585c30b9225b42e3896f0686257c2688417057a17144b88a8509ca138c48c8961008601143ec88750c8e08ec11a8833082702744a8428b86860bdc2e285c312e2171c4b789630a5a17244b6834312be134415e84c9097e0b84209896106c200bc32f8a9509ca246402180450fb221d43248239046a241c4a88d5b0515104e2718a5c86870af42e185c912da17144b8841312c2138c1a1800d0b8e25bc17282e1150a134c0b5890688270d0c00684c9098a1b742e185c912da171c4b785cd120e134c11c85c512e216e44b1852d082611ac309465f8b8e17142a14097812e001a323c5c50b8625c423985c912da0e640df81250b8e25bc2dc82e70c8d19262e285c312e211cc2e4896d073206fc09285c712de16e4173852d0826191e2b286f50bc217dc3578073095e040402881711191184e2b286f30bbe1a741e445cd86860034172842f85c205aa1a1c2bd0b86171c4b785c912da17144b884c9098a0b94170834309a6241c21789bf063205b427284e31232258409f82ef12a2152c29789c2885f170c2e4896d0b8e25bc1a184d3120e00843ec80231066173421785c30b9225b41cc85c712de184620d85ff824601dc2f6c5f70bc2182c06a4109815617142e189710b7212dc17382d308e60a0425782c90212045c46443438b8617244b685c512e217b427284e31232258402180450fb221d409281bf08e60a0418383430be90c1e02187d9024a0c1a2f6c2bd1509173611c823b120e008c419442f837a06fc48380210fb10c1e1cc8076857b170c2e3896f0b92171426284bf09f610bc15e8413082e106c4b1895f10660bbc1f3809d0a890af621785c90b8a13ec15e84e10b86171c4b789710b72131425f84b70b9a14ac296852f12c625441f3809f069a0bbc43a895f08e60a0418385df0e12165422a896b0886111453543078b8617244b683950cde0c1a2e6c4e10b8617144b885b90b9a21d40908473050217662cb870f0bca188c07845cd8b92171427d84fd057a13842e185c712de25b42dc85cd0aca1bd42f086df00861f640df83990a41173611d8235106602644a845cb850211cc2b285970de615f638587088a53010c3ec442f9a3a10ba241cd5f029910be2e185c712de171415e8971151614b44b183d714ad0fb606a86090687177c30e80f085870fa41e142bd8b86171c4b785c912da17142698907057a170c2e4896d0b8e25bc269890705ca0b840b583ed0b86171c4b785c50b9225b4269890705c213f414582c309a2257c0118085068602821f6c2c3011617242e284fd09f60cfe01e8006858717242e282c3067e13f427d835f0b8617244b685c712de13444af84d3120e132426284bf07ce0c640118083008a028a1d7c5e90c210cfe16185c30b9225b42e3896f09a2257c269890709c217144b885b905c213f427d828b12a214bc13d833f05de258c209846b0b2e1c342f0869f07910cfe2e185c712de17244b684d112be134c48384c9098a12fc1f3831900460c8602280a88587170c2e4896d0b8e25bc26989070b8a0af627e85c70b8a0b941708545027e0592155c1ff0a890a5e16d82d3122e099a149c2eb063d09de12d8d3a84df17242e284fa8037006c31586fb0bd9093e6a3814e8453082c53e42278c7a174435e8cf8842705ec05b41eb8b86128c266419f833e09d41388868833f219413f88828027004c078417185a612dc08c4113805e001a077c5df0caa07b204ac49701de0252079c5c90a5103be23a847705f103ae33082c8816f133c6728174816b14542874095873a0c442664071885e0b22037c5e90d6d004e257861d0e161ab2008c12500e201bc008800f01f203bc009805101560b3440980eb0fde09344048009048a1fd411f87f70b7e044c07486130b9a17fc05b840f0bb21f9416a822701e602d42988801012a07841324113852e07aa079c12500e201bc008800f01f203bc009805101560b3440980eb0fde093440482450fea1f94113827704de1fc407480450c261ff42e680390bfe02dc20780f3100214c4234819e81e7025400340eb844e0024123824b0482093c424889d113622a404d88a50a62104c05a827704de226407480450c26228c2e684690bfe067c05b40b58b7e07b432a85df0cc21bcc16482130ac5004e05a80f305a60b3c07c800f001a0024092807100de004400980ef02e2044c3f287fb013e200407587f104521ff414984690afa201c1d3852909c20c82149c06d04520034004800f00260494038806f002203e4077817102261f9407980b501d6012c01780f5013e20043fe84690fe202ac161827104fe1fe4074880b055e0aac309880d116a173402b85ff0ffe02dc24683af100a125c2bf8458845303e4007800d0012) (q (ReplayFast.packedGroup 6 0x17662a280970a8516464d380e31201158e23985d88a971014064452186260bd2281c6b50c4511ae189802a881f17242e284fd145a289c28a8a28845f08bc449888501ce2182117c22f11b2038c4c243ed86fa0cd2155c08919d10a5e12f8259149109ee6bc852084df0c4c014422f81ca038447e42178b86085c437421984be05da10bc5c3128e039449c410b8626009a084c28108e6030e09080f0818318343718636817b048c1f6408f8dee182a01fc663059100d6173802d02e1007600e8d450b9217142e182e705ca0b4c01680c3034e05c44a688ff00a61f8401b8035007e140c137808f145100762e185c9003a211405e80c10186001c2e485c3096e0b9c17082d30106045c10d88ff015a0422061c5c50b8617244d584bf096e0b6c169802d005e273c48b826908b227844c385731349030605e85c30b9212dc17382d300a2046c07c88fe817b27942e485c3013627cc4a6409b85ca0b4c0d4408f8b92170c17282d300a2069c0cd894c811b182c37b85f6803b007404680ab0b92170c2e289ab0b8e26a42dc84c9097e0b9c003802d005e023c0b8889511fe048423982810c4a187c31185e10bca1a7c38780bd0216026c2cb810905561384061836113420f9420783c9133902f62e285c30b9226ac2e389a90a5a14bc4ce809d12ad023605585c90b8617144d585c7135216e405e808d018202fc043808911fe22544d08109081e1544117829f1502291c07180e11aa2261c2b182970df208642f4865a8367068c516410b853e170c2e385c9135208bc2e289ab050211cc2dc84bf096e0b6c16980e301c226944c3845904ca15b448b81d10b26085c38387150cb1026e2e185c905ce05c447f84bf096e038c4d28459122e28ba00ec2e505c20b6c169801d1219023e2e285c30b9226ac2e3809b1351007600e800705ce17142e185c91356171c4d485b9097e12dc16980850122023c0468117133a255c2a5889511fe11ac296827b1366189431180e30bca269438784570ada164a00ec2e70b8a170c2e489ab0b8e26a425b82d3005a046c47f801d112a026e04d8591007600e44ce803f0a06248429684e91529007608f802d0b8a170c2e489ab0b8e26a42dc82e505a611cc14086250c3a177c33081b3124200744888239036a0b241518648803b170c2e385c91352008c00e898d0fc206dc08541b38b8a170c2e489ab08e6047c312861d0bbe17d4016800d05ca0b4c01a803d0fc200fc1c98077036619260d3894c821717242e185c5135611cc1cb85b9082e048435684af091e268433085f505021314170807700e6003400b810b108a0b246cb822f01860422307c6b50c1d191e01880068c8b025c0a14625850203c2309c085077d041626981048ba7174c35545fd895e17e630586f70d5d178e2f185f88ba71c5431245cd8dfa1baa2e5c25d1a310af62e980028557173415e85c70b8a0aaa15ec03f0b92171427d82bd0b95104e06b808101950af615e826f8b9217142e1826f082626aa2e8c25b03ad17362e385c519e909de22182768b9728fc54b82e105a6172a2c8c5c70b8a026c04c854a813f171c2e28545013e150a209c4e7124509be2e485c304dd0c1e52389f9146109be27184e9124107b60168d5a837317a42fe418382a6289a082c015137903be07c89d6807f00fc077826f057903be01f826f0b86171c4cb85c5133217244ca82e505c224742728a8509a2134c4c5890f02da003401085c90b8626543ee839904de17144cc891d09ca26c413f81b90b72012c2098077005e17d418385df0e12164201fc03f028204140ff80ee820b05ec2e385c3132e17244ca803f121e134c13787ab0b8a26640828a850b1a2a442e285c30b06133c12886bd0ba218f40bb41058b8e170c4cb85c9132a00fc48784d3151503be0a1803f825e170c2e389970b8a26642e489950b7200fc4c58417072a1344082891d027e2554297827b046a159407786f2820b06e4272827f030614846b88644807f04bc2e185c5133217244ca803f001a00843ee8125037e0e6403b85f50bbe19140828955027e2474272827f030504162e1803f004620ec01087dd0b8e265c2e289990a5e041201fc5c30b8e265c2e28999007e14bc2968955132204fc04f84c905ce0b94027804d005a01fa01fc12f0b8e170c4cb85c51332132417382e503da1f7403f802d007e22240268473050204fc4aa82350242195a01fc26f0b8617144cc85c9132a00fc48e84e51ad62a520f6c26f0b8617144cc85c9132a07b409f891d09ca07fc54a41ed8b92170c4ca8399037e049409785c7132e17144cc85b912aa09ec11a81ed0caa177c2fa866100e60b2402885c305ce05c407f88e8820b171c2e18997083608d42e2899904f617244ca8399037e049409785b9096e0b9c16981ed0caa177c2fa86090cc201cc06882c900a202ac082811b11d1172e514821d041a0422294c6b9099d104e2e385c3132e17144cc852f0a5a25544c8809f013a222441d812108e60a04078841b0476035430e870b0c110d0e2f186e0860f15b42e185c5133212fc25b82db05a609a422c89770ae6264a15ec2e505b6064a145c6e30ce504262e185c912da0d0c4af83950b8e25bc26885c512e20c1c48c84e50b7206e429086e10bc61ac433286df0bc2182c2e682bd152a14bc4a88413106608ec091828b082e) (ReplayFast.packedGroup 6 0x2794183820f142d06b604081ac807300e46ad401d85ca0b4c0d482db04d200742e1832f13c20b9c4ed432f80720df419a806b1ac6001a18fc6430af2197438242e784be273c4ef819d0b4e24e210bcd3f076905c6183820d042a27a204dc20b1a3101162d38510803f1bf4368401d82e212fc25b845905b60b4c13485c5003a29e412f809b0b72007a00ec01d05d6085a00ec2db05a609a42e485c505ca007454d84fb09fa0cdc022817b02ea1904354867f03520c7a00ecaa105b60b4c13485c905ca007454881a90a2a24d200ecaa1097e12dc22c85c90b8e0b9c17282d3152206a45518515128a00744a480e70a9a153c45e89431256031408b421784be33c20d6c039000d05c60ca82db05a609a42e485c5035a0bac0b884fb09fa0cdc0228cff063d06b6539819d144105c625f84b708b20b6c16982690b9205c40d6825f042e0674207844512fd085e2e485c51526147c48d897f09ca260a0b8c17b035a097c0b841ad954206745194171844e05da01cc02f0072245c0b88a20803f170c00f89470ae624e201cc02f007100ee28287d500aa22f201cc5c90b8a00e427e82db05a609a417283fb00a206b40b884c914e629e453781a3042e097c48a803b125d00e61fd8051007200bc2644039805e0b6c169826905ca0fec02881ad02e229cc01c821682e30fec2e982eb0b8a170c0b889170b0616041288431065e0c8c33f86a90c8206cc0bc432f86d228b20b8c2e500a20b4c0d6831b097e12dc16d826908b20cbc0b8893112f2068c28f4171863612fc25b845905ce01440b883690a3e234402c8932865f0c6c25f84b708b20b9c0288171098a068c1b4832f01ce24ea1fdc02d07f616442e9c31b005a132626484b707050fee01683fa842f29e412f84bf096e116410b85a714ed16e6499856f126d085e2e1801d042e14244bd43fb87f6164601789d48a63246c2b8891e87f700b41fd8917139d0fee016831b097e12dc16d82d304d211644f083fb04be11144bc431f863612fc25b845905d6342c18f851f0a62142c284801c8a63172410b8505126a0394436451f888a2a82262c25f154112b61758cfe885f10bc3e780590fa510be02a805711750fee2e182e505a6276c4f08445035e277c2d3801d0a12251a197c5c90b8623bc4768507116d0c361758d088473005c0db85fe846b12642db41bd829e060e66d817282bb0e8423b84cc821b150423e859e820f022c1e140f185021652077c41f093a0e7426640df895e174c086409f824a11c40784091824209f4078407f810a0f641e0403d8476106c25785f901a100d6017832e803f007c01685c50b860b6c1698007010609944c48583052d0086092823b083617b403a401f803e027c2e285c30b8e05744d6401f8b8a170c2e389ad003a00842698913003e0b9417081648043008400f85c50b860b941708a0d006a211c01e89bd02da060c489403d8b8a170c17384b705a6035c08d89ef01f2240201ac035003e17142e185c7135a007417384c905ca0b8403f816d01dd00d61898a56804317142e185c7135a00744c7839509a2105c010830d0ce61b8c30689af006a211c11d80d4806b170c2e2803512b200742e389ad131e134401089af137a0e5420b830d0ce21bdc35785b905ce12dc16980d7013a026408d89ef133e225c480810708da12ba01ac021003a17142e185c7135a263c26889bd135e027c5458395082e0c3433986e30c1a08d429880d5133e211c04880d7006900862e285c3131e007c17384c905ca0b84006807f0fc600640b68912803f17142e185c7135a007425f84b701be0204003801f131e134430e802f0b2229ea00fc02101be020400384c905ca007c26282e1063205ac0a18141013a00f417c415d93ba275c2ae89de804317142e188470b86171426482e505ce007c03f87e300420054217891281bf00842e185c509920b94173801f00fe1f8c09284c5096e0b8416980df0236211c4808017131e057417d81a70bc905762e285c30b8e26b420d823b013e268c057848f13ea034430387150d460fec2ae89ee8043007c01040c19a8e053204bc6c3099d008604f89c30b8a170c2e389ad137a15744e2401f825e17142e185c7135a00740068097037a12b4010801f1226211c269823902ba048c20d80c101a912b604b84ad037a00342e285c30b8e26b400e87e30a3e134c4898023108e08ec308415d8472057228fca8913ae17142e182e505a617a204bc00d0b8a170c2e389ad003a16e417282d3131e0e542688417061a19d435a86e513ae025c3f181bf0a3e17a651381a50bd1025e2e285c3131e025c311461d899212dc042861d000e0c0c0178382812f0bdc17a80370086025c0a24623803a17142e185c7135a134452b461d803a17142e185c7135a263c2688085080a00d6003803513dd182e1a7802f009117ee1cc85fe895b00342e285c30b8e26b400e84ad09520e641c887e31332008400f80430082244c4238923112e08e42fbc27d017906f600e85c50b8606f40df891300421f8a2f4c1af129d17962e285c3133600744a785090b8a170c4cd894f00ae276a2f0c6b50bf517660df839900e504162318d8081df1f8c0828912806b17142e18035005a03bc480459194da115422089a6813f34742e285c30b8e12fc25b85d9013e00bc01a889708aa16422efc3e505ed)))) (q (q (ReplayFast.packedGroup 6 0x4e45dc8299176e2ee417584cf1a0e10ec6a78ceb0bae33bc6b2801f0baa27f44fd8515034211ac0cc828b02fa06041498d0b06ca10cc0ad443b88760d9c191446b8abe136420883b0853327f44fd82eb07d60fbc5db8d65099e33ac2ea801f1a0e33bc2eb8687051714540cc81a102fa060419d828a834306842d5850c833314540bb817509da13bc14c819908de09d4145c33902b701bc2e385610516136426d815b061104e61758139099e33ac6838cef0bae04f419b86690d39094e149850909dd08c60048d4282730bac2678ceb1a0e33bc2eb813d06720cec19b817f05d633ac677817502ee0a642948d250bae35942ea83ef07e60fac2b686430332148435a81390cba2dea09ec17f0d0904e6128817f1aee0fbc1f5856d066e0cec19c86b50cba0024512846b027a04e412982308d6b35dc56789b70a2a170c17a84ed0afa0c1413a85930aba1362359c17f16421acc28a8521066e13ba359cb210cba2a92358c433040e053a357c19b0d5b08540a746ab850602ea354c36301ee01aa352c43106451a8e0cd814e8d3f33740ba42078422081c037469d85d6189234dc31d07691a4e21085688d23339c0ba4231846201ba347c00915911a2e0f481d48d0f110468541df82aa05fc69a813702ee080c0f3825103bd1a1633984311a151a0e0cd81748cff01e4014467781ae00aa33ac2ed0ce2133a339c17709e2094416946719a9e341c336c4411a16355c335c3370cd30f1417c466582f61994333c1510281199619b84e705ea0c1426e4627866e0be417a83c5060a189a29cc55d0a71189631284ce8c470bb4311426184c2078a331c4411a05198612881768cbf0d7417c465d82fe196232dc1e70a8d19660ac8657801204e232ac3231b16174a329c2590c59193e2ae86499aca17342ab464385da133c6838d4f0882342c6ab8337078a0be4604451b8a3605f4277463d8b16161231bc55f00dd18b60eb817703ce05ec0a246278aba14d427184d88c4b353c1d846239a7e174a30ec3050c370cdc17a43718d260dc230cc44104b20c8c0ec86070d01185e04381e488d72fe41f98b7b010e04f40f381e2827b04dc09e81510012301456780d708d5004e090801284730e5c11c403b8a1600ea01ec1230079158e090856281e316f407845658b7e15922d6c5bb0b5916be2dd85ae80ef049403b4073824a01ca06ac12301a9034609180d081a7048c06945938b7a164a2cbc5bd0b2d16562de859486470bac191451d8b821472005c66b0015184635a86908007197400146078cba194a302c65d0c35180e32e86048bf31aa430c45f38d52180a2f8c6e30d1d17b637186848bd31bdc35245e78dee19c22f2c70b0d05176e36a86e88bb31b5430b45d78dda1b322eac6fd0d8d172637d86e6899f1b0426744af8d6e12ba2e3c6b1095d171635784ae8b871ab425745b78d5612ba164c667059116d633282c88017179c00540038bb6000a1d8c2ed07610ed617683b480eb049403a42358b8608d2086c5c5021907f62e381fc8b6704942ec411b824e046a08bc127022d149e2e485268a4b172429245238b92148a2d1c5c119a916862e285a28b3f170c2db456b8b8e15aa2b4c5c70ad1159e2e38566822b049c08a4119824e04622cec5c30b69120e2e185b2881f17142d043b38b8a167a1cac5c50b3901be16484af00de19a214bc4cf0d7a1bb431e814784b205da077c0ef028e31146238bbf18920bb40aa817f099e1aec36086b90dfa1aa437d862d0d36189c69a8139026e080c10a800903ce2e0c56a808101ae032c05283e9078a0ec20d9c40f0c55051e1068bdd028e3294651817f02aa0fec00084830271051e10682ed036503be14b80ef18be2f1462a815505d6133c36086a90d36175c35d86fd0c5a0534101821517120bac001800915b6104c1f485e481df0bac0a38c53146e28e45e0815502fe133c35d86bd0d721bf437686fb0c5a18f431381751a6a04e409b81950336080c10a800903ce2cac5c280ef15ad051e1758147072a05fc05b439585d627fc50084cf0d821af435486ed0cfe1a6c31e817502fa06041ca8211040e0b24334866b0d6e11041da83b31a160fbc1f58469067212ba1cac2eb049d051e175819503362f1c0bf84cf0d761b0435c86fd0d521bec31686c70cfe1a6c31385d5040608540a38139026e00240f38395147628f45968b8715b203be04080d7005a01e420980a100d2009c07a80ee872b0bac1ca85e588820ed21cac2eb07de0fac2a884df09b60e54184866d0e2a1a2c1b88441064517560cd8d35029a2cb40a8815315b230e403c826e8ba7110417583b48af30b24335866887f708340aa80c085cb07640bc82e18baa193a16dc02d00f2012a169c58b0b0d0a5e1758d4c8367133c35d86c10d7e1bf435486d50c5a175c327814d03aa04cc00141b1899e338c36941ab83560b3c0d841af8af21c0c33f41ad8b4e0fea0b8cd87029d00e635485f2803b0b9417082db05a600740288039035e06b410e81711aa606cc1328297124916e6101825103c9164637680f90be2017a28fc55d0aad132636a86ee898b1b5438041b3833606ca25fc58d099e15dc6b786bc896f1bb4369440f8df6189c09c43fb8af233b437f432f800634bc31943078b4e1bb4369851085cf133c0018d2f0d81007601c85c30b8a34f400e417182e2) (q (ReplayFast.packedGroup 6 0x95c37b851b0526342c2188485086e1b8c2c485870ce631ac2d2858b02f613ac0a285190dd60f041dd808907d22e2c2ac8555041218da11ac08b0d821b340f28643040608d42d2857b0586156237bc337187a189c17c83d518d51bb637682eb19d6349c6778d170ca631840458007005a2d6c6b08c268ddb094427082eb19d633bc12c8c61011607cc36086cd03ca190c11a82b50dda168237ac0851ae91bbe377808901162e2c5fe86f3842a0532377c3c1078a0f5429c8c2f033633cc5ae46ed8962167a371c55d0b12161c2d2858b0aaa14d41f483c50775199e0bd86668da7160437183c08d83022c36046c585d6349c68b8ceb19de194c5f94261841e076203dc07b02d50916130824501de0bac6758cef02ea05ec3628c1e8c2f185c61b46438b12160c23c86d284c3091413086428dd715042c346c58d8a0502374c20d03a914de2ae853684271ba4109426184c21ba60a882eb1acd0986077821385d6084c0a041f383e60982373c1c901e51b960f381428d87132431846c183ee198235ec65b03a91ace101814c8d5f020c5c246a582f605da342c3f30d0909163528c830d4a307c0cd8b5505d6330c29485c91aca175467585d70cf633bc0ca80ef048a0cdc31382f907ca3332038c0710b5d1a96321819b0cea0bac59e802d099e349c0038d4f1a2e174c36383f3187a021c5ca4661828a078c0bd8660848b342c149843106c619cc68a8cfb00f605ec0a08145048a05aa32bc1f703c1136633886410ca2194a113c6570d01081e14984e70a1d077e04581e4827b096417240ef81de077c09e82eb19d63594677867b0bae12dc66c85cd040e089c1498d0b08621a940bc863d04a213642828bb70d5e0f0c1f484050ab2080c10a820d03ca2d92352c19d1761089e103813d05d633ac25b8cef01de077c5d886bd033a05d4273850f06d21b0a103c13d05d6359466c8ceb19de077c113817904a2081c31e8bb7029e080c10a820d16da185c5e14207827a0bac6758cef044e05d46b28cd9096e03bc0ef84e1066e139c2878369063a081c3528cf30d5f022404586ad0d811a960d589c913960bd4188830f0a461ad44a24207827a0bac67584b7044e33bc0ba84e70a1e0da407781df040d089e09e82eb01de077c0ce81a3040f2c243578cf281df077c0778bb503be03bc09e819d044e05e412882eb1aca33641038b1119e6053c10680831781081e0288d37040e080c10686171781077e09e81df05d633ac33d817f0bae33bc0ba81a3033a06540bb82510a52349458d8c0502fe145432e84ed1592162c67d83630d4a161a0efc1df027a0bac675867b02fe175c677817504a60cdc0ce8177099e1acc045852105d608c412c8ac68d670bac675817f0bae33bc0ba81a3033a14a46928cf30d65077e09e82eb19d605fc677817501de0674601813d05d633ac33d817f0bae33bc0ba8253066e06742948d2501de14840ef46e388fa1682370c3c1077e0ff435a46df893e167a11ac5870b060ad411a46d58b12160414485a08da70a3c2d046d1848615a2366c08b03c508960bb82e103ad088611282cd04411b1e12c8d288d8b05446b346c399e62c3235ec08901162d9c35e8bbc8d8335345b246bd842a352235dc0e700bd1abe044808b16c62ebc1078d48840f2c443578b6a827b1aec09e86bd05d633ac6b2867b19b22f4c5088a15040e1b0417a82f706060d741ac83cb08021332360cbeb142a2844188830f06260bfc35a8ac30786055c044814d042a2dba103c36305fa081a35fc15702991af60778be48d7704f45dc46b9810a0f4c1e046b7810a0f5c30983c105e60ff418786b58892113c26646b18b0e1684165859e853335b429441df98361974566413d85d633ac6b2852919de19ec2eb8cd91a4a04f414c81df066e34421fdcc0303362cda0efc2eb1812322c0ef83fa8d3b0f5417c43fb987a30241fd8c8a853303bc270831b183e0a64661469b85d60b9a256c4ad052519a66c58d568cab020467943ef8a2a137219cc4410ca9066601c864081df198c0cc80ef06722f4c2358a03140e0fac1f7866917a11a1610a80ba867305fc0cc82eb19d633bc0ba819d033606542948d250866133c68380ef167a2b94016807900d20d8c2208322833303bc5d880ef05d605fc32184cf19d6341c67785d702ea094c0bf82eb19d6175c6bb84cf1a9e174c50c82eb099e341c21d8ceb0bae33bc6b2801f0baa0fac09cc28b180903be09c8199067203ba331c2eb0cc518f617585151aca133c675801f1a0e33bc2eb850d1a1605e427585a50862094431e466985d6359467585d5003e33bc2eb828a8caf17740ba462386260bda30dc23b00dd0ce619c862289b313ac286858b0b4a1612235c19d05d633ac6778175099e353c6b2801f09ce1a6c287433b8aa6143219cc19d05d635942678ceb19b2007c6838cef02ea05f40c083ef07d60ce42e085150a2e139c50586b11a150ce62868553029d03be0778622840f186c14940ef8332283c50983ad09c20bac18d83eb07e60fbc5b780ef010e35942678ceb19b2341c6778cf3162611040cd8d611a16359c0a7817504aa0cec19c81b5040d10ce0a986568533077c077419985d6133c6a785d302fe0bac6758cef02ea06740cd85291a4a359466c83ad09c20c6c1f980ef03be2eb45ad808719e5056e0d181748273) (ReplayFast.packedGroup 6 0x103c09681270252132c117884b0ade1f6c43681b7037e14c4373897e90db04a443e84c105b215b4207898308e60a0409388d109260a9c2dd84cb05c621bc436887581e625fa436c11d025620dc09687db098e0b7c1cc806f083621b2437c12b106e131c16f823b10db15ac4c0486989960b8c079486185c60b440d4484b824e04a42ba85710d8115be09381290ade1c0e38188d68243067409047fb869e1c2e3fd8636835f0974222870b0b4e06ba313c2e305b204a4096862690930bb456f453f85da31fa1f0c2490a7e15a21edc3db07c20ba2423c34d066517be1b481a50bdd06660cc8178908b0ccc1cd8334908716642c3439f873e149a3f0c18f10360d7c27f87e10a011ffe17583691a1d12d623b82f707421ffa18cc4b3096a0c6418142858552051414281428e270e6c07a83c30e260f02420cceb096e02d241fc2ed1a8120ee0968129009120e616f812705a204ac10e80c6906b049c095896511e602b4420482f824e04ac4b488f5015a210a415c12d024e019a413c12d024e20961be8066904704b4093812900920c94033454b824e04ac044854a8533163414c481d81a2023c01f40a9878a02a240dc18f0289206650f821513d9023611d841b01a6023403a4817872611a42e24815847e07040b544038116205c0f28d8f055a04642018814902f022c15980c50232205624d83c29027110c6ab46df869e0bd20c6c4b1097a0e0a0c3c18d030e09b215ac2b50dbd024e147810c809b024c026480b80620df419848098842159a321c6430dad200e20785488feb0ae43fa4801838a03ca3ffc49505d21ff620f841d05ed1fee17c833305ea109424b8475073a0ba23f7c4950fdd07ee0fd816182c2050a3fbc6050d010e9e1d385268feb128c2cf47f188a60f0a3f7c41f02b91fae1b483228fcf0d2c18882e8850b08fc14240c585660314250811a8bdf0c8c2f7805e850b071c142826c8fc704a409580831b211f8614784f3021a0be23eec39f038a149a3ecc4b5097a077c22a47d58746149a3e9c3a70a451c5625081148e27107424ec49d05d11c3622983328e171114191470985d6252a1b3c20b06cd1c1e210856a8e0b10741db84088def09342b446e188e615f412f85948d6f127c15a859c8abf0d341984291852213e420744df82ae137c2af814c87a7114c19980050781091e1af82f481eb11dc23d83c0814f12ec07a83d3014e028c1238d96803b007435b46b5803a1b82266c01d0d69057600e815c812b007404a42e9803a1332136c01d05d109ae13582cb04d9036e06d86f68d831b0447d470381c6220a0b9c66702e51c0630381d68dff0a9c2d743ef9aca17541f746fd910e239c07089748df7212c45780e511551bde03c80268ddf055c0a546ed9ade33bc0bb84e90aed1bae12f81788dcb082c0ea46e38bba05da369c55d0a2a1eea360c98301c22242343c4451a3d06c60d880448ce7349c68b81d48ccb0bac267466181ee06540354649806201aa322cd471a6d085e1f982168c8700e402f41998332017a31ec56f11b118de017834f0661189e0c98046844f068c11344f1841e192214cc29909e1175e09f81928b9b05540a54437886e075a2b0c14b0abf18d436445558406079c0f0453782a21b92113c2270525146e07c805e8a330df419d431f863e05e2277c1a5029513ae0ce814a89b715f42e1446b8106078a127c19d049d10ee41780af118910de69c8d5687d715746b285d509bd0d9e197814c816f067405b4365811e035219dc02f06aa0cc2161c2430ad50a2e23a845884ab0adc08c420787b607ce18882f68293145414c84ee8273078c0f082510406337a074c1f301d204e41758d650baa33ac10384b70bae33bc63f8a51149a300c59b8515033a143431e81750b520cdc145817b0abe00b402584db00f2055c56f413983e603a409c82eb19d633bc0ce817502f6359466c867b01de05040a881490d0e0bac6758cef033a05d425b84e7067611aa09cc2eb19d619ec21d8d650baa133c6a784b70bae33bc22085d31a160fac50c8a1d0271094e6938d1719d633bc32941a1847a087a090c25914c103a60f982eb19d635942ea84b70bae19ec0c280ef04aa0b0c129817b02fa06040a081510cea10dc28a866509b618f40d084eb0526342c2df85610abe05bc232836706ca01bc08f812101d112160ce8d6684a70b0c002825503e60bac6b285d519d6175c33d8cef01de05d4129833705f20bd41828675086e0fbc0a88644886f020c62942c384aa07cc1758ceb040e35942ea84cf01de001c161817b028a05040a8802d0ce22d44595851509b607dc2ae8b568587001c12a81f3005a0bac67585d70cf633bc0ba8253040e14a42e48d650baa03bc33a8b511656189c33081f716ad09561758ceb1a4e345c677865301dd09162be80ea846b0fcc1d84207896e19ec67783690346081c0ba42138336084a104c20d029907ce17580ef048a1bb46758cef0cf614a42e48d650b9a3364270820902ee05e40bd81450282079c12a82c31a1610c421b808b03e61b0411a83c30da6098c36f4437987a054437742c385d614a42e48d650baa33ac67786f70cca13a436085371931095607782eb19d633bc104817702f605140f38d1a84130bac07782450dda33ac677867b0bae14a42e48d650b9a1754270825104b208d45208a4504aa))) (q (ReplayFast.packedGroup 6 0x1be41cf888a80df15c42ce822e8027004c039808f04ae01ba047c12d024e004c070803f025217042de86f911f613cc27a804e80e704b4093801301c21f3c01f84b902520b440db81bf0df61be427a8883025a049c00980e10f9e06fc37c803f025206dc37d84f711ce13d443686c104e613842b280f10e1e140c04f406f8026212c0488013109601bc11d803c80e316241d9406f825a049c00980e10f9e09cc42584c7023a04a426585b501d60b241a1860f00e22384061807301a201bc238846d0dfa035404788f081a3004c070812711c200fc27084cb05c6034428e85270df10346093801301c20dac17e88ea80e70474009827301d6030c096812701c201cc3e740c3825a049c00980e10f9e09cc01f84e102520e4c1cc86fd0df213cc37086c080e716d42f18072802704ac41b88850d42106c2df801304f204b43ed812711a2047405e897f037e0e6408180ff01f60a8c14f808d126614bc31e40bd89960b8c2934013802609e40958837007e1384163823b04661a844a980bd0a7a158c36040bd825620dc11d86a1045a18f426386d0802704ac41b84c70a56004c116823b0c7a1b443504013825620dc0098091883600f644286a0802704b43ed8013123606dc0958837098e049c09484cb047225cc01e84a908e211b42ff86fd12fa023e00686dc807b04b43ed812b106e004c48d81b70a5609e409388d1098e047404880bd0c3e140c00a808f1216034437b80fb0d4216fc16440138a5609e409687db025620dc09388d1007e131c16f82bf0d8216f4239803d058a06fc4bf856909ee1a844ba841b0726030c009861f01fa023c068403d857e1b04239812d0fb6049c468803f09c212e4265803d12fe13dc4ba83930b2e178c2f680730682014402a82808b2f04b43ed803f057e1b0401e897f09ee25d413c8621013d00f62de812d0fb604ac41b812711a2131c16f811d007a15a435042bf84f200fc27a84f912fe25d423882bf0c42030a15fc12d0fb60e640df803f09c212e426585e30bda0d0c2d983410a3a01441b4828186360e0c4bc4279807e0afc160827d04f20a0448d8953130613d44bf8597025a1f6c1cc812b106e131c2ff8415083625f41f086a08b2f246c4a9812d0fb604ac41b82df05c6003400a883d1215136e2cb839309b509ee0df839904f51f7e094812d0f9621f401f81b7037e219c27a86f88dff13cc2b745e58726170e2e185e506811be60938129111a038447b46a18d422602360c12702521b02350c127025221ba31ec1270252256c46180e310e1186e01783328bf704b409388eb0fbe014c49d45d785c60b440d345c58836186a2c9c02f06aa0cca235c1f908d5043604586cd021a0f022c7c4b905a216722c2c12d025200bc0234573805e0cd2113c369044d15962b285730ae223f22b2c63d11a114c6016882a86cb0d942e2403f89720b442cf8129007e1614073812701ca21a442d85310b1215922c2c12d024e132c17185850f9a164c093812d0b0a1f3401f87e90252213c44287f90476106c2c78467023a0a6c1178487095e1cf42eb85e1801e0b9a2ebc3af01a9163e093858509960b8c2e0858e8b270e642c7c0f311a5161626082d90b0a103c14d85888b0b04a401f80e310d221fc14d85310b0a159654c8a9f0a2a2a3a054c29b045d00fe01f84cb05c602a443a454189261bfa054c12b007e20dc4428981083608ec054812910fa04b43ed812711a2047416c82e3037e0e642a0810304f209f44a9891b0bfe00542eb890a8a8304ac41b812d0fb6049c46880ff01f60a8c14f808d1266256c297c00d002a20544854103837e0b242f0860f0b6603e4068403d837e106c11d8281007a040c07e881c807b0a042398399037e106c11d806f01f600f2054c03f09960b8c2e0887480e3183c20c86f8807f049c425807101c200fc20d80a8807f049c03880e1025a1f3c425803f114e00540dd823710d217ec47b403f824e01c4070884b007e08ec054c88511f100fe12b807101c204b409387cf09960b8c01f81bf0ac900fe03880e10b1e049c1398531098e04742bc8711007e230405488f90dee14ac29e886d0b2623ea054c07101c2049c01f88c1023a163c139886911ee15e4350871105b2130429785a10a561504478846d079100fe08e807101c2163c139803f011e212c05480d48a5f01c413980e10a62049c09482d905c621b447d80f10b2614bc27288c10bae1bea37cc01701a9163e09385c110d223da054c12700e2038426582e3015217042b2c0f311ed02a6038812701c2212c09687cf002e238400681e704e6131c08e812909960b24281809f0dfa02a436e88f0815304a409580a880e30a6c03842d38bc601da14dc4b905a2167a038c12900e2224426082d90b12103a038c1270252216414d884b04ea2214447823b08360b4c2de8129025a1f2c09388590a6212e408e84cb05c60b4454c859d045e124c2b280f3111a06fc28a80708acb049c0948859092616f409687cb023a21a444681bf073215e403786f90b1e1592442c4c705be15aa441c5870b3914c625c82d10ada167429843f98b8a17a41fc4881825a049c3e681bf11a51fe6093812911aa038c4404703824e04a438147e9824e04a409587e901c61fe2437c88f01c223e2436c0e108e623ea425c127025204ac40280e10fd914c626082d90ada) (q (ReplayFast.packedGroup 6 0xd4a279c1a509e513de1d680e889eb09e4228844b04f913ce32180b489b7176407644b184b2335a13cc33504f20cca257c55d07e613c20c5c18b1aad12a61058d36893b09641144489833629f2243c19d14f90dae243808b06d50ebe04183ae88e7020c23944879702022461b43e1810a0f82240c081170511ce0428c4488e317b42e34467810202145c7446381022e7222ec0851901116e0ca86a885c305fc12c814705c2348220dc085083510e612d817887eb02141fa443581022da220dc08117490fd60408b6a87c3020435743b3810a314a1d7c081170106ce0aa81b30b990e7e221825d097d0e5e0828d2d058d0e4e0428083186d0e3607685f90ca108a60cd822886d7021c5c743658a2a055c2b084dc86a71904341429f86c60a7a14bc17f052d0d2612c8c4286870e8c291434181062d92163c155058d0c76355864a85a7180434242c981022d92163c20b02990b160408b8685832f0c0ab8bae857f02045d642b7878a20fa153c15502b22b32151c443107d0a76002829c853f065467d429d80f233ec033829b856e045a148c4410cd2342a140c15502a62aba13ec02f01fe0ba41ba833084f70cd4198849508ee115a13cc37b01fd011e094812d008d09d62c6857684e7097c2bb40ff869203fa138c57f05120eca12bc335108a1272122c49b022908e615b811a832304ac09480a0831306440c4826c84670964691422f833a1ab2116c19d0b9907a604581e083770aa413441b988ea11ec19941b782aa05b20cfc4270acd05b610a814d0d86147a0b4c1e90dd1059e229870d02731c4c19a41258d66078208ec441107d04366c683b0820b07a43724103887e20fa07fc35305d103ee22b801281e3067409c40eb82461712072c2ed0c4901d620a807481ab00bc3fd40d3824a205a068c30f0fcd030e002882281530e1c082409f82d20b740b3409180622092047c4950e09023621383e080e700c4413407181160efa037c47f052100fe04381e0807b1174258845a804307341cf4017831e0502009c129024e02a401e8013002e0394093812b0252039c3f2823b083604b43e385bf007e138408e8575090e0a74010885f08ca09d42ca870f0e2212042bc8393073206dc429885b09ee1bea010c017053a004c2438575007a0394093812b0252039c3f2823b025a1f1c2df803f09c20474010846310a613cc27c885b0df606fc138827b0af2134438d88510b5e16b4282854d10aa0bec42b4021807e004c00b80e501ce01bc14e84870aea169401e8127025604a43f2823b08361cc409687c70b7e0b7c08e82d905a216dc25783f5075e16b42a7854d109a215c03885e101a602ac0104071824e04ac09487e50e6204b43e384c709721024055807280df04a409681270f8e0e4c1cc885309e6216a010c21f0b12043200bc03d0b7e004c01f812d024e047409487e9083608ec00b88430042038c23387cd0b1e08bc243808d0026049c094803f002e210c01080e30b1e08bc243812d0f9a119c01e87e9083616fc270811d119601bc2f2831d05fa233a037c0130042038c0938129007e005c421858f045e121c233803d0fd208ec20d85bf119a01bc0388127025a1f3408e88d307320d9203ac0d5079217ac304406f824e1cf409685e10f9900860098129025a1f243f48021001e1cd41734021824e04a401f80171086163c1178013109e122409687c90a5600f43f4823b083616fc270811d004201bc43f8075058206dc43284f709ea21e426d870280eb04a408e87e9025a1f24093884f091201bc43f82a7013e0e4c04886ff10f101be0df8399013d008601f80171086004c21c843500fe2a0a00bc129002601bc07187e900ea118c230887b002e004c03780e3025204b43e480bd10fe0e640df803d0fd208ec20d802101f2034c169860c802f04a400b8878804304b409487c9073206fc0104017825a04a43e484c70996003400b86dd10ed01d60968129002601bc07187c9017a21fc1cc81bf0e6a122401e87e90476106c2df811d095e06e42f0808f00e9027e04784af037201d2048c12d02521f24270811d09520e4c43c84f709e6067c38185790e221652038c4f70bee1bea037c4cb05c601bc00981270252213c233812d0f9a00f43f4823b0b7e00fc270811d053608bc048807107260e641c688cd11a6233c27b84f30fba1bec38188b304fa1654152824480e3004c0938129045e0244243884f08ce00f43f4841b0b7e00fc270811d05b21304240870f01e201c4381409185b213042b683b30add023600b839706c901be2938880807b00f400980e501c6049c44288d4807b004c442812702521fe4073885c8027131c16f80130ad61a82009c03f002600f4094808d058a049c42c812b0fda0b7c168841b00de0244069406f802600f43ef86c1025204b43e581b710ce00fc43e81bf0df213dc443846f05821384304857d00de1652047c0f9020217f4069408d825204b43e581bb10c606dc43382df05c600340c7816c807b049c0948013011e00f2039c5e101a500f6095812900261fb409687cb007a1cdc0078d430252004c39b84ce807b00f4094812d00261f2c039812710b204ac3f682df05a20234048c0ab015a088c439408f90b204b43e5805310c221aa037c56d09720b4409381290d82004c037887c80e704a4009887d025a1f2c1718399071a) (ReplayFast.packedGroup 6 0xd54256812d024e04a416c84c1025621a430588050f9e216447b8399037e01dc2fa8d7b021223ec2d0852b00ea020c51a4075871a062c10280748c1701cc4e980f90959099603980c305da274c0098251095a04b409382bd01f200443e740c3885e09944e980c319e50996017804702f6013c1aa84ad025a049c16c82d10c4e182c4dc80110fc628d413280f904b21f32305c12d0256009450d85fb82a217de0cd8d010d0502b645c80ad104110be17682e6809f04b4094804f085e000a2ebc25f14cd0cbe004832e8a9703e42d3874c895b064c2a5802f13da04b40948003009e0cdc01689c713e20da4256454b832604b409480470a9627aa113c085044d0a4e34082928a97182c0014353906202bc4b342bd8326274c15e89ea826f055409b432f844e26e20edc32f0295064e0c9808706a6004c093812b018e076c0c8435383260d4c043811286a712e4260835308a9003e0078d60885f00bc41d437185b20b44229873686a70224093812902561f2a17ec1d10f8d089e094812b07ae028a10dc34d05e906f62208a4a81f712e407d4193810220e20a3c2eb149504fe0cd8d66824b0da40d1804481fb20c4416854d106501960a8813f024900ee2ae84de801f336c351400b816202cc3f9400383260b7c16880490a96086c16c8265002610c417180650076000c097817b025a049c265812b14e228ac52189f101e60bac0a38259041619043eb8829118625746838d430732003c07c80fd0646002c1b84065831e000a01dc1930092064c01d82e305a206a409681270a96089c03281bc844f152c0c9803b02f600b44e689d1138e0674105869e837b27344e8857d138d064e3f18002809312e426087dc8077132c17180490a4e00ea024c4b9099601441c182e305a206a40bd81270256152c02480c71072080c0c981e304a2089c21781a3037a287c2208a22844f12e426084548327080c0d1817b02ea18ec3208cd91a0e076c69b8013143e10c43f5404989720b6426082d1010e17da01dc2d10972167c0d184cb00a20e0c17181a9000605ec26382df024e04ac111803b103e22dc4a08927015a27b411389f713c60cdc2a7820d127e279c2fd86570ad1000e0bd84b905be04b4093812905b2132c17182d10256064c00185fb06a6091c024802d0bae1f7c0b182ff05fa0324293859f0d221f6c0d184c705be15ac01d87d1127a240c49f84d3137500ee16f82d1044604b40938369007629d440c892c8fb728444e08a87145600243ed47d1825a04ac40f87d1002a240a3efc313048d17ee0968129000a0122217c12d024e10bc2fd46918d2227223eec4550f8d1f6e0cd81b286a7000c0bd883b005a274c5258a0505be04b4171812b06a600243e489b886a70bac1a98a1a8f9703241db80a280070b8c16c819306be000c4dc82df025a0b8c09587c982ca0092001c2e305b2064c1af8a05001205ec19b82d905c6064c1af8a4b05d6000c6a186810c821f222fbc2650bed1f26685817708620944009422793e2089c4e347c785b20b4439b469193b226d44e6819d0d2210ca39bc26500250f8e1ee83e305d11cc60e3816a8e370f942a346f981160ab437c471387b2151a211c42308520efa065c2b3019604520d0c1db03411c46154822280b7361402d46e983ee1ba2312c2b30c490f461e883c08e1f0964112470585da350a23ac47509320ba2381cb43088a2d6237fc6ff0882110c63e46ff9912111463844ab895611142218bd88dfb022c1e042578372095a37dc679003e011237cc2b303c91bde06b80c88dd30a140f1426d8562071413646e587aa0efa09cc1390665095e20e82568dc311d420e849505d11b7617b82f90fde0f02252c0cb019a10a425282e88da3066c0d18c1e8d8307fc0a1423385d608ca1cfc2ed073d1ace175809684f300bc13c46af85d6000a03ac46d00e912d625a82f8814f0214053431d841e0c72354c5990b010136002804c8b17162c35446ab859e0992354c17b0a010c7618e82608d43020c62746698106311a316c5990a01060e6758d2719de345c31641738306079c0eb864b0c9a336467781730295060e0a1814502a205ec0c1814a8cb70fcc0b64643893e120a29ac58b0aba14d2304c5a7063d05862a281610c1101360c7881b06aa013231ec57d17c9189611f821c8c430aec2cf461f8056009c0e581648c1f05ec27f45978b32165c421448984b212222a4c5990a9118361068d36891308342444609884e15aa2fec25d102634e469445f788aa004a2f6c0f901d917960a980c084cf082c133448782a2005a133c25b090d03ee16884c105b2099c07d45e3833a14f2162c0830589136e0418b28857b03e426d82bc821b1ab41f9810c845f359466c822e8bc335b427645d98102020c5c545c7810631b22e2c081173d17062ad865a8b6f020c5e445b599de05ec0a345b381022c0a240c083090116be0418bbe8a6f351c29b45ad8b0e165e2c08595855e167a29bc20b0ce614dc0a6458f8a92150c2bfc2490e0d15f612c820b19c114be6ac8cd68683055429742c98682021c16444f381f20da4279457587d202ea2b8c083076515be07c8259034606622b2c08318ad158e0418b2a8ac303e412c81988a7b05fc0ba452f865e13ba28fc38106f20ba228ecd0b0fee03b21c6c38d03b1140e6a386a289f30da438443539a86))))) (q (q (q (ReplayFast.packedGroup 6 0x355436f8637037210942a4c37f00e514ee12f85ec8a63055c275452b85da0bac62245278a4e31742228c448a4f11042218c508a3f145407c8748838b071429244fb841a13ea28ec6350d65141e12f819889fb110427c44fb9a561a2a22ac20b08a913d619b8290899b055c27742dd899a0b7458d44cd8336068c6044447888e01ca263c0b90c02053a257c083081104e6044813885c70bb425740fd805e03f2126c24d05c5029604280a483430aa40d0447983f21c6a174c42505d109c623c8270894f129c3104319848e0d7c0c78017063213fa24cc0970bba056a22ac20f18190b760ce8b3c83fb028c1e1410985ba04242a485990a8609240e48527098615aa091c49f0b2901d61cd81fd00ea1aa2084c59909f615242a1857f09320d542a485990a86092416e8455055e042206fc123091602bc06f44558a9216642a182490c26115224cc5990a861524124856b0afe13ec35484b30976131a22ac5870b06126422a84bb0ad511de23b849500e5085e17682168997067413242dd85ba18b42cc84fd0746150c2cb847700e61084263c61306aa1152262c6ab0a4d0b76316859909fa0e8c2a184b305b90af61f882bd15c1125e24b844b06ea01ca260c4410ffd02960fc83d9014909f60d2827c89730da435d87ea896b027401344ad805e013400340b386f60dd40c583db01660be214dc0d7004d019e033829b00d1129623484a48543154c15044a5871e0cf216ec56b05ba149a238c1cd02c90fc655e8bd102ae2ec20cfc53b033d0a8615083f0875311a423841cf8752073c079437986f20c3c181439d868a01ca07ec6370dbe35541ce80fc811b109c04682c303c112860d2884087830f541e043cf88020f3c039407f88a601fa063c0d7018d11d60fc81e08877078c0f082510406003a21bc6030de110260fa81e3017a0782186c25906190fb624a84588007020c001418384b200040c14265842a09921f3c08b00050b2e01883ec825b00bc09641fd892e0e6c0394129805e04a207ec0fd05de114419941c1848607f20d3c1c1034e0b340b54201847a0874165820087c7083435f424b849605aa1edc2f505ee0e6c0c5410b81ae00dc085403b841a00ea1b8c25b0dd90aee1e68072822f0aec08b4353892e0e0a197c3cf05f1000e0018656863f0f643094319839a0e9a17ec2ad0235045e2538116817f02fc00342e988f60e8403942e38ad2027c0b581c71ad50b7e3688b1e85b310fc68f42d19a2e1a6426281d71aae14cc2bb40778abe211c03b821a85830b040a9815917f10af60aa8ac88197032c08c429988960cca149c1cf0a4d064604283d703210a1624b831884fb1ab413cc0f91b0d09b624d84a1020d09960a786010175095e1b486fb0645089e2d3825f033a0c7a102c0810ded07ae5768abf15e20b8456a41bd887e1c220c9c19b033106460c883be8007000c374419180061b720c5c00307c50626001826c830f000c12b4139800604e20b3c00308e9058e00186e082bb000c25241478006147a096c00309e904ae00182788253000c0b340ff800603fa093c00304f90426001818881fb000c1ed40d58006035207dc003030d034600187ee8187000c25a40bd80060a12059c00301a102c6001870a803b000c00e40ad80061ad2051c00309990256001815c80ef000c04a4075800607aa039c00305d1013e187834505e901261a682f8808f13ec28081c9074d004e34286610d59002e3f88453000a0cd2001c04705b20b4439b800309721304009812b000604b40858193098e12e416f82e30092114c204816b001501260018049008f1f8c25c8193098e011c204812b000604b408582df05c6058c005c2df05a2064c11184b905c6167c0d480bd009e01dc03a80730a0e002a03bc4c705be15ac16884b90b3e12b403b882f1252259c482850709a62a1a03bc4c705be15ac16884b90b3e049c03b88b11192231c283854d153901de26382df0ad612b409580af06a603f440784d31519013e25681270256013c21d8834801712b4093812b001602b2039c4ad00e628aa03ac4ad024e04ac41780b301622032039c2151539013e2568127025620d405980b1100d002e25681270256002a024c22701f5011e11380028027089c22a400385be04b4171812b009210c4009804f0006011c0de8005149e04243e3404f809e00bc1aa862700e61f8c51a4073809210c417e401380260d8c0398a4b0a62274c1b48a5e80e7004c1b18049086215ca009c0751496004c027835514b612b409384cb05c601cc4e980f914be03cc3a4851514a9004e03a8a4b0b9e33bc024843100260944352858480eb013c19b86af0525012602489d3005a030c03b40498146012452784ad00a201d4051804f066e051c6898a4a8147028c0c589d28147013c016804700060d5452d817b000201245278337025204ac04280a307b2298c14c8a6706e21f8c313418b8092293c0278337095a0b7c09682e3025603e404280c31496147412c8a3502131f8c50287c9065d030e0248a4f010a044a03ac0f900ea0af412885d708a6004a03ac049149e049c16c82d10e8e114c2eb82690e79012602484c100ea0eb425c845480ef000c023404980ea0eb4009825100ee020c0244077875a131c09484c10256064405181e7078a0f9c21b81f9146901d6017800704ca030c0098251009e) (ReplayFast.packedGroup 6 0xbb41f481f91906169c3138c02825712cc24a812a861314243be41f9801a190c0e2840107fa02ac1808309006206ac38a82dd0efa1ce42d381f886130cd4198858500ce06ac38a82dd05af1dbc390877d0e72169c02a8b3c859f18bc67786ea857319bc2f583c685630f5c31141c585620bac0e28c7b080a2e340a882eb001a31f41f482eb180231dc2d38626856b163c23f869c856306440e2c2ff0389098e17682eb19560124652800d04c632b20e2c2ed05d632ac6518603009232940068cad056232a4404858d0aba1f041ca847d03890ac62ef860284c7329c32185150b4e1efa0e2c47f05e506860bf85f682db0bb4175819d1821003606182ed05d602ec60881a105da0bac05d80c3194e32ac0248ca5001a32a465188090a2a15740b641a185da0bac05d80c3033a329a0b5c16b0f761e8c26a875882d705ac3a984d10ead05ae26b84d30f41048e07c873a8187033c1fe840100e6101405d800d00920bac0e283b702d60ad4091859f0af61f641668693018631e463d8b8d186a083c167416b8092003420081c507720edc1fe8405017605ac0c8858305d631dc63c8c7b171a098c0d082b905d62e3463d8c01042a0ac4078822085730bac124823d05ad06861758b8d18f631e42c185690572068416bcc01042a0b3e3c5878d0a5a1e1a131c2eb04c630d40908c0085730ae411181e885730bac5c68c7b186a087c10782b18f1a1e1c299877e82d701240068401038a0ff403985a105ae0b5400683fd0ad201241db80bb0a4a05ac18782f682d70bac6398c7718f231ec3698c748177003402480bb02d6100422981c58daa048c358416b81760034024816b009e07140398495093e1b5210dc37d0c6d07163fe816b85da321c1768c8300923204006816b038a202c63f88090a2a0d0c3dd41c585da2cdc0b582ed19060124640800d180631fc40481a50a2a05b63bc81c50f7505ae176800d094a321205dc44b0176160409185868177112c23f8301065901fe66d84ea801b02ec03f800c82c706742ac400d893e0124175830105fe167c25382cd059e0ae438385250bbe31d46398c7705d614543d087490eee1eec3d684170922135c1c480590eae0dbc0b5868d001a179c184407f80fe03f405d849f00920bb464083011906167c2538c7f059e0ae428a85250c920b743bb40bb82da01fc10d82eb02da31ec2028b8d009231d41f4808519e62cd407c80bb063a30d205dc2eb0116001c63b816305d600b41f38b35179a03e40d1853d017617cc320421b832205b60b683ff0842107c261804905da148c1038c811906321c63f85150f7e1e843dd854f09ae1e243ab823f06021eb4111850b05621dda0b6c2eb05da086c0968c70811f0d2c1ce404988ae023c0968457011e0d5c200834702da0cb42238385076e101440587150c86012427082eb05fe0b740d5877d0eda1ce43b587710b76124c08f8411075107e607c8b3c82db115c0478357080207e40028405068e202c38a864302da0124270836306ea0bec195807308be0f442b3843d06b6326c5ca8b3d086e326221ecca1193e2e645a084378aba03e43a5435b86b6169c59f8b9703460f6607c850686b70bac3d5874d0f4a1ee43e1838f023e10f42df84170b8507e61a3857f03f20cc21abc04905da32240478c8306ae169c3218c030602067413d877d006206aa1abc2ed0092321a1a6c25f0dd619f42f641f986ea111a0b6c16d009232320b6c1f902da01242028b9082db05b40fcc0490a7d05b6055808f0c86012422b8401068e202c38a8c8b191e152c59c40a584d61da2047c3e900920bac3018405171a31ec052808f18f20bac639855d086e058e10a8c00811f01243018401080a058c084808f0b2d058e0248603014a0bac63d8405171a0fa40b1808b08ea07e410184370ab61c4a067c4490d710296067804905d6029463c8c7318020bfc02482eb0c0631ec2028b8d07d205b40a8815700562b72052c0490c060f640248603019e0424052816380920bac3018405171a31ec61a820f18fa08843218c770b4e1e3a024c45705d60bb41f4804902c60d6c1ab80730cc210042038b9b043632a417f82ed05d6304410a8ca30aba05b421b815102ae033c0158ae884370bfc2ef416385fe0bd2024c049069a013c0b1832d05f6086a18ec25906390cbe1978072886f02e421b855688af107c20e82f708ae0bb41fe83ff19062e3c64383e90996300a252c55d18fd115e17683fd05d631c42c982ed07fa0ffc1758c71171e115c1be80f9166d0ea61d484a488af0bb41fe83ff171e321c20e8421083e12cc25d83e905da300c07b82eb18e2115c07c8109166e32140188091101601ac0e18c7f0faa15740b687bb09aa1e8a330c4011955195e331866b107d187e1898623013a187a310c6350bba175a1f8c3130bbd0af615e83f10c4205646024447889a111a1a8cce70cb10d1e1a8834700e50d2612f83488453096c1144559842a15643564627842a1bcc2acc6c30ab118860a983f08c172c9c0cd8bf286db12441b64135826a346a301c2ed05d631c2212cc0f087e300a0dcc1b9084a01ca09fc155027d018606b829b0056072c0308165059a0462300c259071917d60cd86ee8baf35842dc86a28b9f083412d800e8b2b069413c84a88b0b0e9423b41db8336076a2bfc84506660d44039455f800a)) (q (ReplayFast.packedGroup 6 0xec1a98106806f002c1758037171a0154600803b166a0bb46388c7b042a014c04582210245014e005803b05d62cd400a8c0118ee06941818037171a0bb463883bf07860ba4218844f069a31f201bc05500a60bac0058015180200ec59a82ed18e2022415580c9019a31ec63b8423017e0efc0d281fd02ce00dc63e81ab05ad015600a800b05d60bb46388055171a0224155830309360ba41df405580160bac63b800b00760bac59a8c01034a02ac1768c7118f6085402a826d044206ac3b340558472046c159876680a704e400ac05307360052029c00b05d60bb4638804907fa0d8423b86b8802b002c17582ed18e210145c68c7b006a00341f4803b166a0e141d083a3074a300410a80570d6e0314073805f037e00543a0806904c900560298055098e1d543cf8015083208dc2ff405f85d61c9c392871f02561c742d186db06d9015e10a87850e46015c1a1403b801600ec1cd805f00c6019c024803505f610141b0867f014d019e02f861300760e0402f839b08f60aea031c03b073605ac02f806307020c4404a806e80bf002c02f860300c700ec1c083da80bf002c01d860306220d740a3403b8016006401d81ed0a5500ee00580190c06017c18182ef0075017e00582eb05da328c301816b0746098a01dc00b00320bb41758cab0c06328c181830506263044574820d0d7e137c01d86310ab632a468b86bc8037006c2b582d50492200a00dc54701c6150a00cc08519e5002e005801900be006c083844d00e20ba418140418b4e1df2005c04100be006400d800b069e018c1a4826b00cd01a602c80570e39019e16e876880c7010402f803100d200c4020805f074a01ac028804100be006400d800b069e018c0558111021e0344205826b05d60bb41a487690f261e5c24583f70d4e17c41b9850b0b3a1e72031c2eb022e09ac1a487690f3a1e4c3cb82a50a16122c1b986110e3235fc150854d0f021e6c1598243043d010602f80190272006c00c805f00da1134194807900160d3c223840b035601441818811085610b403883bf0112019c0e1829300c601040d4834904d60a5439a87950f261e5c3cd872f0f321cf4236838b0b7e037a068c44701a1018e031825480f3017c00c8079060502463da85050f6501e600d83a1062e111c036c2cb0355006e1a7805f05da300c6418171060a0cec640801b032a01b4165853f06ca2b7c03c83170122126c07f406d8356006e1a782ed00be0cec64081710742320c0c3801b00f20b740364187869e0bb402f833b190205c41d08c831806345459b81a500db14fc29185150eed006e1a782ed00be0cec0178171060a320c601819d030e01b442482ed166e006c63f41878ede01ac0e784a703021dda00dc001099a055c00d417180be0064181413987420c0a095c7270e52141439540e78f5a1d2402a872881c70a3c207406f87ae01ba02fc05f06f60c941cd801901a20c9402f8019079a01ba068c07308f60eea02fc05f0ada0df41bd82ed069e320c59b8c03034a321c2d381ab09061df202fc34f064e0c9400c80d100be038c09c810706fa0dec1dd8115084e10a411081ab0ee61ce43bc872d0ece02bc2a88b9681c70df416e405f86fa0bb46418c89166e038c0d1812b0b4a0df41768b3719060c941b185110dae1b6401c85dd00be05e407387f50ee904ae1be837b064a0e6c2c4811305da2cdc641853f05da0a1c04180810b26119c22e84c505fa147a071c019064a0df41768b371912320c1b18c03190e0694095858904a2061c0fc80e301ee064a071c1a501c61d343a2855302e107e61768c83166e300c0d281ab0e65061e1768c83166e300c0d281ab0ee904ae25387f50e721dd4071873281a30dec176832507360064039847f08f601bc2d68c8880df02141de401985da07e400c827b19050066176801903f2003413d8c890b4e321a021ccd90d59006600c800d0c85006609580490eca00643df83a30dcd006601a875b03f20fa400c832501a21ebc3d284d50a7e322c6468c05080a14242ac8b9080330034095876500de1f1401a875b05da1ee402184650e560e642b982fb064e1e940c3801909aa1ec41858411057109ee200827a82570bb40fc804902560b0c13d8c80858707e4095817b02fe09ec01a82ed02822f3a13dc3fd01fd08ee2d3855883f30d140b5c2ff02d507160ab8c1082d700d402482eb05da0bdc20e847b00e60d3c1e78407194630446558b9b042a148c0b582c30f121e0c26a875083031414184417d89c61d82093c04f088e0cb201ac03501aa0712075c19d05bd00d600682ed006a03ac093817d0c86321c2d38181166e068c0d5877c830307140be800d00620df413d417d806a05f409380eb001a10143218b97063a169c3df8515172105f602482ed190210145c94127801a0bb46448405173103ae1768c83080a2e52054c2cf029500d60e282ed0152321c1fe8401024e00340e282ed0152321c20083fd19420bb46438447193603ac07f803506c60df41ec8b3e81d7067460640a9838a0544006804905da0fa40fc8c9719120ff42008347024e01cc223845f181e32745328a690de6189c10a819d0c5e18c42d485ab098e33bc25b84c902ea155c0c0817d047603ac2bc80ff0a2e1a243d3850f01521eda093c4bd024d0d1e0e6852486870154132431d839a012429241f982a2) (q (ReplayFast.packedGroup 6 0x340388107011a011c63e80f10092143c28680410c5a13fc2808c7904e2166c2ae81df0ef208f40c4404985d600dc0078c01008a30d400f808b18ee003407881e700e20f146398c7b002a1b3c36c85c90c6a14e42e68c7903ee2f32023c01f05d600dc0078c01008a30d40068107086231ec63b8035002a169c304850d04a21b640ef863519f90036175800f006e31ec6008c77003e00541f4800d080a31f411d8b8c808b0054007803705d60964172820d18f5010600f8037001e0bac63d8c770b4e31f40618363006a31d402087d30605010600f8037001e0bac63d85a718fa030c2d2800102f6015c048819f0a9a1eea01ac00f05d600dc6398c77000205ec00585130a2a13fc63a400185d600dc0078c7b003e0bac0078037002a05d431d8cd9006a31d40208b8d00023004639814b029e06cc0a88203041a2f340a0805f186a050c0f786f901f500d6175800f006e00d40228bcc80830bac0078037002a0102022c2eb001e00dc00a8001180206cc6394035802a05d431c8d6d006a13b4175800f006e31dc28a8c7280831ab46004035802a05d431f8d17006e007c00782eb0082079c01a83c5008a31f406180710e1e30d2022c1e7006e003c175858d18f207dc2e88c34808300540ba863f1a2e18ec66c82eb001e00dc00f80151802053c10181e9186a1b1c63d40358c721724175800f006e31cc01a853918f500d6175800f006e007c63c831f006a1b0201bc045003f003c17582ed0c06007c5ec8ca7063200da00fc00f0c06002c290800f05d60bb4651801f0c06002c574804702f605fc6528247061e0a4c27f401f801e0bac17686030016007c2908ae9194601045ec804702f600b40254047802a0d440ba4041801e010418c86028083003c17582ed006e329a00fc2eb001e0bb4301801f04de2ba400a8ca3038a06ac3a7401f801e0bac1768603002a002c0a8801f0a420c145748ca30082144c26e86c90c6a1bbc6084041801e0bac1768041194a002c00782eb05da180c29081511686005460881a70bee01bc3b64041801e0bac176800b02a22d0c27f817b0bee304201bc00f05d60bb4005860319461484574801f060a00546528365182100863078658803f002c00782f50c05003e005880b01aa003c176801f191200841bd81ab05da32246418015190e120c020402185da003c641800b18060cb46438431044d007e176800f002a002c05d8021003e06ac3b687710ede1dcc1c3848b081a0be45268a5100e9007e06a837b06c6008405d82ed001e00546418b37006e007c07b811903320ab415982590c2d007e1768b3714a2293464180150016011c080804904a205e431d8d05003e0174287839903561dc43b9840d00ea1db2024c2ed166e011c08080ab14a2005400580490f2a1e5c3c88179081a18ec1fb8d050bd2034c02e404981560bb400a825901c230dc1b580c903c606ac04c8732808f00540d58738806f0bb459b8a51149a005400582eb022a2e3c07c851b0e7e1d143a18d05007211a4206863b0dae05d428785110722139c24685c2804306ac007800b005e0cc41ba837b002a06e43b58333092e109c3bc82ed0042062c63f4021802a134426b877700421d3a007c00b1016003c05d804e801f003c0d580690126002c01b80470d9a07a414481ba801f002c01b81ab008e00540d582ed001601a43bd800f06ea0dec18087730eda11bc2de810708060cac22387390372102c2138429023e123c241876b0ef21cb4033877c808f00541a480a4801f011c005801503561dec01b800f089a0cb2007c00b002a1db43b7838708de16f4175806b0eee01243ae84e904fe296464b8b3b067a301c344825f001e02a411581b50af2084464a406b801600543b684e3192e32440c0825f00d61da2024c1c90a49011e0058049008e0c0a034c00b00d201b2037c4e70eed01a6005806907a600dc1ba844707fa01c41a4806e80eb0bb4234861480df002c1e9806906ea111c40583fd00e2005413581ab0ed101b6017833080d70abc2ce40698016186a033c54d015e0e3c1fc40578016015c03384e509d21e9a033c00b0f52139c3de406386ee152202bc00b0ec605f43af403b8abe33ca01bc03b006d00560058057002a0bb417a831100c6202c01b80ea80c7015c0058d1102da005202bc2dd00ae002c405405785d600540ce8c00802b0bac00a805718ed017e0448a7e80af0054005880b05b901560178076809f1c3400287f0808b0f5c00582f880770f2c18882f0806f013c093837b065d00560c882eb05da329c005880b05da1b445aa400b80ae0154175800b05da00ec01b8b43002a017c18982f70606329c0c68c1119560694022814f0c1a1ab4101852b1736021c0ae404580160bac176803700aa017c00a83130606015c01d8383094612cc6088b43194e06941a9836305ee0f14655818d194618ac31785c9096e02d40228ca5195a01d42c085351951017e00a803700160bac1768ca300be0d7c6528c1100762d0c65381a50a2a06ac3bb405f802a0d7c175800b05da00dc5748ca300ae00ec5a180f31002073460881c503361d3a02bc055073604e202ac01506b205ac00a403783220056005803b05d60bb46388037073600545c683530555014e2448c7a802b0bac0058015186a00ec59a849d1801005601b839b002a002c17582ed18e2) (ReplayFast.packedGroup 6 0x85c0418b30818b16cc06285d881af00ec00380c901f6040c06b81931986147416340d781ae106a081c0d70882040c10580f90c01040e27e82be81f700ec00380c901f615c41f081550aca03fe1b481a504f213ba07dc03b000e032427e80fb02aa176407c80f30b8d03ee01d8007019213f416280f919a20fcc3428a530ba50326064800901f603fc59a8b45155602041f88aff072e2d2a07fc00901fe17146588c7715de0e5c1f88cb881ff069407f820b095218c468b81d5026600da07fc12b08c503ee26d866908e612040aa80f90d4203ce16986f2819303cc07d81d10102032207dc103023d03ce0798b43168a05540d08b4881e7047c07d866880ff055403f4053956213ec5594007814a014c00380f3003a2aa2079c053000e0ac405340c995fe2d140798b28815b0964064405380a602b400340d7833609640b585cc815b064415e80d6803b0f5c00e83590159014e00380ff00a6032c2448191172e326c0c9c3690b29014e07f81d1000e00ec0c8805281ff001c07f82b1000230e207fc03b000e0ac406582dd032600046458b9106d206a407f419398e6031463b40d7833600da065c2ab080a035c0c3844f0195061e202820482d30da413e407f841601e2003c0670012001c03f8aad166e0c4c1238b5116a6030c5aa415b84b202d203fc00700ce002401d807f155619d4554413188f211d40e085de80ff001c03f811b014f2ce40aa8189167901fe003803b166a1f7c5a28b4702aa01fc5a44007814e019c00480070262122457b4131814e001c098819b04b205e431d863f19b2345c2e68d2107e23312098c489190d001e01d8067014e05a40048187000e2b5c57a819b007303fc01c8d070972011a003c00702621f7c6618193199104c60048187034a0da40cc851b0b623414317863b09de04c40ad41998fbe2e940618ba6830f2ba465387df1946030c652416987f603be0cc803681b7066c18640a782ca019c00480a709fa06d406d87df0002333c0778cd081b7000457c40a78076066c0298187001205a42e686311a2e1f7c05380da80a7014c61a41b58002322a0c3c18d000232ba0b4cc730fbe2baa08fc11f1961046e2908623078a13d206dcad515e205a4579403b8252036c01d811b04b2031c5f3408f80de04cc03c4063811e114419a403b81b6061c01d80311a8a0b2c2188b67042e2f5201dc18700c6130c01d418781aa061a0d9c157006d061e08d80db161a09640d3410384b2040a08dc11b01b6061c10d8bbc830f357408dc0db02360354586411b81b6061c5e38bc3177a18dc02a836302362f120d8c19d00ea16e402340ff8c6619042eb4063805e018c198833508a203fa031c02f06fe018c07f8298835b2c041cb8b56835300e428d41a78336011a0cfc25902450656041816482fb04c402b412d966212c45af40db825a065400480db033e05f4405821b06aa0af403f8ae2833f067c572417d82fa04b40ca800901b6069c1a783110c360bcc21882b6834f2b840008aa881b700bc06d80d5034e2cf464d84891ab630f20d3c0c5191a356c0908c3883431c1431984ea811b0944046419f869e0c441ee82f281b70df42598113062e036a0ccc13102e10656217817c832705540d0418d82fe05c20c4c19d006d061e0178d5a83030964093417d825200bc6ad80d5186e321c0908c8281b7036c14e411f82aa047a094c085025101fe03f85e281e705540794171826a1a0a046c155011a07920b6c1a504ad05ae66d817882cf0f1409f4043808603420b2c621014103ae1b480ea82bb0d7c16d41538c5219720a6c25b0245052e107806c8247028403385dd024605da066c0cd0ca105262ea80d0828f0f9409fc35f05f104ee0bf81398dc6028209ac5dd014104ae0aa8036824f06740234001800204fa091c0010269047e00081da8237000425041198002193a08bc0010931045600084be822300041f5410f8002191204dc0010135042e0008252820700042974101800208ba07dc001068103d6000829681e700041b340f1800213c2075c0010361039e00081ac81c7000411840e1800214a206fc00119d5034e00084ce81a300046b240cd8002350a064c0011a31031e0008d32818b00040aa8484818705fc060c22d19b6352a05fc2d90cd6040a05dc08b1a220f5c37a80f500e2100422c409787aa1b941e082b507d900ce00080970c52054c00480330aaa04ea05bc431055502d60008d22815f0c1c31740a982aa01e2053c3e5021102460488144804707fc6b585df00460242052c00900cd02860008096813314840858d44812b018401f40078626001a049c15700f102461f2832105f10236101807880c30a6c0308676800f0a6c33b800700c3072c11f8164800f001c20980c7080e018203cc001018100ce00085e4804b035c6a28413004a080401980a080eb0004127406f800219ca034c1f500d101b600085ca80d7000429b406983d202f4366402b83d21b341548223047e0904015406780020b9a02ec4050826081415981fb0439015e00080b6809f000469340498346011e0008cf0808b082c12d8d3102990106106820b174100de0008d66806b1094600401f833a32ea00ac0cb0191003e12c825f18d1003600081490c3a0fba005c50300030bac0058015001e007c01b800102f600d463b8c0118f631cc0228c350116)))) (q (q (ReplayFast.packedGroup 6 0x97400840098052002c0158009004a313c0448ba0801300940048041011607d421d4041815600ac012800b189e32ec020807480570024034800b004a00242448c4b0312199c08b402980d20022012c00900d2002c004810b17e900260c880250012022c089402580162f340058c770012009415584310116002c0148b4d000e2c745a78b45011a039a014c0250012100c02f82030016043c6004025801631ec0058b35001631dc5c68025180100460668d2880130214089800b00122f745df801117650026005800917ea312c59481a5006e05546234025842a043a004c00b0052019c0048b8d004a2b72014c00b0052300463b826718f9001e58e8007161d00a6094800b180201e45ee801d977e00460908bde80170c6c005801d002202ea00ec01d00d2002a00ec01d00161a6c0658093063600a420282ab00e210c4075828b024a01e45e94029812600a4004807901822b9c0b48ae480532d9c5e9816917a90076158801c804f097c0d3401d803a002c201818700561bf408386b9079a00a420082ff00e601f4013402b886200ac58d8b41167e089c59e402b8016022c0b280ee8053022c06e809d03c21c44366401d8016100c0c380cf00520ff42008073062a00ac0fa800b0806061c067802908020ff40398315005601f4013809d003a1bf2014c08b00e20f340fe831500fa12d4015401d8862002c201818707fa0c0417f80a3005601f40f8802908e234341d5401584b2011a005c19100150046042801c80170054005801100ba010c57e8b31165e040458c4043808604dc5ba404380a6066c0218c6318da13cc07f848718cd014e5fe80df06d2068c2c840158016004402e8221002a013c68b8053160a1b1c5ba4053814217740278d1704b209840968b22802b021400a81ab05ba02dc22a80f91161005638a8245078500460298011177a001c5f940118016014c0128011163601e458a812116250046008800705ba2dd460483690ac100460088b7509122dc2008c011032612245f7401181b22ee2005c69b015a002c0c18b268017014c05680150d36002c5c08c4101f22b4c0088bf30c16016c356400b801602de09e8b748017021422a800b08aa303407c825904c20e343258431050615d41e140ad8d3602b4065405380a602dc02e8053004a02de0c880b70d362c9c08580ca816f064402980b7011204c205bc6c500a6009406240898336096453e81790406190402f85f901ee02dc0764025811210140c38413063e189401240c583221a6c056c093012e12245ea800915cd025e5de800915a5024e3478bb080a702b40298afd160e2c140638afa80a703141588053015a025c0358b3101262a9a04bc0ad012d031602980ad012e01ac5934097964a2c8c0a58b1880a7014c15880ad0d362c6c04b8b0b162e031c58a409782562c9a029c0ad0d360c6c04280c50196344419b809701e600241408053154d03ce3438b1681972aa40048b0c818b1a6c5848009154902be12e81a6815b02bc10980ad16ea2dfc08f8d10815b02b406580f3018a31ba079c44503360d32065cbff088a0284302853a815b12740658c33041e02b2065c14b088a03ca057c69b015e032c5b2800917020ac455a40cb819605745b985cf16e10576004813d011e0ac455c408f841a023a09ec489172d032e5b18b7f16fa002409e82b101962ada09ecb97172a032e1b481ae815f1a6c065813d01922f1c5e58bc906d2069405786ac827b04ac114819317e1032e0658bff0196111427c8bfc81971a6c0cf80cb17e203661b4856e819703e412e8445019635cc107836917dd032e07c825d088a0e3200ac40501120aac227801501960efa063c25b018d024e59682150125032e06580d9013a04ca09bc131170104ce0a18731028904c661e80b7024b06943f585ef0cf203dc66c8cfd00bd030606081a5172903be06f8d1f096e0cdc68880ee81e703cc591411f866e1a1a077c0ef163503ce27c8c3081df303c6068125181103ae24a82848187020c098402380461b0203cc12f00f103065cb8b9501d62e6205ccb3906d2322a01cc07917ca00e45e0807902422f9a01cc07917ca01fc58881a5002600e203fccf3002701e401d801317ba01fc2be843480ff00ec03c85ae8027001403c807f010202e433a8b6717a6064c586801317a902e603f80790c7a0fd203fc07901062f045de807f02362aea03fc2c902ae04cc2db407980f2019c05c807f000e33cc095841a80f301e405cc11f01de01fc003806700120e4c1d9808515ae315c06180c118aa05ec0ae407f817203cc03f80ef000e0014105844104b204f430c845b071903ce05c807f01e603ba099c3f30de636342e940f38882085c32b8083188102e60cf80ef00fe19d41d7407f817203bc01d80f302aa01fc0c485c481e702e4077803b08c615f465840b9826603bc01d856d09021a840aa821507e61bcc31380f3020206dc31985410be6353c38b80b907620ed42f5841508c20f22099c0ef007619a2095c20b011d047e04180ee80270fcc2e983390d2a0d8c1418cd90025040e0418c3c81f70cdc2c540ef99e6001a06bc17d031101e60aa8123006e038403c81d302de349409b40c9833603ba062c2150015001e0038085000e019c00480d7018a2d442b18b37155a02041f881ac818b035c01d80070192001c0cf80c50882) (q (ReplayFast.packedGroup 6 0x4600484af0022042c0008c36802312bc019831b021600040088ad3006e006c6208c3f004a30e40ab865b075e33ca012c0010216009201bc001187613dc62040338216000401984af188230d43238c3d02020eba019c10b004e07d404181e104060004050863505ba053a017c14300a60512013c001004b007c593401d8226004200dc6c103fe1664084854507be058412640018322007400d8001004e009433a8027800201e401d8bbf0b5e2f6c5ee819d008e06cc1288abf03c607c430f401d8036000403c803b004e19d401d8079000e01fc5ed401b81aa12bc008800f021612bc0688cd90cea315c629853115ad003e08584af188e004456a81570312312a005c3dd03e500060c880010fc2003a000c00100aa003a000c00b003a003c00d81470002013c32a8d17005e014412d81d91a42082c5d44001805e0534595800118a5006e005801d001e006c09f81470caa0f1433a804f1a2e1a644098cbd18a204145d1401b803a003c09f83c50cea0a8c5a78001196500560a484dc8017003c02a801d03da005405085dd00362d540058b58803700046b0825f198d00560078247003a020c0b28033062619d4555400f801e04bc00a8040801f035402b801d001e006c03e802e8037329401b8c54801f003c1f2865f040e006a007c057003a01bc007812718ca334c1198cb480df0384692801102fe10cc33a81ea80af020c679801d00de015c5a980011981015e037808319e600740bf818d00ae2d52037c08319e6030c00e806f02fe015c0c6813b04be2d82037c675195e0004037404181aa12bc020406b887e342a028c00b18ad0106020805102163152028c0bf02163122020cccb196e1364634401d81aa0104003805103da0072028c25f017e049c5ee404197d22f842558656804707b4003401580a2010400a80d500d50056011801480d701dc046807300d6042c06f8d6f012101ae62e806b1755023603b8073011a042c06f8d6f017e31342c6852704e5023603980d3011a01ac3388ba280ef01cc03b8655011d024662c8c4504be111413a408f96562d645ab825b0e06045203bc65500ed02363388c5080ef01cc03b808d017e0e7c5a5408d817e2ca203bcb3309b22d3a03accf3000d010606a8007009e1a6406f867b01a23364679808300220074336804080e7020c0fa8073028a0cfc29040159ad61b0400a81c7049501ce04181f5028604cc11f82cd05aa09a40ee405180a2007c003405382f617ea017c00900ed009e0048072803b002403a401583fe0242003c015161a005400381911621001e00a80071612007401d80270022014a003c0151612007401d8675000d009e00a8083162600540d88b08803b005458b8b0900162c4a00ac009002a2ed400e803b004a2f6200ec009002a2fa400a8009004e2ed200ac015003a2ecc06a8bb0803b005433a8bb0802b005401d802f003a2f32017c015007600740ca8011088200bc04b8bd306d2036a017c4c117a5007633a801500762f740ca801c802b00540138bd6802b0054017811b158a028431a85f517d900be00a81bd05b202841b483370c6a148456185f517d5005600a808d179a00bc6ad8bbc811b005406a8195177d00560578bf1034a0052037cb4716922d3c5a28b4b02fe1454037408b82a60282038c071027500a61e280288113110408483c50522355c19b86970b6a18b203ec25f027501de656803918b901d60398bc080570fcc015407380722f62038c25108d501be070858d0bc1017e050825b0e010166002807680a7032c0334039863607440088009006e09645da8ac106362f8c04f802502ae12ac01e8038806f029401b403984d6242a01bc259063607440088009159a049c57a401f833600dc33381708023004400f805900722fd4627831305ee0f14625819d021a02645c1401f80b200e400f831305ee0f1407283e906060de41c0818a803f004402c805f00720c4c00482f7078a007c03c80a10bba181c3298052803f06ac01e826b00de097422185fd003e24ca037ccbf09122d3a02fc01100b7067c02d405980b2004461a405980b200440858bcc80b7042c5d9405980b201e41a4812280b30044600405389622f7201cc0110012329c62281811821004601c811b002100e600480390022315c0048bf718b6040404c8b848073042c00880090072067c5f24039830200245da800904660fc46104025807201e45f14011802200940048c37187a2fcc220866500ae1c2468f81271a9e05ec1b183370692174c620814101d20fa40af8c3b06060e9c27f402580222ef461e8bf300f204d401240118022014c12c84410e120a7c0234053821600246018c8700a608340368c88802301640088b2704262fca02cc10b0021010e04d8b8e8023002402186ff00222c9c27c8c3c802300445eb8b0d17622f540b68bd28023004458d8b3f018e2d02008c01100b6097402f80ed037a02841b480b900b218d42e68c0880bf061406f4011801232245e78c371806321c047801080b713e464e404380b60024021807900bb302427e8b1a80b70024029cc0300f22f3a021cbd3179e13f4586404197be2f6c5df83e3157d00ae2d381628053083c03785c101e100961a48cd68033096404d400980320022005c25f024d00260428113005200240058b4d0012002c594800900162c740908b488023) (ReplayFast.packedGroup 5 0x136401c4005800a02c400580b300c5004e01c80370046083c1f982768023008c01b83f3007200a4072400d807200440a2814302f60032000c0010072008c1058003006e0eb401d8bd1002601b45eb403b807600e4011820b02aa01e40368c8e807700e4011820b007601e40548045191d00ee0118003006e00e41d68bd1002601145eb40398036020c5f9801b007219d401b403981aa003a01bc0850072067c01b403980722ed40858036807300dc00c8022806f020c00d8bf68047020401b810b006e008c0cf8b66806f008c0418b8080470004011403397e6042c5d88bf304b2022405a8014806310245d880218042005403880f517e500861708bf3010633cc0bf813505ba05d200ac0151842302c010802f8cea003a010c0d5181500560c88c0a801f003c02d8bf4801f300400781911821003e0618c171832304c069804f1a9e176c0078c15002a0c4c31183c50a7208d425781e7012a2dda007c0c3182e30640418c13001e2ddc1f981190406079412884af02762eca007c00f1766020c0508629182605fc32e813915960944189806103c9005660c80d31a9e2b2c0108b77001e0052010c1670469003e0fa8087001d00565d98c1302b200bc60a824706be0c1405080150c52144c010402f81162eca016cb1b005a2c7c06a8675163900b60c88b1a800f000c03c8006805700045a0402780022e62012c4af02162fda007c00f007d008e5ba802500462dda012c0d516e9008e004867516f1007e00480391821006e00d801f00ce000406480a6803f006c0008cf300ce035c081401b8006006c0018022803700045de401781f615da006c151001900460f3805e8007000c0348003010a042c6798026801f02f40f14003895e000c0078001186e0044644825b002e00c46a28042802f000461b8011191202bc59b400f8006003c0ff80110002005c621802f164e00c46a28b81188200ac61e40178d8205440ff8011000200bc00b86550036083410486311a2e0d240ec401b972e011465040179682096c16e8172801f000c000810b187e004400080270c8e310c1a48443009a045461d4003801e000c008800f1ad605ec00080a10bba0d240bb400f801e0004019801b031e206c00b81e703ea007c0858c36803f1b2c0978025003e0b645938337005a0b6c03d804a804b10fc12d81d7044a19443268d0719de35bc0358323087215dc1c381970519006e000801b021612bc61b401b8002004406f8cef009e10fc16c801b03ea009200dc01b187e0dc4649401b803630ec1a481148067000400880a10c6a00cc0858c428067020c0fa814300ca0512012c14502f6086200dc25b05a1))) (q (ReplayFast.packedGroup 4 0x2400e80030049002e33a801080030074000881b001607d4014400b8012000c256800f1036079c60181d104b2075c32680330012003c60780350012300c677867b1ade05dc00b806a800300740018c070002008a002c009000a0084097800b183a2fdc12c801f183e012400a400b833e00ac005856d000a00840978bfb04be110c004826b00260154563803d013e0b0448540158a3200b2005c00b002a00ae002819f17e50056015800f01fa0054002802100aa056c5fd402b8cea00846038033000b0034007802b023a003c01583c5000a034c01080e3023604fc568402b8012308c601802b002a00240108c1d1836091c004830506260a9c088402b8012030c60140058012300c002805c8043008401580d5005d00ae0bf80df19de05d4004800505bd00a600d8bf28047042c5f94001800200c200ec00100e9004e000801c8017002c6074007800e00aa008c003001d00360008112801700040048c25022600ba002ccf3000300140008011181900160098011000200dc01c8005185a016400540058002004c01b8039000a002e26c800e800b0044000801300160014618800d1865004e00880010072067c5dd40118002002c01c803700460b8c00880148017000461480010072002c0cf8bb68017004c0008c2b000200dc6028005001e) (q (ReplayFast.packedGroup 1 0x4004812300ce096c06480068013001400c8002800f000c00480070caa009a004c00300f20002002c01b00070014000c01d0002000c006800a8007) (ReplayFast.packedGroup 0 0x50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21642 : (runProg 6 (evenMask 217) (s21642,get4 s21642 0) p21642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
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
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h13 h21 h34 h50 h51 h53 h57 h67 h70 h74 h85 h99 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u77 := (R u13 Z618 13)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s21642 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4930,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1355,Z6359,Z1355,Z1355⟩,⟨(R u99 Z2226 99),(R (R Z7589 u34 34) u83 83),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3427⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5145,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1535 32),(R Z6648 u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2390 112),(R Z7749 u34 34),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3670⟩,⟨⟨(R u13 Z739 13),Z5312,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u115 (R u99 Z1808 99) 115),Z7061,(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,(R (R Z2785 u114 114) u117 117),Z3870⟩,⟨⟨(R u21 Z1104 21),Z5744,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u99 Z2021 99),(R Z7343 u34 34),(R u99 Z2021 99),(R u99 Z2021 99)⟩,(R (R Z3152 u117 117) u121 121),Z4471⟩⟩,⟨⟨⟨Z186,Z4973,Z186,Z186⟩,⟨(R (R Z1410 u83 83) u123 123),(R Z6420 u83 83),(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨(R u112 Z2274 112),(R Z7615 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3455⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5198,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1579 32),(R Z6700 u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2434 112),(R (R Z7768 u34 34) u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3715⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5505,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1896 u5 5) u53 53),(R (R Z7101 u83 83) u116 116),(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,Z2866,Z3995⟩,⟨⟨(R u21 Z1163 21),Z5859,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2067 112),(R Z7375 u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3208,Z4575⟩⟩,⟨⟨⟨(R u70 Z288 70),Z5043,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u96 Z1445 96),(R Z6517 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u13 Z2313 13),(R (R Z7695 u34 34) u123 123),(R u13 Z2313 13),(R u13 Z2313 13)⟩,Z3524⟩,⟨⟨Z542,Z5242,Z542,Z542⟩,⟨(R u32 Z1633 32),Z6799,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2480 112),(R Z7818 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3773⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5565,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1948 u6 6),(R Z7136 u34 34),(R Z1948 u6 6),(R Z1948 u6 6)⟩,Z2991,Z4223⟩,⟨⟨(R u96 Z1232 96),(R Z6014 u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2134 u97 97) u121 121),Z7515,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,(R u48 (R u32 Z3284 32) 48),Z4723⟩⟩,⟨⟨⟨Z328,Z5072,Z328,Z328⟩,⟨Z1499,(R (R Z6556 u34 34) u119 119),Z1499,Z1499⟩,⟨(R u48 Z2349 48),(R (R Z7719 u116 116) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3615⟩,⟨⟨(R u13 Z621 13),Z5272,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1654 96),(R (R Z6842 u34 34) u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2734,Z3829⟩,⟨⟨Z1029,Z5679,Z1029,Z1029⟩,⟨Z1971,(R Z7169 u119 119),Z1971,Z1971⟩,Z3061,Z4355⟩,⟨⟨(R (R Z1304 u81 81) u121 121),Z6168,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2179,Z7545,Z2179,Z2179⟩,Z3333,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4934,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1370,(R Z6364 u34 34),Z1370,Z1370⟩,⟨(R Z2238 u123 123),(R (R (R Z7593 u34 34) u83 83) u119 119),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3433⟩,⟨⟨(R u65 Z447 65),Z5164,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1549 96),(R (R Z6660 u116 116) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2405 48),(R Z7753 u34 34),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3679⟩,⟨⟨Z743,Z5363,Z743,Z743⟩,⟨(R (R Z1840 u34 34) u35 35),(R Z7082 u83 83),(R (R Z1840 u34 34) u35 35),(R (R Z1840 u34 34) u35 35)⟩,Z2797,Z3874⟩,⟨⟨(R u70 Z1137 70),Z5752,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u48 Z2035 48),Z7348,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3157 u117 117) u121 121),Z4499⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4991,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1414 32),(R Z6432 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z7621 u83 83) u116 116) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3496⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5205,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1599 96),(R Z6738 u34 34),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2462 48),Z7800,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3756⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5526,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1906,Z7120,Z1906,Z1906⟩,(R Z2892 u116 116),Z4035⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5870,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2076 112),Z7380,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3228,Z4615⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z5057,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u96 Z1452 96),Z6532,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2327,Z7707,Z2327,Z2327⟩,Z3533⟩,⟨⟨(R Z560 u67 67),Z5257,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1642 32),(R (R Z6808 u34 34) u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2484 112),(R Z7823 u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3800⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5581,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u70 Z1954 70),(R Z7148 u119 119),(R u70 Z1954 70),(R u70 Z1954 70)⟩,(R (R Z2997 u114 114) u121 121),Z4239⟩,⟨⟨(R u96 Z1242 96),Z6114,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z7520 u123 123),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,(R u112 (R u96 Z3310 96) 112),Z4757⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5100,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6567 u34 34),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2359 48),Z7726,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3619⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z5284,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u96 Z1658 96),Z6856,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2754,Z3847⟩,⟨⟨(R (R Z1039 u83 83) u116 116),Z5697,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1993,Z7312,Z1993,Z1993⟩,(R Z3101 u123 123),Z4379⟩,⟨⟨Z1316,Z6252,Z1316,Z1316⟩,⟨Z2189,Z7551,Z2189,Z2189⟩,Z3339,Z4910⟩⟩⟩,⟨⟨⟨⟨Z153,Z4941,Z153,Z153⟩,⟨Z1378,(R Z6386 u119 119),Z1378,Z1378⟩,⟨(R u48 Z2253 48),(R Z7605 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3439⟩,⟨⟨(R u74 Z489 74),Z5185,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1560 96),(R Z6672 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2410 48),(R (R Z7759 u34 34) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3686⟩,⟨⟨Z768,Z5414,Z768,Z768⟩,⟨(R u99 Z1846 99),Z7088,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R (R Z2813 u51 51) u53 53),Z3879⟩,⟨⟨(R u70 Z1141 70),Z5801,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u48 Z2044 48),(R (R Z7356 u34 34) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3180,Z4519⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4999,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1424 32),(R (R Z6444 u83 83) u123 123),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2295,(R (R (R Z7628 u83 83) u119 119) u123 123),Z2295,Z2295⟩,Z3503⟩,⟨⟨Z522,Z5223,Z522,Z522⟩,⟨(R u96 Z1603 96),Z6745,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2472 112),(R (R Z7804 u116 116) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3761⟩,⟨⟨Z895,Z5534,Z895,Z895⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z7126 u123 123),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z2962,Z4123⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5934,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7491 u34 34) u83 83),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3236,Z4671⟩⟩,⟨⟨⟨Z300,Z5063,Z300,Z300⟩,⟨Z1466,(R Z6543 u34 34),Z1466,Z1466⟩,⟨Z2335,Z7711,Z2335,Z2335⟩,Z3560⟩,⟨⟨(R Z588 u10 10),Z5263,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1646 96),(R Z6813 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2645,(R (R (R Z7838 u116 116) u119 119) u123 123),Z2645,Z2645⟩,Z3820⟩,⟨⟨Z989,Z5597,Z989,Z989⟩,⟨Z1958,(R Z7152 u116 116),Z1958,Z1958⟩,Z3009,Z4267⟩,⟨⟨Z1254,Z6126,Z1254,Z1254⟩,⟨Z2168,(R (R Z7525 u34 34) u116 116),Z2168,Z2168⟩,Z3322,Z4818⟩⟩,⟨⟨⟨Z360,Z5127,Z360,Z360⟩,⟨(R u32 Z1521 32),(R Z6614 u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2363 48),(R Z7741 u34 34),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3654⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5293,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6860,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R (R Z2759 u50 50) u53 53),Z3857⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5707,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R Z2002 u35 35),(R Z7318 u123 123),(R Z2002 u35 35),(R Z2002 u35 35)⟩,Z3109,Z4395⟩,⟨⟨(R u74 Z1336 74),(R Z6278 u119 119),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2202,(R Z7563 u119 119),Z2202,Z2202⟩,Z3385,Z4922⟩⟩⟩,⟨⟨⟨⟨Z160,Z4967,Z160,Z160⟩,⟨Z1385,(R (R Z6409 u34 34) u83 83),Z1385,Z1385⟩,⟨(R u48 Z2260 48),(R (R Z7610 u83 83) u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3447⟩,⟨⟨(R u74 Z497 74),Z5193,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1574 32),Z6686,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2430 112),(R (R Z7763 u34 34) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3703⟩,⟨⟨(R Z774 u77 77),Z5453,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1870 u116 116),(R Z7096 u83 83),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2852,Z3885⟩,⟨⟨(R u21 Z1152 21),Z5816,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2050 48),(R Z7361 u34 34),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3189,Z4539⟩⟩,⟨⟨⟨(R u70 Z281 70),Z5013,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u32 Z1431 32),Z6508,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u13 Z2305 13),(R (R Z7691 u34 34) u116 116),(R u13 Z2305 13),(R u13 Z2305 13)⟩,Z3517⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5229,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1607 96),(R Z6777 u123 123),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2476 112),(R Z7812 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3765⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5541,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1927,(R (R Z7131 u34 34) u116 116),Z1927,Z1927⟩,(R (R Z2970 u50 50) u57 57),Z4199⟩,⟨⟨(R u32 Z1216 32),(R Z5990 u34 34),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2122,(R (R Z7497 u83 83) u119 119),Z2122,Z2122⟩,Z3264,Z4707⟩⟩,⟨⟨⟨Z320,Z5068,Z320,Z320⟩,⟨(R u21 (R u13 Z1483 13) 21),(R Z6549 u34 34),(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨(R Z2345 u77 77),Z7715,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3572⟩,⟨⟨(R u74 Z594 74),Z5267,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1650 96),(R Z6833 u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2649 u50 50) u51 51),Z3825⟩,⟨⟨Z1005,Z5652,Z1005,Z1005⟩,⟨(R u70 Z1963 70),Z7157,(R u70 Z1963 70),(R u70 Z1963 70)⟩,(R (R Z3025 u51 51) u57 57),Z4303⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6154 u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2172 74),Z7539,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3326,Z4848⟩⟩,⟨⟨⟨(R u70 Z380 70),Z5139,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u32 Z1531 32),Z6628,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2377 112),(R Z7745 u34 34),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3663⟩,⟨⟨(R u13 Z735 13),Z5304,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z6870 u116 116) u119 119),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z2780,Z3864⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5727,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u99 Z2010 99),(R Z7325 u83 83),(R u99 Z2010 99),(R u99 Z2010 99)⟩,(R (R Z3131 u53 53) u57 57),Z4411⟩,⟨⟨(R u74 Z1343 74),(R Z6288 u123 123),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2212,(R (R Z7582 u83 83) u116 116),Z2212,Z2212⟩,Z3395,Z4926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z4931,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1360,(R Z6361 u34 34),Z1360,Z1360⟩,⟨Z2228,(R (R Z7590 u34 34) u83 83),Z2228,Z2228⟩,Z3428⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5146,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u96 Z1546 96),Z6650,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2401,(R (R Z7750 u34 34) u119 119),Z2401,Z2401⟩,Z3672⟩,⟨⟨(R u13 Z740 13),Z5332,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),(R Z7062 u116 116),(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,(R Z2786 u114 114),Z3871⟩,⟨⟨(R Z1121 u6 6),Z5745,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R Z2027 u119 119),Z7345,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R (R Z3153 u117 117) u121 121),Z4475⟩⟩,⟨⟨⟨Z187,Z4974,Z187,Z187⟩,⟨(R (R Z1411 u83 83) u123 123),(R Z6422 u83 83),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R u112 Z2275 112),(R (R Z7616 u83 83) u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3456⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5199,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1580 32),(R Z6712 u123 123),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2435 112),(R Z7797 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3716⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5508,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1897 u5 5) u53 53),(R (R Z7105 u83 83) u123 123),(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,(R (R Z2887 u116 116) u119 119),Z4003⟩,⟨⟨(R u21 Z1164 21),Z5862,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2070 112),Z7376,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3210,Z4579⟩⟩,⟨⟨⟨(R u70 Z289 70),Z5046,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u96 Z1446 96),(R Z6518 u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u13 Z2314 13),(R Z7696 u34 34),(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3525⟩,⟨⟨Z548,Z5247,Z548,Z548⟩,⟨(R u32 Z1635 32),(R Z6802 u119 119),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2481 112),(R (R Z7819 u116 116) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3774⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5573,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1950 u6 6) u34 34),Z7145,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,(R (R Z2993 u114 114) u121 121),Z4227⟩,⟨⟨(R u96 Z1235 96),Z6020,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7516 u116 116),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,(R u112 (R u96 Z3300 96) 112),Z4727⟩⟩,⟨⟨⟨Z334,Z5083,Z334,Z334⟩,⟨Z1505,(R Z6558 u34 34),Z1505,Z1505⟩,⟨(R u48 Z2350 48),(R (R Z7721 u116 116) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3616⟩,⟨⟨(R u13 Z622 13),Z5274,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1655 96),(R Z6843 u34 34),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2748,Z3830⟩,⟨⟨(R Z1036 u83 83),Z5692,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1977,(R Z7307 u83 83),Z1977,Z1977⟩,Z3075,Z4363⟩,⟨⟨(R (R Z1305 u81 81) u121 121),(R Z6242 u83 83),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u74 Z2180 74),(R Z7546 u116 116),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3335,Z4903⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z61 u6 6) u10 10) u34 34),Z4935,(R (R (R Z61 u6 6) u10 10) u34 34),(R (R (R Z61 u6 6) u10 10) u34 34)⟩,⟨Z1374,(R Z6377 u116 116),Z1374,Z1374⟩,⟨Z2242,(R (R Z7594 u34 34) u83 83),Z2242,Z2242⟩,Z3434⟩,⟨⟨(R u65 Z452 65),Z5167,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1556 96),(R Z6664 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7755 u34 34) u116 116) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3680⟩,⟨⟨Z744,Z5368,Z744,Z744⟩,⟨(R (R Z1841 u34 34) u35 35),Z7084,(R (R Z1841 u34 34) u35 35),(R (R Z1841 u34 34) u35 35)⟩,Z2807,Z3875⟩,⟨⟨(R u70 Z1138 70),Z5760,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u48 Z2038 48),(R Z7349 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3158,Z4503⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4994,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1418 32),(R (R Z6434 u83 83) u119 119),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2285 112),(R (R Z7622 u83 83) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3498⟩,⟨⟨Z512,Z5211,Z512,Z512⟩,⟨(R u96 Z1600 96),Z6740,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2463 48),(R Z7801 u123 123),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3758⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5528,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1912,Z7121,Z1912,Z1912⟩,Z2946,Z4047⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5871,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z2079,Z7382,Z2079,Z2079⟩,Z3229,Z4619⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z5058,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u96 Z1456 96),(R Z6538 u34 34),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2329,(R Z7708 u119 119),Z2329,Z2329⟩,Z3555⟩,⟨⟨(R Z562 u67 67),Z5258,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1643 96),(R Z6810 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2485 112),Z7826,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3810⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5582,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1955,Z7149,Z1955,Z1955⟩,(R Z2998 u114 114),Z4243⟩,⟨⟨(R u96 Z1244 96),Z6116,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2164,Z7521,Z2164,Z2164⟩,Z3318,Z4763⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5110,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1517 u77 77) u85 85),Z6604,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u48 Z2360 48),(R Z7727 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3620⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z5287,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6857 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2755 u50 50) u53 53),Z3852⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5701,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1997,Z7313,Z1997,Z1997⟩,(R (R Z3103 u116 116) u123 123),Z4383⟩,⟨⟨(R Z1328 u10 10),(R Z6254 u34 34),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2192,(R (R Z7553 u116 116) u119 119),Z2192,Z2192⟩,Z3341,Z4913⟩⟩⟩,⟨⟨⟨⟨Z154,Z4947,Z154,Z154⟩,⟨Z1379,(R Z6387 u119 119),Z1379,Z1379⟩,⟨(R u48 Z2254 48),(R (R Z7606 u83 83) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3443⟩,⟨⟨(R u74 Z491 74),Z5186,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1561 96),(R Z6676 u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2411 48),(R Z7760 u34 34),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3688⟩,⟨⟨(R Z771 u77 77),Z5417,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u99 Z1848 99),(R Z7091 u119 119),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2840,Z3880⟩,⟨⟨(R Z1143 u85 85),Z5810,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2045 48),(R Z7357 u34 34),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3181,Z4523⟩⟩,⟨⟨⟨(R u70 Z275 70),Z5001,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u32 Z1425 32),(R Z6448 u83 83),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2300,(R (R Z7632 u83 83) u123 123),Z2300,Z2300⟩,Z3505⟩,⟨⟨Z531,Z5224,Z531,Z531⟩,⟨(R u96 Z1604 96),(R Z6746 u123 123),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2473 112),(R Z7807 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3762⟩,⟨⟨Z897,Z5537,Z897,Z897⟩,⟨(R (R Z1922 u97 97) u117 117),Z7127,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z2965,Z4135⟩,⟨⟨(R u32 Z1209 32),Z5942,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7493 u83 83),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R (R Z3258 u119 119) u123 123),Z4679⟩⟩,⟨⟨⟨Z308,Z5064,Z308,Z308⟩,⟨(R u21 Z1471 21),(R Z6544 u34 34),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2338,(R Z7712 u116 116),Z2338,Z2338⟩,Z3561⟩,⟨⟨Z590,Z5264,Z590,Z590⟩,⟨(R u96 Z1647 96),(R Z6829 u34 34),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2646,(R Z7843 u119 119),Z2646,Z2646⟩,Z3821⟩,⟨⟨Z992,Z5603,Z992,Z992⟩,⟨(R u70 Z1959 70),Z7153,(R u70 Z1959 70),(R u70 Z1959 70)⟩,Z3018,Z4275⟩,⟨⟨Z1255,(R Z6130 u34 34),Z1255,Z1255⟩,⟨(R u74 Z2169 74),(R (R Z7527 u34 34) u119 119),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3323,Z4821⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5133,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u32 Z1522 32),(R Z6616 u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),(R (R Z7742 u34 34) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3656⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z5299,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6861 u123 123),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2774,Z3859⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5712,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z2003 u35 35),Z7319,(R Z2003 u35 35),(R Z2003 u35 35)⟩,Z3115,Z4399⟩,⟨⟨Z1338,(R Z6280 u119 119),Z1338,Z1338⟩,⟨Z2205,(R (R Z7578 u34 34) u83 83),Z2205,Z2205⟩,Z3388,Z4923⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z4968,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1407 u83 83),(R (R Z6410 u34 34) u83 83),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u48 Z2261 48),(R (R Z7612 u83 83) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3449⟩,⟨⟨(R u74 Z498 74),Z5195,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1575 32),Z6688,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z7764 u34 34) u119 119) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3704⟩,⟨⟨Z775,Z5459,Z775,Z775⟩,⟨Z1871,(R (R Z7097 u34 34) u83 83),Z1871,Z1871⟩,Z2853,Z3886⟩,⟨⟨(R u21 Z1160 21),Z5837,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2058 112),Z7370,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3193,Z4543⟩⟩,⟨⟨⟨(R u70 Z282 70),Z5028,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u32 Z1432 32),(R Z6510 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2306,(R Z7692 u34 34),Z2306,Z2306⟩,Z3519⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5230,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1608 96),Z6795,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2477 112),(R (R Z7813 u119 119) u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3767⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5561,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1932,(R Z7132 u34 34),Z1932,Z1932⟩,Z2984,Z4207⟩,⟨⟨(R u32 Z1218 32),(R Z6006 u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7499 u83 83) u123 123),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R u48 (R u32 Z3274 32) 48),Z4711⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5069,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u21 Z1484 21),(R Z6550 u34 34),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2346 u77 77),(R Z7716 u123 123),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3579⟩,⟨⟨Z600,Z5268,Z600,Z600⟩,⟨(R u96 Z1651 96),Z6834,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2650 u50 50) u51 51),Z3826⟩,⟨⟨Z1009,Z5658,Z1009,Z1009⟩,⟨Z1967,(R (R Z7159 u116 116) u119 119),Z1967,Z1967⟩,Z3052,Z4311⟩,⟨⟨Z1281,(R Z6156 u119 119),Z1281,Z1281⟩,⟨Z2176,(R Z7540 u116 116),Z2176,Z2176⟩,Z3327,Z4854⟩⟩,⟨⟨⟨(R u70 Z382 70),Z5141,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u32 Z1532 32),(R Z6632 u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),(R (R Z7746 u34 34) u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3665⟩,⟨⟨(R u13 Z736 13),Z5305,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u99 Z1796 99),(R Z7055 u83 83),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R (R Z2781 u114 114) u117 117),Z3866⟩,⟨⟨Z1095,Z5731,Z1095,Z1095⟩,⟨(R u99 Z2014 99),(R (R Z7326 u83 83) u116 116),(R u99 Z2014 99),(R u99 Z2014 99)⟩,Z3134,Z4415⟩,⟨⟨(R u74 Z1347 74),(R Z6349 u83 83),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2214 u35 35),(R Z7583 u83 83),(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3397,Z4927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4932,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1363,(R Z6362 u34 34),Z1363,Z1363⟩,⟨(R u99 Z2230 99),(R (R (R Z7591 u34 34) u83 83) u116 116),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3430⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5147,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1547 96),(R Z6656 u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2403 48),(R Z7751 u34 34),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3675⟩,⟨⟨Z741,Z5357,Z741,Z741⟩,⟨Z1818,(R Z7066 u123 123),Z1818,Z1818⟩,Z2795,Z3872⟩,⟨⟨(R u70 Z1133 70),Z5746,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2030,Z7346,Z2030,Z2030⟩,(R Z3155 u117 117),Z4483⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4978,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1412 u83 83) u123 123),(R (R Z6425 u83 83) u116 116),(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨(R u112 Z2279 112),(R Z7617 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3460⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5201,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1581 32),(R Z6735 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2436 112),Z7798,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3719⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5521,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1899,(R Z7106 u83 83),Z1899,Z1899⟩,(R (R Z2888 u116 116) u119 119),Z4011⟩,⟨⟨Z1167,Z5865,Z1167,Z1167⟩,⟨(R u112 Z2071 112),(R Z7377 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3211,Z4587⟩⟩,⟨⟨⟨(R u70 Z293 70),Z5053,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u96 Z1450 96),(R Z6519 u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u13 Z2315 13),Z7705,(R u13 Z2315 13),(R u13 Z2315 13)⟩,Z3528⟩,⟨⟨Z557,Z5254,Z557,Z557⟩,⟨(R u32 Z1636 32),Z6805,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2482 112),(R Z7820 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3793⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5577,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1951,(R Z7146 u116 116),Z1951,Z1951⟩,(R (R Z2994 u114 114) u121 121),Z4231⟩,⟨⟨(R u96 Z1236 96),(R Z6024 u123 123),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,Z7517,Z2136,Z2136⟩,(R u112 (R u96 Z3306 96) 112),Z4731⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5091,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1513 u77 77) u85 85),(R Z6565 u34 34),(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R u48 Z2351 48),(R Z7723 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3617⟩,⟨⟨(R u13 Z628 13),Z5275,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1656 96),(R (R Z6844 u34 34) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2749,Z3831⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z5694,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z1980,Z7309,Z1980,Z1980⟩,Z3078,Z4367⟩,⟨⟨(R (R Z1306 u81 81) u121 121),(R Z6244 u83 83),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u74 Z2182 74),(R Z7548 u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3337,Z4904⟩⟩⟩,⟨⟨⟨⟨Z141,Z4936,Z141,Z141⟩,⟨Z1375,(R Z6380 u116 116),Z1375,Z1375⟩,⟨(R u48 Z2243 48),(R (R (R Z7595 u34 34) u83 83) u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3436⟩,⟨⟨(R u74 Z486 74),Z5183,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1557 96),(R (R Z6666 u116 116) u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7757 u34 34) u116 116) u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3683⟩,⟨⟨Z749,Z5380,Z749,Z749⟩,⟨(R Z1843 u35 35),(R Z7085 u34 34),(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R (R Z2809 u51 51) u53 53),Z3876⟩,⟨⟨Z1139,Z5785,Z1139,Z1139⟩,⟨(R u48 Z2039 48),(R Z7354 u34 34),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3163,Z4507⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4996,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1419 32),(R (R Z6436 u83 83) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2286 112),(R (R Z7625 u83 83) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3500⟩,⟨⟨Z518,Z5212,Z518,Z518⟩,⟨(R u96 Z1601 96),Z6741,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2465 48),Z7802,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3759⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5531,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7122 u116 116),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2958,Z4067⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5872,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2083,(R (R Z7384 u116 116) u119 119),Z2083,Z2083⟩,Z3234,Z4635⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z5061,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u96 Z1457 96),(R Z6541 u34 34),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2332,Z7709,Z2332,Z2332⟩,Z3557⟩,⟨⟨(R Z564 u67 67),Z5259,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1644 96),(R Z6811 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2487 112),(R Z7827 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3813⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5583,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1956,(R Z7150 u123 123),Z1956,Z1956⟩,Z3005,Z4251⟩,⟨⟨(R u96 Z1245 96),(R Z6118 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2166 74),(R Z7523 u34 34),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3320,Z4773⟩⟩,⟨⟨⟨Z353,Z5111,Z353,Z353⟩,⟨(R (R Z1518 u77 77) u85 85),(R Z6608 u116 116),(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u48 Z2361 48),(R (R Z7728 u119 119) u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3652⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z5288,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6858,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2756 u50 50) u53 53),Z3854⟩,⟨⟨(R Z1041 u116 116),Z5704,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1998 u35 35),(R Z7314 u116 116),(R Z1998 u35 35),(R Z1998 u35 35)⟩,Z3105,Z4387⟩,⟨⟨(R Z1333 u10 10),Z6262,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2193,(R Z7556 u116 116),Z2193,Z2193⟩,Z3351,Z4916⟩⟩⟩,⟨⟨⟨⟨Z158,Z4950,Z158,Z158⟩,⟨Z1380,(R Z6388 u119 119),Z1380,Z1380⟩,⟨(R u48 Z2255 48),(R Z7607 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3445⟩,⟨⟨(R u74 Z492 74),Z5189,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1572,Z6680,Z1572,Z1572⟩,⟨(R u112 Z2428 112),(R (R Z7761 u34 34) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3699⟩,⟨⟨(R Z772 u77 77),Z5427,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u99 Z1851 99),(R Z7093 u123 123),(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2841,Z3881⟩,⟨⟨Z1148,Z5813,Z1148,Z1148⟩,⟨(R u48 Z2047 48),(R (R Z7358 u34 34) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3182,Z4527⟩⟩,⟨⟨⟨(R u70 Z276 70),Z5004,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u32 Z1426 32),(R Z6494 u34 34),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u13 Z2302 13),(R Z7689 u34 34),(R u13 Z2302 13),(R u13 Z2302 13)⟩,Z3506⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5225,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1605 96),Z6768,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2474 112),(R Z7808 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3763⟩,⟨⟨Z900,Z5538,Z900,Z900⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7129 u34 34),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R (R Z2967 u50 50) u57 57),Z4147⟩,⟨⟨(R u32 Z1212 32),Z5958,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z7494 u83 83),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R Z3260 u123 123),Z4691⟩⟩,⟨⟨⟨Z309,Z5065,Z309,Z309⟩,⟨(R u21 (R u13 Z1474 13) 21),(R (R Z6546 u34 34) u116 116),(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨(R Z2343 u77 77),Z7713,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3564⟩,⟨⟨(R Z591 u10 10),Z5265,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1648 96),Z6831,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2647,Z3823⟩,⟨⟨Z993,Z5624,Z993,Z993⟩,⟨(R u70 Z1960 70),(R Z7154 u119 119),(R u70 Z1960 70),(R u70 Z1960 70)⟩,(R (R Z3020 u51 51) u57 57),Z4283⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6140,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2170,(R (R Z7529 u34 34) u123 123),Z2170,Z2170⟩,Z3324,Z4822⟩⟩,⟨⟨⟨Z378,Z5137,Z378,Z378⟩,⟨(R u32 Z1523 32),(R Z6622 u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2375 112),(R Z7743 u34 34),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3658⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z5302,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6865 u119 119),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z2775,Z3860⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5720,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u99 Z2004 99),(R (R Z7322 u34 34) u83 83),(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z3121,Z4403⟩,⟨⟨(R u74 Z1341 74),Z6284,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2208,(R Z7580 u83 83),Z2208,Z2208⟩,Z3393,Z4924⟩⟩⟩,⟨⟨⟨⟨Z184,Z4969,Z184,Z184⟩,⟨(R (R Z1408 u83 83) u123 123),(R (R Z6411 u34 34) u83 83),(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨(R u112 Z2269 112),(R Z7613 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3452⟩,⟨⟨(R u74 Z501 74),Z5196,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1576 32),(R (R Z6694 u119 119) u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2432 112),(R (R Z7765 u34 34) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3708⟩,⟨⟨Z777,Z5480,Z777,Z777⟩,⟨Z1873,(R Z7099 u83 83),Z1873,Z1873⟩,Z2864,Z3983⟩,⟨⟨(R u21 Z1161 21),Z5849,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 Z2061 112),(R Z7371 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3205,Z4551⟩⟩,⟨⟨⟨(R u70 Z283 70),Z5031,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u96 Z1440 96),(R Z6512 u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u13 Z2311 13),(R (R Z7693 u34 34) u119 119),(R u13 Z2311 13),(R u13 Z2311 13)⟩,Z3521⟩,⟨⟨Z539,Z5231,Z539,Z539⟩,⟨Z1624,(R Z6796 u34 34),Z1624,Z1624⟩,⟨(R u112 Z2478 112),Z7816,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3769⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5562,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1945 u34 34),(R (R Z7133 u34 34) u119 119),(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z2985,Z4211⟩,⟨⟨(R u32 Z1219 32),(R Z6008 u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2131 u97 97),(R Z7512 u34 34),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u48 (R u32 Z3280 32) 48),Z4715⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5070,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u13 Z1485 13),(R Z6552 u34 34),(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R Z2347 u77 77),Z7717,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3613⟩,⟨⟨(R u74 Z605 74),Z5270,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1652 96),(R Z6840 u34 34),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2651 u50 50) u51 51),Z3827⟩,⟨⟨Z1015,Z5659,Z1015,Z1015⟩,⟨(R u70 Z1968 70),(R Z7167 u119 119),(R u70 Z1968 70),(R u70 Z1968 70)⟩,Z3054,Z4315⟩,⟨⟨(R Z1301 u81 81),Z6160,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u74 Z2177 74),(R Z7542 u119 119),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3328,Z4875⟩⟩,⟨⟨⟨(R u70 Z392 70),Z5143,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u32 Z1533 32),Z6636,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2386 112),(R Z7747 u34 34),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3666⟩,⟨⟨(R u13 Z737 13),Z5306,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u115 (R u99 Z1797 99) 115),Z7057,(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,(R (R Z2782 u114 114) u117 117),Z3868⟩,⟨⟨(R u21 Z1099 21),Z5733,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u99 Z2016 99),(R (R Z7330 u83 83) u123 123),(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z3135,Z4419⟩,⟨⟨(R u74 Z1350 74),(R Z6351 u83 83),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u99 Z2217 99),(R (R Z7584 u83 83) u119 119),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3399,Z4928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z4933,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1369,(R Z6363 u34 34),Z1369,Z1369⟩,⟨(R u99 Z2233 99),(R (R Z7592 u34 34) u83 83),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3432⟩,⟨⟨(R u65 Z446 65),Z5160,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1548 96),(R (R Z6658 u116 116) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2404 48),(R (R Z7752 u34 34) u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3677⟩,⟨⟨Z742,Z5362,Z742,Z742⟩,⟨(R (R Z1839 u34 34) u35 35),Z7067,(R (R Z1839 u34 34) u35 35),(R (R Z1839 u34 34) u35 35)⟩,Z2796,Z3873⟩,⟨⟨Z1134,Z5749,Z1134,Z1134⟩,⟨(R u48 Z2032 48),(R Z7347 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3156 u117 117) u121 121),Z4487⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4983,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1413,(R (R Z6428 u83 83) u116 116),Z1413,Z1413⟩,⟨(R u112 Z2280 112),(R (R (R Z7619 u83 83) u116 116) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3488⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5203,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1582 32),Z6737,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2437 112),(R Z7799 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3721⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5524,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1901,(R Z7118 u34 34),Z1901,Z1901⟩,(R (R Z2891 u116 116) u119 119),Z4019⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5868,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2073 112),Z7378,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3222,Z4607⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z5056,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u96 Z1451 96),(R Z6528 u123 123),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2326,(R Z7706 u116 116),Z2326,Z2326⟩,Z3530⟩,⟨⟨(R Z559 u67 67),Z5255,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1638 32),(R Z6807 u83 83),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2483 112),(R Z7822 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3794⟩,⟨⟨Z941,Z5580,Z941,Z941⟩,⟨Z1953,Z7147,Z1953,Z1953⟩,(R (R Z2996 u114 114) u121 121),Z4235⟩,⟨⟨(R u96 Z1238 96),Z6106,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z7518 u119 119),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,(R u112 (R u96 Z3309 96) 112),Z4751⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5097,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1515 u77 77),(R Z6566 u34 34),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2352 48),(R Z7725 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3618⟩,⟨⟨(R u13 Z634 13),Z5280,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1657 96),(R (R Z6846 u34 34) u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2750,Z3842⟩,⟨⟨(R (R Z1038 u83 83) u116 116),Z5695,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z1991,(R Z7310 u34 34),Z1991,Z1991⟩,(R (R Z3099 u116 116) u123 123),Z4375⟩,⟨⟨Z1307,Z6250,Z1307,Z1307⟩,⟨Z2183,(R Z7550 u123 123),Z2183,Z2183⟩,Z3338,Z4907⟩⟩⟩,⟨⟨⟨⟨Z152,Z4940,Z152,Z152⟩,⟨Z1376,(R Z6385 u119 119),Z1376,Z1376⟩,⟨(R u48 Z2248 48),(R (R Z7596 u34 34) u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3437⟩,⟨⟨(R u74 Z488 74),Z5184,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1558 96),(R Z6670 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2408 48),(R (R Z7758 u34 34) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3684⟩,⟨⟨Z767,Z5389,Z767,Z767⟩,⟨(R u99 Z1845 99),Z7087,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R (R Z2810 u51 51) u53 53),Z3878⟩,⟨⟨(R u70 Z1140 70),Z5788,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u48 Z2041 48),(R Z7355 u34 34),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3175,Z4511⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4998,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u32 Z1420 32),(R Z6440 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2287 112),(R (R Z7627 u83 83) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3501⟩,⟨⟨Z519,Z5217,Z519,Z519⟩,⟨(R u96 Z1602 96),(R Z6742 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2471 48),(R Z7803 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3760⟩,⟨⟨Z883,Z5533,Z883,Z883⟩,⟨(R Z1919 u97 97),(R Z7124 u119 119),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2959,Z4079⟩,⟨⟨(R (R Z1199 u83 83) u119 119),(R Z5930 u116 116),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2084,(R Z7490 u83 83),Z2084,Z2084⟩,Z3235,Z4647⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z5062,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u96 Z1458 96),(R Z6542 u34 34),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2333,(R Z7710 u123 123),Z2333,Z2333⟩,Z3559⟩,⟨⟨Z565,Z5260,Z565,Z565⟩,⟨(R u96 Z1645 96),(R (R Z6812 u83 83) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z7833 u116 116) u119 119),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3818⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5586,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u70 Z1957 70),Z7151,(R u70 Z1957 70),(R u70 Z1957 70)⟩,Z3006,Z4259⟩,⟨⟨(R u96 Z1247 96),(R Z6120 u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2167,(R Z7524 u34 34),Z2167,Z2167⟩,Z3321,Z4779⟩⟩,⟨⟨⟨Z359,Z5114,Z359,Z359⟩,⟨(R u32 Z1520 32),Z6612,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2362 48),(R Z7732 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3653⟩,⟨⟨Z671,Z5291,Z671,Z671⟩,⟨Z1749,(R Z6859 u119 119),Z1749,Z1749⟩,(R (R Z2757 u50 50) u53 53),Z3855⟩,⟨⟨(R u21 Z1044 21),Z5706,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1999 u35 35),(R Z7316 u119 119),(R Z1999 u35 35),(R Z1999 u35 35)⟩,Z3108,Z4391⟩,⟨⟨Z1335,(R Z6272 u116 116),Z1335,Z1335⟩,⟨Z2201,(R (R Z7562 u119 119) u123 123),Z2201,Z2201⟩,Z3384,Z4921⟩⟩⟩,⟨⟨⟨⟨Z159,Z4966,Z159,Z159⟩,⟨Z1381,(R Z6408 u83 83),Z1381,Z1381⟩,⟨(R u48 Z2259 48),(R Z7609 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3446⟩,⟨⟨(R u74 Z495 74),Z5192,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1573 32),(R Z6684 u123 123),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2429 112),(R Z7762 u34 34),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3701⟩,⟨⟨(R Z773 u77 77),Z5429,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u99 Z1853 99),Z7094,(R u99 Z1853 99),(R u99 Z1853 99)⟩,Z2843,Z3882⟩,⟨⟨(R u21 Z1149 21),Z5815,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2048 48),(R (R Z7360 u34 34) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3184,Z4531⟩⟩,⟨⟨⟨(R u70 Z277 70),Z5007,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u32 Z1430 32),Z6506,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u13 Z2304 13),(R Z7690 u34 34),(R u13 Z2304 13),(R u13 Z2304 13)⟩,Z3512⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5227,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),(R Z6775 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2475 112),Z7811,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3764⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5540,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1924,(R Z7130 u34 34),Z1924,Z1924⟩,(R (R Z2968 u50 50) u57 57),Z4171⟩,⟨⟨(R u32 Z1215 32),(R Z5977 u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,(R (R Z7495 u83 83) u116 116),Z2110,Z2110⟩,(R (R Z3262 u119 119) u123 123),Z4695⟩⟩,⟨⟨⟨Z310,Z5067,Z310,Z310⟩,⟨(R u21 (R u13 Z1480 13) 21),(R (R Z6548 u34 34) u116 116),(R u21 (R u13 Z1480 13) 21),(R u21 (R u13 Z1480 13) 21)⟩,⟨(R Z2344 u77 77),(R Z7714 u119 119),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3566⟩,⟨⟨(R u74 Z593 74),Z5266,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1649 96),Z6832,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2648,Z3824⟩,⟨⟨Z999,Z5649,Z999,Z999⟩,⟨Z1962,Z7155,Z1962,Z1962⟩,(R (R Z3023 u51 51) u57 57),Z4299⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6148 u116 116),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2171 74),(R Z7530 u34 34),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3325,Z4838⟩⟩,⟨⟨⟨(R Z379 u6 6),Z5138,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1530 32),(R Z6624 u123 123),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2376 112),(R (R Z7744 u34 34) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3661⟩,⟨⟨Z724,Z5303,Z724,Z724⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z6867 u123 123),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,Z2776,Z3861⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5724,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2007,(R Z7324 u83 83),Z2007,Z2007⟩,(R (R Z3130 u53 53) u57 57),Z4407⟩,⟨⟨Z1342,(R Z6286 u123 123),Z1342,Z1342⟩,⟨(R Z2211 u35 35),(R Z7581 u83 83),(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3394,Z4925⟩⟩⟩,⟨⟨⟨⟨Z185,Z4971,Z185,Z185⟩,⟨(R Z1409 u123 123),(R Z6418 u83 83),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u112 Z2273 112),(R (R Z7614 u83 83) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3454⟩,⟨⟨(R u74 Z504 74),Z5197,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1578 32),(R Z6698 u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2433 112),(R Z7767 u34 34),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3710⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5501,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1894 u5 5) u53 53),(R Z7100 u83 83),(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,Z2865,Z3987⟩,⟨⟨(R u21 Z1162 21),Z5852,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u112 Z2064 112),(R Z7373 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3207,Z4559⟩⟩,⟨⟨⟨(R u70 Z287 70),Z5035,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u96 Z1444 96),Z6516,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,(R Z7694 u34 34),Z2312,Z2312⟩,Z3522⟩,⟨⟨Z541,Z5237,Z541,Z541⟩,⟨(R u32 Z1632 32),Z6798,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2479 112),(R Z7817 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3771⟩,⟨⟨Z920,Z5563,Z920,Z920⟩,⟨(R (R Z1946 u6 6) u34 34),(R (R Z7135 u34 34) u123 123),(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,Z2988,Z4219⟩,⟨⟨(R u32 Z1221 32),Z6012,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7514,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,(R u48 (R u32 Z3283 32) 48),Z4719⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5071,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u21 (R u13 Z1486 13) 21),(R (R Z6554 u34 34) u119 119),(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z2348,(R Z7718 u116 116),Z2348,Z2348⟩,Z3614⟩,⟨⟨Z616,Z5271,Z616,Z616⟩,⟨(R u96 Z1653 96),(R Z6841 u34 34),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2652 u50 50) u51 51),Z3828⟩,⟨⟨Z1027,Z5671,Z1027,Z1027⟩,⟨(R u70 Z1969 70),(R (R Z7168 u119 119) u123 123),(R u70 Z1969 70),(R u70 Z1969 70)⟩,Z3060,Z4335⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R Z6164 u123 123),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u74 Z2178 74),(R Z7544 u123 123),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3331,Z4878⟩⟩,⟨⟨⟨Z404,Z5144,Z404,Z404⟩,⟨(R u32 Z1534 32),(R Z6640 u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2388 112),(R (R Z7748 u34 34) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3668⟩,⟨⟨(R u13 Z738 13),Z5309,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u115 (R u99 Z1799 99) 115),Z7060,(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,(R (R Z2783 u114 114) u117 117),Z3869⟩,⟨⟨(R u21 Z1102 21),Z5743,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2018,(R Z7331 u83 83),Z2018,Z2018⟩,Z3141,Z4423⟩,⟨⟨(R u74 Z1353 74),Z6357,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u99 Z2224 99),(R Z7587 u83 83),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3424,Z4929⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21642 ok21642)
