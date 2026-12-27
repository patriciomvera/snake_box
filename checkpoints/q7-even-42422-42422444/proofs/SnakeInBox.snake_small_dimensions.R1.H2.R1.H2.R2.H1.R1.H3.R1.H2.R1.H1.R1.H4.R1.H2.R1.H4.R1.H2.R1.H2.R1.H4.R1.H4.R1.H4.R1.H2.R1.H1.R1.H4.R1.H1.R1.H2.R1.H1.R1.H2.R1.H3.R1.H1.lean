import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s33172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 1071946878650040356) (lf 57349)) (node (lf 1351717) (lf 7895918118056491204636) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 7822320309438543102010) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 141303082827884) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828892453707914) (lf 3506553) (lf 8707773038774536716358) (lf 918828892453707914)) (node (lf 11142328850567662002190) (lf 6641584558137745408030) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 131405532717255) (lf 9298276037806919712880) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773255855) (lf 666609714020384780) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 810733705035423890) (lf 6198808653873847435288) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12416639157) (lf 9372026940224896368670) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 1157509776159227918) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204713140443) (lf 78073244827662) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 102815008776331) (lf 7600869289869380583448) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819292335) (lf 9371864818334892130348) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 1125988427864424474) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 882790199426498582) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3342667) (lf 108864805060658) (lf 1122313)) (node (lf 15436529838) (lf 7895981168451274506268) (lf 15436529838) (lf 15436529838)) (node (lf 120410416455883) (lf 9372062984415078187066) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846282987) (lf 639585917232857096) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955787) (lf 3506559) (lf 1126010965705277514) (lf 113810124955787)) (node (lf 11879702701) (lf 6862972508620426952734) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 725160912994074632) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107217) (lf 7453223273088327909388) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10256777044239291965446) (lf 6862900447727854010392) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8254873651) (lf 7822239234749645635624) (lf 8254873651) (lf 8254873651)) (node (lf 5973286937) (lf 1157562552718147598) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025498287898684) (lf 8781713106670514438158) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 85835946946058649289785356) (lf 7527109335172172431384) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564857) (lf 7600896323561772761134) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 111061479538738) (lf 14967070879) (lf 14967070879)) (node (lf 3473689) (lf 891820488425783318) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261177481) (lf 3375457) (lf 111058593857586) (lf 110512261177481)) (node (lf 128105521160357) (lf 7379535384781250838556) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285802504204) (lf 9372081006510169096264) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104127639725) (lf 675614718815289352) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 82209907429036952849055752) (lf 9371648630159615164432) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 29140480991253) (lf 7822257243650597011486) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948497) (lf 141296371941384) (lf 16174948497) (lf 16174948497)) (node (lf 16980287669) (lf 8707773006888699510796) (lf 16980287669) (lf 16980287669))) (node (node (lf 31337759301653) (lf 7379454317788934766616) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107771) (lf 9150485872852442087464) (lf 8389107771) (lf 8389107771)) (node (lf 12765696389844770185242) (lf 141297177247764) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 1056895) (lf 693635714394570772) (lf 1056895) (lf 1056895))) (node (node (lf 17044242358287) (lf 9371846792941266337816) (lf 17044242358287) (lf 17044242358287)) (node (lf 116561924391109) (lf 9371927869829187059758) (lf 116561924391109) (lf 116561924391109)) (node (lf 106390194915959185433296928) (lf 127556503478376) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522847) (lf 1125982378402955286) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42333143965709) (lf 3244399) (lf 1126008771648110662) (lf 42333143965709)) (node (lf 130304007577765) (lf 8043708243428550230044) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 9150666037728258162766) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1648386740367253582) (lf 1044942874817134600) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 29139004497941) (lf 9371729694952907980816) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633258007) (lf 9298077834343338311710) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777877) (lf 141296639819788) (lf 1777877) (lf 1777877)) (node (lf 2039929) (lf 675618017350172686) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 6641611576436974796824) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 8855220876281263800364) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 88520753332246) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 1125981278890770452) (lf 3318163) (lf 3318163))) (node (node (lf 105014032031887) (lf 9298122867041077215256) (lf 105014032031887) (lf 105014032031887)) (node (lf 126458200129735) (lf 9371783759039157452854) (lf 126458200129735) (lf 126458200129735)) (node (lf 1925351) (lf 1157562556476244038) (lf 1925351) (lf 1925351)) (node (lf 3440941) (lf 1062957274534608922) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 872488965) (lf 3506497) (lf 1071964474460454948) (lf 872488965)) (node (lf 99517413531813) (lf 9297870667660967264284) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769540) (lf 8043699252721969889338) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 141303217045614) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43432789811215) (lf 3375485) (lf 8781695123058330501190) (lf 43432789811215)) (node (lf 16040583343) (lf 7527028273677414498334) (lf 16040583343) (lf 16040583343)) (node (lf 131406606491847) (lf 88519813898248) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762365821102) (lf 8707529812508821061644) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 954862087519273109) (lf 6715317487938654404632) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416622761) (lf 7600833269868454576168) (lf 12416622761) (lf 12416622761)) (node (lf 14967038151) (lf 107762945212430) (lf 14967038151) (lf 14967038151)) (node (lf 138004481663163) (lf 1044942875219787790) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 6862900449933387776138) (lf 9371756720948718764056) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325167) (lf 7896161321232462676012) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 141300398850084) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 7453223278585886048278) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133852209157) (lf 3359055) (lf 130855037943858) (lf 40133852209157)) (node (lf 89464347826477860678565896) (lf 6862972507520915324956) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120410282221707) (lf 9298077857433082495048) (lf 120410282221707) (lf 120410282221707)) (node (lf 1941613) (lf 8707502788712033533960) (lf 1941613) (lf 1941613))) (node (node (lf 927837190414786698) (lf 6198790635077291409424) (lf 1071986461606002796) (lf 927837190414786698)) (node (lf 11879686313) (lf 8855220868584682405918) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 1157515273314795528) (lf 7583965257) (lf 7583965257)) (node (lf 132507057856689) (lf 107761535172620) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 100615985504407) (lf 7822131139562495524888) (lf 100615985504407) (lf 100615985504407)) (node (lf 138001394393243) (lf 9371765736944066543656) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 738678859507204116) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513899808129212) (lf 9224443971639603740686) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736230924) (lf 8855274908481676066840) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548473) (lf 9371783754641110941742) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 141302814277682) (lf 17114587343) (lf 17114587343)) (node (lf 3244315) (lf 107762206818326) (lf 3244315) (lf 3244315)))) (node (node (node (lf 109962438246537) (lf 3490145) (lf 1126027458379579442) (lf 109962438246537)) (node (lf 19998818348) (lf 8855274910680699322396) (lf 19998818348) (lf 19998818348)) (node (lf 130305886871749) (lf 9298086866831360507980) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 882795696045195272) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697043081) (lf 7526983229984559317008) (lf 114908697043081) (lf 114908697043081)) (node (lf 11363464596172608667668) (lf 9297996769550045495326) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14698602643) (lf 1157503178955145228) (lf 14698602643) (lf 14698602643)) (node (lf 16644735156) (lf 6051198666989325418510) (lf 16644735156) (lf 16644735156))) (node (node (lf 84628054252200188107194376) (lf 7895963151853741735960) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094009373) (lf 7822347321140702724136) (lf 4094009373) (lf 4094009373)) (node (lf 14832853147) (lf 1157509776696098838) (lf 14832853147) (lf 14832853147)) (node (lf 2105599) (lf 7305649324896429572116) (lf 2105599) (lf 2105599))) (node (node (lf 52228882915343) (lf 9371864807339775852568) (lf 52228882915343) (lf 52228882915343)) (node (lf 14228750533) (lf 9298276001523035996206) (lf 14228750533) (lf 14228750533)) (node (lf 2105567) (lf 13154656374) (lf 2105567) (lf 2105567)) (node (lf 3260709) (lf 738675009203240986) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9887797121271134789636) (lf 3375473) (lf 111063828709450) (lf 9887797121271134789636)) (node (lf 130304812884109) (lf 8043735265026314502172) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197556295) (lf 9372062995410194464846) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735783) (lf 1126007668109950984) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182981059645284720644) (lf 8043618164838932889616) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12819292311) (lf 8855364983772758523934) (lf 12819292311) (lf 12819292311)) (node (lf 14832803989) (lf 909815644810723340) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070709319761976) (lf 9224065669270903930894) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1270064576834289691) (lf 7527055291976643887128) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341791) (lf 7527109346167288709164) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 88521021210650) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 1062957274131955732) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140627843104918) (lf 9298275989428408090648) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 9371846809433940754486) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908967) (lf 1071967772794011722) (lf 1908967) (lf 1908967)) (node (lf 3408175) (lf 9224263834251578359834) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 2483134469) (lf 3227975) (lf 891802894092255268) (lf 2483134469)) (node (lf 12081004709) (lf 7379454319987958022172) (lf 12081004709) (lf 12081004709)) (node (lf 8560262142083443769480) (lf 8043708259921224646714) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621465800) (lf 141304022384758) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9961593097067841052678) (lf 3473789) (lf 1126008766682021958) (lf 9961593097067841052678)) (node (lf 3288719405) (lf 9150341752166807830558) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 108862456733766) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 882787999732121612) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47830433718279) (lf 7600761203478323494936) (lf 47830433718279) (lf 47830433718279)) (node (lf 16711622825) (lf 9150368779262130241576) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 1157536164438687758) (lf 1777753) (lf 1777753)) (node (lf 9372081034554964132026) (lf 8560181040999756775438) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043618171440365453450) (lf 7600878297068635340824) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516145) (lf 9371927868729675431980) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 1157554857613033508) (lf 8523604055) (lf 8523604055)) (node (lf 3277077) (lf 107762206261270) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 1044943972181000242) (lf 40134926016521)) (node (lf 15637749925) (lf 8855220867485170778140) (lf 15637749925) (lf 15637749925)) (node (lf 981897982156300426) (lf 7896161336625625464904) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68726792233005) (lf 666607514997129224) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9346855575561) (lf 7895891089861657165840) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686377) (lf 7379517371482252951582) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 891801246032773128) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464106941382832) (lf 1125976880844259340) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118208171532435) (lf 9150296712871999160344) (lf 118208171532435) (lf 118208171532435)) (node (lf 1126004373065261210) (lf 7896044225443127574568) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 141300398718996) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634616894) (lf 6051225691885624573972) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121506572230797) (lf 7527172385566955733016) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515697) (lf 9371864819434403758126) (lf 1515697) (lf 1515697)) (node (lf 778333) (lf 10805493810) (lf 778333) (lf 778333)) (node (lf 3375389) (lf 891795197510860822) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10403029131) (lf 3228009) (lf 130849803452466) (lf 10403029131)) (node (lf 3288702989) (lf 7896107269240841109532) (lf 3288702989) (lf 3288702989)) (node (lf 130306155323533) (lf 9371927886321861476428) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080994218401956012) (lf 909801896485994504) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7674638256168252833928) (lf 6862963493724590800912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058213) (lf 7822320294045380313118) (lf 12685058213) (lf 12685058213)) (node (lf 14631469202) (lf 1157507577001721868) (lf 14631469202) (lf 14631469202)) (node (lf 8121147479) (lf 9224038647673139658766) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969714099905612644488) (lf 9297915701458217795608) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685107373) (lf 9150548923247225389096) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 107762945277974) (lf 138003676356811) (lf 138003676356811)) (node (lf 3162371) (lf 9224110708565712601108) (lf 3162371) (lf 3162371))) (node (node (lf 52231030431767) (lf 8855364980474223640600) (lf 52231030431767) (lf 52231030431767)) (node (lf 1468220762355195910) (lf 8043618184630142189620) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2105565) (lf 909835987185123398) (lf 2105565) (lf 2105565)) (node (lf 3162411) (lf 909811792090644506) (lf 3162411) (lf 3162411)))) (node (node (node (lf 112710479093899) (lf 3482023) (lf 1126027463345782888) (lf 112710479093899)) (node (lf 1062952877965025420) (lf 8855419025868775440412) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61029271330831) (lf 9372026969911710318676) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203907735727) (lf 909801899438981128) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108257235091) (lf 8043699229632225706000) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825655833) (lf 8043744273325080887326) (lf 3825655833) (lf 3825655833)) (node (lf 14564368581) (lf 1157555955514064908) (lf 14564368581) (lf 14564368581)) (node (lf 2056315) (lf 8707601871202370748430) (lf 2056315) (lf 2056315))) (node (node (lf 120407194837147) (lf 8043564126041450856472) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341879) (lf 9371783753541599313964) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 891801247240732698) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 7453376399873705295892) (lf 3383707) (lf 3383707))) (node (node (lf 270367) (lf 6346391615862070296604) (lf 270367) (lf 270367)) (node (lf 110514274869385) (lf 7896161326730020814902) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1126010968322555978) (lf 1908841) (lf 1908841)) (node (lf 3309875) (lf 9224434971037418749978) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 4764803079) (lf 3195211) (lf 9224434976534976888868) (lf 4764803079)) (node (lf 15503646895) (lf 6641602571436743295004) (lf 15503646895) (lf 15503646895)) (node (lf 1486237360290627659) (lf 9150566947541339553850) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1117024664621220008) (lf 7305541231908302716936) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 113809185431691) (lf 3383707) (lf 1062960570653573194) (lf 113809185431691)) (node (lf 7583703085) (lf 8043555122140730982430) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 725156514947497992) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991998988336) (lf 882790198755409932) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 47832446984199) (lf 6346391613663047041048) (lf 47832446984199) (lf 47832446984199)) (node (lf 4094124059) (lf 7896017203845363302440) (lf 4094124059) (lf 4094124059)) (node (lf 5973401625) (lf 1157555955648282638) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025499227553884) (lf 909805197973864462) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 33537051025429) (lf 9150404799263056248856) (lf 33537051025429) (lf 33537051025429)) (node (lf 466993) (lf 9372080991117006307372) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 1157562554194542628) (lf 8523603999) (lf 8523603999)) (node (lf 3277079) (lf 1062931982679687190) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 1126008766681628722) (lf 79791760605864921497911300)) (node (lf 15637749897) (lf 6863008536317934354460) (lf 15637749897) (lf 15637749897)) (node (lf 1679437) (lf 9298239987019668127816) (lf 1679437) (lf 1679437)) (node (lf 1639378441399271468) (lf 666607519560531976) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 26939175837705) (lf 6862891436130552741904) (lf 26939175837705) (lf 26939175837705)) (node (lf 1378133375436881971) (lf 9371765731446508404766) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948557) (lf 1157554855733985288) (lf 16174948557) (lf 16174948557)) (node (lf 1007667) (lf 107761535729676) (lf 1007667) (lf 1007667))) (node (node (lf 963857191877664914) (lf 6420223625954293252120) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548349) (lf 7600959370658021179432) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 1157554856539291668) (lf 1794139) (lf 1794139)) (node (lf 1153061709118423230) (lf 7453178241490100633620) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 8117414157133615939732) (lf 8043681219631762702360) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105521) (lf 9298086850338686091310) (lf 2105521) (lf 2105521)) (node (lf 1056861) (lf 141304022384690) (lf 1056861) (lf 1056861)) (node (lf 3490077) (lf 8781559988681230073878) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13624369291) (lf 3244397) (lf 1044943978355294278) (lf 13624369291)) (node (lf 7315234829) (lf 8855355975473992138780) (lf 7315234829) (lf 7315234829)) (node (lf 8117504253868195217548) (lf 9372062994310682837068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574799) (lf 74774709944328) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403111059) (lf 9371720687753653223440) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 9298059819944828796958) (lf 1499191) (lf 1499191)) (node (lf 1531274456747122708) (lf 738678858970333196) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 66528440148023) (lf 7453160223793056235534) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269787) (lf 7527046284777389129752) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 9372080988917983051816) (lf 12685058205) (lf 12685058205)) (node (lf 138003407790235) (lf 1044923634303172630) (lf 138003407790235) (lf 138003407790235)) (node (lf 3252619) (lf 1044916484390141972) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614550798358) (lf 7896161310237346398232) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 127008023060679) (lf 9371864822732938641460) (lf 127008023060679) (lf 127008023060679)) (node (lf 1777825) (lf 1157555959406379078) (lf 1777825) (lf 1777825)) (node (lf 3309867) (lf 84670314594330) (lf 3309867) (lf 3309867)))) (node (node (node (lf 112711552966797) (lf 3375481) (lf 130855038009454) (lf 112711552966797)) (node (lf 3288719375) (lf 9372026939125384740892) (lf 3288719375) (lf 3288719375)) (node (lf 114912858300559) (lf 9372081014206750490710) (lf 114912858300559) (lf 114912858300559)) (node (lf 131407411798191) (lf 8707502790911056789516) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 99516339658901) (lf 9372026932528314974224) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639541) (lf 9298140884738121613342) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 725160913396727822) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 909805195020877838) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120407060603019) (lf 9371729699350954491928) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325111) (lf 7600977387255553949740) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 1157554856941944858) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 1044916485330108436) (lf 3178765) (lf 3178765))) (node (node (lf 1319071) (lf 7379409283991684235292) (lf 1319071) (lf 1319071)) (node (lf 119310502125705) (lf 9150666024534118629430) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500509225) (lf 141302814392424) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522871) (lf 891802890870865956) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 17314136068) (lf 3408193) (lf 90167872733220) (lf 17314136068)) (node (lf 1315075283132653572) (lf 8043492070646436053020) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 119310502109321) (lf 7896107285733515526202) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915977) (lf 1126029660020228204) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828892453732493) (lf 3539321) (lf 8781560015069509140550) (lf 918828892453732493)) (node (lf 11879702671) (lf 6715371534432717832222) (lf 11879702671) (lf 11879702671)) (node (lf 113813078204559) (lf 9372063014101892137072) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762366017742) (lf 882786900220477452) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 954848893111279762) (lf 6346382606463792283672) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12416639145) (lf 9298275992726942973982) (lf 12416639145) (lf 12416639145)) (node (lf 12618104422856315822102) (lf 738678859104550926) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 139105067163867) (lf 1125977980355887118) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 120407194820747) (lf 7896017195049270280216) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819292319) (lf 8855364991469339918380) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 1157562553523453978) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 693636813906198550) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13745036271621) (lf 3391821) (lf 111063828348978) (lf 13745036271621)) (node (lf 1384489) (lf 8043555121041219354652) (lf 1384489) (lf 1384489)) (node (lf 129206509478091) (lf 9372080998813587701818) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943819) (lf 882783601417109512) (lf 16040943819) (lf 16040943819))) (node (node (lf 113811198697611) (lf 3539327) (lf 9224435013918372233320) (lf 113811198697611)) (node (lf 11879702697) (lf 7379481342685233922078) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 1157506477221642248) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107185) (lf 8707601870102859120652) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87421443301523) (lf 7379409281792660979736) (lf 87421443301523) (lf 87421443301523)) (node (lf 67623924949019) (lf 7896026211044618059816) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901657) (lf 725164212334313492) (lf 8120901657) (lf 8120901657)) (node (lf 16980599021) (lf 1062927585304739854) (lf 16980599021) (lf 16980599021))) (node (node (lf 85837127537679366701088780) (lf 7600896311467144855576) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564849) (lf 8043618181331607306286) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 141300800766002) (lf 14967038159) (lf 14967038159)) (node (lf 3490073) (lf 909834886935298070) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261243017) (lf 3408225) (lf 1126010965704917042) (lf 110512261243017)) (node (lf 128104447385737) (lf 7527109337371195686940) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082885) (lf 8043708269816829296716) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 693629112761401352) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 79724190736521) (lf 6346391609265000529936) (lf 79724190736521) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 8043618172535514284062) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14698602709) (lf 1125988426656464904) (lf 14698602709) (lf 14698602709)) (node (lf 16913465556) (lf 909804098462236684) (lf 16913465556) (lf 16913465556))) (node (node (lf 48929945346069) (lf 7527028270378879615000) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074925) (lf 9298059825442386935848) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357895706) (lf 1125988427461771284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056893) (lf 9224065672569438814228) (lf 1056893) (lf 1056893))) (node (node (lf 34636696870935) (lf 7600977376260437671960) (lf 34636696870935) (lf 34636696870935)) (node (lf 116561924391109) (lf 9150666020136072118318) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827037) (lf 141302815031400) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 738675004639838234) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42334217707533) (lf 3285391) (lf 1044946177378549834) (lf 42334217707533)) (node (lf 103915460010125) (lf 8855364982673246896156) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 9298239990318203011150) (lf 1695823) (lf 1695823)) (node (lf 1648379043718479918) (lf 1062957273326649352) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 46731190542357) (lf 7600878292670588829712) (lf 46731190542357) (lf 46731190542357)) (node (lf 65425170161687) (lf 9371864810638310735902) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564368533) (lf 107762945196044) (lf 14564368533) (lf 14564368533)) (node (lf 13872528070710259417176) (lf 9224047654872394416142) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1270046982769180699) (lf 6715398552731947221016) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564735) (lf 9297942734051098345516) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 141297311465494) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 891820488291565588) (lf 3326211) (lf 3326211))) (node (node (lf 122608365592731) (lf 9371909843336049639448) (lf 122608365592731) (lf 122608365592731)) (node (lf 126458200178887) (lf 7822320307239519846454) (lf 126458200178887) (lf 126458200178887)) (node (lf 1917158) (lf 1044946175029739594) (lf 1917158) (lf 1917158)) (node (lf 3457325) (lf 107762475253786) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1409359877) (lf 3522881) (lf 107763146342436) (lf 1409359877)) (node (lf 98967590600869) (lf 9371657643955939688476) (lf 98967590600869) (lf 98967590600869)) (node (lf 7969930299079227113608) (lf 8855355991966666555450) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803241) (lf 1126030759531855982) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43433863553039) (lf 3391869) (lf 8781713137456840015942) (lf 43433863553039)) (node (lf 16040452239) (lf 7600815249972386922526) (lf 16040452239) (lf 16040452239)) (node (lf 122609439662223) (lf 88520082333708) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762097385646) (lf 8781316788803793485836) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1237015) (lf 6862891440528599253016) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 6641611585233067819048) (lf 12416622745) (lf 12416622745)) (node (lf 14967038103) (lf 891801246435426318) (lf 14967038103) (lf 14967038103)) (node (lf 1144052860663447770) (lf 1062957273729302542) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 8043492070650799079562) (lf 6863008534118911098904) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325151) (lf 9298122878036193493036) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 1157533966891794468) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 8560027923010472411158) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134925950981) (lf 3457359) (lf 13154304050) (lf 40134925950981)) (node (lf 11879653541) (lf 7600842270470639566876) (lf 11879653541) (lf 11879653541)) (node (lf 129206375243915) (lf 9371864833728054919240) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727060930637) (lf 8781289765007005958152) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 927837191354318991) (lf 6346364587667236257808) (lf 9224444023316650246252) (lf 927837191354318991)) (node (lf 11879686289) (lf 6862999530218191224862) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 88519813251080) (lf 5436416017) (lf 5436416017)) (node (lf 9445818464107210014928) (lf 1062926485121548300) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118208171548823) (lf 7895918115857467949080) (lf 118208171548823) (lf 118208171548823)) (node (lf 138001528610971) (lf 7379535391378320605224) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384921) (lf 1157515274120101908) (lf 14564384921) (lf 14564384921)) (node (lf 69827243729007) (lf 1125977980356444174) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 86322065875085) (lf 9150422813661565763608) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548465) (lf 7600959373956556062766) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 129753177489458) (lf 14966972575) (lf 14966972575)) (node (lf 3277083) (lf 1126007669049475094) (lf 3277083) (lf 3277083)))) (node (node (node (lf 109962438312073) (lf 3514795) (lf 1071986461069115442) (lf 109962438312073)) (node (lf 19998916652) (lf 9150422815860589019164) (lf 19998916652) (lf 19998916652)) (node (lf 112713566560397) (lf 9150548943038434689100) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 8707601867903835865096) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674566190327676371080) (lf 7895918111459421437968) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101716973625493) (lf 9371783745845017919518) (lf 101716973625493) (lf 101716973625493)) (node (lf 14631485652) (lf 725160913262510092) (lf 14631485652) (lf 14631485652)) (node (lf 16913170612) (lf 666610813532012558) (lf 16913170612) (lf 16913170612))) (node (node (lf 84122774184073) (lf 8043537104443686584344) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107757) (lf 9150512894450206359592) (lf 8389107757) (lf 8389107757)) (node (lf 14967070923) (lf 738678859641421846) (lf 14967070923) (lf 14967070923)) (node (lf 2105597) (lf 7453223277486374420500) (lf 2105597) (lf 2105597))) (node (node (lf 52231030431771) (lf 7822347312344609701912) (lf 52231030431771) (lf 52231030431771)) (node (lf 1630279) (lf 9372062977818008420398) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 17248583798) (lf 1826977) (lf 1826977)) (node (lf 3309861) (lf 9224110711864247484442) (lf 3309861) (lf 3309861)))) (node (node (node (lf 95117487743115) (lf 3408241) (lf 1126010970671366218) (lf 95117487743115)) (node (lf 846773498580074636) (lf 8043744272225569259548) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 43435743043599) (lf 9372081009808703979598) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192058063) (lf 7453376393276635529224) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10182981059645553156100) (lf 7600959357463881646096) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 104465954168982) (lf 9371873817837565493278) (lf 104465954168982) (lf 104465954168982)) (node (lf 1745093) (lf 1157536164304470028) (lf 1745093) (lf 1745093)) (node (lf 16712016089) (lf 738668407570071566) (lf 16712016089) (lf 16712016089))) (node (node (lf 87421711769747) (lf 7600842268271616311320) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341883) (lf 7600896322462261133356) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 141297579343898) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 1071964473386713108) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140627843104910) (lf 9372062965723380514840) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455614661) (lf 9371864823832450269238) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 1157555959674814538) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 909811795043631130) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 2483200005) (lf 3293511) (lf 909817292601770020) (lf 2483200005)) (node (lf 12282355881) (lf 7600815248872875294748) (lf 12282355881) (lf 12282355881)) (node (lf 8560262142083443753096) (lf 9371873833230728282170) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117024664621465768) (lf 5460866824533992112136) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9961593105863934074886) (lf 3506557) (lf 8781695125257353756746) (lf 9961593105863934074886)) (node (lf 3288719377) (lf 6862963501421172195358) (lf 3288719377) (lf 3288719377)) (node (lf 8781587041621250719886) (lf 141303082745889) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129722695761) (lf 7305586270103599759372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47832447000599) (lf 7895909108658213191704) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622809) (lf 7379508369780556333096) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 1044923633766301710) (lf 5973401685) (lf 5973401685)) (node (lf 1135045110511911098) (lf 891790799464349710) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 8043618172539877081226) (lf 7822239225953552613400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 499769) (lf 9150666019036560490540) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 1157555957124677668) (lf 6376054815) (lf 6376054815)) (node (lf 3162391) (lf 891795194289471510) (lf 3162391) (lf 3162391)))) (node (node (node (lf 40134926082057) (lf 3424597) (lf 1062958370958917682) (lf 40134926082057)) (node (lf 11879653513) (lf 9371729701549977747484) (lf 11879653513) (lf 11879653513)) (node (lf 1053955576194228362) (lf 9150539933640156676168) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1639378441600868428) (lf 882786899952041992) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 44531361898509) (lf 8043465042451602014224) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686353) (lf 7600878300367170224158) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 1157533965012746248) (lf 16174948559) (lf 16174948559)) (node (lf 9445818463007429755056) (lf 891820487754694668) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118209782145171) (lf 9297870665461944008728) (lf 118209782145171) (lf 118209782145171)) (node (lf 1126004373065261210) (lf 8043618178033072422952) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 891801246838079508) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186097745982) (lf 693635709831168020) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 103914386137229) (lf 7600959361861928157208) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515681) (lf 8043708253324154880046) (lf 1515681) (lf 1515681)) (node (lf 778321) (lf 8658010162) (lf 778321) (lf 778321)) (node (lf 3391773) (lf 9224263832052555104278) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624254603) (lf 3309929) (lf 1126030756914511922) (lf 13624254603)) (node (lf 3020201997) (lf 8043681221830785957916) (lf 3020201997) (lf 3020201997)) (node (lf 121509793800333) (lf 9150666036628746534988) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930401964) (lf 1044909887320375304) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10134659219) (lf 7527046280379342618640) (lf 10134659219) (lf 10134659219)) (node (lf 12685058197) (lf 7896107270340352737310) (lf 12685058197) (lf 12685058197)) (node (lf 14631485586) (lf 725164211797442572) (lf 14631485586) (lf 14631485586)) (node (lf 8121147447) (lf 675618012786769934) (lf 8121147447) (lf 8121147447))) (node (node (lf 7969822190145161576596) (lf 9371702677753190219800) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107357) (lf 9298122875837170237480) (lf 12685107357) (lf 12685107357)) (node (lf 16846119115) (lf 107762206908438) (lf 16846119115) (lf 16846119115)) (node (lf 3195139) (lf 107762072043540) (lf 3195139) (lf 3195139))) (node (node (lf 52231030431759) (lf 9150512885654113337368) (lf 52231030431759) (lf 52231030431759)) (node (lf 1468220762757849094) (lf 7822320306140008218676) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1810593) (lf 1157536168196784198) (lf 1810593) (lf 1810593)) (node (lf 3195179) (lf 1044919782925025306) (lf 3195179) (lf 3195179)))) (node (node (node (lf 112711552835723) (lf 3506545) (lf 1071986466840494188) (lf 112711552835723)) (node (lf 1062952877763625100) (lf 9150566931048665137180) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100948774286038799349235726) (lf 9150666042126304673878) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507191861423) (lf 1062924286769856520) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 99516339626131) (lf 9371864802941729341456) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639543) (lf 9298122870339612098590) (lf 8120639543) (lf 8120639543)) (node (lf 14832804037) (lf 88520082243596) (lf 14832804037) (lf 14832804037)) (node (lf 8523849851) (lf 9224110705267177717774) (lf 8523849851) (lf 8523849851))) (node (node (lf 102814874558611) (lf 8855220865286147522584) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228243487) (lf 9150485875051465343020) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 909815645750247450) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 891794097999233044) (lf 3178761) (lf 3178761))) (node (node (lf 270365) (lf 6420178592157042720796) (lf 270365) (lf 270365)) (node (lf 128107132035271) (lf 9371900852629469298742) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 1157562556744679498) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391797) (lf 1071941381629263898) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1543626759) (lf 3244363) (lf 1071946879187402788) (lf 1543626759)) (node (lf 12215238824) (lf 6862963500321660567580) (lf 12215238824) (lf 12215238824)) (node (lf 181424653697099) (lf 9298140900131284402234) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040960235) (lf 5460875831733246869512) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938927759) (lf 3408255) (lf 9224434997425697816650) (lf 96217938927759)) (node (lf 3288670225) (lf 8855211861385427648542) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 1157502079175065608) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991730552880) (lf 9224065668171392303116) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10256632915856673923078) (lf 6420178589958019465240) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4228341811) (lf 8043591156435308150824) (lf 4228341811) (lf 4228341811)) (node (lf 8120901717) (lf 88520216461326) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227553852) (lf 9224281842053018107918) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 51129237069845) (lf 9297978751853001097240) (lf 51129237069845) (lf 51129237069845)) (node (lf 1056825) (lf 7600878309163263246382) (lf 1056825) (lf 1056825)) (node (lf 14967070935) (lf 13154656306) (lf 14967070935) (lf 14967070935)) (node (lf 3375385) (lf 1071939182068645910) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 1044946171204288562) (lf 79791760605869319544422404)) (node (lf 97318121808009) (lf 7896026204447548293148) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162635) (lf 9372026963314640552008) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057873101) (lf 6051207670890045292552) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361882121) (lf 7600761199080276983824) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 7379535385880762466334) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1071945231127920648) (lf 14027432081) (lf 14027432081)) (node (lf 16980582613) (lf 1126007668378386444) (lf 16980582613) (lf 16980582613))) (node (node (lf 963870386419851410) (lf 6641584554839210524696) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094124085) (lf 7822320299542938452008) (lf 4094124085) (lf 4094124085)) (node (lf 51133398212635) (lf 1071945231933227028) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445881521099197104318) (lf 8559982885914686996500) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8117414157133615939724) (lf 8855337958876459368472) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105505) (lf 9371873826633658515502) (lf 2105505) (lf 2105505)) (node (lf 1056857) (lf 108864805806150) (lf 1056857) (lf 1056857)) (node (lf 3359007) (lf 909809596020375574) (lf 3359007) (lf 3359007)))) (node (node (node (lf 909811796654784651) (lf 3309933) (lf 1062958376864809030) (lf 909811796654784651)) (node (lf 59926403915789) (lf 9298077833243826683932) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 9372081008709192351820) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574767) (lf 1125974681821003784) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237139) (lf 7379481334988652527632) (lf 1237139) (lf 1237139)) (node (lf 31339772796951) (lf 8043699237328807100446) (lf 31339772796951) (lf 31339772796951)) (node (lf 186923151433748) (lf 738667313360044044) (lf 186923151433748) (lf 186923151433748)) (node (lf 8523800663) (lf 8559964868217642598414) (lf 8523800663) (lf 8523800663))) (node (node (lf 32437673631771) (lf 7600833261072361553944) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 6862972516317008347180) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029609626) (lf 1157552657650221078) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260675) (lf 1062930883168059412) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614550798350) (lf 8043744270026546003992) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 127008023109831) (lf 9372026952319524274228) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105553) (lf 108862456643654) (lf 2105553) (lf 2105553)) (node (lf 3326251) (lf 1125984577425653786) (lf 3326251) (lf 3326251)))) (node (node (node (lf 774704907479523466) (lf 3408249) (lf 1126030761880666222) (lf 774704907479523466)) (node (lf 7449485359) (lf 9372080982320913285148) (lf 7449485359) (lf 7449485359)) (node (lf 131405666967751) (lf 9298239996915272777818) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452495) (lf 9224011624975863758860) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108525703317) (lf 9298275985030361579536) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825541145) (lf 9371927861033094037534) (lf 3825541145) (lf 3825541145)) (node (lf 48934106488855) (lf 725162012908371982) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523833403) (lf 1044913185855258638) (lf 8523833403) (lf 8523833403))) (node (node (lf 120409073885339) (lf 6715425574329711493144) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 8043699245025388494892) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 1157555956453589018) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 1071938083094380564) (lf 3244301) (lf 3244301))) (node (node (lf 1319069) (lf 7526983236581629083676) (lf 1319069) (lf 1319069)) (node (lf 128106595147913) (lf 9372026953419035902006) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361844068098120) (lf 1126027460996972648) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3359035) (lf 909817289648783396) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 1204363) (lf 3440961) (lf 1125990074983792676) (lf 1204363)) (node (lf 1315079681179164676) (lf 8855148809891132719132) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 128106595131529) (lf 8043681238323460374586) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 1157562559026380908) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3187075) (lf 909835984299442246) (lf 1171471)) (node (lf 16040468655) (lf 6862945487022662680606) (lf 16040468655) (lf 16040468655)) (node (lf 122609439694991) (lf 9372081028500401651824) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372026984762366017710) (lf 7305577262904345001996) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954862087250813074) (lf 6420169582758764707864) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416639129) (lf 9372080983420424912926) (lf 12416639129) (lf 12416639129)) (node (lf 14564384967) (lf 1157515273717448718) (lf 14564384967) (lf 14564384967)) (node (lf 139105067032763) (lf 891820487888912398) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120409073868947) (lf 8043591147639215128600) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325175) (lf 9298086849239174463532) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 90170758414372) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 738672805616582678) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541129293829) (lf 3457357) (lf 127556503011378) (lf 22541129293829)) (node (lf 57727112224777) (lf 9297933718055750565916) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813212455051) (lf 8855355999663247949896) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250187) (lf 7305550239107557474312) (lf 16846250187) (lf 16846250187))) (node (node (lf 783713206245908618) (lf 5756068777307456864272) (lf 9224444021117626990696) (lf 783713206245908618)) (node (lf 11879702673) (lf 7600842271570151194654) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 725162012505718792) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 738667312621846540) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 100615582834835) (lf 7526983234382605828120) (lf 100615582834835) (lf 100615582834835)) (node (lf 8254873627) (lf 8043600163634562908200) (lf 8254873627) (lf 8254873627)) (node (lf 14564384981) (lf 693635715132768276) (lf 14564384981) (lf 14564384981)) (node (lf 16980599005) (lf 9224434964440348983310) (lf 16980599005) (lf 16980599005))) (node (node (lf 85837127663781805736280084) (lf 7896044216647034552344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564833) (lf 8855274920576303972398) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 127550328553505) (lf 17114587351) (lf 17114587351)) (node (lf 3522841) (lf 1062957274266173462) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92369178460297) (lf 3440993) (lf 1071984262045827122) (lf 92369178460297)) (node (lf 8560118009301034107016) (lf 7822257242551085383708) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724082829) (lf 8855365009061525962828) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091597) (lf 882790198486974472) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 97316511015053) (lf 6862900443329807499280) (lf 97316511015053) (lf 97316511015053)) (node (lf 11363464596172608782372) (lf 8855274911780210950174) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14430150803) (lf 1157562552315494408) (lf 14430150803) (lf 14430150803)) (node (lf 16913465524) (lf 1062926485793112076) (lf 16913465524) (lf 16913465524))) (node (node (lf 84628054252200188107210772) (lf 7600815246673852039192) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074909) (lf 9371846801737359360040) (lf 4094074909) (lf 4094074909)) (node (lf 14832853195) (lf 1157562553120800788) (lf 14832853195) (lf 14832853195)) (node (lf 1056889) (lf 738671706104954900) (lf 1056889) (lf 1056889))) (node (node (lf 52228882915351) (lf 8043699234030272217112) (lf 52228882915351) (lf 52228882915351)) (node (lf 13691846853) (lf 9298239972726016966702) (lf 13691846853) (lf 13691846853)) (node (lf 1827033) (lf 141303083466860) (lf 1827033) (lf 1827033)) (node (lf 3195173) (lf 882795697253154842) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42334217805837) (lf 3309935) (lf 1062960575888064586) (lf 42334217805837)) (node (lf 130304812884133) (lf 9371873816738053865500) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523139599) (lf 9372026966613175435342) (lf 44535523139599) (lf 44535523139599)) (node (lf 1648386740299874350) (lf 1071964472581406728) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 46732801155093) (lf 7896026197850478526480) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544570728470) (lf 7896134291938117009438) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14832804037) (lf 141300398653452) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259286072) (lf 693632411296284686) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1270064574955225115) (lf 6862972505321892069400) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228341815) (lf 9371729710346070769708) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 738678859909857306) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 909834886801080340) (lf 3350935) (lf 3350935))) (node (node (lf 7010483411371519295630) (lf 9150666008041444212760) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1646665) (lf 7896107283534492270646) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1157552661139882058) (lf 16040927463) (lf 16040927463)) (node (lf 3506477) (lf 1126007669317910554) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 2483101701) (lf 3547567) (lf 1126007669988999204) (lf 2483101701)) (node (lf 11544101029) (lf 6420223628153316507676) (lf 11544101029) (lf 11544101029)) (node (lf 8560226109437932765320) (lf 9298077849736501100602) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 1157562559160598638) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43433863667727) (lf 3416479) (lf 1062958371630317638) (lf 43433863667727)) (node (lf 1071961176731410574) (lf 7822176178857304195102) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532684431) (lf 88520216551438) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372022478413690945710) (lf 666609718583787532) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 30238650343447) (lf 7379400274593406222360) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622837) (lf 6715398561528040243240) (lf 16711622837) (lf 16711622837)) (node (lf 14430036119) (lf 1157533965415399438) (lf 14430036119) (lf 14430036119)) (node (lf 1144052860663447738) (lf 107761669947406) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 8043618172539944263826) (lf 7379517368183718068248) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 9371806279240076607646) (lf 8855419034664868462636) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604059) (lf 909817295487451172) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 8707601875600417259542) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666230281) (lf 3539279) (lf 137452107808818) (lf 22541666230281)) (node (lf 12416524453) (lf 7895990175650529263644) (lf 12416524453) (lf 12416524453)) (node (lf 120410416439435) (lf 7896134315027861192776) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930605) (lf 639585921796259848) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927837191354310794) (lf 7526956208386795044880) (lf 1126030756914577518) (lf 927837191354310794)) (node (lf 16174686381) (lf 7379508364282998194206) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 107762945163272) (lf 7583965201) (lf 7583965201)) (node (lf 9445818464107210014896) (lf 1071933684510507020) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 118209782161559) (lf 8043492068447412797464) (lf 118209782161559) (lf 118209782161559)) (node (lf 104466222637210) (lf 7600896320263237877800) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564368585) (lf 88520618557460) (lf 14564368585) (lf 14564368585)) (node (lf 69826975227999) (lf 882788000268992532) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 103914386186389) (lf 9297996766251510611992) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548449) (lf 7600977388355065577518) (lf 1548449) (lf 1548449)) (node (lf 17114587295) (lf 141303082745906) (lf 17114587295) (lf 17114587295)) (node (lf 3293467) (lf 7453376400973216923670) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900812294652559497) (lf 3539297) (lf 129750291808306) (lf 900812294652559497)) (node (lf 19998916654) (lf 9297996768450533867548) (lf 19998916654) (lf 19998916654)) (node (lf 121509793849485) (lf 8855419052257054507084) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399416012) (lf 107761266737160) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7674638256168252850316) (lf 8043492064049366286352) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622757) (lf 7527172388865490616350) (lf 12416622757) (lf 12416622757)) (node (lf 119861130461330) (lf 666609719321985036) (lf 119861130461330) (lf 119861130461330)) (node (lf 138555109834932) (lf 882786900354695182) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 101715094462601) (lf 8855193843688383250456) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107741) (lf 7896161319033439420456) (lf 8389107741) (lf 8389107741)) (node (lf 16846151899) (lf 88520752775190) (lf 16846151899) (lf 16846151899)) (node (lf 2105593) (lf 8707601874500905631764) (lf 2105593) (lf 2105593))) (node (node (lf 34636696838159) (lf 7896134288639582126104) (lf 34636696838159) (lf 34636696838159)) (node (lf 1468220762757857351) (lf 9372080992216517935150) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810649) (lf 137452108128378) (lf 1810649) (lf 1810649)) (node (lf 3424553) (lf 107762474696730) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112709673787531) (lf 3441009) (lf 1062977068562481256) (lf 112709673787531)) (node (lf 1062952877965025444) (lf 9298122869240100470812) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 61028197556239) (lf 9298122900026426048596) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192058031) (lf 8707754990291166740488) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86321931657363) (lf 8043681215233716191248) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 7896161313535881281566) (lf 1515577) (lf 1515577)) (node (lf 14295802005) (lf 1157552656979132428) (lf 14295802005) (lf 14295802005)) (node (lf 16711884985) (lf 882795696447848462) (lf 16711884985) (lf 16711884985))) (node (node (lf 87421711769739) (lf 7822203197156533583896) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228309039) (lf 8043618180232095678508) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 107762945310746) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 107762072600596) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843072142) (lf 9372080980121890029592) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119310502125765) (lf 7896134305132256542774) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958119) (lf 111061479899210) (lf 1958119) (lf 1958119)) (node (lf 3522863) (lf 1044919783864991770) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1006706695) (lf 3342663) (lf 8707908128071660404772) (lf 1006706695)) (node (lf 15503581353) (lf 7895963154052764991516) (lf 15503581353) (lf 15503581353)) (node (lf 1663051) (lf 8043735281518988918842) (lf 1663051) (lf 1663051)) (node (lf 1080992019110232232) (lf 630578717978099720) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9961593105864873598982) (lf 3539325) (lf 1044946172144058442) (lf 9961593105864873598982)) (node (lf 3288703017) (lf 7379472335485979164702) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 17247944737) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695729) (lf 6051225687487578062860) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47830836371463) (lf 8043483061248158040088) (lf 47830836371463) (lf 47830836371463)) (node (lf 1531963) (lf 7600869298665473605672) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 1157554856136638478) (lf 5973401673) (lf 5973401673)) (node (lf 1144052309766652090) (lf 8560199055398266290190) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1286173) (lf 7896026202248525037592) (lf 1286173) (lf 1286173)) (node (lf 499761) (lf 9372026947921477763116) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 141298250989604) (lf 8523604047) (lf 8523604047)) (node (lf 3211543) (lf 909809593067388950) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79790579942186610048679940) (lf 3490133) (lf 1071965570347876402) (lf 79790579942186610048679940)) (node (lf 15637815465) (lf 6862999529118679597084) (lf 15637815465) (lf 15637815465)) (node (lf 1053962173263995018) (lf 9298122893429356281928) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1639378441600868396) (lf 7305577260705321746440) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 26939175854089) (lf 5829873768000938803216) (lf 26939175854089) (lf 26939175854089)) (node (lf 32439284441139) (lf 7896026205547059920926) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 909815644542287880) (lf 14027448465) (lf 14027448465)) (node (lf 1007735) (lf 909834886264209420) (lf 1007735) (lf 1007735))) (node (node (lf 118209782210711) (lf 9371657641756916432920) (lf 118209782210711) (lf 118209782210711)) (node (lf 137451571470490) (lf 9371783751342576058408) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564270233) (lf 909815645347594260) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711701987074490430) (lf 882790199292280852) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 121506572181645) (lf 7822320290746845429784) (lf 121506572181645) (lf 121506572181645)) (node (lf 2105529) (lf 8855364992568851546158) (lf 2105529) (lf 2105529)) (node (lf 761945) (lf 17247944754) (lf 761945) (lf 761945)) (node (lf 3440925) (lf 8560199059796312801302) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10403045515) (lf 3342697) (lf 137447141720114) (lf 10403045515)) (node (lf 7315234853) (lf 9150485866255372320796) (lf 7315234853) (lf 7315234853)) (node (lf 130305886822541) (lf 9372026965513663807564) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399170220) (lf 1062924286098292744) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 10403094675) (lf 7600833256674315042832) (lf 10403094675) (lf 10403094675)) (node (lf 12148056213) (lf 8043681222930297585694) (lf 12148056213) (lf 12148056213)) (node (lf 1744981) (lf 693631317086257164) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 882787999866339342) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7969822190145161576584) (lf 6420241640352802766872) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091067) (lf 9372026945722454507560) (lf 16980091067) (lf 16980091067)) (node (lf 14698504347) (lf 141300398735382) (lf 14698504347) (lf 14698504347)) (node (lf 3219847) (lf 891794094777843732) (lf 3219847) (lf 3219847))) (node (node (lf 86440483642843358226989070) (lf 9298086838244058185752) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 118211393167559) (lf 7896107282434980642868) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 1157554859894734918) (lf 1777873) (lf 1777873)) (node (lf 3244331) (lf 1062934181702942746) (lf 3244331) (lf 3244331)))) (node (node (node (lf 95118293082253) (lf 3539313) (lf 129755526381676) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 9298140883638609985564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929432590) (lf 9372026971011221946454) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485263) (lf 1125974681821560840) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108525670547) (lf 8855364976076177129488) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825639465) (lf 8855419026968287068190) (lf 3825639465) (lf 3825639465)) (node (lf 121510330671253) (lf 141296640376844) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827377979483) (lf 107761669390350) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120407060603027) (lf 9150368770466037219352) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341871) (lf 9298059827641410191404) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 1157536165243994138) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 8781559987581718446100) (lf 3211529) (lf 3211529))) (node (node (lf 270361) (lf 6641539521041959993372) (lf 270361) (lf 270361)) (node (lf 114912455614601) (lf 9371909859828724056118) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 1157554862176436328) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424565) (lf 1125984577426210842) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 4764852231) (lf 3260747) (lf 9224443983734231646244) (lf 4764852231)) (node (lf 15436464296) (lf 7527046286976412385308) (lf 15436464296) (lf 15436464296)) (node (lf 181425459003467) (lf 9371927876426256826426) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846266603) (lf 5534662808028219293704) (lf 16846266603) (lf 16846266603))) (node (node (lf 113811198713999) (lf 3441023) (lf 1071967769908330570) (lf 113811198713999)) (node (lf 7583703081) (lf 9297933719155262193694) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 725157614459142152) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279994892218925104) (lf 738667308058443788) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10256777031044749778950) (lf 6641539518842936737816) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4228341787) (lf 7379517376979811090472) (lf 4228341787) (lf 4228341787)) (node (lf 5973385241) (lf 141296774594574) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227422780) (lf 8781695092272004923406) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 33537051025421) (lf 9371765728147973521432) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 9371765740242601426990) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070927) (lf 108862456250418) (lf 14967070927) (lf 14967070927)) (node (lf 3408153) (lf 82471291338774) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92919001391241) (lf 3391835) (lf 1062960569982206002) (lf 92919001391241)) (node (lf 128104984289445) (lf 8043600157037493141532) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551710733) (lf 9298276015816687157320) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873069) (lf 675614714251886600) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 82209907429036952849072140) (lf 7822122127965194256400) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339638579237) (lf 7527109338470707314718) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948553) (lf 1157555955245629448) (lf 16174948553) (lf 16174948553)) (node (lf 16980582581) (lf 7453376395475658784780) (lf 16980582581) (lf 16980582581))) (node (node (lf 1253401) (lf 6715371531134182948888) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 7896107275837910876200) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978075) (lf 1157555956050935828) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153061708313116862) (lf 8707556838504631844884) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 8117414157133615890572) (lf 9150485864056349065240) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445588753034933305504) (lf 7896161322331974303790) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729121) (lf 141300533329990) (lf 729121) (lf 729121)) (node (lf 3408159) (lf 9224416954439885979670) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1155085) (lf 3342701) (lf 1071965576119566406) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 9371864809538799108124) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 7896161339924160348238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856700463) (lf 891820487486259208) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269907) (lf 7600842263873569800208) (lf 1269907) (lf 1269907)) (node (lf 65424767508503) (lf 8855355976573503766558) (lf 65424767508503) (lf 65424767508503)) (node (lf 1531274456747122708) (lf 1157515273583230988) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 7986667575) (lf 8707538820807587446798) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029859676187) (lf 7895981166252251250712) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 7527055302971760164908) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 1157554856673509398) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 1071938082557018132) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614550765582) (lf 8855401009271242670104) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661570236615) (lf 9372080995515052818484) (lf 117661570236615) (lf 117661570236615)) (node (lf 1712289) (lf 141300532691014) (lf 1712289) (lf 1712289)) (node (lf 3375405) (lf 891820488694218778) (lf 3375405) (lf 3375405)))) (node (node (node (lf 918820095555379338) (lf 3424633) (lf 137452107808886) (lf 918820095555379338)) (node (lf 4228243471) (lf 6346436652957855711262) (lf 4228243471) (lf 4228243471)) (node (lf 114912858267791) (lf 9372026973210245202010) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773452463) (lf 5682263784414951669772) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136316053) (lf 9372080975723843518480) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639529) (lf 9150666011339979096094) (lf 8120639529) (lf 8120639529)) (node (lf 52232641372183) (lf 1157507577135939598) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827243499579) (lf 1062927584633176078) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102815008776339) (lf 7379508360984463310872) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325087) (lf 8855355984270085161004) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 88521021767706) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 1125981278891327508) (lf 3293453) (lf 3293453))) (node (node (lf 1319065) (lf 7600770212876601507868) (lf 1319065) (lf 1319065)) (node (lf 128107132035269) (lf 9372062982216054931510) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621357445551554600) (lf 1157562558757945448) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506491) (lf 1044925280483164196) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 1196170) (lf 3473729) (lf 909834887874822180) (lf 1196170)) (node (lf 1315079681447600132) (lf 9150296715071022415900) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 128107132035209) (lf 9150485882748046737466) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 130852689199214) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 25840603766799) (lf 3219847) (lf 9224281872839343685702) (lf 25840603766799)) (node (lf 12819226767) (lf 7379454321087469649950) (lf 12819226767) (lf 12819226767)) (node (lf 131405532717199) (lf 9372081032898448162936) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 7453151215494289850380) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954862087519248530) (lf 6641530511643681980440) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711622839) (lf 7379472340983537303592) (lf 16711622839) (lf 16711622839)) (node (lf 14564384919) (lf 88520215904270) (lf 14564384919) (lf 14564384919)) (node (lf 140204578660539) (lf 909834886398427150) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120409073868939) (lf 9150395792063801491480) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819226783) (lf 9371873825534146887724) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 107763146694692) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 882795696984719382) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133315338245) (lf 3490125) (lf 129755526299698) (lf 40133315338245)) (node (lf 10920940896786848227336) (lf 9371720694350722990108) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 129207314784459) (lf 9150503904843137646664) (lf 129207314784459) (lf 129207314784459)) (node (lf 1126030764565946570) (lf 7453124191697502322696) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 927828394321764490) (lf 5829855753602429288464) (lf 1126027458379694184) (lf 927828394321764490)) (node (lf 16174686383) (lf 8043564129339985739806) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 738678858701897736) (lf 5436448785) (lf 5436448785)) (node (lf 132507057856721) (lf 9224110704167666089996) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118207768879251) (lf 7600770210677578252312) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550665754) (lf 9150404808059149271080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384969) (lf 1157509776561881108) (lf 14564384969) (lf 14564384969)) (node (lf 16980598973) (lf 1071934784559497230) (lf 16980598973) (lf 16980598973))) (node (node (lf 85837127663781805736280076) (lf 8043618169236979400728) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105535) (lf 9297996778346138517550) (lf 2105535) (lf 2105535)) (node (lf 14967038111) (lf 127554154201138) (lf 14967038111) (lf 14967038111)) (node (lf 3195163) (lf 1071964473520930838) (lf 3195163) (lf 3195163)))) (node (node (node (lf 109961364504713) (lf 3473761) (lf 127551268519986) (lf 109961364504713)) (node (lf 3959808045) (lf 8043618171436002656284) (lf 3959808045) (lf 3959808045)) (node (lf 121509793849541) (lf 9150512914241415659596) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091565) (lf 738665109035188232) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114908697059465) (lf 7379409277394614468624) (lf 114908697059465) (lf 114908697059465)) (node (lf 11363464594523139899412) (lf 9150422816960100646942) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14698586259) (lf 725157614727577612) (lf 14698586259) (lf 14698586259)) (node (lf 138555109834932) (lf 1125976880844816396) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 84628054252200188107210760) (lf 7822176175558769311768) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 9371864816135868874792) (lf 8389107765) (lf 8389107765)) (node (lf 16846135515) (lf 725164212468531222) (lf 16846135515) (lf 16846135515)) (node (lf 1056881) (lf 882795696850501652) (lf 1056881) (lf 1056881))) (node (node (lf 34636696870927) (lf 9150503878454858579992) (lf 34636696870927) (lf 34636696870927)) (node (lf 14228717765) (lf 9372026949020989390894) (lf 14228717765) (lf 14228717765)) (node (lf 1827025) (lf 141303217684590) (lf 1827025) (lf 1827025)) (node (lf 3227941) (lf 8707601877799440515098) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9887797121270329483268) (lf 3342703) (lf 1071967775142821962) (lf 9887797121270329483268)) (node (lf 130303739076749) (lf 7896161312436369653788) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232104534087) (lf 9298276019115222040654) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507192090799) (lf 107761267294216) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182836931263069331460) (lf 9371765723749927010320) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416639127) (lf 8043708244528061857822) (lf 12416639127) (lf 12416639127)) (node (lf 1810645) (lf 1157533965281181708) (lf 1810645) (lf 1810645)) (node (lf 113643749955258445145505848) (lf 882790198889627662) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1270064576834273307) (lf 7379481339386699038744) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341807) (lf 9371765739143089799212) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 1157515274522755098) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 1044942875622440980) (lf 3416479) (lf 3416479))) (node (node (lf 8191075032088930599054) (lf 9372026936926361485336) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729796874311) (lf 8043681236124437119030) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1157554860163170378) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 891797396534116378) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1409392645) (lf 3211591) (lf 7453376408669798318116) (lf 1409392645)) (node (lf 12080971941) (lf 6862945485923151052828) (lf 12080971941) (lf 12080971941)) (node (lf 8560262138234951729288) (lf 9371864826031473524794) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835670185) (lf 137449758998646) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9961448981879765196806) (lf 3441021) (lf 1071965570885075014) (lf 9961448981879765196806)) (node (lf 1450033) (lf 8043537107742221467678) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 88520619204628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 9224038646573628030988) (lf 1974385) (lf 1974385))) (node (node (lf 47830836387863) (lf 7526974227183351070744) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 7379481348182792060968) (lf 12416524441) (lf 12416524441)) (node (lf 999917878962077846) (lf 909815644944941070) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1144052860663316666) (lf 1126007668512604174) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8043618172539944263818) (lf 7527091320773662916632) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 516153) (lf 9298140892434703007788) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 1157536165915082788) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 9224110709665224228886) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852274697) (lf 3375445) (lf 909835981346619442) (lf 40133852274697)) (node (lf 11342749833) (lf 8043564128240474112028) (lf 11342749833) (lf 11342749833)) (node (lf 1053962173398221003) (lf 8855365006862502707272) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129722466349) (lf 9224011622776840503304) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187857) (lf 7600743184681767469072) (lf 1187857) (lf 1187857)) (node (lf 11879653521) (lf 8043591150937750011934) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 141300398620680) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107209818288) (lf 76973733199884) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 100615985488019) (lf 8855148807692109463576) (lf 100615985488019) (lf 100615985488019)) (node (lf 137451705696443) (lf 7822257249148155150376) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885013) (lf 141297176690708) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634747998) (lf 675621315885056020) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 121506572230805) (lf 9371783742546483036184) (lf 121506572230805) (lf 121506572230805)) (node (lf 2105533) (lf 8855355985369596788782) (lf 2105533) (lf 2105533)) (node (lf 9371950412022486253726) (lf 141303216980018) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326235) (lf 8707754997987748134934) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9597722763) (lf 3211625) (lf 1126029657402867762) (lf 9597722763)) (node (lf 1417261) (lf 9371783744745506291740) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 9298140910026889052236) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399415980) (lf 891787497708077064) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7674638256168252850312) (lf 6420241635954756255760) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103915996881045) (lf 7600959365160463040542) (lf 103915996881045) (lf 103915996881045)) (node (lf 14363033746) (lf 1157506477490077708) (lf 14363033746) (lf 14363033746)) (node (lf 8523817079) (lf 8781316789903305113614) (lf 8523817079) (lf 8523817079))) (node (node (lf 6789122479188201341064) (lf 9150341748868272947224) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685107381) (lf 8043744278822639026216) (lf 12685107381) (lf 12685107381)) (node (lf 14967070875) (lf 141297310908438) (lf 14967070875) (lf 14967070875)) (node (lf 2105585) (lf 738671710668357652) (lf 2105585) (lf 2105585))) (node (node (lf 52228882882575) (lf 8043708241229526974488) (lf 52228882882575) (lf 52228882882575)) (node (lf 1468216364308684806) (lf 9371765743541136310324) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1810641) (lf 141304022990970) (lf 1810641) (lf 1810641)) (node (lf 3457321) (lf 891797393312727066) (lf 3457321) (lf 3457321)))) (node (node (node (lf 95118293049483) (lf 3457393) (lf 127556503126120) (lf 95118293049483)) (node (lf 1062946280693858444) (lf 9371909845535072895004) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 61028197523471) (lf 9371909876321398472788) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735759) (lf 891787500929466376) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516071190675) (lf 9150485859658302554128) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655861) (lf 8043735266125826129950) (lf 3825655861) (lf 3825655861)) (node (lf 1745045) (lf 1157554856002420748) (lf 1745045) (lf 1745045)) (node (lf 1153058409375531192) (lf 8560027918612425900046) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 102815008792731) (lf 7895990173451506008088) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309023) (lf 9297996777246626889772) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 141300398768154) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1126007668915257364) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 6198817663272125448220) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 9371873831031705026614) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892551) (lf 141300801126474) (lf 1892551) (lf 1892551)) (node (lf 3277107) (lf 1062934182374506522) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1543577607) (lf 3162443) (lf 9224416962136467374116) (lf 1543577607)) (node (lf 15503646889) (lf 8043537106642709839900) (lf 15503646889) (lf 15503646889)) (node (lf 50033081294923) (lf 8855419042361449857082) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117020816129196200) (lf 882782501905465352) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 96216999387275) (lf 3359103) (lf 8781713139655863271498) (lf 96216999387275)) (node (lf 3288702993) (lf 7527046288075924013086) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 137449759055994) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991999184944) (lf 693631311784656908) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 47832447049751) (lf 6198817661073102192664) (lf 47832447049751) (lf 47832447049751)) (node (lf 33539064487963) (lf 7822230227550390878248) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901719) (lf 1071945231530573838) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 8707773007988211138574) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 8043600154838469885976) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056829) (lf 9298276000423524368428) (lf 1056829) (lf 1056829)) (node (lf 6375989279) (lf 1125990077601628196) (lf 6375989279) (lf 6375989279)) (node (lf 3227927) (lf 1044917583901769750) (lf 3227927) (lf 3227927)))) (node (node (node (lf 79791760533807327459983364) (lf 3539285) (lf 108859570569266) (lf 79791760533807327459983364)) (node (lf 12416524425) (lf 8043591149838238384156) (lf 12416524425) (lf 12416524425)) (node (lf 1053962173398212746) (lf 9150666034429723279432) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1639371844329504812) (lf 7453151213295266594824) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 44531361898505) (lf 6420169578360718196752) (lf 44531361898505) (lf 44531361898505)) (node (lf 3959857203) (lf 8043600158137004769310) (lf 3959857203) (lf 3959857203)) (node (lf 14027432137) (lf 1157552656710696968) (lf 14027432137) (lf 14027432137)) (node (lf 974899) (lf 1071964472849842188) (lf 974899) (lf 974899))) (node (node (lf 819742003801809042) (lf 6346436649659320827928) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 137451705688218) (lf 7527172394363048755240) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711884953) (lf 1157552657516003348) (lf 16711884953) (lf 16711884953)) (node (lf 140204578824383) (lf 7305604288900155785236) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8117288054694580748428) (lf 7896107267041817853976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1450145) (lf 9150512897748741242926) (lf 1450145) (lf 1450145)) (node (lf 761937) (lf 137449758998578) (lf 761937) (lf 761937)) (node (lf 3473693) (lf 8707773012386257649686) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13624270987) (lf 3178861) (lf 909835989533933638) (lf 13624270987)) (node (lf 4094009357) (lf 8043699236229295472668) (lf 4094009357) (lf 4094009357)) (node (lf 8707854109071898132676) (lf 9298276018015710412876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1071931485487251464) (lf 1957999) (lf 1957999))) (node (node (lf 1220755) (lf 8043555114444149587984) (lf 1220755) (lf 1220755)) (node (lf 846777897163456660) (lf 9150485867354883948574) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1531274456747122708) (lf 1157509776025010188) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 69827109511223) (lf 7305586271203111387150) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7969822190145161560200) (lf 7379472332187444281368) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685058221) (lf 9372062974519473537064) (lf 12685058221) (lf 12685058221)) (node (lf 16846119067) (lf 891801246972297238) (lf 16846119067) (lf 16846119067)) (node (lf 3227907) (lf 909808493555761172) (lf 3227907) (lf 3227907))) (node (node (lf 86441664234464075638292494) (lf 9371873814539030609944) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 127007486189767) (lf 8043681235024925491252) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105561) (lf 1071965573770756166) (lf 2105561) (lf 2105561)) (node (lf 3260715) (lf 1071941381091901466) (lf 3260715) (lf 3260715)))) (node (node (node (lf 112711552868493) (lf 3252619) (lf 1126029662369038444) (lf 112711552868493)) (node (lf 1433647) (lf 9371927859933582409756) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 9298276023513268551766) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773485231) (lf 6051171644292049518604) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283283) (lf 9298122862643030704144) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639449) (lf 9150566932148176764958) (lf 3825639449) (lf 3825639449)) (node (lf 14295802005) (lf 1157562552583929868) (lf 14295802005) (lf 14295802005)) (node (lf 69827377979451) (lf 891790796242960398) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102814874558603) (lf 9297942723055982067736) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341855) (lf 9371846803936382615596) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 1157552657918656538) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 909808496508747796) (lf 3326217) (lf 3326217))) (node (node (lf 270353) (lf 6862900449926877265948) (lf 270353) (lf 270353)) (node (lf 128107668906183) (lf 9371927874227233570870) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129453998121) (lf 1071984265468428392) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359031) (lf 107763145785380) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 4764917767) (lf 3293515) (lf 1125990074984349732) (lf 4764917767)) (node (lf 15436529832) (lf 7822194192156302082076) (lf 15436529832) (lf 15436529832)) (node (lf 181425459019851) (lf 9372026955618059157562) (lf 181425459019851) (lf 181425459019851)) (node (lf 15906726091) (lf 6051171642093026263048) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 3473791) (lf 9224444004624952574026) (lf 96217938911371)) (node (lf 7583703057) (lf 9371720695450234617886) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 1157503178686709768) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107241) (lf 882795696313630732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10256777044238889312262) (lf 6715326495137909162008) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3959840795) (lf 7600878305864728363048) (lf 3959840795) (lf 3959840795)) (node (lf 8120901705) (lf 1125988427059118094) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672121417788) (lf 9224416950041839468558) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069837) (lf 7379535382582227583000) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564861) (lf 7527109347266800336942) (lf 1564861) (lf 1564861)) (node (lf 17114587355) (lf 141300532297778) (lf 17114587355) (lf 17114587355)) (node (lf 3424537) (lf 1125982378402398230) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110511187435657) (lf 3318163) (lf 1071967769371164722) (lf 110511187435657)) (node (lf 101716168319113) (lf 9371765730346996776988) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249052440094493458444) (lf 9372062992111659581512) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139104127639757) (lf 882787999463686152) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 82209907429036952849072136) (lf 8043483056850111528976) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 33538661834789) (lf 7600896314765679738910) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027399313) (lf 88519813808136) (lf 14027399313) (lf 14027399313)) (node (lf 16711852213) (lf 891789699952721932) (lf 16711852213) (lf 16711852213))) (node (node (lf 13745439023113) (lf 6862945483724127797272) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124061) (lf 8043681228427855724584) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 88520619114516) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105473) (lf 8781343814799604269076) (lf 2105473) (lf 2105473))) (node (node (lf 1302559) (lf 9298059816646293913624) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 8855419035764380090414) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056849) (lf 111063829061706) (lf 1056849) (lf 1056849)) (node (lf 3490079) (lf 1062931983351250966) (lf 3490079) (lf 3490079)))) (node (node (node (lf 24740957921293) (lf 3211631) (lf 108864805453894) (lf 24740957921293)) (node (lf 97318390243469) (lf 7896134290838605381660) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 9371927887421373104206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438094895) (lf 909834885995773960) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1220629) (lf 8855220860888101011472) (lf 1220629) (lf 1220629)) (node (lf 34638307680279) (lf 9150503881753393463326) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564368581) (lf 88520081686540) (lf 14564368581) (lf 14564368581)) (node (lf 69826975031351) (lf 8781325797102559870990) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738724379) (lf 8043555118842196099096) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 7600842279266732589100) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 1157555956185153558) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 81371779710996) (lf 3293443) (lf 3293443))) (node (node (lf 87421577519247) (lf 9150548914451132366872) (lf 87421577519247) (lf 87421577519247)) (node (lf 126457663258823) (lf 8043618185729653817398) (lf 126457663258823) (lf 126457663258823)) (node (lf 9445732885817342951584) (lf 1126008769299300422) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391789) (lf 1044942876025094170) (lf 3391789) (lf 3391789)))) (node (node (node (lf 918828891648401546) (lf 3449251) (lf 8560199086184591867974) (lf 918828891648401546)) (node (lf 7449468943) (lf 6420223629252828135454) (lf 7449468943) (lf 7449468943)) (node (lf 122609439695047) (lf 9372081016405773746266) (lf 122609439695047) (lf 122609439695047)) (node (lf 131407143362735) (lf 6051198665889813790732) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 117110136348821) (lf 5829873772398985314328) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639513) (lf 9298239963929923944478) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907479) (lf 725164211931660302) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204713140459) (lf 1071934784022134798) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 120407194820755) (lf 7527082313574408159256) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325179) (lf 9150503889449974857772) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 141297579900954) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 693636809342795798) (lf 3211535) (lf 3211535))) (node (node (lf 1319057) (lf 7822131141761518780444) (lf 1319057) (lf 1319057)) (node (lf 114912455598217) (lf 9372080996614564446262) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 1157555961956515948) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 1062939679261081636) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p33172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c004800d058e0d541d083a922a60cb44d09149122e0c241818101123a247c15a8f44a2930cfc176830b061e0c145408a83227b0ad41b285b98b720b0a1aac2c7032a07040ac810b004e008c01280af010a002c0068021227a3d147a88f4722b20c7c8b080830896456c8a99149124624841df834f06aa1b2a8b0c08505960e7c1d1913104da245c30e9160a27b0654010913d09de040a89ec195021644f28b1c5ef0bc544f68938531227a041a8b0c5e30bd209128afc1fd224e175c2988535020e2a1c8a8c357228b0aa41de42cba2a627141a882ca858f07040ac810b004e008c01280b5010a002c004800d00420b1c8a283a122a608b4105830b122d45160ca80af00f6014c04181c102b2042c0fb8085228a45648a883a3074e456c19f815f22ae245c49182310422457c18f8f52a2bf12dc22a83bf0d6624a4497856b0e8e45760d487b50f721da43b688331126137438e851b12661af4498515b821645640e08159010a44c44918921096e0de41bd91370116249c11085ef0bda124a8a8d15902b2454c8a8833f1232245c4918231045612dc69783af04220d6c499857103521edc3b587e304ba18a431686b3125d45660fe814ea2a3454c8a483ad029e24841a78210a28b06540e0815902160214897915102be45148ab913d0206248c29684b7077e104c1188916a2af0e9404281e7070e17142d085ab224e25c404589cea28b05648a99145225e44f4081892322ab14b425b83bf0462104a8a9c1f903c94546085912f059e07040ac8085138a44c48a2810b225e08c48a88103124614b425b83bf08254546085913ca27f18742f1513d81fa449c89cc52b099d44c61d2808503ce0df41c385c50b56449c6d1c9a3011625924e2c32d22720794165c92102aa2aea163c1c102b2042c0138023004a021401082cb058e0e841d981e5045a245c543853502a12686542830f12410b1e165825f04c607040ac810b004600940428021058e082489e913f029e245c0f3837d0b4224fc0af894a858f002c6d182cb04be098c0e081590216008c0fb80850012003401089a1062a0cfc0af8d2f074a053c8a589c50ade06a43da87690fea0c7c7b09131058e2472898c3a503ce0e0c1c3838b0b4208842f08714938b249489889c4a29f11ac1e74d2f863e34b469783bc9343098c0ac8023016a07dc042800b001200848a48363074a053c8a589a11242249448e837906fe15bc1a2891f126a06a41778741229b1ee41ce876d101126861d281e706fa16842d589a1134e105c4d1514b80e6001a8a4c32d227207940a78920a27307e40fe8920859706540109139059604048a3c30f041d450e4a88155168544fe89e81e5077a245c2eb9126a27b07e40fe8916a26316840f34da3849e06540e080af0016451c6d1913d00a601f422591311ea544f67ab9131863e05a4898824a9b47097c1318195038205640858027004600940428021227e001c029913d228644bc6d1820904360e1c8a25143a28644bc6d182090706451289cc10b032a44e26d1c31f1b4636841de514784c6093c0ca81c102b2042c0138023004a021400580210002057c0038053227e3d5c12587d30eaa1e5408d82e11eed44fe8a3913f07420ecc16581e502020c3c5425147865a44941d0912f041245165438155122d450e1658305020145061bc832ca27f44bc104893f02aa2caa89ec2cb227708b4107513985aa44be080912f020d448e3109122a26f2a8c0aa891aa26b13ac26851338bde0882898c7ab10c61f5a897c531224d44b620d90db049544ae31091298bda178a0aac1fd0a6a0552893c1fd02a944960fc837d03c9448e2f585e2a24321dc3c0511f89de134288ec80f0eaa206420d511b80020f3a88cc6210bc51cd63a085950e69445e3a08734a22b1d0c2b8839d0352200c889c88d0f6544463a3869b221f0e744378871100d20763a187470c691d760b487ab0eba207420f510d911a21aa414c8991051215e4428856a217436c20e510985aa08422dcc7f30fea1d9c3b488030f6a0e742dc81a88f33218c3cc51078e9e1d2c3a48c6b0cb6318a882c5c907760e9c0bf80db03d12ec63a7874b0e922f345e3862b1761204e41f8812a207438420f47578eae000a880c00f21e6000c3edd0df0f511d963b287daa1ff1f643afc0030ec21d7a87ec41f21b60932868d0d1079d1dfe443877ea1f70f941e28dca903721dc40d47d58faa080c3ac87c6a1f30cb438650f18e9e1d2c87850f788960f2287ac2070f861f4285fc003217e081a879c19702cd43c6224864ca1df1adc6b150ed9c1211a46ee40eb832e003c07550eb8e9e1d342ed85d70bce102c30c50e989d61b0a3e1c8850f85439e3a6874b076a0ebc36290e305ad439616b86c48ef322143bc50e38e9a1d2c27786c28fdf218c3f750e18006206c86fc8770ead4376061804f01512f1686c841e96c71d3c3a58bc516c5436e3ec90d9907e207a86bc46921ab107c869c3d321a342e440c50cf89d60f22866c4c70d85432e26186c2a1930efc22b4bc58e9e1d2c31786311789431e6f786b71b452d8e5b1862b16c143161d383af0659430e10290c1800642fe3e188850ea142f60278006a1771d343a586c4a173221c40750b790ee1f5285ac259087a2dea859c50d09a531ee317863118f542c623483d2a15f176c2eb83d50811) (ReplayFast.packedGroup 6 0x2d40128023004e05640e082c70596042c04281f903ca079c1c18387071644c41b1839f0b86169c2d586510372244454a8741081e241456b8ad11272022c4a24ad792ce022c4d94ad18746008c006802105aa09143078acd063e400a566c6d70dbe277a556c00700e20f22207c33b05de0ad41ce840f05852a564bc808b13ad24464b1808b132124164b0808b13011946482808b12210b2e085808503fa053c89385110b8a17342eb85310a6a14dc29581e7150e2b4c5688ad713f21d1407c8aad05f20b2c19185670ad22b3456c8361077a06ec1b18079152a0d0c27fc2c9073a103e3f9888d10050c8e3a284dd10621d9c421887b0b8213fc37242cb85520a8c54a913706860b243f98767100609f41ce42c7838205640858023004a02d40fb80850016002400682c70de20b2c17683a10752454c191891706120c0c48e891f227a0cc44d0432387520e84187914906622a12165c2c70de207040ac810b004e008c01280b703ee02140058009001a00846978651122e3a241658e7f22aa45947a582108597248c0058009001a008416583a30646336c74f824509ee17c4307892922ba24c2191cce107460654104891922fa040c29684f71d520c8c1188921081e0de41bd913299c3065406b8100859700240068021059633841a782cf12420c8c74e42cb8012003401082cb0d723a723d4c8770f510b2e0ac8211064a0b2a744c0210046042c69781c1004e0034004800b03ee02dc01282c70ca23a24011915aa2bb146c2b584dd106220cc3b3876910f61ed437483930351456e1cf86f102b2455619a86e29e930be488a4e898042008c69781951e923a247a5c34f0dc53a2637881591d1136266c48d8707793d2601180271246009448b86f1015e002c006802122aa456c7a3915d075609141f78f4922ca020c2258f4b0a7e11ac192875ca2cb0d44371515d9a5234ac1de82a90562020c48c892f08a611547a6872922cd456e0808109000a01ec03e82a9077e36246c38ff7077a0c8c1a88920a2ab1bc40ac821104c63a2619986e3864a2482328c195021607f40a7912722ca144429885350a6e14ac8ad8107150e2b4c5688ad7074615ac3a282d5048a17c426e88310ece210c43d85c109fe1b8a163c195038205640858023004a02140058009001a0b1c32883a122a63a2448b8309045a39fc8bc8e9e9d4b08b473f4e8986160c3c1828a83041e3a741708ea48ca30b1c0ca81c10216009c011802503ee002c004800d004234bc8b683a322aa45dc48b892322ba246432883491d1245f61a480f7125215ac0d487b50ed220cc16a82450c1e24c428d84dca2cf18b4499515da2d207040859177124645f40ca81090a5a13dc75d915d1d3e08c48b1840ea2bb0e8c1cf861d04e14556010800d0012002c0fb80250046009c163810b1a5e45b40ca81c122ce245c491917f123245cc1a491871d133a3c73f8ccd1d1224a42b5915c9d1324648aa86c1124a24cc3188e89231318743295187832a45cc081918585aa460e27b8e9ea2ff008c010810b1a5e0704012800d0012002c0fb8027058e45b48b38917032a45fc1048e7f1d3e460627b8102a2ff0084011810b1a5e07040068009001607dc0128027058e45b48b38195020245f67478e8103820e8c1cf810b04e20c7c30e892106f20dec48f91370bc60b8413f85ed1ef5459e1d281950216053c89385110a6214d40838a8715a215ac8bd8a950692459a8bdc20922eb0f1c74f516d832a0704085808522da45dc48b892322f633841d58651069e248418f91751d01194648c82111cfe3a7c753824502120efc3068650a2f745dc0ca916f123a0d148bd835f12661d0c2b881a90f721db4449871ca2f745bc8bd82a9077a338c8bc8ccaa2f73394667917989ee04228bbc1fd22c945b60ca810b22b6245c8b6917322ea333c73f8e81199608ac1de834f063e24828bacce1069e0b3c8bb892099c305644e28ce122ea0ef41159177863e3a728bac31f19bd338618f8ce08ca32494497862f1d4618743285173820245c61088e7ea2df0aa41ab820919b3337466c83bca2db05648b481011d020c7c165516985520d5c104826aa2b70654085912722b614442988535152a2b441a4856b22cf06a41aac7b50ed220cc26b42c78382056408580270046009405a81f7010a002c004800d00420b1c1aa82ed07420ea48a99167122e0c24181891d123e44f419689a0a27b0d1489e516787520e841879149065a2a121aac0af032a001403e807b03ee02146978355074a459448b892322ce45b41049169123945b61d1839f22d709b422a8f46a2d30d148aa89290ad606a43da84db8ed220cc26d5167874e0e8c1cf819522ce0824122826d0bd2190c2f15167896e0424296857b077e102c20985e70c1e1b142f1864b0e52189422b5165829e449c8b280ef0a6a0d145564d979b2e36641de500d83fa449c2eb83bc86ab06540ac82cb067e057c8b28917124624b41aa82a9201a0d5c10480f704da0914325860f0d85403625b81090a5a0efc20985e90c1e08c436285e30e0640328b2c1fd029e449c07780f10a6a14dc5568ad115ae0be42b5916183520b243da915f90fe1fd28adc1fd22be053a697c159010a07e40f281592262057c8ab435582b20b2c1548d2f04c60c7c7a242c7832a07040ac810b0046009405a81f7010a)) (q (ReplayFast.packedGroup 6 0x6820f2c10707460b5412285e9044106ce08580270046009405a80b703ee0214005800d000205640e082c703660e841d483b322a6079447f891706120c0c188891d123e24c43a2839702c61e9c3aa8795023a0b8c0dc915b8aba15e42bf892d12522a262c4918e85c707dc05b80b5004a008c01381c1058e06cc042810b02b20e848a981e5122e0c444988001001a002c184891d0606247c3a2839702c61e9c3aa8795023a145c17682e303691f961df807e872f0d9420742e383ee02dc05a80250046009c0e082c70366021408581590742454c0f28917062224c4184891d11fe0ecc1d482ed001600041a18347067624644998163071a16143d3892503761d540378795023a145c16589290ace0c8a165c0f5000d07961d983a905da0564085800b001a0084000830b061e0c1418989ef150e2a0c5408a910a6a054407d8a8d0a3606d41a1833b14fa058c1c687a715121d542b38795064604720dac74505921fcc3b3880310f60e7417186e483670b1c0e08159004e008c01280b5016e07dc0058009001a008416581e511fe245c49181fb03660e7c1d183a7036a0e5c0dc857f0b06161449489251266136c104891906961f9226dc3c91e8d0e5e0da81b3074e0e8c1cf81c1004600840068009001607dc05b80b5004a009c0ac82c70596079447f8923122e03fc49484db1232456c49283970fcb159c8b3892f097a183435986290fc90e5e8ad8021001a00240118027001607dc05b80b5004a05640e082c70596079447f891703660e7c0da84db01fe24a44928567123200041cb833d1242058c1bf87a7126a1d543ca811d0b22463a8adc1c100460084006800b03ee02dc05a8025004e056416382cb03ca23fc0d9839f036a03cc0fd915aa2ab12dc24884970896108c206860d0d09136e07f80f302b208241c683c922f23a7a21fc6230bc50e360fd858300f206ea0dac1b3073e07040118021001a002c0fb80b7016a00940138159058e0b2c0f288ff03f624740da81b90aba15e42bf85830b0a24b41c68928836b00840068009001607dc05b80b5004a008c013815903820b1c16581e51246042c0d9891d22ee44dc0458927074e0e8c1cf88ff03f6245c0da8919068610fc49791551d1206ec2bf85831252459c492443f8c1a084412241b583660e7c0e080230042003400581f7016e02d4012802702b20b1c16581e511fe07ec8be8929036a06ec2ae85790b061614496838d924a24cc21f8743230e1be438e84db111d06d60e0802303ca0084006800b03ee02dc05a8025004e056416382cb22fa24a4491810b036645dc89b808b124e12c41d388ff03f600040da8079124a159c21f9187062a462c49a838d0e820b6408d87950eaa1e9c0b2858d231e24ac29385a30bbd463e28984d78b82135c421918d911a20c28c5c4b1074e0d8c1c285a9123e177c20785330e8a24c28c3c363000224840b1837906fe1e9c48f89350eaa0bbc3a08795073a047440485130b2221263b688490b8145de1bd9177124110fe2b381b306c60794010800d0012002c0fb80b7016a0094011802702b2070416382cb021600041cb833b1242058c1bc837f06f61e9c48f8935226e1d540458795023a144c2c886df0b82210442187710ece225c4118731087e45fe29f875ca2fb06cc1cf81c100460084006800b03ee02dc05a8025004e056416382cb03ca23fc0fd857f01ea06ec8bcc06f000d45de1b183810712247c49a89c58e82103a0d9c1c1004600840068009001607dc05b80b5004a009c0ac82c70596079447f81fb122e06cc1ac89c5037215fc2c185851a5e2494499891922db0d2c41349c58382008c010800d0012002c0fb80b7016a00940138159058e0b2c0f288ff03660d640fd8917010a03cc07f89291a5e24643f083bd056224bc4e29167124a456e2c1915b0375459e2b3862f0fc9456e0388006938b008401180270216009448b88ff06b2003400480ff1a5e24640ac833d13891f863a5874d0e9e24cc498892f0ad20d2c28d862d09ba0974419887f0fc134be1ac82a922de082403c83c91b1106ce010800d0012002c0fb80b7016a0094011802702b2070416382cb03ca248c48b88ff123a34bc0d9915b06720eac1ae8361123224cc413892522ce45961df82111e8d456e0fd81b9077a160c2c282a9124a24cc48c8347104d06ce0e0802300420034004800b03ee02dc05a8025004e056416382cb03ca248c48b88ff22b60ce41d5835d06c206cc48c8933104e24948b283bf22cf0844122860f0d9945961088e9ea2bb144429385330a5a24ac498892905f215a419148278ada18c43f2c25d08821f944258826a2b707dc05a802303820b1c010800d0012002c05b8025004e056416581e5123a34bc47f81fb1246245c08583bd05520ac41518919125e44dc1a187470116249c8aa8e89037615742c18585124a24cc318825d0e421f8c43888909d1307ec0da8e88a2ab1d1c1a180010b0e16a42d1893512560dd432d915502361e543aa87a7048e058a8aac2ef0dbe45261ce9117226320047a5c899112d3a2625885df0a5a035c0824d2f80160034000873f0e921d2c3a68935126624c41a382f905921fcc3b38803073a0dac1b88163023633863d38cdb910e1e5256cc73f0e921d2c3a68935126624c41ba8ad1868e0be427f41e58042003400581f7016e) (ReplayFast.packedGroup 6 0x2cbc2dc417182de07e40858023004a02140b8838705b6078c49c808b081a25120f1c2db03f2042c04281e3081b16ac20647fb841209120d7c57f0b0606c40d783c31d05078e16d817107160e1c1c1837d074e0e7c0b781f90366009c01180b503ee002c006891115ae2a546d18741072e24143fd85c30b8a169c0f181b915122b340dd80f301fe1ff65568fe28ff70b6c0fc810b010a10360b681e6864f0c9c7a78e8d041201fa193c0ff03560f2475c42db82e20e2c1c3838306fa0e9c1b1816f03f206cc0138023004a02d40fb800b001210344a0890112a624fc49e89390e820cfc04581a1128a1ec43d985ab09621dc43b387fb10060e7417982db129e0c9c29986fd0dee177c4a5857712a110360b8838b070e0e0c1be836302de07e40d9810b004e008c05a81f7010a002c0048021081a2f9c3fe85ab17ae079a3fec38b070e0e0c1be83a306c6042c0fb8a951b46194458b8741067e455c0d08b2f0dfa1ee4193876d0ff92f9e48689c1133e26343a0833f03421ec43d987710ece1fec401839d05e60b6c4de83270dee1af44df4bd797ae0374296800b0012040c5f38006962f07dc057891115ae2a546d186510e820cfc0d08b2f0f661d9c401839d05e626b4307824504122c6416a8e80935b274c0458974881b05c41c5838707060df41d1839f02de009c01180b503ee02140058009001a266c4c285ab0819261658b89c0881b042c0fc81e7015e002c004800d004212c45eb852d02122f9c003817f130a26b424884970c46103421a827108923a0a206c4b1092201f48aa844b0c0e10325f3c4b100a201647418be387da12425ebc02113d6181c11049eb896210444d6c3d70441266e0fb89111b461944482890985de44f20b8c10b010a454c0b8816d82d605b40034171821602140fc81ed0b5a169c2d0858702de06cc0118025016e07dc005800902e224244808953129625243a0856505c6068c4a387b30ece210c2e085170d7e253a484c10b010a07e40f685ad0b9217140b78027004624243a0898715122702484c085021607e40f681710b5a16ac2d385a10b0e05bc0d98027004602d40fb800b0012266c4848ad7042626b2484c9eb00420034004800b016a008c013810b036605bc0b8899b010a454c0fc81ed0b9216b42d585a70b42171c2e2858705d645440fb8bd705462a54328890712220d240d087b10f661dc43b38897100624225ebc0af22a22c641de833917ae00145f18e7f16622cbc7404be382060b3c8c14bd7815e2c640c880d517ab0b4473f4b2f83ee2a54328891103420dc416d914c93d7002400580b50046009c08581b302de05c44cd808503f207b42e485ad0b56169c2d085c50b0e07dc4f58a8904262b5a58cc05100f527ae54489ad936e24344dc89c1133e263436f856506d61bf40d187311e961ec24cdc08503f207b42d685ab0b4e17242e2858703ee0d3c1de82a905462b5c54a86511512241c1a481a10f621ecc3b88767112e200c48482eb122124261b88acd222e0e7413f82f312e9241e4aa808b12b505c6085808503f207b42d685a70b42161c0b781b3004e008c01280b5016e07dc0058009001a2c644c38171127624044a7894b12920d145ea4171804605bc085808503f207b42d6800d0012002c05b80b5004a009c0d98b19130e169c2d085c90b0e454c0fb80af02e22cbc06a8909120d261e3a0874513d5242608582ea920f26148a28339120e0d7c4c38397133a2664484899b06d63d224c3c90b1356262c4d789ad05f20dc488a4985800a01ec8b84907930a241c4c1898717ab15940d0851705852f4e3b7884c965f0034004800b015e05bc042810b22a607e40f685c902e2008405b80b5004a008c01381b3163216b42d585a70b42171c2e285c3037e07dc00081010322014402c91731d0639fc6668e87049e0aa41de833906be099422e83c512fe2cc43288b2f03420b643d9811b0ece1e5440187550fa60924125808b06ce274c17c839c966308c410a83e308212cbe0fb8911152a1944177839706e244544d6497f930a260420b897e9633042c04281f903da16b42d385a10b0e07dc58c893b1202254c4a58949068a06843a085650f620b8c3b889471076150458dc6f50d76254258cc08503f207b42d685ab0b9217148a981f7015e05c45448ad71382084c58bc74103c92a2630786ee83cb26344be8397133d05c60fc817d030205c41548351077905c603d917282df07e40d9810b004e009405a80b703ee02140058009001a00840b882ed07420ec4185830f060a0c4c8a981ed0b8a16842d385ab0b5a054454481e502de03ec58b8b19072e2c9459182e316412c665988b3305c62cba58bcb1b162e0b8c58c41e5804a2a240d980b5010a002c004800d03ca2c3614685ed043d2a263a0874516ad1e9e28b81b4881f1da443e42df83460b0e2e087b3111a210a0f2c1f703ca103c1a281a10f661ed43b3876910061fd41ce82c305be2ca41ba8b0c881f284c0458a0c83cb2c2c0458b1482e307e4085814f224e171429885350a6e14ac0f381ed01aa0d8c1be8383070e0e2c0f2817101f21e9c5e9840f0e821d1461f440f97ae157c5448bd5081e2f925ebcbd7081e2f9a5e9cc3317a62f8c3a2840e8f4f301c3a28c0118063014171c55f151107961b181e516562d0458e8a11067e1d1417982c7a29a))) (q (q (ReplayFast.packedGroup 6 0x8c05a81f700160024006890704ee0a8c003805100b2333c666917319963a1c12783bd04260d44124818d0fb214e43b0881f083e022448f8921072e2472483c45302160214003805100b2333c741917319960aa41de8351031a241c4bfc59d166225ae2b985750791241e175899a899b34ac69483bc88a70354080416f8b7205b40d98027004602d40fb80af0016002400684cd000a114c491808712ce241c0b780f712d505be0b781e2920f0a8c0028171130a241c4c2897f021126161c4837b070226124bfc2a30f2b13dc3aa4453899a00140d980af0016002400684530f2a25ae7988aad1cf92546493808712d5114e4a883a7074a133400285b902da06cc01180b5015e02140058009001a00840b8824f0f2a3cc479a8e7d1a4a099c03e8439096e112c2298f39135a1944598897f0b8a2c6a4d6c023016a07dc005800d04ee09243ec8761103e106c482c08922ee2472328c36303ee19444828bab068a068429987b3135a1d9c17c8a9590060e724a8c4cd000a06cc057800b001200344a88a95154601ec74a8e7d19a62b5a54acd67155a335a4a8c4cd000a06cc057800b001200340b882a90f2a241e6918f311a4e254473e479581ae13323aacd6f1f8a3a646b68950899b16e40b681b3004e008c05a81f7001600240068a9506c61334491808712ce16be1c4837b07022f9c4c244cd952a0e9c1d281b3015e02140058009001a16bc3aa8f311e6a39f4104807b0106014c22983bf099a06cc00587551e6a002473e80af0b5e003479882090106115479e807b00a63ce425b8021152a0e8c1d385b902da009c01180b50f2a0a241188f3f0d623cec236869113a11e561048d25021619444838b1706920de41bf8b2f1e651d562dc85af0366003408184f705aa3f122d7ca950b7206cc0058009001a04047988f351cfa084412782670b5e1e5425881b300163cf40048e7d1e6a009c042800700a62f8c13b82490fa61d54407885f180e300c619c2890929301e231911b1e6d300e23183ef09123cec79f8c018d22198a5f1c021001606cc79a800d1e62001c0048e7d00a6008c279852d09620e9c1d28085166225fc58dc231082125fe2588f3d074e0e8c1f784891e761acc79f827f0d2225ca2d7c1b3001600342dc81011e62002473e82111e6a16bc3cad14b079116be0068009001602d401185b9152a2c6c0d98101015e39f47988211049e349479a8027000214b41df807d00a63ce45d5827706f60e0412487d30fb23ccc3aa87610f2a203c40f8be30b5e0fac8a78f368b5f06cc0058d25074e0e9401180b503ee003400085df0b5e13e42cd811d023e25fc0448397134516be00581b302da008c2d785391e82107c1708089123d2f8e00581b309ca3cd25ebc11713212eae1d3836303ee1944482834503421ecc3b38803073a0be454489ac96370e241c2837f13352a562dc816d0366009c01180b503ee02140058009001a2a54491890d010e07340e7808912ce26cc1518b1b05ba255c1048d6715450b76151834903421ec43d987710ece225c401828d0426195c340898d13821d0488b82dd07392c6e0808d231e62349c73e83bd159f098c1084a958b7205b40d98027004602bc042800b001200340108a9516362b3c6918d271e6a39f48a8807b0106014c22983bf099b2cc42ce85a309992cc62588be30bbd258e48f808712c52c6e0578a9502162b3c6918f311a4e3cd473e9151010612dc22983bf1636177c11583bd069e2c5c59882310a12104258dc527099d2c5e4838da3048e44dc044896a959f02bc0818acf1ace335c6b78209077e020a567c0af15462b3c0418cd31d2a2b5e167822b07792b3e29684b7077e3f142098d6d059e08f41de4aa3841235948a84a958202348c7988d271cfa0844154895184c60ef22dcc16d0366042c01380850012003401081fd029e449c2e285d50a6214d429585b912a203545518a95000d2a8e06a898906f60e040c4805100b20f741e38ea91d723ad475982e10a0211ac5f6495192a20014267495183c6042c057816f01ae44ba2dcc0210216449c29a85310bae07f40a7816d0366009c0578009001a16e406a810722a22c644a88009001a08ac8ba495183fa053c893853101aa041c29a900d059e45d22dcd1270a6a14c40fe814f015e02144a88aa3020e16e44c4416f82de2ab6104807a952b016454a4aa3a24e14ac29a85310bae17542e281fd029e2544083915102de01ec0298a95892212542f583e0931326240458089154526265678087175516e615185b892a3449c29a853103fa053c00280ef02e20aa480681e304c605ba488c52b0a62133a2dcd1270a6a14c40fe814f201a0b3c0f1c3c71f8905c603d82111d2905be1e38e9882db06cc08580270046009405a80b7010a002c004800d004205bc0b883a122a605b40f1440d8e620b6e898839c83c7042c04281f9074207b42d685a70b42161c0fb81e31202254c4a589490e82159417181a3128e1ec43d987710ece20ec42185c10a2e150458d894e83c7042c04281f9074207b42d685ab0b4e171c2e2915305da07dc18483030622261c0f182db130a05f40c0800685b70c0c188898706120b6c06a817d081a16e456689950daa26622dccb311e9d10364c489af072e267216dc3090202001c0288b311cfd078e0fb8a950ca22414488834506e2) (ReplayFast.packedGroup 6 0xbe43a281fb072e24841a983bd0e921d2c3a78935126624bc1b886d7068e196416d8734871b07ec3a6860f077a09141ae821082e324740fd810b03ee02143b0913702e20e342e685270a6614b48ae892b126224a4499874505c60d8449681b902ea161e0bc8006871b247456c84b103f613d4495838d151224c43a28586871b13d4495891d123e0e344988745072e24848ad890786a624060fd81b90b5f05cc16e438d8c1e27aa0b8c91d15b207ec0b885c50b9a14b48ae8105126603541b08e8903750b1e1c6892482e307ec48e8ad902e224c43a284b109ea24ac16385878b0e456c2ef458785f21d142c3859d0b5224b449a86d506ea16bc3db8921081b0cec37e840c8f6f07ec1a98379077916be1ba82f90e8a0aa41588919125e0d0c32d914889eb12c40fd85a307aa177c205857f05bf160c1e442c7923a07ec56c817112621d1448f839712420be4258892b0a2e0b1c494832305c61574601892c858f24c448f892b0db203d41a982c705bb05dc00342c78afe07ec0dd8fc9000e01bc1084171896214cc3078413082213dc1ea8bab099503b60fd810b029e449c07d80ed227105be0b681b3004e008c01280b503ee002c004816f05da05c41638941150e28441858313039a2c4c27a8b40858f0bb4184830f062225f4491890d0b5e26f20b8c16f05da05b40d9810b0046009405a81f7001600240b882df122e240404381cd011224e44a28795058e0d1449d830105b91e5625883b507621d043a2874712a6253c4a686810eab182435842df85da0214185830506260b7c1d883a1161919fe1d483a106590b7e0fb82df010e07345858a0d09ea2c4216fc9ef15022a445418a7f068a1d141b682c682e305bc0d9800b001200340b882df1d4a02bc0288b1900fa0ec41d4822d22d516be0e684f5868a1d1416344538116022448d42df845a3cc20b8c16f061e0c240d980af00120034010845302020424002817100fa13dc74c41718a5a12dc1df8fc50482104a0b7c16d0366042c0138023004a02dc0fb800b001200840b7817112822a1c5089127039e1444298853716762d042b5874505bd05c60b7816d0366042c0118025016a02dc0fb80af010a002c004800d0042055448b8087039a073c0448939128a05c427a85af199e3a0c73f8ccb041e08345d58357054206342dcc37b077916be006800b0042042c0aa8917128a13d4258805100fa16bc1d283a706f60e040c6893d0b3a15d408b85df0a4e25222d7cb1905420a3433f8b1689eb042c6918f311a4e083c10682a106ae0ef41c082dd927a045c4a481a38a4e06862d183d50a1d05c6258810b02aa240448b8171034203542298103135a016455689430ade068c3db876b104a110431484f51d3e0b3c16e820c89eb03548c042dd854209c20d0ccd319ae3a5474c8cd5041e08345d582cf0542252c1de8e970aca0e241bd83810346254c49f893d0f621bf41708771112e1cc20b8c10b02aa06840b880d50ca1068625883a5074e0e0449e81171292149c2d183d50bbe102c24884f521ed05c60858155120205c416e893f067e06843db876b0fc6035c0858155120205c416e893f067e12c4081800700a616bc15087948b5f24dc041825d077e15ec314845685bb0d3c196418f877e102a0b8c101021200140b8807d05420efc3aa416f82da06cc0138023016a07dc05780850016002400685b902de063c491890d010e07340e7808912ce26cc5ea8907199e333466585af05460b744cd83bd12ae0d44484c21303c9241e005800d1632241c6198984920f24340058009001a2cbc483821312fa267c484898c97ab243406a84530ca2266c1c4837b07022f9a4cdc2dd22de255a328c051000d063e0b785b902da008c057808500160024328818f074a0e9c5ea8c331d062f8c5d5818d06f6266a5f1c65117aa002400580af02da05bc0c78c331d0616e40858027004600843b0837b031a25ac06e818900b23a1c5f1852707da3a14746846b0a0227325f1c5390042008c013810b02da1d8400580091d060e9c1d2800119c60a2410a8e8b17c611b41f5841f21a23a12671c3fd0a9e177a619c39f1632301e10482d6980716742ef4bd58b7205bc06a8103001226b4028800d23060b5432849ad81aa001a0c7c65102de16e40b6810b004e008c057800b0012003401089ad031e2cbc58c8ccf19961d845ea82a307792f56328800d135a002400580af02de2cbc58c8bd497c7177c208859b07c51d863b08950965f0aa4597418f935a19440b7816d015e02140058009001a063c1548b19045639fa0c7cb2f1632333c7418ccb077a0d3c5d5818d831e00140c64bab896216744b58b310bbe108429683c8965f08241ab84cc935b19440b785b9001200344d64b1b8b36177a58bc6790bc51ace3a784bd0d6526b605780d5020626b48c24ad799c633941de4aad877e15ec22c4aa38c0e178a4d6c051163201f4154820906ae0efc6c4497f8b3a12c42108c32920f0aa41a8828d065e085488c49058e9e1aca328c16f01ba19423b0c08b011244da328c5b902de114c0b681b3004602d40fb800b00120034483865104ee0dec0c681890a72014402c91731d0e093c12487d90ec2207c482841e8ca30e9c1d28453010a001c0288059199a3a0c328899b12fe06324cdc3791d02258c1708e8c920f16e40b7845302da)) (q (ReplayFast.packedGroup 6 0x252c171894882ab2504296815482e31d140b8894e835b12c40fd85a307aa177c16f840a82e312c43a0874712a6253434082a70ea905564a084b103f6042c2bf85df0b46252408b893d070205541de82a1041615fc0fd8171035a45940de805100fd06b60d5918282e33cc427b8fc482ab250419c835d06c2082c49b9143104e250c1df9165035a3f120a7c1fb021607dc042814f224e055407c80fb0a2217142ea85d70a6e14ac5438b1316762d0459e808701121d1417c811705c62c3c59c8323163a2cfc2b4856707022d0c59b836108420ef4142849481db05bc0fd816d0366009c01180b5016e07dc057800b0012003401080ed02e2248c04381cd039e02244b389b305460c9c1ac81e3077a06bc1c4837b070214442e689c1133e263408b89b70a4a14a44da89bd0dae25e44dc87e10b0e14941e38fe283c71cfc3a5874d137e26f40f180ff071a26d20f1c74f13761d2c4df83a7199e349c6988b2f00a2255c03f862d08aa34e20d7c359054607ec1de838906f60e044e0899f131a045c4db85a3035e26f436b81e3136a146c4bc89b905de12cc25789bb13620f0c1b18957041245ec26d81ab1f89078e1ac81fb0afe03fc2ef81b9037a12bc028807f04120f147a341af933e07ec35f89b503c606bc2ef84b3095e26ec4d8836312ae08248bd81ab09b50d8e19e916683c7078c1e382d51e690c9e15181fb12fa261419383bd0e7e1d2c3a689bf15a226f2193c35306c226fc3a1890882e300840068009001602dc05a8023004e05b40b780ed03f606cc08581f702e20d641b181cd039e0c9c28885cd0bae149c299852d06e20a8c1de838906f60e043ac8513132a278c4d28acd12f225544ed451387120e044c389550e690dc604381f712de25d44b6874505c625544b843278112073c0e6810b03ee02bc1b883270e7e1d2c3a685130ec206844e989d513960e3628d838c8ec3084c3a687490ec226544f18acd12e51d863a687490e7e174408b8735133a26643f086d50ffa25a46a047599326045c4ec4513874e03fc6678d271a622cbc02887e4864f0a8c1ac81fb02160ef41c4837b07022a244c385130342275c4d1899113a61b5c17983271396146c4bc89cf0af2166c2ef84b7097a270c4e885670b82210442188450ee21d9c3b48897104621f488b87590881144e1ac81fb05460ef41c4837b07022a244c3896109620bbc2898735132a277c4f189a513b2276c28d8acd12f11cd608b899305c6265a289c35903f615fc07f81b9037a014406e819286e3073c043810b03ee1d840d0896f123625b428983710e7e1d2c4bb838d8ad2135a1b8c4b105de25c417187430e8a25dc35e897486c707dc057838d12ca084c48f8363124e0684495873512621b644b9891f125624c436c874509620bbc49682e3064e24a21b1c213123e0a8c1b1873f0e921d2c3a6874f126a24cc498892f0b2a0dc417986d70cb2445c44b8771100221a41ce869b069617c43fd891886c7084c48f82a306b207ec1de836307120dec49a89210b2a25fc54489310dae0c9c494851b124a25e44968579163525e63a0855f0dfa17044bc873092ff0d640fd82a3077a0e2449a87410426247c49586df064e24a4171892d0af21f842c387fd86b207ec3fe81ba924b16543a084b7097a249449785670cb2170488b89799e962102193c35903f615fc07f81b9037a3db402883bf064d0e360fb8761071a25962e685270a6614b4495893112521d14171892d12ab133c3f0c35903f603cc0ba81b8871b12c40d0892b071a24c43a2891b12520b8c49682ef074e1f84697891892370d640fd857f01fe1e9e0dc81bd0b73014427fc0dd000d0e36258874d0d7e0bbc35e8929125a24cc3a182e285df07ec48d417180420034004800b016e02d4011802702da05bc07681b303ee02140b881cd039e02243d3838d0a22175c29385330a5a25544b08213054607ec27f899513be0bbc3a28397036a269419c85b889ff0a8c0fd81171332264c3a282f909fe0b8c1de8323132e159c4bf898e92c327341098bd6871b0a8c0858961071a12c439a81a1042607ec4b2899513be1d141cb89a506a60dec1de874913c61b5c4b94965822e266427f89650e92267436a89739a8235fc4b4c1ab19e925960fd83bd07120dec4ce898b0daa10344cb891b8af2300a27fc2f90e8a0ce427f438d854607ec109899105de25941c689d30e8a0e5c4d18353077a1d2c48d89d492cb0e241bd89d7138a268a4b0c10b130206844aac983022e084c4bd47a7810e07ec08581f7010a1d844b084b10f4e14442e285cd0bae149c299852d12de25d44b6874505f20b8c19189710ace25a42108b3108b201c403c8007042224360ba8fc48f4f12c404381cf039a042c0fb873512ea1d1417c81a112de045c4b1890d0f4e1d2c4bb891b868e13fa3d3c1fb0f4e177a486c5790afe25c4171896c8f4f145c17c87450b3a16a44b889790daa10344b287b705520ac44aa897306860e744008803100a1dc43b38769112e1f7c43e911704ba1d6634886e6881b0be43a2840c8e6b1d3454441718042003400580b7016a008c013816d02de03b40d981f7123a05c413b82a322ee084c48f8735071a24c239ac16f03f605b401180b503ee002c00680010e8a0be41cb8735124202541a98781077a1d643a58797126604741a387a68e6b) (ReplayFast.packedGroup 6 0x10363a6874b0d850dc602e807711ce07dc1b843c38e921d345fe81cf1972114c6fa83fb080a1d3c5fd829d078621b43b487cd081a148c4ce8043044e2ca2229c2fd05fe2ca4021899c881b073c65c8df507f610143a4874f17f60a741e1886d0ed221f43a68bfd0e7e1ba21e1c1cf0e921d3c5fd873f0bb617442e4869d0d2e129424f84ad0cae2fac5f788e708c2030c24b429d853a0a7c594804111cd0e5e0e787490e9e2fec3a58bff077e2fac3158cb9080a37d21c6c159039e1d243a68bfd0e9e2fec3a58bff0e7e176c2e883bb075e037c0dc8a3f0dd20ce40cb887d0c5a18ac3b48b6717d61e24230807711ce0a7c1b8c4ad01810d8e14f84ad0d390d0e51f807903790ce61a685710dd21c8443d8327911a222a191c5db07760ee403b80d085df0aec36241cf8e96073c177874d0d86178c27585e91b850bbe0e787490e9a2ff43a78bfb0e96176c2eb85f10be62fa432686c322c60efc20442e38d32021432b828c85bf1dbc3d241cf8e9a1d2c1da83af05be439417190bb0402187c31487490e9e2fec3a58bff0e7e174402e826716ce0a641a5825d0fbe1f8c3b3876b10d6224439085b70ae2158c34c8a3f17ee073c3f090bc85c742ec16f861d0c3e178431487490e9a2ff43a78bfb0e962ffc39f85db0ba20eec1d781bd147e15c41a6872111161d9c43586c305de2ab432a8beb04121294594829d0bea1a7216fc2e305bd0bbe3a483a7075e0cbc5f0874d17fa1d3c5fd8be90c2217cc176cda9064237f2171c74d0e960b5436242df8e9a1d2c17182df0d890b8e30f874f0e9a1d2c2ed85d107720ebc135865508b213dc36142df8e9a1d2c361861d0c3e1d2c3a48bff0ba217241d783a701ee03fc51f86510666156c5f08bf705bb057c37c8d8285972fbc2cb8ab8858f15c40d4420b877e1b0a0f2ccef04a636420f1c68b0bc21a220e7c7490e9e2fec2ed85c907720e9c32b828d092a2e7432e8bee836b17441dd83af037a03540dd41b38e9e1d2c30d864c835f17ac1f141ad910a1dca0d1c50d07c5068606e818f80aa001a0c0ce0d0d7236ba0b8c57902f206ea0b7c37d030207aa0b6c16d06820cf4512416d94360d2c52641558e8a145c2c485c0829f103c40240ed896e063a012c3a70b9207aa011c0270046009405a80b703ee0214005800d004206cc0b6816f03f603b417683b5029e055448b8941010e07340e78089127225143ca84b102e2251c0d785110b8a173429385331292253c08b82e3127a252c18083230ace250c2108b3108b201e4038820b121a001a0b8c4b1076a07ec2bf852d0bbe0bbc2d485a31296254c4a48117127a0c1c180894f12761b54206893f0b5e0ea48a04155829e07dc042830906060c440aa81ad039a073c0448171137a1d140f285af0cfd05c6188830306120ed4176810b02e206840f181a30eb226544c189df0a3606d41a1895d0622277c181899507620ea41d0828d045a1a0413589e300f21b5c1e4900a83c70c44181830907620ea417689811322274c4e587450a360e5c0da89a30686078c4ad41a183f613e408b87591322266428d832309621d142ae85670e6a263c2ce84211662125422c868100f201c44ce800704221b540ba8fc882e30c4418183090752042c29682c7059606844ca898313be1d141cb817113490b2e188830306120ea44c0899113a61d141cb817113450b1e296857f06220c0c18483b5075207ec08b899112f6266425882ef0bbe265c2d4899d0daa10340b8898a835b0c44181830907620ea417681f7123a247c4988745072e26840d689290a3606d41a1891903c708b4135806f00f2001c1e481731f8906b61d4817182e215fc48041718cfe05dc16541558606053c085845312c625440aa8087022e259c0d1896e82ab053c22989510606258c1888309076a0ea417681f7124624744988745072e26840aa89290a3606d41a1891902e2149c49582e3064624b42b3817b058d05c625884f505de24ac171892c82ab114c4a884b10606258c1da81fb0afe14b42ef84f50b5224ac49a86df120e03d416e857f06120ea40fd81bb1f92084403782ca829f0ec41d482ed03f6042c0fb830b061e0c141898155039e02240b88b13163a2d0408b8745167a0e5c2958b2b02a203ec59d851b036a0d0c0a78b0682e30c4c182830f06160ed417681fb021614d40a880fb02e212c417781e3035a2d445a68b4f0e8a146c2af84d683c7045c5928b21164e157c28d832282e30ec41d482ed16962c5458f8b490e8a146c1cb81b5165a0d0c0a78b0882ab0c4c182830f06160ec41d482ed03f6042c5438a8115062a4429a874502a20e5c07d89a1151a146c0da834314fa053e33f81ab041e09aa076c16f02da06cc08580270046009405a80b703ee02bc042800b0012003401080ed029e245c4a08087039a073c0448939128a05540b8873f0e961d348a1894f03c60e344a341e38e9e253407f8ccf1a5634c41df820d1286099c3158d3882e305c40f18947035e1734293894905c625544a541e386b212c40fd857f0a5a03fc2ef81b9037a168c0288949022e24f41c083bd054201fc1df820d1e8d0556085893b02aa1cfc3a5874d22862b444a7415592762504258817102aa251c0d785110b8a149c2998949129e0b8c17c894b0646159c4a18421092212541eb8b16835f251c25882ef035a)))) (q (q (q (ReplayFast.packedGroup 6 0x55c69c81b90e42272409f81590b6235740eb81df15c50ad61cb85d107760ebc05782b50412020c03f805105aa06e215ac74903ee0e5c02e82010e9a31643a58c5b0bae0eec1da8bd9068e0be40e689c902ae037c16487f50ed21ed415a82c714b90ad63a6874b01f61b1a0e6c74d0e92316417c874b18b60d1c1cb82010ba20eec1da83af074e073406f80e114ba06e402885130ece1fcc16285af000e303c06c82b50abb0bac04d45138e9a1d2462c82f90e96316c1a3874f18aa0a7c0fb873f10060e742d78007181e05ac1b48ae2839b1d343a48c590a460be43a58c5b068e1d3c62a84ad053e07dc1cb805d04021cfc2e483bb074e0b243f987670f0e1e7440180bd028a0e74042810b039a07b4571439785da0ee41d782710e921d3462c874f18aa0e5c2f98c2b0bea2d1c26d88f305da1d2c62d85d107760ebc5c0862d19de017c52e91090379136e2ed83bb07720104068439788a60e5a252c1571391114e3a7874d0bd208c430942ef8e9a1d2c17743c38d6a1c721cbc3af05da0ee43a4874f18aa1d2c62d8df50c5a09c45c043438a2e1ba2176c74d0e9231643a78c550e960ebc1d38655068642ec32685e10c3a45a43098b47065e17d41768c0e868742ec02e874b0e9e195413386290e921d341da83af0c9a187430f86c30686297407f82d6871b1ecc446879c86871d243a58c5b0e7e17442e483af074e07cc2b8834d0e42224c3b687b9034e0564199855b181e057c62842e38ed621ba165c3b9075e001c1658209009201ac13842cb87720ebc136429d832a093c316805f010633ba0e7c74f0e9a082430c409b839e1d343a7809b03a317a430841cf8e921d3c5fd874d17fa026c5f485f31b861d243a78bfb0e962ffc0e7874d17fa026c5f485f31bea18ac5f5862d16ce103428f83b5075e13dc0e8805d00ee01e44738a3f06861b1417e8c07165107463a4874f17f61d345fe809b17d217cc3a58bff039e37d43168b6707720ebc138409b8e9a1d2c04d86c2836b19746ff409b8bb606d401085d7013610442f887490e9e2fec14e8beb094a1d2c5ff862b0ada1cfc0e8805d0882208c41287670ed621ac448869d072a1c8204dc1cf0e921d3c5fd874b17fe0a745f5862b192612942b681b500421cfc1dc83a70bde08840e8805d072e11041c688230ece1e1c421886b0b82026c473829f05c602f204dc7490bb60eec1dc80cf013a026c16541d18e920a745f581b50042176c1dd83b901a2074447343978e921d3c5fd874b17fe0a745f5862b036a00840e785db07760ee40028051009e00946bc80cf1a2a2ae447381c1011235745f783d502750a760da80210e9e1d342ed85d7053a10341df841321d6184a191c053000d0a760da8021039e1d243a6874b0bb6175c2e883bb07720ed41d7829d064617c42098245077e2fcc36682d51a72055c4ce80e3027e28fc6ae81bd00e206e41b8c0d9000d0c8e0e785db0ba210341df8461039e0a746fa8607036a00843a485db0bae17441dd83b5077e03b422b8053064634e40ab899d027e178c6ae842303450c8e3a4874d17fa1d2c5ff873f071a001c07b80f5179e28fc17c8338853b06d401081cf0e921d3c5fd874b17fe176c2eb85d10c5a136c5b3832311ce0a7422b84610826014c02e80790be228fc1b88bf306860e360da80210e921d345fe85d707760ed4291899d02ae03c400343438e961d245ff834d0ae21d3c5fd84ad053e07dc3a68bfd0e7e0eec1a143718e961d245ff834d0ae21d3c5fd84ad053e07dc3a68bfd0e7e0eec28d83438dd221ec43e87670ed21ecc3c48845034e02f42e08159039202140128ab8853b1d243a78bfb0e962ffc3168b6709b606d4010874d17fa1cfc2eb85d107760ed41d783bf17e6146c2b4829d0be21ba443d87671062137406f8157133a038c1a1429d8e961d245ff83bf0e9a1d3c5fd81b5004218b45b383b9076a0e5c12241b5839e1d243a68bfd0e9e2fec3a58bff0bb6175c1dc83b506e217c42fa8b29036a32e420982450c5a18ac5b38beb04120efc36641b58e921d3c5fd874d17fa0dc42fa8b290e962ffc14e80430082267447381f5095a06d45f5856d0c56074402e80c10f0e1d9c411844083a31d243a78bfb0e962ffc31581cf07720ebc677806304e22d9a0dac7490e9e2fec3a68bfd06e217d4594804111ce010c4ce8453053a073c2ed85d107760ebc0e8846108ba0efc1c683c316ce017c51f81b5037613d602c800687871d243a78bfb0e9a2ff42fa8b29039e1d2c1dc83af04ea0e5e10486cc871b1d2c3a48bff0e9a073c3a78bfb07720ebc677862d0d9a2d9c104827483a31d243a78bfb095a1d345fe852303ea073c3a58bff0e7e17441dd83af00ba03043c387890f161d9c3b4876b0f66222c3cf8807108e05240a380df03a228fc03c807103722d9c00381730c5a0d2c6d68be106421c6a0e8c10b0e961d245ff873f0b920eec1d38571069a17040d3839d03a205640f48ab886e3073c3a4874d17fa1d3c5fd874b17fe176c2e883c30c5a18ac5b38beb09b610341cb845708c2014c02e807700f2239c51f81f7053e15c41a683710f0e1d9c3d981a703520e3428b8bf5098a001a26dc7490e9e2fec3a58bff0c562fac3168b67039e1d345fe85d707760ee41da83af05fa0bfc17c8453165226745e7820902ae449c13a80d32295) (ReplayFast.packedGroup 6 0x49463a86d9013501ce3a587490e9e32143a68c8300ba01cc4f381f50a460bfc03a8bdb013a1f8404e87490e9e04c4580807313ce07d42e883bb075e438c0dc815900a216bc14a8007183e22240ba83690ee231f43dd858f03b10a563a587490e9e321403a8bdb068e1cfc02885af000e307c0ba8c7d0ac61be438e409d8e921d3c0988b0100e6279c1da83a702160b0a03ac74f0e9a027403a85e90c25034e43887ce80eb097404e82950e921d3c5aa874d190601cc4f382ff0a4601743a58c850bb6175c1dc83b5075e0e9c2098409004201142f780c3043e087406982d7041a01ac03a828d000e29e42b8834d0aba038c63885e3098a19e41f1455d83ea1a5a069c3b5074e034c175429580e6012c25240d381be1d243a7813116021d34641807313ce0bfc29181f50e96321439f83af074e042c0698145000e1e7c0288769065a201460f834106d20e7414d829511f201ac5ca409da1c60272161c10d0ab902761da83af05ae0804229822f0412027412ec74d0e9643a2099c2eb065a0364328409d8e961d243a78c85172a0d2c0988b010e9a320c03989e705fe148c0fa805d0e7e176c2eb83b5074e104c61d86890bde0f7c1f0809d04262f1c1b98291073a200c3b387df04ba03d40e682eb058604cc003409d8e961d243a78c85069604c4580874d190601cc4f382ff0a4607d439f809b044204341b7809d11f20a5c01787f7873a051c40287e590fe1e7a04ec5db07760ee404e80ce8263144c1da83a702620bac09780068263026c2898131000d1f8653c857101c21dac1c6814485cb20141ce41318e921d343a78c830b920eec1d382e50db231d409880dd03d1144e1dd804f0a250b9606e85c907760e9c0f4810b0e921d343a78c8300e6279c17f85230e96321439f85d107760ebc1d380d3037229e43728571069a21e443d87710ece1fdc44582e50e3a0d943f047e381b6001a3d8c5f10dd1053e374814f0739074e0fa8149018203e63cf887f0f1103be3b6883480e701cc077810b0e9e1d243a68c830e7e048c0938125160231d404d85170db20bcc1b786e511060b943b787f881df01cc085805d0e9e1d241dd83af074e001c027805100a603bc0128a791602074c04d812d18ea164c07c874b0e921d3c642834d0ae207cc39f83af074e069c3d887b90ee21db43dd889303b21c741b487e18de21f761998c1e83a71d2c3a4874f190a0d342b881f30e7e17442e4836f03a6069c3d887b90ee21db43dd889303b21c742c786f10ab631f20e9c7490e9e0ebc1d380f982b60cb460f407387720ed41d783a700e64032077c5d107760ebc02890e3037101ce039800707760ed42eb81530e961d3407880ef0d8d01ce1dd83b50bae054c06f87490e9e17241d3804f03da2c0403980f914f101ce0f8805100ba1d2c3a4874f190a1d34641873f075e15c41a6876b0f661d9c4018073172a074c5aa82fd052a0e741b783690136450460f41d38e921d343a78c83008600f461d88f9052e074a039c74b0e921d3c642857103e201743b587b90eda224c3d987670f0e0d34010873f07720ebc035807311f2073425380c105362d54117826d0f4b18a439041d38e9e1d243a58c850ae212ac39f851f03e6210c2e0859318ea200c3c3834d0bae0ed406080bd004200bc0e989e7073a449c179812d01350b0e3a587490e9e321439f85db0ba217241dd87a300ba01cc038804f00a201b40298b9514f2009447c8457069615c458084ab058631f42ad861d0c9d0b0e0f9815d0b1e0b0c0d347a38e9e1d242ed85d107760ee41d784590852015c02c842518fa03340dd802518ca23e453c8b0101120574680479590961e8a3c7c057000d1dce3a787490bda0a2c342476b869a06a23b0c0d7099d1a266578dbd07d2370a2fcc74f0e921a242f985f88d131d3c3a4868918751d661dc83b50ff51d563a7874b0c9d1cd62e080bd0d9a211a36fc5c10f3e21fc42246cd8ed61e2a34bc149071a06a2345c22f041d144e028802481eb1d3c3a5874901ea144c64245f98bf22d52344c5f5168903e63a6874b01f603e4363467f8e961d243a68c870e9e32142ed85d7082631042f9802f196d161e3a6874b0e92321c36c8c788acf1704374840f1089144e3178b9889531d3c3a583b9075e09ac32a40f58e9e1d2407a44a58e9e1d3430c87491906279c5aa8c3b0bf200cc65b40f58c5618c45ca40f38e9a1d2c07a80f30d8d07360e690e6872f10141e242ed8e9e1d342f482390c250b1e3b7878e858b0ee40e6874905da1d2c62d874f18aa0ebc13a8b810c5a07920e6c4530e9a1d2462c874f18aa07345a385f5053336a435b8df8839b0e5c02e82010e921d3462c874b18b61d3c62a873f039a30ac25485f305322e0415ac20921750a6614c862d0696097434e910d0fbd07361cb805d04021d243a58c5b0e9e315415a8021008223cc0fb829f095a03043c387670fbe07345ec8209170218b41a5825c839b1d2415a8043139201040e688f2856b0e5c02e82010e9a1d2462c874b18b6176c2eb83bb07720ed415a88f3019e013c1628a5d010215c41a6820917b20be416380df01c21292163c1f322c10b162ed83b90776033c042839700ba080417687490e96316c3a78c550e7e175c2e883b5075e01d45c082990c5a0d2c6498cb904ba1f743f182110ee21dac16a87bb1122)) (q (ReplayFast.packedGroup 6 0xf4085874b0e921d3c642834d0ae21d34641873f0bae17442e483bb076a0e9c28d816f02b207a4580815d18fa156c378871d111e1da441984d901be038c0aa416f8e921d343a78c830e96321401e810b069a15c42eb83bb076a01d428d81f305fe038c05bc149071a069204dc0b70e9e1d240b78c7d00b200f4003810b0e9e1d242eb83bb076a035488281531602279c08681cf013505be01e810b0e921d3c2eb85c907760e9c0b7858b0b1e16246328b0118ea07b4241850e82df1d2c3a4874f190a05bc60f86f9030505be0b781d5875e0e9c19741cf876a0e9c1754183816e056420a874b0e921d3c642834d0ae21cfc2a1883b0ee2222438e416f8a721d2c3a4816e82ab054c4f340b7807a042c3a7874b0e9217241dd83a703d22c0405b8c7d02ba05546c1816f8c4a1c2a0aac74b0e921d3c64283af074e1bc437c87dc816f00f408587490e9e175c1dd83b5016e01d603a89e6816f1d243a7874d1906148c05b874b190a0d342b881f3025231c40718355034904a63a4874f074e172401e810b077607a4580810f098631d205bc7490e9e0e9c2e4803d02160eec0f48b0102b6307c1d78553066102761d783b904d61d3c3a581cd0caa03d40f2403d8e961d243a78c85069a15c439f803d0ece222c3d2809d00e61d3c3a483b9076a0ebc1d38275172a04a405b825519b102de09487490e9e01cc1d783b9013a09d405b41298e921d3c01e876711161d2c642834d0ae21cfc39040f780ca33ba04ec03d0ece222c3a587490e9e32141a685710e7e1e9407b809d007a1d9c418874b0e921d3c642857100e61d3464185db0ba20ee41d7812908c20efc638851b09ba038c4f3804304e20832094c03d0ece0734445874b0e921d3c642834d0ae201cc39f83b9075e1c8413880f481ef00f43b3888b10621d2c3a4874f190a0d342b880730e9a320c39f85db0ba230ec28f80f718e21c8431483c708c2073407a84dd0d8e082409441318c52176c2e883b9075e0164138812b88ba03d40e640f7813a03dc1178129813a01cc3a787490e9a320c2ed83bb077217e430c8d5b19da065c0248d77019a049e02a8370824713ac23040f7813a1d243a7874b190a15c401e87670e9a320c1a687f3040202cc5ed888b0e7e1c843148123039e082416585f901ee34da091c74b0e921d3c642834d007a1d9c44585710e7e1c840f987b30ed602de12c8b9481670be4164409d8e9e1d2401e8767013a31c42ed83b9077601cc06888f911161ecc3a58c85069a15c439f85d7076a1c8431480b701be055c4f380e117b602cc2298413077e073403080f5193608240168b5481671d243a783bb076a175c06f815713ce03845ed85db077201cc06888f918761294059820900be2e5205bc7490e9e176c1dc83bb00e6034447c874b190a15c40f985d10ed601841628461077e30ec27b87490e9e176c1dc83bb00e6034447c85d7076a055c651802f13cd02763a4874f10621d2c64285710e9a320c28d84dd0e9e1d242eb83bb076a037c071809c81671d243a785db07720eec03980d111f21d2c642834d0ae207cc2eb83b50352326c06f802f013b055c4f3403d8e961d243a78c85069a07cc039874d19061cfc2ed85d707760ee43ce887b05de2f6c01e89e70a460bfc0a381450042038c0688c7111f200b40178b55187602741008209172a017c05987b1082502ce14b83bf039a129c413409d8e7e0ee41da87b1048900f601e83bb076a175c03ad0e302a500f643d80730e921d343a78c830e7e176c1dd83b9025631d428b807511f20344093814b007a00fc5aa861905fa33b469b86e7032e027203ac7490e9a1d3c641812b18ea145c1778bdb10f6210c3de874b190a15c40f980730e7e04c403a838f05fa0bcc5aa809b024604a40a58b010b2617040ee80b70166326a03ac87b0e921d3c1778bdb0e9a320c0958c750a2e04c442188030f7a1d2c642834d0ae207cc039873f075e0e9c1ce807502961b9436c809b02522c042c983690b82307c1968159013a075c05b8c9a80eb200c0f9874b0e921d3c642834d0e7e21ec3a68c830a2e04c41ce884302460eec1da85d702ae02bc3a4874d0e9e320c28b873f0092055400380750dc905563a4874d0e9e320c28b874b190a15c40f980730e7e176c2e481551602164c1b985c1178e129c25082c518ca1e8c051842507e212420aac74f0e9217241dd812901360d941b68c1f178e027c0b7412387760ed42eb815700421d243a6874f1906145c42187870e9632142b881f30e7e010c61d84ab0b82055405f859318fa02145808123004a060c00341318e9e1d241da83af07320a6c14b8b55172a082416b87490e9a1d3c641873f02960754374412b8e921d3c1778bdb10f6200c3a58c85069a07cc039874d19061cfc2ed83bb077204ac0968b0101360bcc1b7839d0262052c07e80d118e223e428d829b052e1ba45aa8b9503ab17c43ac41318e921d3c1778bdb0f7a07cc039874d1906176c2eb83bb07720ed40ab8131052a23e401e80cd024e18640428d3719da065c0ea429580e61d3c3a4829b052e2d548b48b9482631d3c3a4803f008623e414d8b54824f00f401f85f8813b210c3de874b0e921d3c642857103e601cc3a68c830e7e176c1dd83b90db2026c0948b010b2617040eb80850166033447c40758e921d343a78c83024e) (ReplayFast.packedGroup 6 0x21cc039c84b0f19010e14f84ad017900fe01f82ed21c60eec2ed85d7076a055c021809b04ba102c03980db0a1a001c28981388137010c3a587490e9a321c1dd83b521c6175c0ab89ed05fe00fc2f8873f0a461ba443e887f108a07d401e85d1075e0744039809b07aa31ac24f86c30986131463f80070b1601442e081b90aca29ea04dc7490e960eec1da90e30bae055c04d89ec83a3010c2eb85db04ba102a04dc74b0e92026a021c74d007e1d3c0e8403f875e438c2e883bb0f4e1d243a590e30e9a321c01e83bb0bb6175c1dc83b504ba00fc0ab841313da310433f85f30d1223f469b8cb700e6033c09f804f0fc6356a01fc25d0e921d2c1778bdd14f607cc871874d190e00f42ed85d7004200fc17f8523053217cc2fa8c4116b21024020807311fa017414f84ad01821e143c5889910e21f9c3d081470086001c2898b05021e043463c8bff215e084c6358bcd01120dcc32e828080870ed41d78005180e01ea01fc02104ba1d2c3a48a7b03e6438c3a68c87007a1cfc1dd85db0bae0ed44f6815305ba102401f804300e623f45ac805d053e12b42fa82fd01821e34286884b18f222041a142dd8e921d2c12e874d190e00f462085f31b85082e3a6874b0415026e0e7809b17fd0b2e06b8006858715c43b582c30e410b16286813883b70fc41e2409b8e961d242c381db18f101ce04d807309fd0b0e44982b590961ee214ac5e70825076e0898d628137431404d4183830629dc52781611415060e1658acb02ba307204dc09b00e61d343a586c3098e001a04dc09b0e961d24387409b8e9202642e883af077606ec04d85d70b920ed41d3818321c6028c0a981e91a9226bc1618aca83670efc23041838e9230742e483bb074e057456581e90147036c859409983660c9404c409b8e961d2453d8a77149e1be40d98099863e36e2039c7490ba20eec1dc83af074e026c0dd829500ae438c04c8271065a0d5403980a3058a060c0aa809f03b629dc5278a0b02c206ca0edc3af077209c41d3832d06aa01cc3a482f9183a2b2c0ae825d1aee0ad416e4183875e0e9c19685d1077606ec01e874f0e9209dc0f1818306e2304c32e8cf103b635ea1b8c5d1075e0eec0dd83a7065a060c3a7874904ee078c01e81b302be317c32e8cf103b7065c69e41838e9e1d2413b81e3007a1d2c53d8a6514ee293c32e818281470ebc1d3832d00ae0d5403980850e961d2405080a302aa076c53d8a0b14ee293c37c836d82c2360a039c74b0e9201ca1aac74b0e9217442e4855b0c3a1c320edc3af074e0cb4314874b0e92076c03982f883b707cc3a587490e7e308c60e8acb0ae20d34390858f06e6057444a81db06631dbc3e042f98e920b2c0d9cd83064235aa04cc29500ae17441d783bb013606ec3a7874b0bb606cc2f080990166195204cc0570bb617441dd83b908ba073409580f501a202641ef83f11b8906ce02b90e30ba20ebc1dd81bb0e92176c3aa845d039a04ac07a82f90132025c519803d0e9206cc6ff865d14c90a562e883af0776026c0dd874f0e96176c1dc83a7019a0a5402d812b0852109421581b3051a0d54327833086ab17441d783bb037600f43a5874906aa29ec3168a2686ab0eec01285db0772033401e874b0e920d5431688fd179a31ac02f808b19910d5601e8749170e2d9454f8b910cba05746bd433187720e9c14685db077603343a48cef1a2a37fc13f88e11466017c5b2412b8e9e1d2c0e6865501ea04aa17ccd7919de065c69c42f3a21e1a7216ec03d0e9a1d2461085f516690b2e0af815b15f50b163a7874d0bce184c1ef83ef056b176c2e88459056a0ee41d784a904e90a5604d874f0e96176c2eb83b9075e0e9c02d827104d6187c878864d084a06cc14684530bde0f7c10e822f082505563a481551465075e192824a83671d3c3a481a58bd61a0a0c1c6f91c1905563a58749179a2f0416e8ba88263057c6c1409b8e9e1d2c2ed85d107760ee41d783a70262015406690e3037a026c0e6812b217619548b4864d03661784146821c82571d241dc83af19de09c405bc0b71182019446c40b780c2018c513409b8ba201642ed80550e9e1d2c22e840d155a02dc04d864e816f176c2e485e10c3612541ef409b8c86458a03ac3f1008d01ce30e8710807b1d243a783bb00e617441d7803d14f2438c0de403d80e61d243a785db07760ee41da83af074e00f4085807501a2403447c89e7013607340308c9b027e438c667409b8bb601cc04d85d10167097422c407581361d243a780730bb61744010815518e201d416284eb08b101d60f9874b0e921d3c6428571069a00840aa8c7100ea04ac0d3807307720ebc0328b9504e201cc3a4874f03e61d2c6428571069a00840aa8c7100ea04ac0d38065172a10e405989e70e9a320c29182ff016e03845ed803d02160ed41d384a90c9a08242f0816f85d6087a095c7b90eda224c3d9876710f61d243a7802102aa31c405989e70e9632142b8834d0e9a320c29182ff0e7e0f0c37241299aea10f466b40b783e602da059c075013600f4085874b0e921d3c642834d0ae207cc039874d19061cfc2ed85d70ba20eec1dc83b5075e054c07e80df17b606943da87b90ed21db43fa889301661c84100862904ea04aa03ac03d02161d3c3a485d70b920eec1da83a702b207a4580815d18fa04a403a41558136))) (q (q (ReplayFast.packedGroup 6 0xa343a585d10d2e014c0dd818102aa197c09886d917722ecc1b68ba08cbf1d2c706876b0cbd04c60aa874f026219645df41818bda060404e4697875e0e9c19983b9013a02142f6828d030e37ac02d806f01ed19fe2f0874f0e9617442e483b9075e156c21480530c3319341384187813a02142f0874f0e961d241dc83a7082a1a6c30c828d0ece014434b81870ed2193c33f82ef01ea09fc3738bbb17721bd45d942ef8e921db45c3418184fe06020c3c09d010a0ee41dd85db0ece01440668697074e105430c828d0d3617843a7874b075e05c40c387690c9e0bbc33f876d01ea1b9c123827f1741091e12386f717711db62ed84150ba211743a78b7917062d7c32d81b48cff105404e80850c3219fa3b4c5d1082a1d9c02885e10e9e1d2c2ed87708ecf0ee404e8085074e105430c828d0d3617843a7874d0e961d2402d842d0e1a1c2c18a85390cfe107c40f883f0fb2092c126824f04fe193c6ff85130c5a382401f86cf18cd19fe236846b0bde3762216c3b9010a0e9c14684150ba217241d783330ab610b433f8ba1182209fc3b6467f882a17442e4855b07760214012846d0eda2b0c0468ba2885b10542e885c90ab60eec04280250e961d243b5827f08da1b645dd8bb917660db637b836c813b027421680570bb6172433f442d813a1a6c2f0874f0e961d241dd85db0ba20ee41d783a71a22014c02c8425085a033466481bb1a02193438582711a2a3484199812b04b20c943c087598dea2dba34dc5db0b92105433fc5ed0bde123a33cc43d04b21e12094c415025214fc38840b78bb6172430c8494813b027405b80550bc21d2c3a483af074e17b487c80571bd601546ba85d1075e0eec02781bb0e9217241d383330ab637cc07b809f0ecd03de6ba8df3064a17442e4855b0eb203da32fcba30dea2e9a07bc749007a055432e8c12816f02742f0874f0e961d241dd85db0ba20ee41d783a70b0e0a3468c8d1100a601640668cc9037603dc3278d1504b202dc32f870b085204ac33c8b7c8cbf34043a483af074e3484199832516b62dc432f8b6a816f1d3c3a480b716c6197c32d8b8281ef016468083bb004a17441d78053037617843a7874b0e920ee41d382710c9a10a43858d210666060c3958d1c813b17843a7874b0e92176c2e884150ed2193c33f804f00aa11742f6869b0e1a1c2c18a8539013a073420e881f107e1f64125824d01ea197c32d8c4481eb33c412c8dfe813b17441d783bb037617843a7874b0c9e06d404e827721fa17bc2348ce7087a375204ec5e10e9e1d2c32781b5082a03d404e80f721fa2d8c32c8cef00ca28c207bc74f0cbe196c8838a630c6203da04ec5e10e9e1d2c32785db0ba211741dd83b905de027406886c7845e083207ac74f04961f6441f881f083e03d432c865f16c106d6678843d1bfd03d63a4803d01ea06d45b2469b8bda17441d783bb009e01540dd85e10e9e1d2c32785db082a11742e483a70666156c3c5879f0eda1a6c0988097013e1b1a34dc5e10e9e1d2c32785db082a174422e81cd0d361b9a3cfc1cd0e9e31346048c430cb21daa3c5c4150ba217242ad83af077606ec3a787490e2204a4192853f1822305c5238c1d16da19640328cf08d8f10542e883af077606ec17785db08ba1d2c2e483a70666156c363878b0f1a1e7c37a86fd18191e7e3a7874b189a295c627829d11e11e365b486fd16f51e2e20a85d10b92156c2ed845d19ee360c70290b504b22da40b08a968d8f10542e885c90ab60ebc1dd81bb0bb611743a7874b0e221b1c09483250a7e305c5238c1b053a23a2094c1291af11b1e20a85d10b92156c3a5878104ba1b1a3c0cb6d0dee2e3a388ccf7087a381233fc5e10e961da43a483af074e19fc02890f90ed2105430c83a70cfe014468085d10b920ebc388467f882a19fa3b4c5e10e961d241d783a70f02014487c8781009e01446808769082a17442e483af074e1c46199855b1a421c44192853f18211e16885824a8f0310542ed85d10e9e1d2c2f08771877202ce1d780b2826304c43b7c65f0cba00f2098c74f02aa19645d28a310dfa04c23b6cd7b0a7e38323b5cd7b064a38323b4c4150bc21d3c3a585db0ba20ee41d78619009e02ce13880b30c9919fe2ed85d10bc21d3c3a5864f08ba17246648d111a2a17b42f7843d092a346468684690cfd1d9e0c187598e5637ba3aac08901162a9a388cd1908d217bc68646e799ee17843a7874b0bb61744327845d1c0a10f433f46d98e9e1d245758ae90cb62a92363c53f1add1a6e37a8c488d2f17843a587490e1a061c3854689989e31343168b7a8cff07343a7874b188a19e632c8b790c5a3122289c5130e9e1d2c5da8ae918c6021c47a806d00d631143188b828c3317842ed85c90b0e17ac24845af931223aa2c9c1c10036025400190df0f01161e3a787490bda1a0a2a1c1f301c60bec0a442ab8556033228dc6630836436443245178b3e1cf2254c4c10566033a252c4b70aea177a24fc7470d3510ae25f80cc837b07ec0de43c3855609c21c7c34d0e3d0e362d6838b0e790dc62e185c708b90d5629385a30962177a1a1c61b0d1906a60fb80610ade06a20b1c0030fb6058a17ec0d7223d0be6295815285df176c2e883b9075e09c422e812a85bb1d3c3a685e707de1842114c2fd04510a662f2861283a3112c029807c8137) (ReplayFast.packedGroup 6 0x93c4314939865a1c5249bc1e9015924d61ab82a1077924ce2f583de926343fc124492f887a3aa2494c2ad0d5d246e2f4891a924b103c374491d89660f7a48dc23104390b6e16d87328483090448bc2cd041d243625d82aa92130964033424384860fec30a487f90fe2082483c41b0c5e198a480c76510cd23f62f383de91f314340d183e109620f8426983f7118123d6724800b1e8d23ce26884cf0a0a2302478d0c1040523ae1c0828c91cf1c4c38683850a2d23860068213103d237e23d83f307bd237627583c691b30fcc1fb88c109a6134428484e70bbd13a606b84e909a1234629c84f909a523062a3854d0bbd226600b800b0eb5225e34885fc911b005476a488b831607ec0d885de811f023c443c7830fb1221620283c690ff1d94124487d87d60f7a43cc5e707de0f7a43bc27f049121be2f3886e90e711a41e64827801a209a438c463037e02b2437c3ef07c121b61e383c50a4a15ec2ef486b8296012a434c255040d218e111820c90c30b64111821e90bf007423590d308352166345822f05a2087410f83810779213e09f800b002e047c3cc875a909b00543af484b83be02920f0c221043a0784195c30305d50ca6194832a908f0b3489d48458976033a195c32b0779210e29b8104908321ec41fc3270e390a162f682850456087241ec00b0ebd20ee05880669073095441ac22510670034101483185b20882415c4f908c60f8a413c0170ebd2096145821c903f088410f82770446207a411c2770491207e3ea8248901f005405880090eae1dec033480d8446202e13b821c90132124450463984b210f431c4807803a11ac88e83d0900b0f9421c83c490071d4c85c83d08fff00743ff4801887a106a3ffc46b07a51ff634c87dd85c61f72161c1f305850ce63a183388f0b007c3c2438d8e920e322a1c51d0a850e3e3a1838e8dd31d1437441a783e6069a398c7410e611cce3a087328e5f1d0439746e58e8a1b9238dc7430e3503060fb80c0817b07dc05e469d8e8e1a720a4c1f5029105160fa8144828f07d40a3471d8e861c72390c7430e411c663a187188e3f1d0c38f46998e8e1a623f6c80d0fd91efe42587be8ec71ffc3b147af8ffe1eba3bbc7ff0eed1eb641f87ac8efb20fc3be47fb90e220aa3fcc87110491fd643f88388fe721fc41947e7911a20f23d5c8630f551e4643187908fc321dc42c477b90ee1dea3efc887109d1dd644387748b8321342e047dd908e17023edc8450b811f3e42185c08f9b21042e0439d90120e723a8c8070739000e3a880028ec71d8c00147538ea6000a0ecc1f103b102fe0fb80be83bb07c40ee476b8c4a1daa28bc7490a2d0aae0ff82aa885707fc21542f983fa0be2021c1f700850d8e3a3836281db14b4076417183f605c23e0c4b715591ef63b7910681a307fc06840cb83fe032a067c1ff019d06e60fd81b8819b07fc06641b783f606da0ddc1fb037507b60fc81ec83d307e40f446b18e9e1ac2357c74f0d5d1ab63a786ac8d571d3c355415783fa055a0a8c1fd02a1054e0fe81528e7b1d2439e46ef8e9a1bba0f3c1f903cd07ae0fc81ea8e771d2439d47398e921ce2394c74b0e5112a60ff84a88f77089c1ce88050f7321fc3e647b5873a17045e9880a8f6720041ce47b1873a203440547a78bd612341f144998186029a249c4990b8e124a3d2c6b71b3d1e8e44c87e68f3f007486a475b8eb6000a3c5c74b0e921c323b5c74b0e921daa3c1c83f0f051e1628083d28ee32ad404488e48edb0ebc1d3870d0e16155c196476b8ab21c2a3b4c74f0e962ed43168bb88ecf42e43e9442988523822373c5d10b9203742ad46d987a6198c34dc8110d2f21dc43045f9815e029a2fbc53f083d06166348bb70cb63182012c1550e9217843a5870b0e1a00941d783a7065a0614003436d8e9a1d2401e85f906da17dc61f467f803e140432fc3d30c33000c40788870ea510a635b8dae87771bdc37a90fc86db1d343a485f916ad0a763958664848f14041708bec830f221c42f418184ba372a0aac0f70263384435b8db881ef1ad435c8db4816f1bf437c803e816737fc2348dd4813b1bcc60d40258e9617843a480250e16154c01287490bc21d2c38683150772027404283a70bda0a340c3874f0e9a02dc6f5827f0bd217bc1268de51ba61f4c00e846f110e2ed45db880f0be60f3a012c3b9013a02141d385ed051a061c2f0874f0e96176c2e8802500a2016467580b71bd609fc059864f08ba379c5d88259084902ce01280590772176c02885e10e9e1d2c2e880b2804b027404285ed0bc21d3c3a585db0b92060432780f7004a17bc24b40258ba20ebc1dd8053037602141dc85db019a0e9c1998025051a1d3c3a5829d08520db413f813102aa109446e8a2b1742091c02f8cf686db17441d783bb037635ec3b580f514362a4c0ae8b6c853b17441d783bb037602141dc85db019a0e9c1998025051a1d3c3a5812b06da09fc2128619176a2ee446e829d1455186632c88df01122aa2212cb610cb22d7a1b6c5d1075e0eec0dd876b19e203d45b48a1b00c2234207bc5e10e9e1d2c0c0864f075e0e9c19983b9013a02142f6828d030e35d405b8deb1be6016c6f3827f01ee0c945b18071173d060604e80850bc21d3c3a583b9075e060405b8053084a18620c0c67f075e0e9c19983bb013a021401283b90bda)) (q (ReplayFast.packedGroup 6 0x1b9c1d783b90eda01e4229826d03ca1d2c3a481a101322db43ac8b7083cb02cc0f285db0b92123c24880250516088406d81ce83cb01e42ed85c9016612443b68453217a0792059c0b300f10eee310858680f3097403c8dc281671d3c012874d0c261d2417684530166078c2c3862104ee0a2c10983bb0cc61ad44c243bb875e0ee43b6826d218e0eec2128c9f08d632ca1ddc76d0e9e1d2c3a4887f17062e1c5c2862b077510968638025016e362c2358d04816f003440f40b3875e0ee43b6845304da0bb43a780250e9a184c86380b7016620cc4c5846904aa32cc4708424906702dc3b690c701661d3c012874d05da114c30982231bb232f46c9801904aa1ef600688f0816f1d3c012874d05da114c86383af07721db4136861304461d2c05b8cbd1bfe364c12a800d17062e14101862b133102de863874f004a1d3430883e505da114c3b680b71b2232e46ea800d12d902de22982ed0e9a1d3c0128613044602dc40887c70f7a32cc6c5825510651ef622982ed0e9e00943a6861107ca184c11183cf00020064654843b84aa080a05bc3af07721db4136874b0e9242dc40d841b083e10f421d85390f7a0c5405b870f0cc625c412447bd849a092c14887bd04aa45b24c2c76d1309136e85e84da9347306c0ad8a749343265c62946898e9e1d2c344499f90ae205a4cec3b9076a0ebc1d3899d087a2b5a4cec76d1b89266e2ed85c907720e9c24a828d0849266620d90d90f950eee1dd8e04932f1d343a58c570c5a2dfa4c8c40f0fb5262e6c784691b15261670082551b2900fe0d580d5020d00f601e862b007d1e0e3c18094930309b404148ef910e0252403c6f515951e96029844b08651da6317862d18191cbe136807a8d2b176c1dc83a7051a172424a869504fe1da2379c3e50d091a5621c869384fe21fa177c76d07720ebc13882ef0ed2096413f8cf081eb0ee41d7876d04e211b407a88d301162d72342c46b003a1a0e868841a80f31db44c581330be21db43a7874b0bb6175c2e8807904ba115c20486830c5e18c461c46838e9e1d2c612862d185110a66688ccf109e326a1b6c621130209dc34240798be2176c2eb807904ba102203cc0790e9a04cc3a586c506da10a46ee407982661d343a586c506da10a4863874f0bb6172403c869318721bcc341865708d2123c617469382661d343a586c506da1db41dc83af0d2217d43498b7513062d0a349c4290de61a0e01285e31322384203cc76d0e9e1d343a583b9075e30dc5b98c3d0d261a4434a82710de618ac02e8c2700f201dc52a88ef0ae20d3438e888911223d2c366872f017a164440344298eda1d3c3a6874b0bb617443678c37187a18ac12e8457184d0db63b6874907720ebc1b6898316ed04ce012874f0e92176c2e4898502aa04cc31086830ee61242099c9850266176c2e4848f0852431c4cb90ed08d21e924cbc76d0e9e1d3463086911315261607b89850261264e012911893231884704498587ca00944c7899107c226141104991804a1d343a5874904ee0f841ef85e308c618844c8824d062a432c38749918fa6061c6008428931f1db44c5ce010d6e36b24c3c43903b6373a4bfc6cf0e61198e3b683b9076a0ebc1d38e0504aa365a1f3c83f0f9d04ce1f383e5004a0f7c2ed85c9130e25fc07b813107ce0f9401283df091a261c13b8463026614e42f9874b0e921c3c18a898b1bd6198c43387650499262e3a581330a721d243878315130e0f9c1f2802507be123413b84630be609343e987d9030e4364331841b08720f146e3498787ce009411083e507c2261628681ce92ff2c5c24a41e583ca095412c8cdc8e7f17441d7804f00aa06ea1f3c5f3007a03dc1f3851f8d9e38421f3c74b026614e43a485f3007a1c2c31086cf0bb6172424785f3007a04cc2c6851f01ee1d3c3a5873f192a37bc6ee8e0921da0f9c87d8c630872158c28d884906ea228439841338be600f407b876d004a176c2e885c90d9e04cc7088def1bba0fa466085e321f6188421c845d1c12123c876851b04ee09fc86e8d1c881b08bc02541338be600f43678def0be600f4367898501ee0f94708840d12fe118c20f88210eca00943a58749076a0ebc1d389870e1e0c54125824d04b209dc67a81330441261e01284c307c126163b68e009307082413649818e961d24385870d0a720c5487e497f804a0f7a44fc61b0bc521fe43f841a8f17227c34c476b875e0e9c3c5876b065925f60e080948edb1d243a581550c3a1db2097c12f03d125ee2ed83b90ca203324bcc3270f9d25d65e287d8830b25d43a7874d0e920612216c42d1a4110963a787490849227e171889e92ef08bc10e49758ede1d3c3a68749178619645e549738cb22eba212c971084a2d924b8c76f0e9e1d245c1865b170d25be30f8053089e10ca4b6c019129d25a630f843292cf224c3904965860e1bba082c1b703760d64082496386ba09c24b0c2a70d5d256e570815b14b5255e14682a3043d25561c381ea92a70fb41e349518aae0374268494f8c320f3a4a6c2a501a120c613b8830929711a420d49478462246c10f820f06020e0417549459ab635641de49078e3a19861938a948bf71a442fd86d50cc11a5e34b881b216e11b413f89070491250e87f824a8ef71dec3ab494181b63e6a41ec017107924f62f285e29277155c06e84d290c7) (q (ReplayFast.packedGroup 6 0x5d601284a482d700941aa4155804a2eaa099c0250f6d04c601285de825700941de4129866a0e7c19b4025804a0554312876a81ef00741e740f38d8e08bc03b80488143268c57c407982ba2932038c7c3040500f62fe88630c6d00960aa80f3007a01c403c90c7000e03dc0278129133a076c1e48079004a175c1da850d034613b40508157027104a603c802500e2001c07b80550bc6264c1dc83af0eda013c138873f131e03cc094803d218e1d3c0d180a301421c241768cd71af609640da8b7c81ef264c03c8025007a176c2e48495034503ce0388993039a01e42ed85d10eda115c01285c9092a082c1ef403d80e200f44c790c7000e264c6af80f701e607341778cfc81ef00f44c98d5f131e01e486383b9074e10f46688d55009e0b740ba8cfd051a356c23686910a2503ce01e8071000e264c6af90c70bb617241dc83a701e6013c67e8495051a11b413f8bac81e7263c09485c9074e01c400380f303d21db43a7874d0ba20ee41d78271037605e44d040f3807a263c863876d0bb617442e483b9075e0e9c028805508ba334413881ed12f633f421e81e480e3036c01e90ef1a9d00f64c7876d0e9e1d343a583b9075e01c4095803d01ee04cc63b8c810c5e2e5c1388131000e16e4079413180e204cc3a6874b02622c0c07b83b9075e1db44c7812b0e9e32043178b9704e2264c1d3804f00d6061414688fb1a32021c5e4413381ee00f44c7812b087201c403c876d004a1d3c3a683b9075e18ac3188c73172609c4136899302fa090c0ed8dc31b8e04cc0c28c37009e030c85e83d500fa03cc0b580a682fb042c038812b131e175c1da91270302042c3a680710e9e04ac4c7862b02fa2bf408681cf17f105f608580f70e9a01c43a7812b131e18ac1dc83af0eda18c45c9817d04e103de095843900e2042c4c780f700f2175c1da8dcf130e449c66283c9030204fc2768d4483031d3c3a6874b13ca18ac4f4403d931e04ac01e86db030109761bb873282571db42ed85d102560972079c4c901e5061632b80710bb617241dc83a7092a0a340c242ef88da1a520bec5c9074e07b40f4817d21790976038898f0e9e1d340948c5305de311c32c815505de0eec03c874d00e2042c2eb83b504ba076c89389c7079232f409f84ed1a790bbe3a680710216175c1da807904ba076c89389c7078a263c3a78c53132e0ee41d7876d02aa09c42e483a702ea0f54625810f15be05f40f4425d931e01c43a7874d18a605543a58c570c5a04a486389931b8e06d632c865b10fd063e3cc811a82eb176c2e490bd13261252059c59906ee1ed2038c131031e1d343a58071016605d400380f5219a03ca0bac0f70a3d05ce52b8adb02b63022079c74b0e920ebc1d380f281eb03742ab818a81670014085818f026201c40ba80b302f201544bd817313260ee41d7876d04e2263c2ed85c9074e125414680f51992346412c899a81eb1db42ed85d108ba263c86380f505dd05ce1dc83af0eda09c42ed85d108ba263c86385c9074e10f46648993092a0a341778173036905e61dc83af0eda09c42ed85d108ba263c86390c504ba0bb421e899d19ea0f2436a817885db1d3c3a582ed06da1da4605436d8e9e1d2c4ad862d15ba056c52c42ed96d228740ad8a9684bb1b3c6bf41798eda176c2e8845d131e01e4863843d133a33d40ed84ed0dae10a2059c25d01ee33dc3b690c70e2217442e4855b1b06176c22e898f07720ebc1d38271066602cc12c817702c22da20bac175132605520bbc9f11532057c5494175809e01440ba85db0b92125407b842d218d05d603c80250bb6013c2e4849507c60e9c028874d0e961d241d786c3098603ce196870e80e317441d7807101e605d40bc90e3037105ce3b78b6302e505d63a58749075e0e9c3878177065905ce3a7876f12e503ce038874b0e9205d438780070ba20ebc0b980f282eb17441d7800702ea035c0dc40f381e606e2038c5d1075e0bb40dc81bb00e201bc1b640718ba20bb41d781bb037203dc6c18131131e1d2c212845301e6001c02780711a42070454e862f15c1114e21285d105da0ebc0dd81b901ee360c098898f0c5618b41b6804f00e234840e08a96884b174417683af037606e407b8d830262263c3a7874b0596013c0388d2103822bfc56e863115350db6079800685db04c427f825d931e03dc863876d0bb617441dc83af00a20154138845d019a1c4467b8d2103cb096454b88d30112021c43f41d58186011a098c10b0b920e9c0f481ed00aa03dc0988006839b1db42ed85d1217a1172098c10b0b920e9c0f4813102fb1d2c3a4817f02fa1c3a0c7c5db0ba21db44c781290257097422b4129807a0732059c74f0e9602cc5bd8b8f0c562e32059c24f0e9e1d2c63d868881330c941264079a18e00943a787490bb617240598463091e0db4094809903ca1d343a7802500f2184c11185db0b9202cc2488463218e1db41768453198a366485e800d0e2226641014129813207943a780250e9a01e430886130bb6172405984910eda0ee41d7845309b609b485e818f0eda176c2e8845d0de2431c3a585c9075e0e9c199855b037604ac3c681290f0102660f2874d0e9e009403c86130446176c2e480b30922123c1dc83b5075e0e9c17684530ee6188404c8de1198a365c00c87bc8133176c2e480b3091e12443b9862103aa) (ReplayFast.packedGroup 6 0x5cc1648aef077e373420984570c0e0c5e31285e2859315ac26e414f925a0ecc0ff81f903de07ec1db81fd140622fc1b4814f14ea0c5c35e86bb146e0424534833b05ee039428e8c8f0da6285c49a8a71053e0b943f2915f02920b24010802f0402180452946d3805a0a6c4158148862f07ec0a78a7503f2280c1b4892d0bba0edc53982ff0a461f6c4828a7112521b4c19e833b062e288c51b87a3142e17d46d347a3875a0edc4c146d383f607fc45f829f0a460bfc3a281ef0f621ecc44187a30dd20cdc2fa85cb074a1cf432b81fb142e07fc45f829f03f2280c3698a3d042628bc0438280925307ec0ff88bf076e17740a78a75125a29cc17f85230fb62414538829f0e8a07e45018369013a07bc0c1859906321ec4451897e8fb707ec53987450ba60eb439481f914060da40ff88bf03de17741db85f1070a1ba4357888314e20a7c3d8833d0676288c51b84610e2a17844c1861288c3172c1d288fa829f07e40fd8a0306d207fc45f892d0bba1c5c1a087db14e60bfc291898b0e1e11842f8814f052e0a4c14f8a23145e29c43388928829f148c17f874303de053a230c71705fe148c4c5870f0e8607ec0ff88bf0b9607bc2ee83b7074a2414538829f095a1ec423091110c57195c39e4461912a1c5c387809d0e3607ec1db85dd120a29c42f98a53112a07e404e862b02e61c742ec85cb03f617742e983a50ad229a41df873d08ae1184204805309021f224c5c74303f607fc45f81f9140602742e581ef0bba0edc1d28e030e72060c2cc898b0be22414538829f0d220b6a4c5c1fb0e8607fc45f81ef131629c414f814e931707e40fd8a030b3217741db86af0cae1ccc492889c8fb71c5c49685d907661f6c387898b0ddd263e35f8a68931702740fd81ff117e261c661802f005a294c3078a16930f07fc0fe88c10c1e01123fac04d005a330a3edc7170b960e9439e87390c421c4a04ec5cb074a1bc439c809c8a071f6c3fa85028dcb07bc372498583fe07e4462829f158925ee0fc81fb158e0574525407983f207ec03c490b83f207ec0fe890b02ba2482372c84911021b924b9c043032e05124b8c7b111061b924b4ca7302b62bda4adc15b0ae22be2496c1f903f607f4496815b122924d62ee83b70c16241204ec1f903f602740c1492b817e1b343a8409d8ba60eb43788729124e1bd404e492783f207ec37e86f701411bd60fc81fb0dea01e603c8ac881e303c40a9487388d20f1c1e483e508724474439472f876e0eb40fd81ff0e5d15e61c4867d0e790ebe2bc83ae920f094c101471191e21c4247dc739070a1cf2278c4f109e604c247cc449086923ce0d785d1126523c61f084b107c523be87a824a91c323bc12648d9886a12bc21b47df8c3a1c8c38947c58aea1172335c7df0f8912ce33584b30d61234e1f883e087bb208420f42958b8a171c1f1829507b90eee25781e509a60eec26847c98c4610da075c25301d6081c3c887c8919707fc0fd807c918307fc0fe8046911707e40fe892702262b92436c1ff03f2029a42cc1ff03f2120c05348339b021ad46be42c583f207f406d82c490571f941724825869a1c7240fc1ad0005204e1d683a5065d1ef610f87b78bb2172c2f7850e8f5f366c35b8dc88f2f337c35b8cf2846f08dc026878d860a087a3c1c26704211e061fd83de8ee7011402584bf055509ce465810d116109be13783ab04e51dbe00e846b0cbd127e14f84ad093d03e617f8523028e03e405f476d8b8a102219bc2ff0dc907ae892837d03d6142c2d084d284cb112c1e242638a5a14941f0426184ca0984095425f84be098c09541e387c61a1c0f18621066d1ace359891d12091dae2f688248ed3199c35884c100911d662f4861489530ba411040cb846217a43a584a9019612fc30a474f846217a43a5820d0952097c30a84bf019d1d3609f80e68d5712cc355474b845e17a448d820f0d8e0e0610f8381060200923a4c78310c91cfe39f830b041d1cfe022842b08191c4620983e08dcf1b9c2d6c5ad08da11bc81745ada07e11ac81a438b871616b40f545778aee1ca2383c7290d951b9e77f8ef708d23be22cfc59f0e0e1ce234ac5330a5e0f1a2e8c59b0ba11a363488636837b15fc0de46898f5e2082333c4bd0d61198e2f6828b044118c61068357041d117e257849488b7117c2e7845a8c5f08dc10d462d827e00ea300c60f0489177e2a984d28bb708e410e45d7a2421e5a2e8c52702e917262ba84588b7b111c1f68130826b0e0c09a85a703d9161e2d585ad0d19147e11885e90c2d144e6a58ca509ff07fc0fe822f0089136e1978188899307fc0fc81fd139a22c4044892a894b07fc0fe804488a7204c429442d8bde0f7a214c5e10ca6193c25c86b0884b12f435543bd8b4e079a1ddc5250773168c09843b58aa610d21d7c35d03710e9e29486ee870b188449e436d8b6a16ec2de86f706d6241a0d3c571064e444c38f8325034d0cde2d2833686ab02ac05485a7026a0e0c02a81e8866f0e1439c4335889225a2194c35f0c961ca2177c63d0cce1aba176c9050d5e1ca4300911885bb11541e242438bca1a7c343420b8af215fc26841e58aea15ec26841db80361dfc66d809510560482012c0251269073e01288d8839b009447c41bb804a21620dac02510d90616012888a83030094479417d804a23020bcc0250651)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ec0a789f70aca07bc42487cf1126463406981f903f6053c4fb8565121602740fc81fb13ee209456486bb035320ac560414f81a6242c0ff81f903de07ec0ae858f117206a40c18741038a2924256814f038e25ec35d86bd148a28d42af851d01ca135a0e3c5d3075a053c39481a90e2a18942f081ff03f6034c0ae88b9038a292425681f903061d042c7890b0bba0bfc29183730a8617cc52082ef03f6034c0ae81c5149207e40d481830d9e071a2a1c1ef1bc61ba429d899086e71b840ff81fb1172292425681ef0bba174c2f886110dd2220442482ef8ac2157c52190c91489053e0a781ff03f6034c0ae88b9038a292425681f90352060c3a0858f121602740f780790e1e158c7018e0b0d2237ec177897b05fe148c2b342ef83fe07ec45c8987198600bc0168a410c1e283a0a7c1ff03f6034c0ae88b9038a292425681f90352060c3a0814f0b1e242c04e81ef075a174c32b873311420d1c39480790ac6212429182ef12f50d1e310871485df226c19388a103de07ec2b1871d10920d1c28e8a350d7e29120e2c1f903f606a40c1814f03fe034c0ae88b90b1e242c04e85dd076e07f435789050cae17c40e587330e1e227420781c512f624d430487f5141d071617f85230dd106a60ff81fb01a6057445c809d03f217741db81c514921abc48281a90cde28a40558087070a347a0e2c14f01a617642e583b3074a07141b7837305de25ea1b9c65703fe07ec0ae88b91452021c256829f0e8e163c48581ef0a460dcc42487eb05010dce0fd85d903fe07e41d685dd0ba6158c2af8a4d148a1ca40e586ff0bc617ac33d80ab1a2617cc275840914810dbe2e583a50e7907162e583a5038a1cf20e3c0d31216148c17f81ff03f6057445c84ad0e8e163c37241c58cee19f42f1414f83fe07ec069815d1172242c0fc839106ee071c0e1837306de060c5148a3903520d94524897b095a03e40168213141d034e0fc81fb01a62b0c0e28c17029e0ddc1b9818303522e8a0a7c1fb01a6291c0fc8ac30bba0edc0e28c170d5e24140e589a3069a15c432b81fd134e053c60c852305fe150c0ff88e9013a07bc30381830b321ccc45088a310921ec42508293182219cc5d146078bba0edc35781ff11d207e456181ef035219bc5d18c110526165c25087b484bb166412e45bb90821ba20e5c3ad0ba60e1439441c583fa034c4d3814f1832148c17f854303f6291c0ff88e903f22b0c0f783ad076e0a7c25681c5028a0d141a48199033a2f445b681d3005a260c59941c583fa269c0ff88e903f22b0c0e381c306e60dbc07c8ba317be00b41098b32828b0714256829f0f6a0e740cd819f00e61e5402181c10289071614f81cb039207141ce80730f2a25ca0a7c54301a607f44d381fb03fe23a40fc8ac3013a181c0a782fb05ee2ccc5e8893506ca305c0c184ad0b3207f44d381fb148e07e456181ef0d7e1af460a89a30ad614741f3454381a607e4561809d03f617741db87470e821d0c64b8c170306268c37f86af045319a42f1414f81a61b4c303814f03fa269c0fd8a4703fe23a40fc8ac3013a07bc1ce8a950f2a0c9c2dd8b33005a150c1148c148b77034c3698607029e07fc474809d126a16ec2568c168da707e456181fb06ee0382303c1fb01a6291c0fc8ac3068a0d345e886bd134516ee0fe89a703f6291c0fc8ac303de0e7454a8795064e08a460a856b0a3a038c3da81c502890d9e3ca80730a421802114c6bb134615c438e414f83fe23a414d829f166624d460b40d3813a07fc0fc81ef125a053c0ad833f119a034c2dd85b50a3a14842918aef15aa2bdc1148275056a1ec414d829f151e181c57a42b583f20bdc35f8aae84eb07e444a86bb0f4508a60fc81fb06d603861b2818281a707e40a7815b03fe233419f892d013a07ec0708a8f005a0a6c17d82b503060d9c57a84ad06ca2bdc2fa80d3018224943c440d385f60a6c01681f903f60eb41db805d00be065c0bb814904ea1e8410080d304510b2617d829b005a0e74369807305910d9e0ff81f9119a07bc2ee83b70d5e19bc0d48ae701562a9c250875506ce323449542b5925a0bec0ff81f902b6233414d802d067e07bc2ee83b70e820dac36987b1073a065c4518073018216cc256873315ea195c35740e183f2053c0ad892d013a0ad407082ff05ee2bdc557893515ea127e0fc81fb02b60d940c181ff119a12b419f85d9076607bc35e86ef12b62be438785f11c1e1c74448889305c62124396849e86cb17642e583b3074a0bbe47d86ee81c3053c0ad81f901c20d9c1b28aa704262ada0d4c5dd076e19c435740e1829e056c15a81ff03f2233404e81ef03f60eb42ee85d3076e038414b8293053e05dc5538af505de1abc30386570ce619c456a8ae703061c5425585950e521ccc4ad880881c3053c0ad81f901c22abc49681ef056a0cfc3d88837112a1f6c3608aef0ad620aa070c1ef029e056c15a833f05ca1f9449680e103520522415c0e309b91f6e0a7833f02b602740fc895b0f471c7457c46078bba0edc30689048c0300bc255845782920b260cb80c0856b07e43a3874515ea24d457b41a983f2053c0ad81ff119a24b41d685dd0ba60edc0178ad503521d1c3a18af505da2be20d4c14f03f2056c49681ff119a00bc56a802101c20cfc04e85d903de07ec2ee85d30f620e7441b82b50352) (ReplayFast.packedGroup 6 0x7bc17781f9158607fc47481fd134e074c1f387450a4606740cc81fb00861f7c070818306ee051460b85990c521284044819f052e2db432380a10ae221244b3419f8ea21ed4366819f01790b0e3a2862906721ba460d88830c8e1ec414b8b6c83a70bbc369819d033207fc47481fd134e07e456180430c5207bc0fd87df01c2060c3a081d3182e0a7c0a287b10b6a147444a8c150e421aec60d41d383f207ec17780430fbe03842a18182833b06640ff88e903fa269c0fc8ac305de010c31481ef03f60e6c17f82f707ce2f441b281830b321af435f80a1182a15c428e80e30e420b0c449805f00c221245b68173095a192460b419985de010c1c98395069206741a28199069a2db45e88c1b0c8e305c32d81ff11d212b40fe89a703a614742918c150d7e0f9a32dcb6d008619045e881ff11d207f44d383b3076e0084016802f16663014303c20915460912300c721094e25e2179c29f095a0bca2ddc1fb03fe22fc52382ef00860a5c14f8a230c8e135a290c6450de90d8e25687dd06c502ee0fc81fb05de010c3ef85bb05be057407081830b1a1d040ff88c50aca242c0f781fd0d761af40848ac11556147407182f701750b7e17785bb1216010c3ef862903fe07e40f781fb03fa22e44fb80e10b1e060c3a085210d761af40848a45146a157c28e82f701ca02ee6a1853f1a6a136430f814f106e463466582df0f9e02ec0a4452183f207ec4fb83770b1e07fc45c890b0bb20ecc0fe80790dea158c38c888911223d2c17187330cae1bbc2f883631492182c3048521141d16ee02187df05de18a42ec83b303fe07e40fd81fd02be058445a88ff01c2060c37e858d06d616ec50483410e3622244488f4b05c61ccc32b86ef0be20d8c502860b0c1214844f745bb83f207f40fd88ff0d761af408489ff13ea16ce0728d4289af07e40fd8a7102b62bd2026c1f903f60bbc2e583a50e72060c2ec83b30dde24b402181ff03fa1a7c3058609009a159c26b802d006623b22b3c1f903f6285c0ad8a8e8a8717641d986ef03fe23a40fe89a700861a7c305860916661486026802d09af330c65f872b19750f9e17783e71831028617781f903f602821f3c1f903f625a21b7c05308690db6021861d0e2a172c1d2913f0bda1cf21a3c61d12790bbe02187df03f207ec0c6883285db186c49e42db890e1f22113c3b7074a17b414641cb8bba0edc33685e90d61071e14f8698838b0a7c25687fc8367187c0a7c053089e10d2070c5cb074a1ce2021c1f903f606340218d7d0d6e35a2069c46d0d25027604e86f90dee2bea04ec8071585010e0fc81fb075a174c04e80d301c205840af81b30086195c0a78183068e0dac39487331412226c2b18341107d053e02185cb074a44ac39c40438b960e9439e80430bc207ec06980e102c207e40af814f140a027438a8e031c161a442f48dfa808706cc0fd80d301c205840ff81f902be22d40a78a05095a0a7c3a381fd11fe02740f780431412158c1a0871d1126212428e852313fe281c35f836513ea060c17b836c808706cc0fd80d301c205840ff81f902be22d40a78a05095a0a7c3a381fd11fe07bc1d685d30e52010c35e86c1140e27fc2f182ff0a46157c37f884903060dac18c839c8087174c1d68729036607ec06980e102c207fc0fc815f116a053c502829f0e8e07f447f809d03de17741db83a513ea0cec17b836f03061c541b58625073a1ec403988a30e66196c4f9828d010a010c02e845d04e227ec03181768367034c0fd81f90b960e942c681830e7a0384069816102be07e40fd858d0306162c17789fc829f034c070815f02c207e40fd85dd076e1abc0a7858d0b16060c33789fc829f034c070816102be06cc0a781f903f617741db86af120a072c50483410ac61d0c04e81ef07cd06ce0fc81fd03f623fc290852313f2071c503414f81c207e4069816102be07ec2ee83b70d5e24140e58a0906821d0c32b81ff116a07f447f809d03de16cc25084ab13fa27e40d98673038e060c4f98a0706d60a4c17f82da81c3034c04e81ff03f207bc0fd83ad0bba174c1db890b029e27dc462822701c225ec17f81c50b6612b425084ab158a2afc55d86af036619cc176865703062a8403c837505260d3416d41c583f2053c069890b03f627dc070897b0a46089c2b281ef038a060c2c68461909222041b9c6cf066d07162e583a50e7a089c069890b01c225ec29181f903f6053c4fb856503de0dcc424888105fe17741db81c5120a17c437441c583f2053c1778abf0cae089c069890b01c225ec29181fb13ee15940f783730b820b7c16387cd10520bfc0ff88c50bb217744c281c50c02115c55d802108220f2c2f5847501162a8433b85e288af0b7c163845686e7034c0fc814f0b162afc1b782ef8cea19ec2f141c58be2053c0fc80d3121603844bd852305fe07ec4fb8565013a072c03c834d0b7506ce2ee83b70cde1aba070c22703f2053c06981fb05de06cc0e2858d01c1089e0fc814f03f617741db87470e822b140c18461120906ce0fc814f01a6242c2ec83b30a3a14845608abb03661bbc0e3898503f20bbc0ff88c50be2183c542802d05f603043c487b9044d06ce0fc81ff118a07ec4fb85dd0ba6017403081b31579071e2ee83b7038d0bbe0fc81ff118a17741db84ad09562b1455d81c78c1224120e2c0d303f2)) (q (ReplayFast.packedGroup 6 0x57c0ae81f9158e02ec03c834d0aca010c314872111220b8c05081ff118a17641d986ef0be2182c039869d1589028602682ef00ba05740fc815f158e07f449081ff118a010c0fd8a85005a1f7c07080bb03061bd42528cc280e712b42558ac50c122aea02ec04d05de0b7c0fc81fb12f60584503404d85de17641d981ff03f6013452388bf00ba0a6c14f8a1709ae01cc1f3860b0ddd01ce021804d00ba0bbc0fd8a4703fe22fc14f84d700e60a6c50b8293145e0e640fc8a0303fa245429180a1028e04340b940a1809a01742dd80a103f607fc45f82971446010c1778a47053e135c3248a570ada0e54314879d064e066438f409d8382072436f814680e707ec0ff88bf0536285c1498a2f052e288c0fe8915076617741db8021005e02e405a8a530c1a091435882670516331a02ec1f903f6013450181fd122a07fc45f8a4705de010c1d983b700ba01cc0e080ed07260cf419d8a23146e190435e83e70a4602740a38021005a00bc50b860714a5027602181fb009a0174039808503f2280c0ff88bf010e28bc0448a610212291c076833b146e1af41f382ef067a288c32384d7030605140e4809d06d218a43cd87a11e960b8c0cd869d0bea159a076c1f903f60bbc026805d00e6021450181ff117e021c517808914c204240c187410382291c1b481fd122a07bc07c819f07ce03b417287e5028e147435d8a68833f148c17f87f682130edc1d28681051903e60a281fb009a07e450181ff117e01cc0438a2f05de072402e8a4706d207f448a80430b9607bc0168a1701f20f9c3a282ff0f660b947a5840f021218740cd81830af2178a0cdc1fb0e621b5c0b9c213147905160fd804d03f20bbc0a28a4680e707ec0268a4705de07e403981458de2038437d818280e707ec0268a4705de0c640fe81fb009a245402e81ff117e01cc0168a17005e294c07c83e705fe1d1452381f9140600841b480430bb207bc2ee82e5081e042430e8aa322c61042084c1fd03f6013448a80f907ce148c0fc82ef01c20cdc367818281f307f40fd804d122a010c3ef86bd0d7628dc53481090b6501ce02e809d03f6013452381f914060da40ff88bf008607bc05f807301f20f9c07686bd0fbe28dc64b833b073903e60fd81ff009a22fc04e81f9140607f448a83b3074a03e4085810d05d628f2076c1fd03f6013448a82f70d7a28da02ec09d03f6013417781f903fe22fc05081450ada15a40b98a6903320174387819b033e03b405f419f83fa07ec48a81ff117e00bc529819d877e3732076c19903f6013452380a10682010c31480ed0f0d066e0fc81fb009a280c0ff88bf076e0e940428087145e0a3402681fb03f2280c0ff88bf011229840438a2f05de01740c18199013a291c02186290cae19cc12e878b09ad03b6193871a80bb07ec0fc804d140607fc45f85cb074a017453080ed010e28bc340836d0e7503b602681fb00ba298405081450ad229a40fc82ef0ada05cc2d88a4706821d0c04e8a0306d207f448a81ff117e07bc1b283e705fe1d441ce86cd0f7e02fc0ee8021005e043c5298a6b07aa03b202ec1fb009a02840a2856914d207e4177856d02e616c452383410e860274501836903fa24540ff88bf03de02241b283e705fe1d4436687fb017e02f4010802f00ba294c3e080ed082a0f2c2394145814205140ccc6f10b960e940fc81fb05de02840268a470dee1ce40c1414583f6013452383410e8602740fc8a0306d207f448a82ef008618a40f7871f112622543d882ff05ee0f9c51b836503061664424851d131d02760fd804d148e07e4501836903fa24540ff88bf05de010c31481ef076e16fc2db84a7095a12840b984d714c2192431d8645014205b404e871f112a1ec417d82ff142e0f9c3058344813b0bbc2e581f903f60e9437886f7030619bc39d404d85de051404e8199063a01320ccc1ff03f20bbc0a2815b119a010c0fd87470e86135c57c86450c8e2b6c0418061191502760ff81f905de05140ad88cd053e135c02181fb052e05dc31e8293154e072c2f1404d83f20bbc0a2815b067e24b40f781fb009a16d428e852315de0f9c1b282b503061ec413a86bb124d01360fc82ef028a056c49681fb013a0bfc17b83e7155e0d940c186bd0e1e249c026849f09ad02760ff81f905de05140ad88cd067e24b402186290bb207bc0fd85dd0ea21ec454a839d0ff20b8c44a879506ce2b540cc82c9033a02743da895b0ade066c2b5817302922bbc3228021077e135c20985f105e50276177814502b607e45478ad503fe233419f80430c5217741db85b1033e1a6426b860d0d62069c050871f013a19bc338875515cd069e0ff81f905de05140ad88cd008618a40fd86470c8a05dc56d805f0881067e04281f905de05140ad80430b9607ec2ee83a50cae11c4573849707aa0f5c5788591030644fc39d419d83de051419f8a9503321ec444a875105c61b340ff81f905de056c46680430c52172c0fd83a5033e02f42d8805f00c205dc0b9864b0c92028426b871f038e1bc404e86570e7506660ff81f905de05140ad88cd067e010c31481fb094e12b40b984d70c8a1924050817700be069a0a2c2ef008607fc0fc81ef03f617741db81fd1586269c4748199033a074c1f387450a461f7c070818306ee051460b82c30be21ac430d833918220d1625985e28673) (ReplayFast.packedGroup 6 0xe7612a82c1217d0e6e0098f6c873302bc02443958fb2092a1c9c4e109950e46237865e871f09fc23786d886f300743af43779fca0c7c816433b80260cea181c221060608721b9c0c300890db600e876286d708bc3b54369863e092a1b3c21d04420c0c12243658d6e1ae480f4363803e38f21a9c3cf08a6225a1a2cef706831adc7894235846a18da19fcef5067b1adc786433b858221a219cc6b91e3d0cde35c8f0e86570c9c194c6b70d723caa193cf030d6a3c0217fc6b91de50bce06182f285ef09b403d42f383aa02d605a804885930b2402242ef801a004c71942e5803e004c1f482250c590b8e111876a85bf0e1c0f442c9a2b2054c29a804880f701ec03f858303710b1e27c80ec835706ac081408180f6211404042c3861614ac89342b583f607fc03d429f803e1d7a059c1f1016508d63f087c683c7007c401416f87460ec411a816e82f705ec0f1429786f204aa0cdc445033509d6110832b0439090e1fa804683c70d4c0dc41dd886e23641dc41d38b42079a0e6c4691e2d072e23d86a102ed04060fe81fb0201072628283f7017d071e11c804a838b120421b88f3086506a62b9857b0869069e28384ce833f154c0a4819d877610da0cdc44d026102ce3a080b281d7003c07541998bce07320c2c0510309060e117873e82ef17ac0f140cb819607fc3a7417387d616f204ec4af0139026e14f809a82db00444834161801220ea078c53101e1057e30f88f882bb13dc1e3414f8c36090a0a4c6250769051e12c8248828b17ac46f41098ae20e3a07cc05710b103b62f783e281c3179c3c040bf8bde0f8205ec4ff0e9502ee1bf859e8173160419440b5861e054a050c35f0afa1ca204ec4b10789026e25680bd0136071a03cc50107a101ce133820c80bb3c4478e84691e2901362f08443078a12c4219404383f207ec177809d03060134039816102be010c03c805d0b1627f4050913f01c102862e583a50cf61cf203cc6f101c101761778073063a07e40fd82ef013a060c02e804d00e6057c0fe816111fe148c0ff88b50e8a010c31485cb074a028443a80b502ee0cf414b80790b6e158c2b08a0913f61914502862b0d3101e644a862903f207bc0fd85c10e3e01e450440b583f607fc0fc88b503de02d42e084a7095a27ec3248a04816b07e40fd80b881430174177804d00e6057c0fc81fd03f6058447f82ff03fe22d43a2804303de02d40bb80a10173158c2b08a090c9627ea050c2ef03f607e4026807302c207bc02e874502be07fc45a81fd11fe0bfc05a8177013a060c29180430c52172c1d280a11412191c502862b038902d619e82970f61028602e82ef009a01cc0af81f903fa07ec0b088ff05fe148c0ff88b50e8a010c31481ef06821c7c3d88893053e0a5c4248a0502ee129c32489fa813b0174177804d00e6057c0fc81fd03f6058447f82ff0a4607fc45a8745008618a40f786fd0b1a0dac04e8a090ac60d0438f8893112a21243d884a7095a0a5c4fd8a050c9205da04ec07306d601342c686fd00ba0bbc0af81f903fa07ec0b088ff05fe07fc45a8745008618a42ec81ef0bba02742b0855f13f627fc322864b140a05dc14f833d05e61ec42f885f3114627e43998731077e196436a840913fa0f54500409d80860bbc026807302be058403c836b0b1a1bf402e81f903fa07ec47f85230e8a07bc3e68f4b12fd01e60fd81ff03f222d425384ad13f61914502407380ba1d1402682ef008618a40ff81f903de07ec485852305fe1f7c04e815d0aca231407081830b1a01cc01784ab016a02844248395052e224c39081770c8e01e2039c04d03f207ec17780430fbe02740ae80e1030616340ff88c50aca017448585230e8a07bc03984a708c101ce02682ef013a05740fc8abb03f6010c3ef80e1030616342b2805d121618a455e8073017102860fc81ff118a07bc5628985095a028205cc1f903f60bbc02187df009a02740ae80e1030607fc462856500ba242c17f852307660eb41db83a501722b041df8dcd0a7e1bd46df863f0c96053c0bb805f15ad02e6071814909ba46343ce407383f22af455d81ff118a148c3a285d90bba00840168a8500e602ec209887b077e46340d4409d80861f7c177804d121607fc0fd88b9013a00bc52080b90ac2157c29e8a43033a291205cc04d05de07e40fd89f703fe22e448580430fbe03840c183770b1e017417f85230e8a07bc05c80bb1102220c42487b1094e12b45218a490c9219140b640bb8a460dca05cc1fb03fe22e4177804d121602740168a0f00860a7c14b82931492286c514863d017502760fc81fb05de010c3ef80e1030601344fb858f03fe22e402e890b05fe148c3a2862903de02fc0768a49013a0e5414b8a1b0c92191c521860100f102760fd81ef121607fc45c81f913ee163c0768a4906ee027425380b90a42290a076c29f095a027205fc1fb05de010c3ef804d0ac214ec29e8a431be211246e640bb842a178a04ec09d0b820b1c05f40b983fe07ec45c862903de16dc2538a430c9219140b680790f62225438f407383f207fc46281ef0be2183403940b5805e12ac050c4570b8101ce1b18ac480bb028402682ef00ba05740fc815f158e1594021862903f617741db87df01c202ec0c180790b1a1bd41a6872111123d2c0398391130a1ccc30586570d6101ce02e82ef009a))) (q (q (ReplayFast.packedGroup 6 0x9ac27f824f197e376c2f79133043e09dc12482090fb2040441e8d3e805b042c2ec85cb03fe07e42ee83cb0922143c01687eb08d637b417085010ee11fae2ec810b0b960f2c28781ff03fa1fac3f68247197e35f40288cf3016222bc08688e2805b176408585cb0796143c00281ff03fa327468d82e10a022654472884f005a33e4591820902011fee6a686b71ac11fd63fa85e28ff337041f48cac8fef1fdc6e887e51bad1fde235846f1bd11fd62e583ad0ba60edc44f862104e21d243d147b989b61efa3a3c0d9031506260fc81fb01ba0622043c1f903f628ac04389fc8c33186407b46438bd6227a26dc1f903f60eb41d280dd01ea136a16ed13f04e109ae0ff81fb075a0edc136826b0c861ee416e807d00a21efc30e85e30e8e1eca3f6c1c10fd707e44458ab28f6717642ee91630f651d1e0ff81fb00fa01443df861d0bc60b742ee83b7080a17b435887230e8d1f96234846d1a151f764ba82488fb7187432d47cf8dde1b223e6c015218220d23e4c01d229d1f1e26180428f73190c1db83ad04d609b4465800500a2013c3df8d090f3618746df85391b0e17640ff85dd03fa1f1c00687b88f8f0f748b18dba8f7f172c2e9879d8ab61e8a321c3b7075a09b413584550c8617640ff85dd03fa1e743dcccad008e011411c916308111e763dc83b7075a09b413584551b0e00341278439075a0edc136826b08aa35446df80170ec61d7c41087d90f391ee61d683b704d6036c8a547b38bd210423d3c043075a0e9419645af83fe07e42d747a39026010a3d0c32f008516be4c485af11b6023446345af83fe07e42d7479f8b9607fc0fc85dd014a029c145848e8f3b10741258539062a010a3cdc5d90b9607e41d685dd074a010c0c2832c8f2b438420d478b865a010a3c4c6950ddd0e1e1518221070e04aa3c3c91102a51e0602b80ac874f1bbc1d3852f099d0a8e10f82a304411d5630e88e68ea308cc141821c8e5b14c4396474f84121b2a3a5c32506423f0a2bec5250afa04c23a4c05100a6156a23ac47505021fb441647478bc2193239fc3a305d51cee06e84ce85530aa44b144e78bde06ea0b2cce102c912a627384d0852f0c0414b4289851212a237dc4ef09a2133c2cd86fb0a1d1cce0cb890e8e5b03f40a941dd83520772395c5750842156a0c3c18705391c8618581368e3f173428741e9814a07a405444c189821ac238ec6cb0d8614cc38dc30d0ddd03a609f800b01d11bfe27584ce833b17840ce843483bb14940ee46fd87d225b204dc46901351be637c83c68df7210c36445d18ba2111c0b584368df30f242e884d08def0fcc48e86108deb179c2f146e985aa083a1c7c01d071d05be2f4816e8c5b002c31646778cee180226bc0dd09ad067e312819e83070ec40c141cb8bde05dc3b581cb0d670ac435946e58c3a458a1afc2a906be09c21a8c35106591b86391870a835f12040d746df897a149c20546d98bd20c5a36bc5e90472087a36ac48307c51b4e39191888d37300434d83ce8d5f1c8c327469f841e0844116825e8827185c15886ae829f0a2c0a743818bd20e021aac5e9128d033e15780ce839712343d3866305160d541ef85270396104a28bc7230fbe1c3421483a30a2d185634f86148d9f14e487946bd86fe0cb232dc7230cb61f7a356c7230d95076e0e081da8d43005c09f811e8d3b08c41064235846a080a34cc01b03820486090875a8acf006c0e085670eb51a4e4b0861282431e6409046898c4a10da0ddc4ff037500f6348803c86630cc4451467381c20fec11c8689043a19cc30a468987f608e410e8615009213044b046818a7e1072050c6c901421b1233ec3b305d519de35b86b9215919d635b901a8ce31ad48244381923608c410783810419182630486b70d723fd2337d0490d6a411a336c6b71fd919ae82186b52081196e385865986fe1cf2316c0170c5905de246828b02ee198a324c2d10421191e36586c30c8b0c341d34641874e1b220e2c623038918f612786c68c771adc35c8f7c8c6f215c001462ba0061ad4802460b9f3a1ad47cf46099fb2181e35a8fda8c03414435a90528be711b42da41bb908e1b1c4bb82a1037502563bf80948b831adc80945bf8d6e40422dec1870ea516ee0e0831f11c116de12a82488b6b09fc2c945b38d6e3c8a2d8c66b112d1686098817d09ce132a1ebc22507ad167e13f824c88fb122c23e81308b233f3c35b8fe68b1f006c3af458d8b4e029a2c1c41d0d1205a22bcc24f104515be00d827f126115b63a48c0086ab1e9c246828b0cc61dac1aa804107bd159e3d581688abf09541b4454380361d8a29ec0d71ea514ee06b8f568a6b036c7c2452b81b63e42291c0db1f311486356842505660ac4024451d81b63e521eec46b06da0f7227bc46b0f3d137635b900a89af036c7c044ad863e0ae2253c31f053e1f2c3f8820510c20ae224fc0db1f1911ee00e876308d6208420d406984b201a2239c25904950fde0e083f688e30b0447744618022094c85f445784a60a7c85f87d9056f0adc12541e98b5607a2229c25b217d0e5614f831f0729113675d800f1edd0e661f28398881f035c20744459f8a004c79a41d58a5a14c40ea44418032007c71f440f9fee004c7a943f78a0204821f3c6b720f10f5e00982c104090eee16083b984aa0c7c477436380320d8a1dac25511dd) (ReplayFast.packedGroup 6 0x7c00b8cb0876f131c1e442718f8a433a093c1270fea1ebc0fd81ff03a2192c22a8271000a1cba138c7f50f5e07ec0ff81d10c96021c2ec85cb03fa09c41db80750ff109c613887ae876f049c1db8ca7002632821dbc12707660eb41db83a5001a002c26641278fea1ebc0fd81ff03a200b415a804f068e049c67c800b09ff13fc64e41278fea07fc0fd87af03a200b458c87bf22561fd40ff81fb0f5e07440168b19056a013c1068161010e172c2ee84950cfa085c3db85ef0fee144c3f681271ae11fee69a846d1a7519f63fa87af03f607fc0e8802d056a013c04383a5076e0a3433e82208ff3143c02383bf099d1fd63fc87fb0fea003c00484ff19411fee3d787fb0ffa1fe2404c8dd0f5d201e27587ae8ffb002c27f8c988ff31ebc3fc801100261fee1a38cca8ff30ecc1d683b7074a33640078d290feb0d1c3d740e7827e22643c880e68f7b1ef40b047eba1c210623f2c1ff03f60cba031c1ff03f607f43f2890300c62292325c1ff03f6192a3e7c05501e91ee63e787b88fcb07ec0fe890f03fe07f44ac805f11591f3e0ff81f903f61f3c4fd805f11911f3e0ff81f903f6019403188b48f8f17fc37747bd802e006c64e45678a7e159a3dcc1ff03f207ec54b89f100c2230a3cfc08d0ef91e6e13f877da1fe09323b8c1ff03f207f4046808b114d0b7606e82dc8e8f00b41db83a50c420a3402782b4882f00b4106434781ae09c216ec1f903f60b72197c02d16310b762aa805903150b161f283c682c3021c3fd4127810e351c2808d7c81cb1adc6ce4039903e00e2055cddf0d6a376a044c6b51bbd021e04480e501b6021c3cd8cde810f036c0728043075a0e94043832d03f207ec3f240878112341c04382dd058a049c01680e500860c5404485cb03fe0eb42ee83a5065e361465582530162092c46b87d90fa21df43e18161106a105c055843d1b4e12541a38daa810f0b743e382c5005a036c04485cb03fe07e42ee81fd026e01d409c8045092213e41098d071b3a021c42f42dd858a02246d04127858a00b41068231058a00b410680db01ca010c04481f9075a0e940fe8137065a369c09382131a0e13fc3b88caa858b039402181f903f60eb41d2832d05ba1d1a04cd0ff013109ae46e845881cb14e404481f903fa039406c85551b421d3c683813909f2022416284f71b3903961d680891ad214e41d981f903f607f406d82c51b3a1ee466f87bd005a36846cd82711a5a003c0cb83dd1a0e04e427c84c30f3e09ac1f28803003232ac27f8d8505ae094c50c890301ca287a3dec0890aa636dc04486b51b611ee604482c51b3a036c29c87b91b0a1f1c13887bd1a5a002c27f8caa8f8f02246cd47b981120b146ce87b91956003429c8d9b0f7b07fc0fd81d1005a368415a83dd009e341a3dcc089058a367406d81f903f607f409c88c109f2130c1f281031a5a42f40098d07003a200a3d9c3ad074a154c021832d05ba136a3a7c05509b5192e016808285bb0eb41d28059065909c60fd81fd230109ae1d683a500aa0cb43e383c6848f11241e242198bd2178a10ac4690d0504361f783c68113022435b810d09d63722086c0db0bb20ecc0fd83ad03fa32fc6e48103110a13fc16b87ce81131ae435b80210112383c6e482c501b617642ee84eb0dfe134427c85531bda0f1c4398411070a381a044c2c51bb5021e0ff81f9010e0224086806511860234467410d83fe07e40fd88b7011a22d2044c1f903f6018c044806113e1021e0558061010d02ae0ff81fb11aa019445d402d805a02ac3df80550f7102ae016826b09fe172c0ff81f9075a17741db83a503fa1d3c0028055009e0b741968271044e44fc30e848f0e7a17a43d9870d0156192c10c8215078a04dc3de82471aa207e40fe810d131a248c08b89b6821b04345f2810f15610436089810d15a51d3e016826b07660eb41d284db0f3e0cb42f782c505ba010c2f182eb098e1c0c3a7821e85bb0eb41db85ef217a0b723f2c05503151f8e6878cb5101e33a22d7ccb5027e34d2289c5cb0bba12440fc87f709922fb40868ae4848f1fe46dd42278bda227a080ccfb193a213c67c402d805a1f8c01687b907660edc1d282eb020244cc891828c82030e9401687b9076e04041468227223104062ec85cb0a1e177424883a507660bac13584ff049e246c11084110bda144c3f285af0fee1fe41e28247087204046fb80d31bc5091e1d283b305d632ac6528247197d1f962ec85cb0a1e177424883a507660bac6878cfb1a0e346c68b87e5048d144e2e585dd09220e941d982eb1b3a342c6ed8d571bae1fdc170827f173500b613584ff04020ecc1d683b7074a00b43fa891b0fd6144c1758cfb128a44cc0808d568fd709ac3fa891b0fd613fc2ec85cb0bba0b1424884110ffa23742ec85dd08221fe42d786b71a351ff62ec85dd082223746dd47f5844e0edc1d287f505191fae0168005049e07e40fe8da11a9a341c09c84f90fd609dc12487d321720b143ff8d9c8fd7341c0168d4d04d613fc655891b1b4e1dc608082c51b3904062ec85cb0bba0f2c1f48491082216ba016c26b09fe17642e583b30bba0e9408582eb005a36846558d071b62040448d91331b4e12442878d9d08220fa423585011859040627f8cab000a093c13b82270492087c3ec8209107a0404696402d84d613fc01686b7000a)) (q (ReplayFast.packedGroup 6 0x69634382130349097e35c86b720f9095e7dd850d2109041627789508207041408142518aa61342123c39f07560a32066c2a50199084e1c4873883ff13bc3b041fd8b2a127442441fb8562183433341f9862614dc89341ef86fa07b20eec57b096e01920ecc34f06f6018a0a2c1450392019428484890529057e19a815f00ea091a0e8c2250b6220e20e7c5e50c29071e81281c587d240820dcc31b0b320c7c19081d906621cc20dac4ef099d067e18f8582833b094c0088930833713cc1e441678fb21eb40b3413982723ac418f8e9a82730c941908e96818300c4060402d81ae13b4016402f827204ec298802e8333077c09c41898b0a0d840dc4185895e0ff41e2418189d600b20bec7d5049500b6267802d0df105e601681b482eb00b42be4173805a07720b5c02d03390586016829682ab00b42e84143805a0e1a0a0c02d0d3d04c60168380825700b42d04127805a11f2092c02d033d0466016819a822b00b40e24111805a13c2087c02d04bd04060168260819700b406540f9805a05ca012c02d004903d601681ce81e300b40cc40df805a0602055c02d02f902360168178811300b40ba4087805a05aa03ac02d02a90196016813080c700b4095406187d6110c1e240438dae071c092830501e100ee02b82da806b007430c402f860a055a016c7af03f607fc01681d1065e00ba016c7af03f607f401d8005230200bc01d805500c201640168797024e1ebc0b081ff03fa010c0318d0f00ca374403a8cb50b5e02c4455875304a61dd46c680350446105a032c127005e00ec02a80610ec6205402c85cb0bba0f2c248804300c600b40b080870bb207fc0fe8ded0a1e140403c833307ca011c2d74063824e00bc01d805500c21d8c410875f0fb2018c02c802d0f2e10e40fc81fb083a106c29c818d062a092c126825704a609440328d030422105c15d822309fe00bc01d805500c2049c3a987750eb61e443cb8161027e144c02f803480cb162c3d7816103fe07e40f781fb03fa1194235827d011a022c3b888b5028204fc0a185650f6a324403a8c888087174c03185dd005e00ec02c845d00aa018421c81271a6a33e43b18821083611ac3fd86431a6500ee017803b062a062201dc02f03f207ec07a85d300c61774055845d024e058401d801f0ec6208421c87a30a7210740b0801f024e0f2c3be82270b961774247886d1bd209fc687403b805e07e40fd803b0a72010a031d0cf0f5d01863d7816103fe07f400f8088808703740c5403b8086037c01d8d9d01be010c01d84f9005e1ae449d8dde807713e401781270f5e05840ff81fb03fa01d4080800500a2016401680bf01da118c01d810f00c21ee421c83bf02061fac2d74061824e438407c403b89f203b423180bf07ca00bc0808059005a01440fe87af03fe01d409381fb0076229445587630ea620843ba80f9006e019420c8cb48077172c2ee802f00aa0164076849508c602fc1f2802d0f5e01440fe81ff00ea049c088822300c2326407c803b0eee2082030c1fd0f5e07fc03a85dd0ba60184031864308b904462e585dd005e015402c84950bde2c5c10e4061824e018402f87eb0fc5040626d802e81f3107c67440df808600bc3d7816103fe07e40fd81fd002e045408c811111fe229c48f80df00ea1ef407c802d1232017c3f28c9881bf058400d802f03fe07e42668d0b094a015410980a4808700bc16e804281570b74017408980361ef403a8d0a8087022401781f903f61f3c02187af068e34b435b8d3e8087022401780870bb2172c021850f1275010e06f87af02c2021c0ff81fd00ea010c0808d0705c2346a021c1fd0f5e07fc03a87bd005a02ac18a80428157049c3b1882101be00bc0ff81f901ba155c0c280ab083e1df404588cc830b05842d7818481571d8c410879f083d010e01785570085022604480ab005a07f43d781ff00ea1ef401780dd068e05842e585d304e2343c2d78185058a33a43a482b4858b07f43d781ff00ea32d40b083470b5e049c05888b10ea6130c3ba82c5006d061601785d90b9607fc0fc81fb0bba07f40c289151166257c02f8ce884e30eb41d287a1024e07f43d781ff00ea1ef43b18821083a107c21c846304e10cce0ff81fb03fa244c458895d0992017c66342718f5e03b426183c881131d3c017c5cb0ba600bc3ce802f04e2049c3d7816103fe07ec1d683a503a202247078d7d1bb633cc00f87570f520d1c69f833300860c94367408984e200bc0448161024e007c280880307ca2022017c7b3005d0ece31285df0aa6001421b402f84e2049c3d781610766192c21c83b7005e342c68d850103c609ce1f288dc805f058413881270a8620840178ded1bb60396235841a805f049c0b0801b04e21d1c3a98cdb0a8620542e585dd09221764043850f01ca058400d812703fe07e40fe83f70a0201e4139876f09920f94017804719691d1e13881611afa35c46b98cff0a02217a1dbc04f005a0ad21d9c8070f4e09c42ec80870b96143c2e987af099e1d1c2ee83b30dde0edc22e87230d851d1e2ec80870b9609c428785d30f5e133c2ee83b708ba086630e821884e30eb41d2878b22c60e9404383b305d6178413880f90c46255c89942718f5e172c2ee85d30ab6187413883a5010e0ecc175874722651cbe2f3913e8cfb11a42fb4513824e1d340b044cd82c2) (q (ReplayFast.packedGroup 6 0x12c0228097054a10aa24ac05901ba0492248c6ff226a122627c853909ed11f61118277082d0dee129824a8417082c0db432d86f6091c196407780ee243222cc4390c6e1a3222ac46d04fe43f20edc27f0b3e076c3e9442588de1e12034c43d032e003c034442188d21e1220cc00521ee09943d281a9835214b4209c48500c90fde192818687e30fb428283e08127221c04943ef803625f21e2c00d002238521dec3bd03ce16ac1f1430f861e1e321d7c22106061cfc1b343ab84fe0dd21bfc6b71fd509161d0824486fb109435583de856f42fc3ab90b7056d0dd600d85ba86bb1adc8344357801a38fa1a8c255077d0d3e23683be840b081441387ca869b0b0407540a5800a030c20c837d01490d2e00283e30b1a02a21a4c4130c210d0e2a2806482f31b14365852f12c904be1c1812e813b17bc46983f1013a05e41ef409d813a21f2102c225001a0812182c01f07ed0bee06b86fa80db014c03642f181ba0fba169c01d060907160e28e4c84e30dec1a8419981ae09c206cc0d9033103c606d80f08567123449942978aea0a5a0eec52d03b90a262f485da83f717b414440b784aa02da067c45504ce07ec3c14041897e010406741fb841a0f241e286c10caa194c30d81fa855b1534381835c830b179c0c242a789762532147c005051602b2135c59d01ba1caa0b3c31f02ce093212ec47d04a6095473c41cd839a3c82114c31f0ef907f609b850e83eb149c25f806483b31c8c0bd41098d6e38b205dc2b3098102ce35b905e80bf11ac4a740338e461874361803300be0ab405985e30bfe12ca059c03300be1ab41ab87230d860c34156806301660dfc30e817b021202ea059c61d0e461c3439b80b282f70e241bd870c821317b41a140ef9c5a1adc71040bb8066017c35687230d860c34156861d0167178c2ff86b10baa1bba02fc7230d86017c05d80b281c7169432c40c186fa0d4205dc61d0c0a178a059c05f0e461b0c30e80b30c06178a059c75900bd00961bd802480bf1c8c30e864d0d5a1b0c18686ef0c8a1c7402f83b30165017e391871d0d5a1b0c322830d0dde1874326805f0e261084059c6ad00660d5c39186c3061a0f1c05982670ec20b5a02fc05f0e461b0c356830d0dde17141bf873d0cf6227a02fc7230d861ab418686ef0baa173438e86450c3a1934019838700be02ec210826a81771ab439186c3061a00cc30e864d0c8a1bbc38e805f078e0ecc059405f8ec2017a059c5cd0baa116202fc35704ce0b5a019d13f0c3a1c8c32786c30bfe00cc38980bb0e1900ce01984f90ec21b4c35687230d8618743278489069e17fc18682d700be1a542f6857509721ac4158807308b21564248405f8d5a1c8c361861d0c9e17fc38d40338c3a1c8c32786c30d5a0c3401987c7227d00ce369861d0e46193c25c86c30d5a1bac01983ab069e1ac4114870c80671ab439186c30c3a193c1698489227e1c8c36185290a6614dc37585110da615d430e864f09721ab418686290de202ec386817b0066018c259816103b21ac41be865700be31b46378b89177a30c44ec8a6718ba2fc4576834d052215c4059405f84ba03bc02f8a6d14de29444898a21145a297c51d8a0106960a44059c49d05e202ca02fc1f301c626dc4f189e1139a1d0438c81fd112500ce14782b1054e0acc084825d018230d45c589e116a623dc53682fb0066017c1a480e30ab903063a18719111e224444a87f30d9a136406089131442285451681f506960bec3d8837514dd030607189b712ba22c44a4805f09560302084cc6d075e31bc5c48b4d177a2764533874306960bec1ba866102111226186861d070e1f7c1bf834f00c61aa435186ef0b8a196a169c4890da61874391864f09721b0c169857500ca14a43b0425d8ad615a453640ef89b220bc0778f4b11261c64579825d18f1124635883a3065902ee30e87230c9e02ec334851685a71ab4169861d0e46193c361830d070e1f7c1bf80630d461cf2244c5c50c3a1c8c32786c30d5a0c343e385e288fb39dc12c8ef0830f167c13f81870fa51196185872c88a302ac265443580de001a219c2d5020d106602780c303d1039e00580e6882f17bc10e43ef8aaa0164218847f08ee134426981910a4a15fc032418587de061216fc14b008d02a605382df015110160028180877f09fc43b890118010ede006884c875f07dc0f988bc875b3b0412a8ea0874b160431f8728811302242a88370872f110c032406d8c4a1e9413290f7096201b21c3c61d0dc101e600f80788703015c092407f8a121394032407d80fa0ebc03f436184ce1144369435d89d60f241e386c30a6602221a3c479086506161f083df030a05e219ac57b00c906b60d6879282e30d740b8406f800a442416a84ef00de041a0dac13105aa211c277864103690cce0e0917e86630ef4269432f8b36156a189c4ef0d910c16237869a85bb0b7471980091d050b76007800b1c2d0b6e23785b4808708e402142c589a6098e26783e311e216742b9826300c90ad61c4873c82c30d3c0b042978b3a12bc03241798b4605e214ac0530249044611180cd87d218b2036c62502220efc2a88434808717a410e8405110a0e5c02180490976001c04b806d019909c627181a681ef21dc237876701ed09862f7821e842718948b141ef8296012c02284bf081106460c581ef0321) (ReplayFast.packedGroup 6 0x390400a8ee088f3006c00b847883930724193c6b90d6e3f020e4c1c90cae03742f784150d721bd419386270902142403283f30dee1a9c47e846308be440c29c84d10d761954127856f1e1d05162f78145052e1ae48384145830a05120d8c88d1c7d051619386770bde06c40a2432781ba0c9a028c05108fb036c14ec50d090101460288ffd1dd63e14802801b05da3f0c801847d200211b413f85bd053911f606e85e7036206140a283278a9212a2028c41500a20acc193852d030a11f2296cf9705da412223ecf91205a0bb6192856680a3014432b847d039e05bc176447d81ba1944193827f08fa1ad40ce8eae88fb067475843fda05607be35a902c80a317bc02881cf03de06c4176cf9700363bea0e7c1cf1c42006c71e41cf802a005c76940518bde01440e781efa08a05be0b786d711d60a220e7c66f0363073c339419190de21e4284845f219d014602881850cdd014633b8051204a1d7c3e587d905da0ff4124847d040501460288191028a411a0c8c677028a19c2028c05101ba170c0d88549032107a60058e468297030c16483a1075207a42bc807a82073e542bf902e81b3052c0f7886b0b9a149c29680d902050bce06b858483ab075417945959eba10847af458d88d2252c40283ce8b17036c7c945858d6e3db22c1c3852051127685e8ea885bf129484b419987ce40a2063c4e903321274063840705bd03d62f384df01ea098a071c70b01c61c4a2bfc50d1275146e30e86d30d5e10e4347851a8afb094c3ee457b8c3a00cc39187c10c9915ce2ab893b0ae31f7c071838683b318740ec45698d6e3dca244c46d083507fe17e848903fd00be01784ce8acb13e40ff455d894a408a2acc6b72109153635b908c8a8f40fc35b909c8a6f1adc75c44379df2048e35b8f18810f154c3128005029210dc09184470996021c1e34531862e014c1ed441980223aa21a3c6250aa60552091c4430af61124091426588960d1c20c40758d6e3afa026c04d00e906a684786b7206901d6132844b0f4a01d41b7404d80a6099487b87a5009a06a21edc5530726189421b88d907b611fc09543938a0a0e4a0aac155085d07ae0f58714866b0cd4287845089af17b47f9444589f21bfa1fdc4ef00650ace29b8546842b0acc1bf854d0ab2035c06d85ed07f611a422290cf09d610e41e3853107ca08547c1444589ae11147f145598ab21adc0c08fe28ab306047e6455181b642f22a6c54d0565127606d849c8a9b17bc2c845478cda3f4a259c6ff096644d229bc5e9056514ce21c90ce89cb14e421744e387ca10e434144b389f214e486b42b38566139427182b389660dfc159851709d644641e383e5219e10e42988f831fe6085600f82148a631adc7eb8f7f0a0221ca28bc0db03010ace2c884b3035f061414b4177856605dc0d7876a8a2711a4288c65f11a2440a285c8d1083d090e064824289d3151c2744445888a19fa283c33b1e8513fe234867e896712cc7f144f780260a7a279c6b91dd10d4e234835287bf3fa435c8fce865f13ac37f9135097a0cba14bc3df052d13c67f186b51fc913967fa86b91fb1138e35b860684c7098c1f040a38a1a028a259c6b71f990fee7f986b71fad073e11c83fb039d0b1e23182c687e317a411886130dbe147a012c22f0d8e009410d4297885e433c1f8829707c50f7e284850509d612f425980648147036c0514263824e0f7a051c26301450dfe1bf8fd089bf151c25444b1880612c226dcfcb0d6a3f2226cc4eb219e0f1c21c83e50429133636e86db0da22ff2257c253002223ba05ac0b5008d0cd6257833480bb0174266909308d64222266c46f08da41fa264c7e10c6512ae1298011128511e635c8e2e824f141409343318a0e019215fc745057e25c20e9c1d30661104e277810287fb09541298eaa82e713440b984d287db0fb4190831f1fe10fb682783251fa90fae1c385a90fb50546488815087830ff41e041e588f2104a030c1e500c10bc602c85550862028c178415f80a6057a0f2c4df07da0f02030c3eb00c2079423f84aa87d701fc2f083c909be139426483eb00ca11fc1f144c98bc20f82186c4770dde0ea4186870688ef1b2423b86c286b702e4394835b04211306260831f064a40e2260cfcf06423fa223bc35b0e5110be27584ca87ab191c1d283a906b6190203fc42f0a1214141cb847707aa01fc1e0442f8a1214141cb81e50bc221f42848505072e01fc1e441e580c20d0c217411980ae0d0c03284310232079406e80d082d703740b542f189060bc225fc057015207d41ef41ad85c206b225ec6470b02433a0d6c6a1035a18b225dc25502f912ce1f583c1095e21f2258c3ff00c9055620290cf02aa2372068c0a901a225341d18936872f111c1cb434780ae0d1a255c19b00c912962758032893b0194055850b09a512062f782c482d701642aa816a835f183435941a584b20da208ac1af0902045449985c7224612042f586230349045624e811509a10d0e2a58342893b04542a5854500ca141426741af890217ac31183df035e142426181dd085d069625e81a486ef0ddc19283211f99118600a819c822b001408a442b885600440048e4888573a7c0068e16854b092412c82551d3d08ae1608460837b08ac1168062828308ac116814101ff0b440314083832a020a04bc0ff0379017e00e805e8097))))) (q (q (q (ReplayFast.packedGroup 6 0x97c81140418426010401f80df01ba036c10a808322c618747d190671e0e006c2b7827f075a08a40ce8ffa81bf00fc21b80070902010401f83cb00b6037c12b86b70205037e020803f0dca401c833827f0036020c2b7819d0759020e75a8011200d0106298808301ba085406d80d7000a00fc8b1861d1f46419c78380df00820b1c2da40418bde1a640ba82d908c60a8c1308221085a010412382f681bf3c1c09a80df03563fea06fc5ef020d020e0418531007e16e409e8437042a1204284850509f217bc051803f0796059c0b2869902ea0b64231822112ae10b4196838907e6037a0bac6991062164a0b3c4f90bde00fc1e583af02ca1a6416c82a304c209144ab413d8a6216e410a85ef01461204041803f0796059421b84810a12141427c85b90bde070400d86990ea60b6466d8221023a0cb415a813d0486037e06f80ab02ea1c3a0b2c2570d6e3e52041c29d007e14c478384810b721414284821502ca059c041416f861e0be20b3c4ef09be01941fa80c90169020e01f85311e0e16e410a81650902142427c80df09a214e4372808282cb17bc1ab810d20ce41a418f811f85c2076a041c5ef1e0e05bc1fa80c9048610b411b8049027a118c22f823303da047c1108277048e09b40418166823f0b64175811f073e06544c0411f823e3edc7dc8fb506a23e2208fc0010382059408f417180163982028cf6b00163992023c0471c6200347a24047802607a201fc03f224600fc02384150565011e0b8804706ea01447a9801309ce3fda1cdceb9001e3db20b8c37509ce014402386b7011904d67c380131e59041e18f808d05c2076c80480131ed502361cd900a808f011c04680fb820e4422046c171008f014407d8ef501ae0dd401f912309d210542f78481014613e4282850900ca0fd42168463096a011c0248237027a08cc09a808d042a07b60008f912052070413f811d0bae0fba07dc0d706ea00fc89184e9082a17bc24080a30a0a142403283f5085a12d40238049046e08cc09a808d042a0cf4216846301f6050e35b8fa881f70eac1f3408d92a2155c04680fb031904d60f68135073e050a1ecc46d07550dd60288375065e1adc733800b1ed90dd61ba81b581ae06d21bac03f00a21054067842b0b72085408685ef01460d5c06b831f09021414274850900ca446420783af04ee0dd21abc3571f0d0dd61ba86b707b1103e1f988fd05fa118c29c875d08aa07047d343f785861ae419743bd9c8a002c79a432f9c9a002c7a942c39cd2002c7b741919c7e002c796414585de23d201fc47d007d04367fb800d1c9900fe01f832a820f035c0838006819f388c0068eec813b027470f80131c350276006800b1d9100fe1de84e7013a014420a80cf1cb600240058eb11ec240b406b84ed007e043419740cf877a10540a280cf013a1ad48154145813a014435a8e5900123aba04ec09d028905c606b8434813b1ae435b809d20f9041e06b84ef05fa0b540b88106828b0ef402884150d72064412f80cf819e05120c8c1910d6e39d20c8c1910012002c0168e8e832339a40048eba828b05140c840d59cce002475c403f89da00fc06a82c30e750ef6207862b00a20ef420783f7001a105c35a809d1cb5105e04e8e5887ef3fdc20a8011205240ac8168ea908da16e41fb8214881f0d94028825f001a1ae435b809d1ce90f662369078877b05141adc25f07f90d660088eb88323433c2758191057a254c32384cb12d60c32159d0cf09d614341e38953096e0f6422842a98d7241ea0e7c20f055208420a2c5eb035d01462f782b300a20d640a281cf052e3bd20e7c3bd028b17bc14b814506b617bc05191230376073c3ab869720510d6e2f7913f052e409a0a2c5ef22460a5c2f780a306b606ec0a287570d6e1a5c83c43f1900210f40a3808b12110d662f782b300a20a5c1ac8ef506b20ef62f7829706790d662f782970dca028c1ac90271f22163c2f783291fed0d662f7829701461adc7d485ef0d6e163c1ac835b8dca1adc83a43598652402a19cc0a30c150bfe0518326856717bc02882b3052e0ff2159c0510bde0a5c12f41b1a09e1ad482640f1a0a2227c8264051826217c402881b101e206147fb40f1836206140788f910e5e09f40c285e7067206c43978185204d06c60c280f105663e1c159872f04fa061407885e71f4a0ca40d8875e8567061426e872f04fa10540c285e70be20ce417f82b306b217cc1c2907286b31cbc2d9433986521d7c413801b1c450ca612a87cb0fb2080c40685b685ff24ec27c872f04fa061483a8e6305c2213c0828f6885db02f41f8420189d612f20d5c201081d035606a81aa857f110c1e442bd8b020d6a0bbc5ef02ed09f62f486728337111c0cd409786b2025a0e4c5ef052d058e29f9102828b006c254405188fa014420a81450566058c0e490171dde0bb47c541c983921ae47de41c986720c7c00d85670be61d7c85287d9044e157c851416382c614b417f831f0ace07220b1c5ef077a058c0f982798bde06ba0f9c6b91f55058e0948329063e006c3af81c10ea608a43f8816319b609dc13e82790d6e07cc20b913305b21a64256811b09f2146415e80bf057e183c563452d8d723e3a0e4c6b7203d051602884150bde051432b81c90a1b064414b41c9828a072423cc6b90d6e429a0e4c65702de072423c84a98d6e) (ReplayFast.packedGroup 6 0x12a026c04d014e17a404184eb018a133c26583c901ba15d42ad85c506190316275820103920c32053c04d0c4e178a026c0a70bd20d6c0b585e100ae13ac02681b7033611dc068830d0dda0e9a053c0a7018a0d6a0c2d0271c9a20e481240c589d6178c867842707aa10ba053c35b0bc6015c275818521ee010c0cd81e5018a10c4053842f0b4e0e5a062c42707820d0a03dc0c500f508de00984fe846714740ca89408453007c008845684431a344cf894a84270a7c19440f5802203d2105c755043507d6234880083df003472f41df8bda0a2c0ef41e19ed60eec83941df83be0782090c01f024105fe00880131d1d00ee14585ed0cc600ec24386230f0205fc2c3812e83db43fc1b4418f802e04fc0c788988243140433f88710241030e06182c8833b1dac2f6828b00aa0d9c1d782af1095064e7f885071fb5062e36b82390512067418384070d2504ce0c981330315029e02b80ad014e0a9c21841e98dfa41ba0eec0dd0301076e1c0862504ca021a0e8c01702dd072e00f876282e715540b940d189d6433c0aa819b078e0afc135854b096203420e4c52908ed06de06d84eb226a1bfc0cd82bf0a960cc20dac2e10609023e35b808e834f13840d341afa17a10aa0d1c0190a21026604c84dd1fed067636b83070bd208e430b414f803a0e4204cc099200219d404cc14f0132060429a8ffb003e13620cac763102a20842c6414f8a2e06540a784d9003e13ac1e3887308060ffc27c84510a59053e0a784d8832f13e400c90d6832b02642e0418789f210ba04cc09920021ae41a3901c82df11cc00490fe813304f40b78187032a405420284eb023e00b40cd90f71f8e06dc7a68ea3063e065c007819d1c96148400383c7093e0f9400f894f010e3f1c80c81291492197404c419d801e006408d910109f213920cac6d90d7240620c3c16f080a13ac87b826f02ee00b408f84eb21ee066c0db81290d72136c7a88ea7063e065c12c8a1a830b175420086eb069105de043812482df00b40b786d90c5505be08e8fff1ffa1a44137817702de40120bbce9d04b21bc474e8f45023e066c094874b1f8606dc0cb8a1a82df065404384f907020e3c775415988de00d20a7c019003e38ea09ec449219d04ae29c9134824f13e408d411f8aaa037489a411d8896433a08dc01907d2200a08cc3a50d95045613f846081eb03d4194410784ce01cc11d842881f3006c2a1858f000620843ec877907e103d686c8800804711f401140ed801e3d4a070c19701cd02fe29f83250cf1028e12a81d6811f0b2c046407f8ae2134a028c2b1085100fe11d820c8047008c0c281c90047008c028803f091a053c0bb403f807e40a401f83e680a3008c0e5803f205200fc0284065850e0baa028c02303960f9a01fc06500a200fc30440658342008a028c03f00ca17bc14b803f00a2008c0d08fcc80cb084c011806501ba03d2032c3550429014601f86b7004606847f1403f8bde06bc028803f00c3050c7c8405182b217bc011805709061b5421685050a1212fc2e78545023210c407081dd0b02191a01fc279007d010608d86dd023900fe01f804104be40aa025c6b9063e3b1c7be825308e1010601f86b703dd00fe020803f009601842f7913f0cae0d541be916309ce05648378e6720563db483a8051108e1a4418f813f0e2245644d48709072501862f7913f0cae0d541be84e702b21adc726853d204e409441e813f0d220144423885310ca0f8c1f0915908c60f942fd89dc809717bc01f8041058a05bc01190bd0bde012c16e913f00c2399c8348f6d20ea3ae400b877b00d1018601190bd0bde012c89f845b02b2082c35b8e4d2046409c7a98ea9027e24bc399404b92ee08bc0258006807f010401f91630c3a05642f78061028a019418f86b720163db483a82c1076901967268ff7204e209c1944061a2c618742f7802304fa01441f183e111e2122c1fc812a80a3008c28484c50c8e1c94093826303ea0d2a01fc0230bde0b14284850501ea1b9426f826300ca0f941fa803f201641bc83a81d11ccd00fe01180f50bde137c13182c50a0a142403283f502b2049c0fa80a9009e0ebc13b803f0d6e061c7fb404182b217bc01180d709d242f416282630a0a142403283f5017e104a01fc0170d6e3932011c02300fe0caa011c03f00c201fc2f78023067201fc2f782ff00470104273803f022a01fc0518051003641e48158fe31cce0ddc0b3859f04fe0704011808e80a3028c03f803f022a010427385ef00a206d402040a3807e0374051405180360ddc02886b701d901461978051023e0ef2076c13d205102fe187912680ff00fc2a985310c4a045402085e307b600142ef82510ae2038c360820f06be084201fc10722460acc03f803f20d101fe01f86b72045018603f8061017e03b423f80f8832b021c2ef404184f201020bac3250b3d010601f8041022a408c020803f022a0d720b2c6b9213d028e17885550902458c268850908460774216404182ca01040ba862b0cee028c77a902d0a56006c0d580dd04fe1ad404c8fd8827b0ddc3cd40a389ea0c8c19585ef032a028c7c88377027a40aa051c5ef01463e7a0cac01b04fe061e0ce8ea8827b04f40d141758082097a0b3c31f0f3505960208106827b118c0c3413586421e6a083c03f020719ac35c86b72141037e35c8f1a8107)) (q (ReplayFast.packedGroup 6 0x23c13f846d08aa146c29c82690fbe1af41c340a7a0ba11b41a8854c814b0224011855880eb0ca41db8e6e809b01340c08089004601d482b8219070a094c052854c80eb008c0c08089014e089c019872300ea15cc15d8215063e12ba053d12b20ae094c82d80a5887a034c047408980460d1c05940758d8a05e429786ef0622086c1d083b105190196058803880af003472e401b8036005c712404d804601d2025d0531d5a0c94255404189d6433c43983c709f212dc228403b80223aea010c02300960084044803b094a408201dc0230096013489580d7004203140448f55002600ec81a858b206e037406d80052066010472780652062408412a8691082a433c2758439078e1a3411a840310ba088c02b8765029501060098023002e226409f87530ec61e640208775104206fc81090cf09d610e41e3841b07ca118c2fc80368113008c025804d2256035c01080c50112004c2b4408f8d6e423a044c021004602cc02584a50096013489580d7004200ec20a80dd042a008c062856905821adc1dc908c804300ec026804b2256035c04c808f004200040d5801309b23d72010c04b009a44ac047803b00420224295402180961294047804b009a44ac01d80db00423e44044c1cb102a40a4034c42120550086025804d2256026404780890076105406e821501ae008400f81cb053e000c0ca88150fb21de48288f5d20961e142db806908c609dc86e8eac804344ac04c841501ba08544a085230a660082047c04b009a44ac04c803b000a0294047803b0096013489580990112029420a80dd042a1adc83c80db01ae11a40a1801f0cbe253c88184f907ca14e426581d5014d01962f482890dae062c03240a5a2560294000801301ae1adc26c8f7a814b1294895841501ba085406d80d70d6e029400f829f032a1f2c7bd833b215102967df83bb1e5d0226025804d2256026401d80db01ae02241b180470ea642e40529029216240ac280852a814b036c1b187530eea42e489580d7082a08cc0ca859520a2395c28082e5109e411416c82190bd202dc82540898096013489580990076105406e821501ae02240a280a504321adc733907908d207a2052c14501321adc09990748113129420a80dd042a44ac06b86b7014a04cc85480891ce50296009800d1c71022600c819480af008c86784eb06e20f1c2878089099501360118057009a0604810404d809644ac0264055844e409a026c04d00ae012c01d84150132068410a90bd03023aa40c090bd0832029406c902700661c8c1fd84d51ea601fc0758539057601540bc86c504ee18bc1d340d98432409a052c92f2052008612a802108d2252c896887f102e0c7418c827704f61f0c42b82890406081c346881d05ea36943dd404d809644ac01d80570096026402680a5204e086403f8539205211a4011841f103242e472680c78032071c1e740a5807642f44978ea9205218a4234894b01ea205c2f487c30309013604c803b00ae012c85e83c5009a029421e80c7102e208486c87c310ae1d94194816d0c720dec2db85e104461c5c18a827711ce086a026cead009a3852063c12b0839029689a84a50dfe14e482581971ca9015e01180570d6e060482f4057809644ac025803b0132015c01d84150096068410a90bd0d6e06041ac90bd0d6e029401983fb014f135435b8f6d069a3ae2052c31f217a029c11180a520ea42f4011825507720e541608f6d01b23ea2052c31f00460a2436b827705b209343eb87ef095a0aec1608f6d018e0bea02bc0990d6e10540d08215014a0464733805720f10466252802d023204ce12a83b903da0b0400c8e38823342a402b8e72814f05f425d82531d8902960c081ae80af11a400681a28097012c01180f1009618ac01d841500ae037410a80db01ae046432b828b0bda198c3b5830304ea178c111839f07060b5c14780a708c606ac09986b5064a0292099d0550cfe3e7a08cc677023219f435a88211ebe3e7400981ca823341548298f61046e3e7a078d0390d6a40da052c4bb01e1015e025818107f90156814849d08d215f2025c03b082a015406e821501b6035c00283650046015c35b86b90c760c9c23c909100260b0400f84f7040a012c86187d91cea088c0a5405781b6035c01185e90d6e1ae431d83272122004c16084a680ab060412f404d803212ca01dc04d0076015c2ae8149009a015c10c803b0046015406b80dd01b6085435b9085212a3ddc7dd831f0066004c160801f040a08a4263877d1ce23b0c3ef827701490156026803b00ae052402a82150d6e0fec0198f7709aa0b04075811880ab013402b82190aae01542b9828b0bda198c0ef819d06061d440994149809a00ec2e04057809a040c01dc057007605242a983eb0d1105260a4813d07f9052609e825e818b16fc04c8ff8809b008c02680c50292001489581c903ca40bc81e90410a3a14ec009801f04aa000c27b87c30fb2080c124822304ee086c16c812083cb008c02680c52256072406e821501ae1adc84c8f7700260eea0e4c099201d052602680c5029206048114149809a03140c0835c823342f476140d1a0ca0cec7b240c5804618942a984950702015c0a4803b05fa1a2446c80db090a0cd427084cb01c614a439386c905ae0e8439e8938809b013401d8102814f13ac08c90ce807700ec3c7404b8d6e) (ReplayFast.packedGroup 6 0x1c42359103006a14e403ac2fd1d0501c683380b71ec9010e018804d018a010a02cc3790f961f6421d8223043a09dc15240438d720074021805501ae0c8c020825b056d01567b58f6f02ce125479a40438d721adc00e82c108a601042dc8fe302ce41e2020ceb71d76059c24a8e98806b11ac4004031809a01040188035044e3bfc09e80431df100d60268041006200d402a85ed1dfa145c1098ed280ab3be40268eff0087145c769801f032900d60208031009a00340218efb023a097428b80c51dfe3bf4769801f08b2433a018c1dd0062089c01a4031808201340188215006a195c00e83cb06f21d8c3ec882100aa40f403a825503ae410a01ac031008201341e586e704e600d2018c04d00620032023c46f077d01060268047008217b435c889f0bda44ac0c08f2501b6084c7714041808e003402c86b9009a13ac0c083c701b60f9420183ff00e23b8c0208ede80e3007c0f1819509f211447944059808e013435b8f190d72060408e80db010e39ec1148ee2808f0134023805588f6201402f4047808e013406280550cae0de489581188097037427a4047809a011c09e86b9009501560ee821480971294075909e808f0134006803106f21f2c01680eb008e425a018c01d09d6066c1e384b107ca152c0c38802801b00c400680550b7210aa018c03100963bd402ac1dd0019012e026804b002a0032025c00d00aa012c01880dd2046016430f817280ab01340068015006201c40628e51207a040c1c28055207501c60258031009a0034038810301ba00742aa84d309f202241e9846f2051022640890b700ad01c624a902280970134038804b001901c600684eb023e2544081405584aa1f32018c031001a013402a832b020a01b471180191d9a0e74785406d844e15ca02ac03109d600344a8832a8063003402680150061012e06e84908063003402681dd0062012c35c906a80970de43e581dd006224ec08284f9029e419c11380d0808f0cec7ba403181ba155406284d309f2016406e8125029e0aa200ac46b003a0374288400d801a0054086802d008d0056006804b009a08547e68e431dca005401880c51fad00c600e879b022a00c405240158db201b474b80151fa5012e006804d0096388402a8ef900321d5c85b8ef5013617b4895889f1e06028c77e4055801a012c0268e210032000c3ab87c3216e3bd409e811d1dfa097441c81d71df61b64781404b801a0134025836d104202c402a809d1ca2023c72d405586f21f2c1b688151c9a01c402a86f110720222038c03100e102c61b68821102a0f2c075807511ba0f94058801d00f20f4402f851d088901d689585ad207e14cc20d404b809a00340258e4d00ea02761b68815013a01c40d882270c01015602a9028813b0de43ec87cb04aa00c441c81d7011101d61b68815003a1b641e581c7018e200c23184f90765012e1bc87d9003a04f408e80eb013a031482580750095027604e887703ae395c8958e5a81634154047904080e300741e5846f0f36031c06c83768063095443b80f701261f440188070814b04e40af83ec813b094c12a8e1502be3952049c01d08de09fc04988768137065477f4089a05a160c81240758db201b4895904500ea3ab200ac3e900290036044800d013a00b4067400d81120034009804d0136029417781ff03dd0296275802d219e0f1c71b84390de5026e00680130022026c21582ef01ae0c8a04dc02d023a384a044c0a50112085427986250aa605547734089814a01340588089063e1d8c3ab90b70abe04ac04d80df0eae42dc2af8109044e1ae479484d91e1d026e42a81230956026c8958133094a086478441339e420654785412b8ec620847138e29044e07b4715824f129619f421c86d31c5d026e1f482250dfa00e404d85fc8163029402680b10256007c00c8e1d036e388a095c757216e157c19b813d021102c631285530db20bf40aa8f091d9a388c11282c10161042635c8f24814b0134084821506f21f642af801d02ce1d8c41080a5023211ac04787950872433c83b822720f504663ec855f02ca089c35c909a814b0de43ec855f003a059c08c846b22061e540f685390872093c17e90cf0da607841c280a4823344ac16f906682130134084801d00061f0c08c86b91fca00b409e8192823318942a986d905fa05547ef8f3507ae3912084c04d06f200740b380c50fb2157c35c80f181e241cc83d80f58aa60fac2b883b281e3101408e813d02ee42aa075c27302b100561128014818b17b421f40b78aca053a058c0192185029e00c8e1c814b41b437e8e62811f11ac2fb408980320422026c0230112013407840658d720192044c6b900460134032c6b72121005600a806480eb003412d87cc809b01d402680231ff101d60268023204201340118ef700ea17a41a38089227e40ca044d02f04aa44ac81a853301a501d6011804d00ea12948194075804601341a3902f20623bdc12a834f225640d202bd029204e095443b404d804616fc01183410112008c02680dd2256085418f805722561adc84780db07b23ec202bd08301ae036c2cf8f711f5a1f64009858e809b01342dc8023011e015c02180b280af023c0448023043217a489582150302015c03a80a502ce422a052c0151cda01d635b8074811f44ac02685b90046022402680a50302085482c831f014e))) (q (q (ReplayFast.packedGroup 6 0x12942758951080a00b40118657092600f41bf8001026206041e483c70e3a019442380db096e1c5c0c4803b0f1210441d186c90b8a149c04081e709960824382804308de284c545815b1659010e83f8053210100f60118039003213ac4a88405005a12244108765000204c41e3871d00ca062401d83a30102093c43b4039894a13ac4a88405005a008c0ed80690302154486783c7087212dc1f2802100860e848958131050e104438e87890b8a149c38b848f099602b405485390e0206fc09780af0436088c01e804f06c6016c02e80531caa3d6c005803880bb3e5c8238e531eb240ec00584fe80b7395c8228f5d1f36414400580ca809f076c03481810aa2433c21c84eb078e0f94010912b0262008c0168951096e010c1d087890822149c26585390e3a1c0420282870b8a123c05681bf025e086c111803d055a178c38b84a5009e1adc02d805d00a6067c84c405d833e425202dc19f2139014e44b869109922142027c37f0d6e135c7f68f831fde007c1a9403d89d625440118591094a00b4011803d033e013c2669084807b13ac01680231eaa40d4819858b1c9e40c441e803c809f067c8428e6b1ee206b47d64043878e026c208871d0d2a1c9c36482cd009d00fe33e90db03ad00f642d885307920f1c21c803c80630c2c1848372804b00040988723012a00fc117868b00620e8c0ec80a30415006e1958019800244ac00c86250aa6125418b801b01b609442ef852501c60094117822d042e010c17e81568087036c011804303d604da012c6c1041d006e00c86250db2154c1a3912b01b2008c00d822f0d8e1a2c012805306de236434480f30eda125a012c0310ee601f423280d704a1006600c822f0d8e1a2c012805d00621dcc03e84650596254402d405d81b2009400c86c7049e02f4117912b00e60174068801f1db63b7476c8edf0a66088202ec023068a007c76a402580321b1c12781bb0bc21a2c05e822f2256008c06d8517000e00942dc807300d601140248911029a0f94204810f0b8e0ba410d827702f6255438b813b09f2092401187d30fa242e40538857079a073402e86e70c6a1adc3488f26804b036c003822f00621dcc02d89511276155c04b812d004a017a06fc2590441006601180d90036145c782801901dd029e0118f048037006c0538ed681b3033c068c0230689033e06784372256034435b8eff09b23bd2068d12b1e1a136479340cf868e0cfa065c50102350326011912b210d031e14281fb00c60b9c06340a585ce0292063c5ed03f606f410f40b79dea1f2481140b58616451a058c3010e4100ee4238141007502ae06d81a680ef01dc164407d85921dcc03e82aa814b0ba408040a382c20092050c0a1042102767488fab017e3e9201fc08d007d026e120810f0076084411e80fe8133446431087230066099c1b0864f09c219a40558386812b1c8c083913e80a31874391913f00e6099c028864e81231e24361408f88d62054410850b0ffd00fe0808649007d023611f8916811306e404a400f8016003c70c40878016398a03ec5d502a5002671a80091d0900fe0318101007d01ee2f282990c2e1a94205404f809e043c03d806280eb03b47544071817e3a4a034c02300c900f61f2803c80cb12942758181219e0f1c06d808706e212dc3e2845d0e3e10ba02fc715071a063202cc5c50a4e156c2174057870a41e202ac02300c9012e02580fa809b083431883c30089012e02582d505fa01343c18576809b13bc16a86ca80830b540e7804080970b3c56740438b4a0e2c0fe404181ae13bc219403b821e083201ac32108e5006e00f801a8063060c00040218042000200ac0cb0001004e0fb8734802304f42758155057e066c1a1869508ed00362e3850e80030004008800d0c5500460008365001b0134000912b0131000600680130022000477a802d1d950006008833d0022003400980310d7200040168ed080030044006801300020134016912b09b23b3a008c00d0026013400a801108323d4c165805303fe408a008c015001a004c008804d0076047401a853b030100ee0168e80802b0034026801500760d7435b81ff011900ee006804d006200d6235800109d6433c27183c68063005400680130d6e00b47bb4015801a004c00a803100760c8c06b803480771ae401d40358d723dba018c11d0d7200b40bf401580260d1c00a82f3064500560098553002201d2006c00d002a00c477a4015801a00c419e400d801a01340188035009600548114035806a089c006803120520034018804d003a0db440a8043009a00340188fcd029e13e41bc87d908de05d42da902d0a56177a006c041009a0074018800d06ba11ac881876f00be1d8c3a985390b1213e4410877f09a6039406e8561042a128c27c84d301b6035c265851507ca1adc27080b5015e02440f881c11aa6140a020c0410bda227c01a4041806a0134018800d0c52007402a82cb00a60de43ec804104a61ae443b80f080ab00741e5805700aa010202bc5b900a625bc0d9844f0a96125c064807c80833adc09a804080ab007411586b900a900d601a804d0062409c12a83790f961f6410180570b6e088c2f6880a8087408c28980690a5500d635b803120ea0134018804306f21f6401a85ed00e2016201ac3790fb200d4038c5b90abe085201ac01d0ec620841bc87cb0676) (ReplayFast.packedGroup 6 0xd41f283e90052009c015801520de05747bc40158462005428f81f9115100d601a801100b60084001869d049e014478686b901ee015c83e4035804200444238f6d00b2012a004c04105b9000e00180210d721adc004801101a900261178011009a1ba422640038022000c004805b00e2007c35b8227012241a2004c35b044e03d2001c035008a003c00180110012016c038829f0fb2008435c86b7008e125401b9070808f06947f1403782d6155424a81bb006e049c7344035808a003c00180110012016c038829f0fb200848318035034a41ac1bf893b09f2013408d8e5e8013419402d8071003e1d4c66d804700b601c424a80691fc23c2c0da907480070114008807100b6007c3ab881b001201240fa80028093007c03b9072801310540044003803e1d5c40d80030ef20a7c42d87d9006a096421e80f908e6051c0d288010c72019c20e831b08ce158c14982810a821f9c3f44045802214da016c023016500361178007017a008c34586c700d6012402280b500c2017c07e802d08120034027406385060a1c031404da25608bc05e86c7011a1ba403e8061059201a4206804d017615ea03ac6b7003a09fc1b6846f0ea61e6c43380890cc901c6008814280970b5418940138262002400982d1075201648958227014100260088021009617b489581bb07ee002202ac1711ecd005e0438f6880130044004802100aa17b40dd80170882012c011875321721dd40388f531f22409472681c5019a0b8c05b407180220024010912b002e1ae48388011012e008402a912b0bda06ec22081f30ea61dd43b1804b01161ae431d801b1cd204443b54055a256004401180552041011e35c9076802f00440118017008e013c2a782ed0dd6143a00bc2310bda06ec008802309c201ec35f820e80130044004912b0105002600480168097012c27782d50dd20e14364831100b1005e008912b09e10026004807500420044113836b2256014404e8011003e0ddc00b86b91d7641dc0b78e68802f40b481380bf1d51002603c8075010a008432b80110046089c1b5912b00a2012c7ee80091f5e01c47d94009a0c20c940048081002e3972040c53f0efa1d6c3ab816312861eac40d829102d21a042cb81c3093611d203cc0750042008c1bf8fad0192089c1b583252102014473581d11d7901d603a8079004217b4895801b0376012c0118099098204a41ef80810022008c04a8f62813300440118fa0812b004401181c1124204fc72e40758042025400d8075012f44ac0814075803a00440ff85ed225606ec04b83bd00e9025e235801d00220c7c03a82c30666064204ac09500223f3204ac079004202542f6912b037604a40258e510102006c7ca90431eae04fc0e086e2812b008400885ed225606ec025832f00360f7429f902c8123008c82f807720f1023e008835a80eb11ac03a4005800a02c2045c005011d02060028150805f0014017407f800a01fa03cc00503a501de002851280eb00142884069800a0e02032c00505290186002878680bf0014488405d800a04da02cc005074d014e002878e80a3001485e404f800a133a023c00509a100de00284d2800f0014003403181320142009c0c70041001602e8005006200dc009802102621adc008906e8027004c010804f0bda06ec023404f80be0f94023802101ae014c085822f0d8e0164024824f078e02bc35b8395073641e4049804e80bf00840988053003e0374085804703761a2c11786c70bda0aec127831f06d21f4c3ec87d721721eb43f783d1057213e416c81170226086c0b482a104e214e43b484cb08ca1afc49f89a90bea26aa023c6b700870044733401387d2004c0104037800a037435b80111fc500c6002801105e5004e0058053072a218c021400580ba035c00280470062017c010813101ba008c0098011038d004e029813f003e1d4c3ba875b0f221d8c40a8757216e008403c8043006e088c14d820d041e093c15d824901d2039c2b583d1129e3f646d984fd09f6128404580e10025017e00280111c99011e008832e8063004429e400580421b1c12781bb0bda08bc029801f00be00c43ab90b7049209dc10d82d90022014c00f80dd000a40a47e6902b06ee0b6c09080ce8063035c00880210d8e093c0dd85ed045e04c4029810b204a01d4814803100e63bd4023902680bf0084363824f037617b4029801f01ae042c4a1824b0fa642e402f8011205601d481484250062033a02fc01107f9017602d80230022408202dc023002202ca02cc05302161a2c232840c80a7036c0088060809f006c018c68b045e00c40614043802e18b4005881e801f04c40104009801e002201ec6530c9e12e42e44039887a037a008c181007213ac01183c7219e004401084b70262211c20886c701720242008c4eb078e037400880390b9a0162008c03909d604f400890cf084e132c01082bd0262191a01cc02d0072060486780db007a0004363822f108e01da01ec4eb078e0ffc20184510302036c20280230a1e01a42d385a3093100e6139803900320d1c2758951005a008c8678439007a088c027837f008600040c0820d01b6093c07b902f1f5a42147358f7105c207040c7404fa19e10e401e822300720064000804f041a093c069403d807200f4021804f8032008c89586850351010e1a3912b0a8d00f601c8019068e)) (q (ReplayFast.packedGroup 3 0x14400a801b204e4094754902d04b201a4811892f0441006e028800d000a097c35b806920ea41bc75c803920d1005600280150d72409a00ac051001a014c0d086b91d52408c7e68259007d00360088198801709fc169400580220d6c00880210c3a01b40058131000a0fec0198723006201fc16e84c30aa600f4006802f071a0304386400d8046000c7c890212052408c00f8076800b002c0108007045e01cc01280050099002e30e9128800b0834318820f014a086c031809f0009000e35b800300a2006c02d8021000600340058071003e004400a806506b500563b1808b20d1002e35b804300b6008400180510016) (q (ReplayFast.packedGroup 2 0x3c00880030002008c8104003805a0006008800d002a023c00c846f04fe0074000800b0006006c002822f0d8e093c049839901ed0016003884701560014004803b00de0ba402a801702ae01740df856c80130014004401b8006042c03a400b88de00140119027204a0efc005863d03890056008800d000a) (ReplayFast.packedGroup 0 0x42000406280128003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33172 : (runProg 6 (evenMask 217) (s33172,get4 s33172 0) p33172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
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
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h34 h50 h57 h66 h67 h83 h85 h89 h105 h114 h122 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s33172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R Z7518 u89 89),(R u1 Z3 1)⟩,⟨Z883,Z5067,Z883,Z883⟩,⟨Z1858,Z5710,Z1858,Z1858⟩,⟨Z2660,(R Z6684 u123 123),Z2660,Z2660⟩⟩,⟨⟨(R Z298 u66 66),Z3863,Z7771,(R Z298 u66 66)⟩,⟨(R Z1173 u19 19),Z5195,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2015,Z5869,Z2015,Z2015⟩,⟨Z2833,(R Z6906 u89 89),Z2833,Z2833⟩⟩,⟨⟨(R Z506 u66 66),Z4905,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1440 96),Z5309,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,Z6112,Z2209,Z2209⟩,⟨Z3134,(R (R Z7126 u89 89) u123 123),Z3134,Z3134⟩⟩,⟨⟨Z658,Z4983,Z658,Z658⟩,⟨(R u96 Z1603 96),Z5480,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),Z6346,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3385,(R Z7297 u34 34),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3670,(R (R Z7688 u34 34) u89 89),Z141⟩,⟨(R u83 (R (R Z988 u67 67) u81 81) 83),Z5096,(R u83 (R (R Z988 u67 67) u81 81) 83),(R u83 (R (R Z988 u67 67) u81 81) 83)⟩,⟨Z1899,Z5751,Z1899,Z1899⟩,⟨(R u113 Z2718 113),(R Z6737 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z341,Z3885,(R Z7817 u123 123),Z341⟩,⟨(R u96 Z1229 96),Z5224,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),Z5962,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2869,Z6951,Z2869,Z2869⟩⟩,⟨⟨(R Z538 u9 9),Z4926,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u21 Z1484 21),Z5356,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2260 48),Z6168,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3184 u58 58),Z7163,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z692,Z5003,Z692,Z692⟩,⟨(R u96 Z1644 96),Z5534,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2431 112),(R Z6502 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3436,(R Z7353 u34 34),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z186,Z3758,(R (R Z7710 u89 89) u123 123),Z186⟩,⟨Z1030,Z5138,Z1030,Z1030⟩,⟨(R Z1950 u34 34),Z5788,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2769,(R Z6777 u123 123),Z2769,Z2769⟩⟩,⟨⟨Z379,Z4767,Z379,Z379⟩,⟨Z1315,Z5261,Z1315,Z1315⟩,⟨(R u112 Z2076 112),(R Z6024 u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 Z2991 122),Z7011,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z568,Z4942,Z568,Z568⟩,⟨(R u32 Z1523 32),Z5379,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2318 u41 41),(R Z6228 u123 123),(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7200 u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z735,Z5020,Z735,Z735⟩,⟨(R (R Z1759 u97 97) u114 114),Z5580,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2471 48),(R Z6546 u34 34),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3467,(R Z7397 u123 123),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z262,Z3821,(R Z7740 u34 34),Z262⟩,⟨Z1134,Z5167,Z1134,Z1134⟩,⟨Z1976,Z5832,Z1976,Z1976⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6842 u34 34),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z471,Z4825,Z471,Z471⟩,⟨Z1376,Z5283,Z1376,Z1376⟩,⟨(R u122 (R u105 Z2165 105) 122),(R Z6060 u89 89),(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨Z3052,(R Z7066 u123 123),Z3052,Z3052⟩⟩,⟨⟨Z634,Z4966,Z634,Z634⟩,⟨(R u96 Z1561 96),Z5427,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),(R Z6286 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,(R Z7247 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z764,Z5045,Z764,Z764⟩,⟨(R (R Z1815 u67 67) u97 97),Z5662,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2511 113),Z6600,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3530,(R Z7448 u34 34),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7527 u34 34),(R u1 Z36 1)⟩,⟨Z920,Z5071,Z920,Z920⟩,⟨Z1865,Z5720,Z1865,Z1865⟩,⟨Z2671,(R Z6696 u123 123),Z2671,Z2671⟩⟩,⟨⟨Z309,Z3873,Z7783,Z309⟩,⟨(R u83 Z1192 83),Z5199,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2020,Z5875,Z2020,Z2020⟩,⟨Z2837,Z6912,Z2837,Z2837⟩⟩,⟨⟨(R Z511 u66 66),Z4909,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1450 96),Z5319,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2226 105),(R Z6130 u34 34),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3151,(R Z7131 u34 34),Z3151,Z3151⟩⟩,⟨⟨Z665,Z4990,Z665,Z665⟩,⟨(R u96 Z1607 96),Z5488,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),(R Z6364 u34 34),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,Z7312,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z156,Z3680,(R (R Z7693 u34 34) u89 89),Z156⟩,⟨Z1015,Z5104,Z1015,Z1015⟩,⟨Z1906,Z5759,Z1906,Z1906⟩,⟨Z2734,Z6743,Z2734,Z2734⟩⟩,⟨⟨(R Z349 u67 67),Z4735,(R Z7844 u123 123),(R Z349 u67 67)⟩,⟨(R u96 Z1238 96),Z5231,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z5976,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2879,(R (R Z6982 u34 34) u89 89),Z2879,Z2879⟩⟩,⟨⟨Z544,Z4930,Z544,Z544⟩,⟨Z1502,Z5362,Z1502,Z1502⟩,⟨(R u112 Z2274 112),Z6178,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3208,Z7169,Z3208,Z3208⟩⟩,⟨⟨Z697,Z5008,Z697,Z697⟩,⟨(R u96 Z1648 96),Z5541,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),(R Z6512 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3445,(R (R Z7360 u34 34) u123 123),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3762,(R Z7722 u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5144,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1956,Z5794,Z1956,Z1956⟩,⟨Z2776,(R Z6796 u34 34),Z2776,Z2776⟩⟩,⟨⟨Z392,Z4775,Z392,Z392⟩,⟨(R Z1333 u58 58),Z5266,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u105 Z2122 105),Z6032,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),Z7039,(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z591,Z4946,Z591,Z591⟩,⟨(R u32 Z1533 32),Z5390,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u105 Z2328 105),Z6236,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7206,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z739,Z5028,Z739,Z739⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5584,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2475 112),(R (R Z6562 u34 34) u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3493,(R Z7409 u123 123),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3826,(R (R Z7746 u34 34) u123 123),(R Z272 u5 5)⟩,⟨Z1141,Z5173,Z1141,Z1141⟩,⟨Z1989,Z5836,Z1989,Z1989⟩,⟨Z2818,(R Z6847 u34 34),Z2818,Z2818⟩⟩,⟨⟨(R Z483 u9 9),Z4854,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u83 Z1403 83),Z5288,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u105 Z2169 105),Z6070,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R Z3078 u58 58),Z7081,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4970,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z5455,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),(R Z6306 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,(R Z7252 u34 34),Z3333,Z3333⟩⟩,⟨⟨Z773,Z5054,Z773,Z773⟩,⟨Z1828,Z5671,Z1828,Z1828⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6614,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3538,Z7460,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3645,(R Z7537 u123 123),(R u1 Z41 1)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5078,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1869,Z5727,Z1869,Z1869⟩,⟨(R Z2675 u114 114),(R Z6712 u123 123),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨(R Z322 u5 5),Z3877,(R Z7796 u123 123),(R Z322 u5 5)⟩,⟨(R u32 Z1203 32),Z5205,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,Z5919,Z2025,Z2025⟩,⟨Z2841,(R Z6922 u34 34),Z2841,Z2841⟩⟩,⟨⟨Z521,Z4913,Z521,Z521⟩,⟨(R u96 Z1457 96),Z5337,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,Z6140,Z2242,Z2242⟩,⟨Z3155,Z7139,Z3155,Z3155⟩⟩,⟨⟨Z669,Z4994,Z669,Z669⟩,⟨(R u32 Z1629 32),Z5502,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z6384,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3417,(R (R Z7343 u34 34) u89 89),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z160,Z3708,(R Z7699 u89 89),Z160⟩,⟨(R u83 Z1019 83),Z5111,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R Z1919 u97 97),Z5768,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2754,(R Z6753 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z354,Z4745,Z354,Z354⟩,⟨(R u96 Z1245 96),Z5248,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z5994,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2891,(R Z6991 u89 89),Z2891,Z2891⟩⟩,⟨⟨Z551,Z4934,Z551,Z551⟩,⟨(R Z1515 u89 89),Z5367,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2281 112),(R Z6196 u34 34),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3234,Z7188,Z3234,Z3234⟩⟩,⟨⟨Z706,Z5012,Z706,Z706⟩,⟨(R u96 Z1652 96),Z5558,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2456 48),(R (R Z6526 u89 89) u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3451,(R Z7368 u123 123),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3795,(R (R Z7728 u89 89) u123 123),(R u65 Z225 65)⟩,⟨(R u21 Z1098 21),Z5151,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1966,Z5810,Z1966,Z1966⟩,⟨(R Z2783 u114 114),(R Z6831 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z405,Z4802,Z405,Z405⟩,⟨(R u122 Z1351 122),Z5270,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z6040,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R u57 Z3002 57),Z7052,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z613,Z4950,Z613,Z613⟩,⟨(R u96 Z1547 96),Z5405,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,(R Z6254 u34 34),Z2335,Z2335⟩,⟨Z3317,Z7214,Z3317,Z3317⟩⟩,⟨⟨Z743,Z5032,Z743,Z743⟩,⟨(R (R Z1789 u33 33) u51 51),Z5603,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2479 112),Z6570,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3517,(R Z7436 u89 89),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z282,Z3830,(R Z7758 u34 34),Z282⟩,⟨(R Z1145 u85 85),Z5183,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1997,Z5849,Z1997,Z1997⟩,⟨Z2822,(R Z6861 u123 123),Z2822,Z2822⟩⟩,⟨⟨Z489,Z4871,Z489,Z489⟩,⟨(R u32 Z1419 32),Z5298,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u122 Z2176 122),Z6088,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3105,Z7090,Z3105,Z3105⟩⟩,⟨⟨Z648,Z4974,Z648,Z648⟩,⟨(R u32 Z1579 32),Z5463,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),Z6314,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3341,Z7257,Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5058,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1848,Z5687,Z1848,Z1848⟩,⟨Z2628,Z6626,Z2628,Z2628⟩,⟨Z3560,Z7482,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3663,Z7560,(R u1 Z92 1)⟩,⟨(R u83 Z980 83),Z5089,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5744,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2680 u114 114),Z6722,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z330,Z3881,(R Z7810 u123 123),Z330⟩,⟨(R u32 Z1216 32),Z5217,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2029,Z5954,Z2029,Z2029⟩,⟨Z2864,(R Z6936 u34 34),Z2864,Z2864⟩⟩,⟨⟨Z532,Z4922,Z532,Z532⟩,⟨(R u21 Z1474 21),Z5346,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2249 48),Z6156,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3179 u58 58),(R Z7150 u123 123),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z677,Z4999,Z677,Z677⟩,⟨(R u32 Z1636 32),Z5508,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),Z6400,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3427,(R Z7348 u89 89),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z164,Z3719,(R Z7704 u89 89),Z164⟩,⟨(R u83 Z1025 83),Z5127,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1924,Z5784,Z1924,Z1924⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6762 u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z365,Z4757,Z365,Z365⟩,⟨(R (R Z1275 u9 9) u17 17),Z5257,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2070 112),Z6012,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R (R Z6999 u34 34) u123 123),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨(R Z560 u67 67),Z4938,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1519,Z5374,Z1519,Z1519⟩,⟨Z2295,Z6216,Z2295,Z2295⟩,⟨(R Z3260 u123 123),Z7194,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z720,Z5016,Z720,Z720⟩,⟨(R u96 Z1656 96),Z5564,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2463 48),(R Z6532 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3456,Z7373,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3813,(R Z7735 u34 34),(R u65 Z238 65)⟩,⟨(R u21 Z1105 21),Z5161,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1972,Z5815,Z1972,Z1972⟩,⟨Z2795,(R (R Z6837 u89 89) u123 123),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z443 65),Z4812,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1360,Z5275,Z1360,Z1360⟩,⟨(R (R Z2159 u41 41) u58 58),Z6046,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨Z3009,Z7060,Z3009,Z3009⟩⟩,⟨⟨Z618,Z4957,Z618,Z618⟩,⟨(R u96 Z1557 96),Z5417,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2341,Z6270,Z2341,Z2341⟩,⟨Z3322,(R Z7242 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z747,Z5036,Z747,Z747⟩,⟨Z1799,Z5624,Z1799,Z1799⟩,⟨(R u112 Z2483 112),Z6588,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3524,(R (R Z7442 u89 89) u123 123),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z293,Z3858,(R (R Z7764 u34 34) u123 123),Z293⟩,⟨(R u21 Z1151 21),Z5189,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2007,Z5862,Z2007,Z2007⟩,⟨Z2829,Z6896,Z2829,Z2829⟩⟩,⟨⟨Z497,Z4900,Z497,Z497⟩,⟨(R u32 Z1426 32),Z5305,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z6102,Z2189,Z2189⟩,⟨Z3115,(R Z7120 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z653,Z4978,Z653,Z653⟩,⟨(R u96 Z1599 96),Z5473,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),Z6332,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3372,(R Z7281 u123 123),Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5063,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1853,Z5702,Z1853,Z1853⟩,⟨Z2648,(R Z6668 u123 123),Z2648,Z2648⟩,⟨Z3579,(R Z7513 u89 89),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3615,(R (R Z7520 u89 89) u123 123),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z906 u17 17) u50 50),Z5068,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1859,Z5711,Z1859,Z1859⟩,⟨Z2662,Z6686,Z2662,Z2662⟩⟩,⟨⟨(R Z299 u66 66),Z3864,Z7772,(R Z299 u66 66)⟩,⟨(R u83 Z1180 83),Z5196,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2016,Z5870,Z2016,Z2016⟩,⟨Z2834,(R Z6907 u34 34),Z2834,Z2834⟩⟩,⟨⟨(R Z507 u66 66),Z4906,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1444 96),Z5310,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2212 u41 41),Z6114,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3139,(R Z7127 u89 89),Z3139,Z3139⟩⟩,⟨⟨Z659,Z4985,Z659,Z659⟩,⟨(R u96 Z1604 96),Z5484,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),Z6348,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3388,(R Z7305 u123 123),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z152,Z3672,(R (R Z7689 u34 34) u89 89),Z152⟩,⟨Z989,Z5097,Z989,Z989⟩,⟨Z1900,Z5752,Z1900,Z1900⟩,⟨(R u113 Z2719 113),(R Z6738 u34 34),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z342,Z3886,Z7836,Z342⟩,⟨(R u96 Z1232 96),Z5225,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2041 48),Z5964,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2870,Z6954,Z2870,Z2870⟩⟩,⟨⟨Z539,Z4927,Z539,Z539⟩,⟨Z1485,Z5357,Z1485,Z1485⟩,⟨(R u48 Z2261 48),Z6174,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u122 Z3189 122),(R Z7165 u123 123),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z693,Z5004,Z693,Z693⟩,⟨(R u96 Z1645 96),Z5537,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),(R Z6504 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3437,(R Z7354 u34 34),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z187,Z3759,(R Z7711 u89 89),Z187⟩,⟨Z1031,Z5139,Z1031,Z1031⟩,⟨Z1951,Z5791,Z1951,Z1951⟩,⟨Z2770,(R Z6782 u89 89),Z2770,Z2770⟩⟩,⟨⟨Z380,Z4769,Z380,Z380⟩,⟨Z1328,Z5263,Z1328,Z1328⟩,⟨(R u105 Z2110 105),Z6026,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z7014 u123 123),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z569,Z4943,Z569,Z569⟩,⟨(R u32 Z1530 32),Z5380,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2319,Z6230,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7201,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z736,Z5021,Z736,Z736⟩,⟨(R (R Z1760 u66 66) u97 97),Z5581,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2472 112),(R Z6548 u34 34),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3488,(R Z7400 u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z263,Z3823,(R Z7742 u34 34),Z263⟩,⟨Z1138,Z5168,Z1138,Z1138⟩,⟨Z1977,Z5833,Z1977,Z1977⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6843 u34 34),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z472,Z4841,Z472,Z472⟩,⟨Z1379,Z5284,Z1379,Z1379⟩,⟨(R u105 Z2166 105),(R Z6062 u34 34),(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨(R Z3073 u58 58),Z7067,(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4967,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1572,Z5429,Z1572,Z1572⟩,⟨(R u48 Z2351 48),(R Z6288 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,(R Z7248 u34 34),Z3327,Z3327⟩⟩,⟨⟨Z766,Z5046,Z766,Z766⟩,⟨(R (R Z1817 u67 67) u97 97),Z5665,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z6606,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,⟨Z3531,(R (R Z7451 u34 34) u123 123),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3619,(R (R Z7529 u34 34) u123 123),(R u1 Z37 1)⟩,⟨(R (R Z930 u66 66) u81 81),Z5072,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1866,Z5721,Z1866,Z1866⟩,⟨Z2672,Z6698,Z2672,Z2672⟩⟩,⟨⟨Z310,Z3874,Z7787,Z310⟩,⟨(R u83 Z1193 83),Z5200,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2021,Z5879,Z2021,Z2021⟩,⟨Z2838,Z6913,Z2838,Z2838⟩⟩,⟨⟨Z512,Z4910,Z512,Z512⟩,⟨(R u96 Z1451 96),Z5327,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2228 105),Z6134,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R Z3152 u121 121),(R Z7132 u34 34),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z666,Z4991,Z666,Z666⟩,⟨(R u96 Z1608 96),Z5497,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),Z6368,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,Z7314,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z157,Z3684,(R (R (R Z7695 u34 34) u89 89) u123 123),Z157⟩,⟨(R u83 Z1016 83),Z5107,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1907,Z5760,Z1907,Z1907⟩,⟨Z2748,Z6744,Z2748,Z2748⟩⟩,⟨⟨(R Z351 u67 67),Z4736,Z7845,(R Z351 u67 67)⟩,⟨(R u96 Z1241 96),Z5236,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),(R Z5986 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2887,(R Z6987 u89 89),Z2887,Z2887⟩⟩,⟨⟨Z545,Z4931,Z545,Z545⟩,⟨Z1508,Z5363,Z1508,Z1508⟩,⟨(R u112 Z2275 112),Z6180,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3222,(R Z7172 u123 123),Z3222,Z3222⟩⟩,⟨⟨Z702,Z5009,Z702,Z702⟩,⟨(R u96 Z1649 96),Z5543,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),(R Z6514 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3446,(R Z7361 u34 34),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3763,(R Z7723 u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5145,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1957,Z5804,Z1957,Z1957⟩,⟨Z2780,Z6801,Z2780,Z2780⟩⟩,⟨⟨Z401,Z4778,Z401,Z401⟩,⟨Z1347,Z5267,Z1347,Z1347⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6034,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z7042 u89 89),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z593,Z4947,Z593,Z593⟩,⟨(R u32 Z1534 32),Z5394,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u105 Z2332 105),Z6238,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7207,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z740,Z5029,Z740,Z740⟩,⟨Z1765,Z5585,Z1765,Z1765⟩,⟨(R u112 Z2476 112),(R (R Z6564 u34 34) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3495,Z7410,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z276,Z3827,(R Z7747 u34 34),Z276⟩,⟨(R Z1142 u85 85),Z5178,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1990,Z5837,Z1990,Z1990⟩,⟨Z2819,Z6848,Z2819,Z2819⟩⟩,⟨⟨(R Z484 u9 9),Z4860,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R (R Z1409 u89 89) u123 123),Z5291,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z6072,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨(R u122 Z3092 122),(R Z7084 u89 89),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z645,Z4971,Z645,Z645⟩,⟨(R u32 Z1576 32),Z5456,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),(R Z6308 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,(R Z7253 u34 34),Z3335,Z3335⟩⟩,⟨⟨Z774,Z5055,Z774,Z774⟩,⟨Z1845,Z5679,Z1845,Z1845⟩,⟨(R u113 Z2613 113),Z6616,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3542,(R Z7466 u123 123),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3649,(R Z7544 u123 123),(R u1 Z43 1)⟩,⟨(R u83 Z967 83),Z5080,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1870,Z5731,Z1870,Z1870⟩,⟨(R Z2676 u114 114),Z6714,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R Z323 u5 5),Z3878,Z7804,(R Z323 u5 5)⟩,⟨(R u32 Z1209 32),Z5211,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2026,Z5934,Z2026,Z2026⟩,⟨Z2852,Z6923,Z2852,Z2852⟩⟩,⟨⟨Z522,Z4915,Z522,Z522⟩,⟨(R u96 Z1458 96),Z5342,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),Z6146,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3156 u121 121),(R Z7143 u123 123),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z670,Z4995,Z670,Z670⟩,⟨(R u32 Z1632 32),Z5503,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),Z6388,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3422,(R Z7344 u89 89),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z161,Z3710,(R Z7700 u89 89),Z161⟩,⟨(R u83 Z1021 83),Z5114,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R Z1920 u97 97),Z5771,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6754 u34 34),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z357,Z4746,Z357,Z357⟩,⟨(R u96 Z1247 96),Z5250,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z5996,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2892,(R Z6992 u34 34),Z2892,Z2892⟩⟩,⟨⟨Z554,Z4935,Z554,Z554⟩,⟨(R Z1516 u85 85),Z5368,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2285 112),Z6198,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3235,(R Z7191 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z714,Z5013,Z714,Z714⟩,⟨(R u96 Z1653 96),Z5561,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2458 48),(R (R Z6527 u89 89) u123 123),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3452,Z7369,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3799,(R Z7729 u89 89),(R u65 Z227 65)⟩,⟨(R u21 Z1101 21),Z5152,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1968,Z5811,Z1968,Z1968⟩,⟨(R Z2785 u114 114),(R Z6833 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u65 Z434 65),Z4804,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u122 Z1352 122),Z5271,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z6042,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R u57 Z3003 57),(R Z7057 u89 89),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z614,Z4951,Z614,Z614⟩,⟨(R u96 Z1548 96),Z5406,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u105 Z2338 105),(R Z6255 u34 34),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3319,(R (R Z7238 u34 34) u89 89),Z3319,Z3319⟩⟩,⟨⟨Z744,Z5033,Z744,Z744⟩,⟨(R (R Z1791 u33 33) u51 51),Z5610,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6572,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3519,(R Z7438 u89 89),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z283,Z3831,(R Z7759 u34 34),Z283⟩,⟨(R Z1146 u85 85),Z5184,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1999,Z5857,Z1999,Z1999⟩,⟨Z2823,(R Z6876 u123 123),Z2823,Z2823⟩⟩,⟨⟨Z491,Z4875,Z491,Z491⟩,⟨(R u32 Z1420 32),Z5301,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u122 Z2179 122),(R Z6094 u123 123),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u57 Z3106 57),Z7094,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z650,Z4975,Z650,Z650⟩,⟨(R u32 Z1580 32),Z5470,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),Z6318,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3351,(R Z7263 u123 123),Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5059,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1850,Z5692,Z1850,Z1850⟩,⟨Z2645,Z6628,Z2645,Z2645⟩,⟨Z3564,(R Z7484 u123 123),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3665,(R Z7562 u123 123),(R u1 Z99 1)⟩,⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z5091,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5745,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2708 113),Z6731,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z334,Z3882,Z7811,Z334⟩,⟨(R u32 Z1218 32),Z5218,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),Z5956,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2865,Z6945,Z2865,Z2865⟩⟩,⟨⟨(R Z533 u9 9),Z4923,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u21 Z1477 21),Z5347,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2254 48),(R Z6162 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3180 u58 58),Z7151,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z678,Z5000,Z678,Z678⟩,⟨(R u32 Z1638 32),Z5524,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2428 112),(R (R Z6494 u34 34) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3432,(R Z7349 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z165,Z3733,(R Z7706 u89 89),Z165⟩,⟨Z1027,Z5132,Z1027,Z1027⟩,⟨Z1927,Z5785,Z1927,Z1927⟩,⟨Z2763,Z6765,Z2763,Z2763⟩⟩,⟨⟨Z366,Z4760,Z366,Z366⟩,⟨Z1307,Z5258,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z6014,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z2984 122),(R Z7000 u34 34),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R Z564 u67 67),Z4939,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1520 32),Z5375,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2304,Z6218,Z2304,Z2304⟩,⟨Z3261,Z7196,Z3261,Z3261⟩⟩,⟨⟨Z721,Z5017,Z721,Z721⟩,⟨(R u96 Z1657 96),Z5565,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2466 48),(R Z6534 u34 34),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3460,(R Z7375 u123 123),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3816,(R Z7736 u34 34),(R Z244 u85 85)⟩,⟨Z1114,Z5163,Z1114,Z1114⟩,⟨Z1973,Z5816,Z1973,Z1973⟩,⟨Z2796,(R Z6838 u89 89),Z2796,Z2796⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4816,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨Z1363,Z5280,Z1363,Z1363⟩,⟨(R (R (R Z2161 u34 34) u41 41) u58 58),Z6047,(R (R (R Z2161 u34 34) u41 41) u58 58),(R (R (R Z2161 u34 34) u41 41) u58 58)⟩,⟨(R u57 Z3011 57),Z7062,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z621,Z4958,Z621,Z621⟩,⟨(R u96 Z1558 96),Z5420,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨Z3323,(R Z7243 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z748,Z5042,Z748,Z748⟩,⟨Z1808,Z5649,Z1808,Z1808⟩,⟨(R u112 Z2484 112),(R Z6594 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3525,(R Z7443 u89 89),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3859,(R Z7765 u34 34),(R Z294 u66 66)⟩,⟨(R u21 Z1152 21),Z5192,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2009,Z5864,Z2009,Z2009⟩,⟨Z2830,Z6900,Z2830,Z2830⟩⟩,⟨⟨Z498,Z4901,Z498,Z498⟩,⟨(R u32 Z1430 32),Z5306,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2198,Z6106,Z2198,Z2198⟩,⟨(R u57 Z3118 57),(R Z7122 u89 89),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z654,Z4979,Z654,Z654⟩,⟨(R u96 Z1600 96),Z5476,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),Z6336,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3375,(R Z7288 u123 123),Z3375,Z3375⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5064,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1854,Z5704,Z1854,Z1854⟩,⟨(R (R Z2649 u50 50) u51 51),Z6670,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3589,(R Z7514 u89 89),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7521 u89 89),(R u65 Z28 65)⟩,⟨(R (R Z907 u17 17) u50 50),Z5069,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1860,Z5712,Z1860,Z1860⟩,⟨Z2663,Z6688,Z2663,Z2663⟩⟩,⟨⟨Z300,Z3866,(R Z7774 u123 123),Z300⟩,⟨(R u83 Z1181 83),Z5197,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2018,Z5871,Z2018,Z2018⟩,⟨Z2835,Z6908,Z2835,Z2835⟩⟩,⟨⟨(R Z509 u66 66),Z4907,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1445 96),Z5312,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2217 105),Z6116,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3141,(R Z7128 u34 34),Z3141,Z3141⟩⟩,⟨⟨Z663,Z4986,Z663,Z663⟩,⟨(R u96 Z1605 96),Z5486,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2390 112),(R Z6358 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3392,(R Z7309 u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z153,Z3675,(R (R Z7691 u34 34) u89 89),Z153⟩,⟨Z1005,Z5100,Z1005,Z1005⟩,⟨Z1901,Z5757,Z1901,Z1901⟩,⟨(R u113 Z2724 113),Z6739,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z347 u67 67),Z4733,Z7839,(R Z347 u67 67)⟩,⟨(R u96 Z1235 96),Z5227,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),Z5966,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2872,(R Z6957 u123 123),Z2872,Z2872⟩⟩,⟨⟨Z541,Z4928,Z541,Z541⟩,⟨(R u21 Z1486 21),Z5358,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2269 112),Z6175,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u122 Z3190 122),Z7166,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z694,Z5006,Z694,Z694⟩,⟨(R u96 Z1646 96),Z5538,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2433 112),(R Z6509 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3439,(R Z7357 u34 34),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3760,(R Z7719 u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨Z1041,Z5141,Z1041,Z1041⟩,⟨Z1954,Z5792,Z1954,Z1954⟩,⟨Z2774,(R Z6783 u34 34),Z2774,Z2774⟩⟩,⟨⟨Z382,Z4773,Z382,Z382⟩,⟨(R Z1329 u58 58),Z5264,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u105 Z2113 105),Z6028,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z7029 u123 123),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z588,Z4944,Z588,Z588⟩,⟨(R u32 Z1531 32),Z5381,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 Z2326 105),Z6232,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7204 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z737,Z5024,Z737,Z737⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5582,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2473 112),(R Z6552 u34 34),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3489,(R Z7401 u34 34),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z267,Z3824,(R Z7743 u34 34),Z267⟩,⟨Z1139,Z5171,Z1139,Z1139⟩,⟨Z1981,Z5834,Z1981,Z1981⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6844 u34 34),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z475,Z4843,Z475,Z475⟩,⟨(R Z1385 u19 19),Z5286,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R u105 Z2167 105),(R Z6064 u34 34),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R Z3075 u58 58),(R Z7071 u89 89),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4968,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z5430,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),Z6294,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,(R Z7249 u34 34),Z3328,Z3328⟩⟩,⟨⟨Z771,Z5051,Z771,Z771⟩,⟨Z1818,Z5666,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z6608,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3533,(R Z7452 u34 34),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7530 u34 34),(R u1 Z38 1)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5074,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1867,Z5723,Z1867,Z1867⟩,⟨Z2673,Z6700,Z2673,Z2673⟩⟩,⟨⟨Z320,Z3875,(R Z7789 u123 123),Z320⟩,⟨(R Z1198 u85 85),Z5201,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2022,Z5883,Z2022,Z2022⟩,⟨Z2839,(R Z6915 u123 123),Z2839,Z2839⟩⟩,⟨⟨Z518,Z4911,Z518,Z518⟩,⟨(R u96 Z1452 96),Z5328,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2230 105),Z6136,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R Z3153 u121 121),(R (R Z7135 u34 34) u123 123),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z667,Z4992,Z667,Z667⟩,⟨Z1624,Z5499,Z1624,Z1624⟩,⟨(R u48 Z2404 48),Z6370,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,Z7315,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z158,Z3688,(R (R Z7696 u34 34) u89 89),Z158⟩,⟨(R u83 Z1017 83),Z5109,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1912,Z5762,Z1912,Z1912⟩,⟨Z2749,(R Z6746 u123 123),Z2749,Z2749⟩⟩,⟨⟨(R Z352 u67 67),Z4742,(R Z7851 u123 123),(R Z352 u67 67)⟩,⟨(R u96 Z1242 96),Z5237,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),(R Z5990 u34 34),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2888,(R Z6988 u89 89),Z2888,Z2888⟩⟩,⟨⟨Z548,Z4932,Z548,Z548⟩,⟨(R (R Z1513 u85 85) u89 89),Z5365,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R Z6190 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3228,(R Z7178 u34 34),Z3228,Z3228⟩⟩,⟨⟨Z703,Z5010,Z703,Z703⟩,⟨(R u96 Z1650 96),Z5551,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2437 112),(R Z6516 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3447,Z7362,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3764,(R (R Z7725 u89 89) u123 123),(R Z192 u67 67)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5146,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1959,Z5807,Z1959,Z1959⟩,⟨(R Z2781 u114 114),(R (R Z6829 u34 34) u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z403,Z4779,Z403,Z403⟩,⟨(R u122 Z1348 122),Z5268,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6035,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z7043 u34 34),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z599,Z4948,Z599,Z599⟩,⟨(R u32 Z1535 32),Z5397,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2333 105),(R Z6250 u89 89),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7210,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z741,Z5030,Z741,Z741⟩,⟨(R (R Z1786 u33 33) u51 51),Z5586,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R Z6566 u34 34),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3510,(R (R Z7434 u34 34) u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z277,Z3828,(R Z7754 u34 34),Z277⟩,⟨(R Z1143 u85 85),Z5181,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1993,Z5841,Z1993,Z1993⟩,⟨Z2820,Z6851,Z2820,Z2820⟩⟩,⟨⟨Z486,Z4863,Z486,Z486⟩,⟨Z1413,Z5292,Z1413,Z1413⟩,⟨(R u105 Z2171 105),Z6080,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R u122 Z3094 122),(R Z7085 u34 34),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z646,Z4972,Z646,Z646⟩,⟨(R u32 Z1577 32),Z5459,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),(R Z6310 u34 34),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,(R (R Z7255 u34 34) u123 123),Z3337,Z3337⟩⟩,⟨⟨Z775,Z5056,Z775,Z775⟩,⟨Z1846,Z5681,Z1846,Z1846⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z6622 u123 123),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3543,(R Z7477 u123 123),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3651,Z7552,(R u1 Z89 1)⟩,⟨(R u83 Z969 83),Z5082,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨(R Z2677 u114 114),(R Z6720 u89 89),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R Z326 u5 5),Z3879,(R Z7806 u123 123),(R Z326 u5 5)⟩,⟨(R u32 Z1212 32),Z5212,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2027,(R Z5946 u123 123),Z2027,Z2027⟩,⟨Z2853,Z6932,Z2853,Z2853⟩⟩,⟨⟨Z530,Z4916,Z530,Z530⟩,⟨Z1466,Z5344,Z1466,Z1466⟩,⟨(R u48 Z2247 48),Z6152,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3157 u121 121),Z7146,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z671,Z4996,Z671,Z671⟩,⟨(R u32 Z1633 32),Z5505,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),(R Z6396 u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3424,(R Z7345 u89 89),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z162,Z3713,(R Z7701 u89 89),Z162⟩,⟨(R u83 Z1022 83),Z5116,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R Z1922 u97 97),Z5777,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6755,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z359,Z4751,Z359,Z359⟩,⟨Z1255,Z5252,Z1255,Z1255⟩,⟨(R u112 Z2065 112),Z5998,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z6993 u34 34),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z557,Z4936,Z557,Z557⟩,⟨(R (R Z1517 u85 85) u89 89),Z5372,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),Z6202,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3236,(R Z7192 u34 34),Z3236,Z3236⟩⟩,⟨⟨Z715,Z5014,Z715,Z715⟩,⟨(R u96 Z1654 96),Z5562,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2461 48),(R (R Z6528 u89 89) u123 123),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3454,Z7371,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3800,(R (R Z7732 u89 89) u123 123),(R u65 Z231 65)⟩,⟨(R u21 Z1102 21),Z5154,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1969,Z5813,Z1969,Z1969⟩,⟨(R Z2786 u114 114),(R Z6834 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u65 Z437 65),Z4805,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u122 Z1353 122),Z5272,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2136,Z6043,Z2136,Z2136⟩,⟨Z3005,(R Z7058 u34 34),Z3005,Z3005⟩⟩,⟨⟨Z616,Z4952,Z616,Z616⟩,⟨(R u96 Z1549 96),Z5414,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u105 Z2339 105),(R Z6256 u34 34),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3320,(R Z7239 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z745,Z5034,Z745,Z745⟩,⟨Z1796,Z5611,Z1796,Z1796⟩,⟨(R u112 Z2481 112),Z6584,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3521,(R Z7439 u89 89),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z287,Z3832,(R (R Z7761 u34 34) u123 123),Z287⟩,⟨Z1147,Z5185,Z1147,Z1147⟩,⟨Z2002,Z5859,Z2002,Z2002⟩,⟨Z2827,(R Z6883 u123 123),Z2827,Z2827⟩⟩,⟨⟨Z492,Z4879,Z492,Z492⟩,⟨(R u32 Z1424 32),Z5303,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2180,(R Z6096 u123 123),Z2180,Z2180⟩,⟨Z3108,(R (R Z7118 u34 34) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z651,Z4976,Z651,Z651⟩,⟨(R u32 Z1581 32),Z5471,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),Z6320,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3352,Z7268,Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5060,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1851,Z5697,Z1851,Z1851⟩,⟨Z2646,Z6656,Z2646,Z2646⟩,⟨Z3566,(R Z7488 u123 123),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3666,Z7563,(R u1 Z101 1)⟩,⟨(R u83 (R (R Z985 u67 67) u81 81) 83),Z5093,(R u83 (R (R Z985 u67 67) u81 81) 83),(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5746,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2712 113),Z6732,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z336,Z3883,(R Z7813 u123 123),Z336⟩,⟨(R u32 Z1219 32),Z5220,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),Z5958,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2866,(R Z6948 u89 89),Z2866,Z2866⟩⟩,⟨⟨(R Z534 u9 9),Z4924,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u21 Z1480 21),Z5353,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2255 48),(R Z6164 u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3181 u58 58),Z7159,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z679,Z5001,Z679,Z679⟩,⟨(R u32 Z1642 32),Z5531,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2429 112),(R Z6498 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3433,(R (R Z7351 u89 89) u123 123),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z184,Z3735,(R Z7707 u89 89),Z184⟩,⟨Z1028,Z5133,Z1028,Z1028⟩,⟨Z1934,Z5786,Z1934,Z1934⟩,⟨Z2764,(R Z6768 u89 89),Z2764,Z2764⟩⟩,⟨⟨Z377,Z4761,Z377,Z377⟩,⟨Z1309,Z5259,Z1309,Z1309⟩,⟨(R u112 Z2073 112),Z6016,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z2985 122),Z7001,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z565,Z4940,Z565,Z565⟩,⟨(R u32 Z1521 32),Z5376,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2305,Z6220,Z2305,Z2305⟩,⟨(R Z3262 u123 123),Z7197,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z723,Z5018,Z723,Z723⟩,⟨(R u96 Z1658 96),Z5566,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2467 48),(R Z6536 u34 34),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3462,Z7387,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z247,Z3817,(R Z7737 u34 34),Z247⟩,⟨Z1121,Z5164,Z1121,Z1121⟩,⟨Z1974,Z5817,Z1974,Z1974⟩,⟨Z2797,(R Z6839 u34 34),Z2797,Z2797⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4818,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨Z1370,Z5281,Z1370,Z1370⟩,⟨(R (R Z2162 u34 34) u58 58),Z6048,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R u57 Z3015 57),Z7063,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z622,Z4960,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5422,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2348,Z6276,Z2348,Z2348⟩,⟨Z3324,(R Z7244 u89 89),Z3324,Z3324⟩⟩,⟨⟨Z749,Z5043,Z749,Z749⟩,⟨(R (R Z1813 u67 67) u97 97),Z5652,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2485 112),(R Z6596 u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3527,(R Z7444 u34 34),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3860,(R (R Z7768 u34 34) u123 123),(R Z295 u66 66)⟩,⟨(R u21 Z1162 21),Z5193,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2010,Z5865,Z2010,Z2010⟩,⟨Z2831,Z6902,Z2831,Z2831⟩⟩,⟨⟨Z501,Z4903,Z501,Z501⟩,⟨(R u32 Z1431 32),Z5307,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2207,Z6108,Z2207,Z2207⟩,⟨Z3121,(R Z7123 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z656,Z4981,Z656,Z656⟩,⟨(R u96 Z1601 96),Z5477,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),(R Z6342 u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,(R Z7292 u123 123),Z3378,Z3378⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5065,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1856,Z5706,Z1856,Z1856⟩,⟨(R (R Z2651 u50 50) u51 51),Z6672,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3595,(R Z7516 u89 89),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3617,(R Z7523 u34 34),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R (R Z908 u17 17) u50 50),Z5070,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1863,Z5714,Z1863,Z1863⟩,⟨Z2664,(R Z6694 u123 123),Z2664,Z2664⟩⟩,⟨⟨Z308,Z3868,Z7775,Z308⟩,⟨(R u83 Z1191 83),Z5198,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2019,Z5872,Z2019,Z2019⟩,⟨Z2836,Z6909,Z2836,Z2836⟩⟩,⟨⟨(R Z510 u66 66),Z4908,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1446 96),Z5317,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2219 105),(R Z6126 u89 89),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3147,(R Z7129 u34 34),Z3147,Z3147⟩⟩,⟨⟨Z664,Z4988,Z664,Z664⟩,⟨(R u96 Z1606 96),Z5487,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,(R Z6362 u34 34),Z2401,Z2401⟩,⟨Z3393,(R Z7310 u34 34),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z154,Z3677,(R (R Z7692 u34 34) u89 89),Z154⟩,⟨(R Z1014 u19 19),Z5101,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1905,Z5758,Z1905,Z1905⟩,⟨(R Z2731 u85 85),Z6740,(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨(R Z348 u67 67),Z4734,(R Z7842 u123 123),(R Z348 u67 67)⟩,⟨(R u96 Z1236 96),Z5230,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),Z5974,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2878,Z6958,Z2878,Z2878⟩⟩,⟨⟨Z542,Z4929,Z542,Z542⟩,⟨Z1489,Z5360,Z1489,Z1489⟩,⟨(R u112 Z2273 112),Z6176,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u122 Z3191 122),(R Z7168 u123 123),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z695,Z5007,Z695,Z695⟩,⟨(R u96 Z1647 96),Z5540,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2434 112),(R Z6510 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3443,(R Z7358 u34 34),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3761,(R (R Z7721 u89 89) u123 123),(R (R Z189 u66 66) u67 67)⟩,⟨(R u21 Z1044 21),Z5143,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1955,Z5793,Z1955,Z1955⟩,⟨Z2775,(R Z6795 u89 89),Z2775,Z2775⟩⟩,⟨⟨Z386,Z4774,Z386,Z386⟩,⟨(R Z1332 u58 58),Z5265,(R Z1332 u58 58),(R Z1332 u58 58)⟩,⟨(R u105 Z2116 105),Z6030,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7036 u123 123),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z590,Z4945,Z590,Z590⟩,⟨(R u32 Z1532 32),Z5389,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u105 Z2327 105),Z6234,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7205 u34 34),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z738,Z5026,Z738,Z738⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5583,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2474 112),(R Z6556 u34 34),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3491,Z7406,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3825,(R Z7744 u34 34),(R Z270 u5 5)⟩,⟨Z1140,Z5172,Z1140,Z1140⟩,⟨Z1988,Z5835,Z1988,Z1988⟩,⟨Z2817,(R (R Z6846 u34 34) u123 123),Z2817,Z2817⟩⟩,⟨⟨(R Z480 u9 9),Z4848,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u83 Z1394 83),Z5287,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z6068,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨Z3077,(R Z7072 u34 34),Z3077,Z3077⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4969,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z5453,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),Z6296,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,(R Z7251 u34 34),Z3331,Z3331⟩⟩,⟨⟨Z772,Z5053,Z772,Z772⟩,⟨Z1824,Z5667,Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6612,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3536,(R Z7459 u123 123),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3644,Z7531,(R u1 Z40 1)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5077,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1868,Z5724,Z1868,Z1868⟩,⟨Z2674,(R Z6710 u123 123),Z2674,Z2674⟩⟩,⟨⟨(R Z321 u5 5),Z3876,(R Z7792 u123 123),(R Z321 u5 5)⟩,⟨Z1201,Z5203,Z1201,Z1201⟩,⟨Z2024,Z5887,Z2024,Z2024⟩,⟨Z2840,Z6916,Z2840,Z2840⟩⟩,⟨⟨Z519,Z4912,Z519,Z519⟩,⟨(R u96 Z1456 96),Z5330,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2240 u123 123),Z6138,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3154 u121 121),(R Z7136 u34 34),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z668,Z4993,Z668,Z668⟩,⟨(R u32 Z1628 32),Z5501,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),Z6372,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,Z7319,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z159,Z3707,(R Z7697 u89 89),Z159⟩,⟨(R u83 Z1018 83),Z5110,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R Z1918 u97 97),Z5764,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2750,Z6747,Z2750,Z2750⟩⟩,⟨⟨Z353,Z4743,Z353,Z353⟩,⟨(R u96 Z1244 96),Z5242,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),(R Z5992 u34 34),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2890,(R (R Z6990 u89 89) u123 123),Z2890,Z2890⟩⟩,⟨⟨Z550,Z4933,Z550,Z550⟩,⟨(R (R Z1514 u85 85) u89 89),Z5366,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R Z6192 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3232,(R Z7186 u123 123),Z3232,Z3232⟩⟩,⟨⟨Z704,Z5011,Z704,Z704⟩,⟨(R u96 Z1651 96),Z5555,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2453,(R Z6520 u89 89),Z2453,Z2453⟩,⟨Z3449,Z7365,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3794,(R Z7726 u89 89),(R u65 Z221 65)⟩,⟨Z1095,Z5147,Z1095,Z1095⟩,⟨Z1960,Z5809,Z1960,Z1960⟩,⟨(R Z2782 u114 114),(R Z6830 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z404,Z4799,Z404,Z404⟩,⟨Z1350,Z5269,Z1350,Z1350⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z6036,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R u57 Z3000 57),Z7049,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z612,Z4949,Z612,Z612⟩,⟨(R u96 Z1546 96),Z5403,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u105 Z2334 105),(R Z6252 u89 89),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7213 u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z742,Z5031,Z742,Z742⟩,⟨(R (R Z1788 u33 33) u51 51),Z5597,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R Z6568 u34 34),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3512,(R Z7435 u89 89),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z281,Z3829,(R (R Z7757 u34 34) u123 123),Z281⟩,⟨(R Z1144 u85 85),Z5182,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1996,Z5842,Z1996,Z1996⟩,⟨Z2821,(R Z6854 u123 123),Z2821,Z2821⟩⟩,⟨⟨Z488,Z4865,Z488,Z488⟩,⟨(R u32 Z1414 32),Z5293,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u122 (R u105 Z2172 105) 122),Z6084,(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,⟨(R Z3103 u123 123),Z7089,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z647,Z4973,Z647,Z647⟩,⟨(R u32 Z1578 32),Z5462,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),(R Z6312 u34 34),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,(R Z7256 u34 34),Z3339,Z3339⟩⟩,⟨⟨Z777,Z5057,Z777,Z777⟩,⟨Z1847,Z5686,Z1847,Z1847⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z6624 u123 123),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3559,(R Z7481 u123 123),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3661,Z7556,(R u1 Z90 1)⟩,⟨(R u83 Z971 83),Z5083,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1873,Z5743,Z1873,Z1873⟩,⟨(R Z2678 u114 114),(R Z6721 u34 34),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z329,Z3880,Z7808,Z329⟩,⟨(R u32 Z1215 32),Z5213,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2028,Z5951,Z2028,Z2028⟩,⟨Z2862,(R Z6935 u89 89),Z2862,Z2862⟩⟩,⟨⟨Z531,Z4921,Z531,Z531⟩,⟨Z1472,Z5345,Z1472,Z1472⟩,⟨(R u48 Z2248 48),Z6154,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,Z7147,Z3158,Z3158⟩⟩,⟨⟨Z676,Z4997,Z676,Z676⟩,⟨(R u32 Z1635 32),Z5506,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2410 48),Z6398,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3425,(R Z7347 u89 89),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z163,Z3715,(R (R Z7703 u89 89) u123 123),Z163⟩,⟨(R u83 Z1023 83),Z5122,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R Z1923 u97 97),Z5783,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6756,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z360,Z4754,Z360,Z360⟩,⟨(R u57 Z1261 57),Z5253,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u112 Z2067 112),Z6008,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z6997 u34 34),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨(R Z559 u67 67),Z4937,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5373,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2287 112),Z6212,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3252,Z7193,Z3252,Z3252⟩⟩,⟨⟨Z719,Z5015,Z719,Z719⟩,⟨(R u96 Z1655 96),Z5563,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2462 48),(R Z6530 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3455,Z7372,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3810,(R Z7733 u34 34),(R u65 Z233 65)⟩,⟨(R u21 Z1103 21),Z5160,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1971,Z5814,Z1971,Z1971⟩,⟨Z2787,(R Z6835 u89 89),Z2787,Z2787⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z4808,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨(R Z1354 u89 89),Z5274,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R (R Z2158 u34 34) u41 41),Z6044,(R (R Z2158 u34 34) u41 41),(R (R Z2158 u34 34) u41 41)⟩,⟨Z3006,Z7059,Z3006,Z3006⟩⟩,⟨⟨Z617,Z4956,Z617,Z617⟩,⟨(R u96 Z1556 96),Z5416,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u105 Z2340 105),Z6258,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3321,(R Z7240 u89 89),Z3321,Z3321⟩⟩,⟨⟨Z746,Z5035,Z746,Z746⟩,⟨Z1797,Z5612,Z1797,Z1797⟩,⟨(R u112 Z2482 112),Z6586,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3522,(R Z7440 u89 89),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z289,Z3854,(R Z7762 u34 34),Z289⟩,⟨Z1148,Z5186,Z1148,Z1148⟩,⟨Z2004,Z5860,Z2004,Z2004⟩,⟨Z2828,Z6887,Z2828,Z2828⟩⟩,⟨⟨Z495,Z4892,Z495,Z495⟩,⟨(R u32 Z1425 32),Z5304,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2182 122),Z6100,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3109,(R Z7119 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z652,Z4977,Z652,Z652⟩,⟨(R u32 Z1582 32),Z5472,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),Z6328,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3359,(R Z7270 u123 123),Z3359,Z3359⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5062,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1852,Z5701,Z1852,Z1852⟩,⟨Z2647,Z6658,Z2647,Z2647⟩,⟨Z3572,(R (R Z7512 u34 34) u89 89),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3668,(R Z7566 u123 123),(R u1 Z103 1)⟩,⟨(R u83 (R (R Z986 u67 67) u81 81) 83),Z5095,(R u83 (R (R Z986 u67 67) u81 81) 83),(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5749,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),Z6734,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,Z3884,Z7814,Z340⟩,⟨(R u32 Z1221 32),Z5221,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),Z5960,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2867,(R Z6949 u34 34),Z2867,Z2867⟩⟩,⟨⟨(R Z536 u9 9),Z4925,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u21 Z1483 21),Z5355,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2259 48),Z6166,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3182,Z7162,Z3182,Z3182⟩⟩,⟨⟨Z680,Z5002,Z680,Z680⟩,⟨(R u96 Z1643 96),Z5533,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2430 112),(R Z6500 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3434,(R Z7352 u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z185,Z3756,(R Z7708 u89 89),Z185⟩,⟨Z1029,Z5137,Z1029,Z1029⟩,⟨(R Z1946 u34 34),Z5787,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2768,(R Z6769 u34 34),Z2768,Z2768⟩⟩,⟨⟨Z378,Z4763,Z378,Z378⟩,⟨Z1312,Z5260,Z1312,Z1312⟩,⟨(R u112 Z2074 112),(R Z6022 u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z2988 122),(R Z7007 u123 123),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z567,Z4941,Z567,Z567⟩,⟨(R u32 Z1522 32),Z5377,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,(R Z6226 u123 123),Z2315,Z2315⟩,⟨Z3264,Z7198,Z3264,Z3264⟩⟩,⟨⟨Z724,Z5019,Z724,Z724⟩,⟨Z1749,Z5577,Z1749,Z1749⟩,⟨(R u48 Z2468 48),(R Z6538 u34 34),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3465,(R Z7390 u123 123),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z261,Z3820,(R (R Z7739 u34 34) u123 123),Z261⟩,⟨Z1133,Z5166,Z1133,Z1133⟩,⟨Z1975,Z5831,Z1975,Z1975⟩,⟨Z2807,(R Z6840 u34 34),Z2807,Z2807⟩⟩,⟨⟨Z459,Z4822,Z459,Z459⟩,⟨Z1372,Z5282,Z1372,Z1372⟩,⟨(R u105 Z2164 105),(R Z6058 u89 89),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3018,Z7064,Z3018,Z3018⟩⟩,⟨⟨Z628,Z4961,Z628,Z628⟩,⟨(R u96 Z1560 96),Z5423,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),Z6280,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3325,(R (R Z7246 u89 89) u123 123),Z3325,Z3325⟩⟩,⟨⟨Z761,Z5044,Z761,Z761⟩,⟨(R (R Z1814 u67 67) u97 97),Z5658,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2487 112),Z6598,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3528,(R Z7447 u34 34),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3861,Z7770,(R Z296 u66 66)⟩,⟨(R u21 Z1164 21),Z5194,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2014,Z5868,Z2014,Z2014⟩,⟨Z2832,Z6903,Z2832,Z2832⟩⟩,⟨⟨Z504,Z4904,Z504,Z504⟩,⟨(R u32 Z1432 32),Z5308,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2208,Z6110,Z2208,Z2208⟩,⟨Z3133,(R Z7124 u89 89),Z3133,Z3133⟩⟩,⟨⟨Z657,Z4982,Z657,Z657⟩,⟨(R u96 Z1602 96),Z5478,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),(R Z6344 u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3384,(R Z7296 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5066,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1857,Z5707,Z1857,Z1857⟩,⟨Z2659,Z6676,Z2659,Z2659⟩,⟨Z3613,(R Z7517 u89 89),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33172 ok33172)
