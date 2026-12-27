import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s21631 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 6420223629252828135454) (lf 548875) (lf 548875)) (node (lf 1071961176664227982) (lf 630578717978099720) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804653068487) (lf 7785480242) (lf 135804653068487) (lf 135804653068487)) (lf 3244315)) (node (node (lf 25840603766799) (lf 7822230229749414133804) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622809) (lf 135249326424076) (lf 16711622809) (lf 16711622809)) (lf 14967070879) (lf 3162451)) (node (node (lf 17044376608779) (lf 8855365006862502707272) (lf 17044376608779) (lf 17044376608779)) (node (lf 1515681) (lf 11140382740) (lf 1515681) (lf 1515681)) (lf 140203907735727) (lf 3539327)) (node (node (lf 160531650773029) (lf 88520752775190) (lf 160531650773029) (lf 160531650773029)) (node (lf 1071978770998018190) (lf 91262820859940) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16980598973) (lf 7379508360984463310872))) (node (node (node (lf 110510650499205) (lf 7896017198347805163550) (lf 110510650499205) (lf 110510650499205)) (node (lf 32439284441139) (lf 91268592222216) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564384921) (lf 137447141703748) (lf 14564384921) (lf 14564384921)) (lf 3260709)) (node (node (lf 1187857) (lf 9150666020136072118318) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 9224047654872394416142) (lf 1548349) (lf 1548349)) (lf 1827033) (lf 3195235)) (node (node (lf 120409073868947) (lf 10805583892) (lf 120409073868947) (lf 120409073868947)) (node (lf 1468220762757849154) (lf 115456506216468) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 66528305913909) (lf 1117024657037197379)) (node (node (lf 57727112241161) (lf 17247830052) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948497) (lf 108858631045156) (lf 16174948497) (lf 16174948497)) (lf 1056893) (lf 7600770212876601507868))) (node (node (node (lf 122891) (lf 7600959365160463040542) (lf 122891) (lf 122891)) (node (lf 12617973941) (lf 78074720927756) (lf 12617973941) (lf 12617973941)) (node (lf 138003407855771) (lf 137453047332946) (lf 138003407855771) (lf 138003407855771)) (lf 3277107)) (node (node (lf 46731190542357) (lf 8043735278220454035508) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341791) (lf 8781541969884674048014) (lf 4228341791) (lf 4228341791)) (lf 66528037642313) (lf 3506545)) (node (node (lf 103914386186381) (lf 88520082227212) (lf 103914386186381) (lf 103914386186381)) (node (lf 119310502125705) (lf 82470351814678) (lf 119310502125705) (lf 119310502125705)) (lf 136905775308983) (lf 6420241635954756255760)) (node (node (lf 7181017099) (lf 1318980) (lf 7181017099) (lf 7181017099)) (node (lf 48933972369477) (lf 91266444836902) (lf 48933972369477) (lf 48933972369477)) (lf 3318163) (lf 6862972507520915324956))) (node (node (node (lf 112710479093899) (lf 7896017203845363302440) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968320663) (lf 91268860657676) (lf 135801968320663) (lf 135801968320663)) (lf 16980353243) (lf 3227973)) (node (node (lf 963857191877664914) (lf 8043681238323460374586) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 17114325151) (lf 10066509844) (lf 17114325151) (lf 17114325151)) (lf 2072781) (lf 3195259)) (node (node (lf 105014032031887) (lf 91270269943828) (lf 105014032031887) (lf 105014032031887)) (node (lf 1695823) (lf 1071939182069088278) (lf 1695823) (lf 1695823)) (lf 68727731871803) (lf 7600977371862391160848)) (node (node (lf 12684992653) (lf 2105448) (lf 12684992653) (lf 12684992653)) (node (lf 65426781003847) (lf 135251071254566) (lf 65426781003847) (lf 65426781003847)) (lf 3440913) (lf 7822257242551085383708)))) (node (node (node (node (lf 1204363) (lf 8043537107742221467678) (lf 1204363) (lf 1204363)) (node (lf 3288670225) (lf 639585920856735752) (lf 3288670225) (lf 3288670225)) (node (lf 8191327264458147414166) (lf 137447141703730) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3391773)) (node (node (lf 43433863667727) (lf 7822230230848925761582) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228341787) (lf 78068681179150) (lf 4228341787) (lf 4228341787)) (lf 17114587343) (lf 3342675)) (node (node (lf 32437673615371) (lf 9372081006510169096264) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105505) (lf 409620) (lf 2105505) (lf 2105505)) (lf 139654084812974) (lf 711654507528044572)) (node (node (lf 30239724216359) (lf 1157560354231730198) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465169) (lf 91266444738596) (lf 5436465169) (lf 5436465169)) (lf 115457138711704186634616894) (lf 9150395792063801491480))) (node (node (node (lf 92919001391241) (lf 8043600158137004769310) (lf 92919001391241) (lf 92919001391241)) (node (lf 168229171806259) (lf 891787497708224520) (lf 168229171806259) (lf 168229171806259)) (node (lf 16711885001) (lf 13288505414) (lf 16711885001) (lf 16711885001)) (lf 3211559)) (node (node (lf 79724190736521) (lf 7379535397975390371892) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074925) (lf 693632414920163342) (lf 4094074925) (lf 4094074925)) (lf 1810649) (lf 3342691)) (node (node (lf 8043618172539944263818) (lf 88519813136392) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14362935495) (lf 84672461881366) (lf 14362935495) (lf 14362935495)) (lf 1675407238955171892) (lf 6420169578360718196752)) (node (node (lf 101716168335497) (lf 91270270189606) (lf 101716168335497) (lf 101716168335497)) (node (lf 1522266157712302146) (lf 14093533220) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 2105597) (lf 9150296715071022415900))) (node (node (node (lf 10403045515) (lf 8043699237328807100446) (lf 10403045515) (lf 10403045515)) (node (lf 65424633258023) (lf 945832893064839180) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 16778215528) (lf 1810525) (lf 1810525)) (lf 3359031)) (node (node (lf 1243039680132481045) (lf 9371900851529957670964) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228243487) (lf 115458251046926) (lf 4228243487) (lf 4228243487)) (lf 1621361844068098120) (lf 3309941)) (node (node (lf 1302559) (lf 1157516373229092878) (lf 1302559) (lf 1302559)) (node (lf 118760746303624) (lf 10066886678) (lf 118760746303624) (lf 118760746303624)) (lf 136356019486902) (lf 7527055287578597376016)) (node (node (lf 7181131787) (lf 17247830084) (lf 7181131787) (lf 7181131787)) (node (lf 46734814781461) (lf 11140628518) (lf 46734814781461) (lf 46734814781461)) (lf 3482023) (lf 8043564128240474112028))) (node (node (node (lf 112709673787525) (lf 9150422822457658785832) (lf 112709673787525) (lf 112709673787525)) (node (lf 1515577) (lf 9395650572) (lf 1515577) (lf 1515577)) (lf 14832803997) (lf 3162439)) (node (node (lf 1253401) (lf 8043708259921224646714) (lf 1253401) (lf 1253401)) (node (lf 499761) (lf 82471156891668) (lf 499761) (lf 499761)) (lf 138554572898476) (lf 3342715)) (node (node (lf 8191210140627843104910) (lf 17247387668) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12322920488879407095822) (lf 747682205102555162) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 140204713140411) (lf 7379400274593406222360)) (node (node (lf 7449468967) (lf 16509747233) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748167) (lf 557106) (lf 119311441748167) (lf 119311441748167)) (lf 3178773) (lf 9297996768450533867548)))) (node (node (node (node (lf 1122313) (lf 6862972508620426952734) (lf 1122313) (lf 1122313)) (node (lf 11879702697) (lf 9126969352) (lf 11879702697) (lf 11879702697)) (node (lf 5973401673) (lf 1126008766681628740) (lf 5973401673) (lf 5973401673)) (lf 3359007)) (node (node (lf 96217938927759) (lf 7600959373956556062766) (lf 96217938927759) (lf 96217938927759)) (node (lf 67623924949019) (lf 5682272792713718054926) (lf 67623924949019) (lf 67623924949019)) (lf 778329) (lf 3375457)) (node (node (lf 10404224882845128286218) (lf 9372081013107238862932) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 680003) (lf 108859436351508) (lf 680003) (lf 680003)) (lf 62129856913457) (lf 1116985074618228776)) (node (node (lf 100617059377319) (lf 10805788698) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965201) (lf 409636) (lf 7583965201) (lf 7583965201)) (lf 140204578824383) (lf 8043735262827291246616))) (node (node (node (lf 900803498022609028) (lf 7822257243650597011486) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64324987412501) (lf 891787500795248648) (lf 64324987412501) (lf 64324987412501)) (node (lf 52232909905947) (lf 108859436630086) (lf 52232909905947) (lf 52232909905947)) (lf 3195179)) (node (node (lf 7674638256168252850316) (lf 8043618184630142189620) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107757) (lf 91268994875406) (lf 8389107757) (lf 8389107757)) (lf 1777873) (lf 3309929)) (node (node (lf 15944730714125) (lf 10805641224) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259987013) (lf 10066624534) (lf 57729259987013) (lf 57729259987013)) (lf 66528440148023) (lf 7822122127965194256400)) (node (node (lf 101166412513416) (lf 1318962) (lf 101166412513416) (lf 101166412513416)) (node (lf 120410819158163) (lf 16509747236) (lf 120410819158163) (lf 120410819158163)) (lf 3187075) (lf 6862945485923151052828))) (node (node (node (lf 42333143932939) (lf 9150566932148176764958) (lf 42333143932939) (lf 42333143932939)) (node (lf 93694038668630720082395158) (lf 7305586270103599759372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241869853) (lf 16509747316) (lf 6241869853) (lf 6241869853)) (lf 3408193)) (node (node (lf 47830836387863) (lf 9371909858729212428340) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325103) (lf 135249460641806) (lf 12819325103) (lf 12819325103)) (lf 909419) (lf 3252619)) (node (node (lf 34636696870927) (lf 9529729038) (lf 34636696870927) (lf 34636696870927)) (node (lf 44535388872717) (lf 891795196571336726) (lf 44535388872717) (lf 44535388872717)) (lf 113643749955258445145505848) (lf 8043618164838932889616)) (node (node (lf 1342130966965370890) (lf 13288611910) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 120960776315090) (lf 108862791794726) (lf 120960776315090) (lf 120960776315090)) (lf 3211529) (lf 7896017197248293535772))) (node (node (node (lf 6346382602072256233604) (lf 7822320299542938452008) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3825541145) (lf 7748524300655548481548) (lf 3825541145) (lf 3825541145)) (lf 6376087583) (lf 3342663)) (node (node (lf 84628054252200188107210760) (lf 8855419042361449857082) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564849) (lf 945840589646282772) (lf 1564849) (lf 1564849)) (lf 69826572574767) (lf 3441021)) (node (node (lf 270365) (lf 115459526115348) (lf 270365) (lf 270365)) (node (lf 131406606491847) (lf 10335174682) (lf 131406606491847) (lf 131406606491847)) (lf 139654890217658) (lf 7379409281792660979736)) (node (node (lf 131403519221927) (lf 16778215457) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311441649815) (lf 108859436351538) (lf 119311441649815) (lf 119311441649815)) (lf 3162391) (lf 8043699236229295472668)))) (node (node (node (node (lf 1188989886728896521) (lf 6862999530218191224862) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686289) (lf 74771354386440) (lf 11879686289) (lf 11879686289)) (node (lf 8120901657) (lf 950340) (lf 8120901657) (lf 8120901657)) (lf 3490079)) (node (node (lf 927828394321764490) (lf 7822347324439237607470) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 104466222637210) (lf 82472901722126) (lf 104466222637210) (lf 104466222637210)) (lf 1056857) (lf 3490145)) (node (node (lf 120407060603027) (lf 9372063014101892137072) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 15972810772) (lf 1630279) (lf 1630279)) (lf 16175194289) (lf 1116992771199623222)) (node (node (lf 1384489) (lf 10805084196) (lf 1384489) (lf 1384489)) (node (lf 14027448465) (lf 7785185316) (lf 14027448465) (lf 14027448465)) (lf 9445881521099733975230) (lf 6715326497336932417564))) (node (node (node (lf 1006739467) (lf 9150422816960100646942) (lf 1006739467) (lf 1006739467)) (node (lf 12617973941) (lf 9127755784) (lf 12617973941) (lf 12617973941)) (node (lf 138003542139091) (lf 14093713490) (lf 138003542139091) (lf 138003542139091)) (lf 3326251)) (node (node (lf 14161207443) (lf 7822338320538517733428) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 1107963581577969678) (lf 12684992669) (lf 12684992669)) (lf 1712289) (lf 3285391)) (node (node (lf 51129237069837) (lf 88519813791752) (lf 51129237069837) (lf 51129237069837)) (node (lf 57729259986953) (lf 747680004871340054) (lf 57729259986953) (lf 57729259986953)) (lf 1684412239320891446) (lf 7379409277394614468624)) (node (node (lf 3154485259) (lf 141303753916466) (lf 3154485259) (lf 3154485259)) (node (lf 117661972979858) (lf 1126035154961088548) (lf 117661972979858) (lf 117661972979858)) (lf 3252619) (lf 7379472334386467536924))) (node (node (node (lf 42334217805837) (lf 8855220874082240544808) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669463) (lf 9224047653772882788364) (lf 135802102669463) (lf 135802102669463)) (lf 6241755165) (lf 3522881)) (node (node (lf 1252047979033067543) (lf 9297996782744185028662) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819292319) (lf 1107963581578412046) (lf 12819292319) (lf 12819292319)) (lf 1974445) (lf 3424633)) (node (node (lf 86441664369572614550798358) (lf 88520752545812) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12249052440094493409292) (lf 130851950936086) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 2056315) (lf 7896107262643771342864)) (node (node (lf 3020201997) (lf 17248698450) (lf 3020201997) (lf 3020201997)) (node (lf 14765719765) (lf 115459861659686) (lf 14765719765) (lf 14765719765)) (lf 3211535) (lf 8043600157037493141532))) (node (node (node (lf 7527046286980775231620) (lf 9298140890235679752232) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711622839) (lf 115458116829196) (lf 16711622839) (lf 16711622839)) (lf 8523603999) (lf 3359055)) (node (node (lf 972865490711134344) (lf 9298239979323086733370) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1548465) (lf 294932) (lf 1548465) (lf 1548465)) (lf 13503584177088541573166) (lf 3359103)) (node (node (lf 1319069) (lf 17247928340) (lf 1319069) (lf 1319069)) (node (lf 1071978771065200838) (lf 115459056353306) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 2072701) (lf 7379454317788934766616)) (node (node (lf 855780697969049742) (lf 141301337882706) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609976631447) (lf 15972810802) (lf 122609976631447) (lf 122609976631447)) (lf 3408153) (lf 8855419025868775440412))))) (node (node (node (node (node (lf 17314627594) (lf 6641584558137745408030) (lf 17314627594) (lf 17314627594)) (node (lf 3288719377) (lf 5534662808028219293704) (lf 3288719377) (lf 3288719377)) (node (lf 135804653068439) (lf 135247849914418) (lf 135804653068439) (lf 135804653068439)) (lf 3277083)) (node (node (lf 43432789811215) (lf 8043618180232095678508) (lf 43432789811215) (lf 43432789811215)) (node (lf 9150418326558640242840) (lf 137448349712396) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14967038159) (lf 3195219)) (node (node (lf 32437673631771) (lf 9150512912042392404040) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105529) (lf 945847186716147732) (lf 2105529) (lf 2105529)) (lf 132507191861423) (lf 900799095143686160)) (node (node (lf 160532187643941) (lf 141297310908438) (lf 160532187643941) (lf 160532187643941)) (node (lf 1712209) (lf 91264028819492) (lf 1712209) (lf 1712209)) (lf 1153060609606779068) (lf 7600869289869380583448))) (node (node (node (lf 92919001325701) (lf 8043591150937750011934) (lf 92919001325701) (lf 92919001325701)) (node (lf 1378133375436881971) (lf 74771354501128) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14564368585) (lf 115462009143366) (lf 14564368585) (lf 14564368585)) (lf 3309861)) (node (node (lf 82209907429036952849072140) (lf 7822239241346715402292) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124077) (lf 693632411296284686) (lf 4094124077) (lf 4094124077)) (lf 1827025) (lf 3228003)) (node (node (lf 6862900449933387776138) (lf 1319041) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 118211393167559) (lf 7785480212) (lf 118211393167559) (lf 118211393167559)) (lf 68727329169461) (lf 1144050653250650179)) (node (node (lf 26940786647049) (lf 10805477412) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 108859436351524) (lf 1728595) (lf 1728595)) (lf 1056889) (lf 7895918118056491204636))) (node (node (node (lf 221195) (lf 8043681222930297585694) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 747674506507747340) (lf 1499191) (lf 1499191)) (node (lf 1126021967399051474) (lf 15972810856) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3309875)) (node (node (lf 46732801155093) (lf 8855392017465150701620) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341883) (lf 891790799330131982) (lf 8523341883) (lf 8523341883)) (lf 66528037642281) (lf 3539313)) (node (node (lf 121506572230797) (lf 88520215658510) (lf 121506572230797) (lf 121506572230797)) (node (lf 118761216090310) (lf 1071939182068645910) (lf 118761216090310) (lf 118761216090310)) (lf 140204310192311) (lf 7379472327789397770256)) (node (node (lf 3959808011) (lf 1056836) (lf 3959808011) (lf 3959808011)) (node (lf 51132995625029) (lf 91267250143270) (lf 51132995625029) (lf 51132995625029)) (lf 3326211) (lf 7379481341585722294300))) (node (node (node (lf 112711552835723) (lf 7379535391378320605224) (lf 112711552835723) (lf 112711552835723)) (node (lf 855785096552431766) (lf 7748380185467472363532) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832853149) (lf 3260741)) (node (node (lf 963870386017198226) (lf 8855337977568157040698) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516157) (lf 945838390622994452) (lf 516157) (lf 516157)) (lf 2072749) (lf 3219847)) (node (node (lf 7010483411371519295630) (lf 141298384551956) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 61028197523471) (lf 9076870023447705403414) (lf 61028197523471) (lf 61028197523471)) (lf 69827243630651) (lf 5829873772398985314328)) (node (node (lf 103365905588364) (lf 17248927854) (lf 103365905588364) (lf 103365905588364)) (node (lf 47834326425623) (lf 137450094542886) (lf 47834326425623) (lf 47834326425623)) (lf 3457297) (lf 8043618171436002656284)))) (node (node (node (node (lf 9799024772) (lf 6862963501421172195358) (lf 9799024772) (lf 9799024772)) (node (lf 7583703081) (lf 9076437670186895654920) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002144061571222) (lf 13288128580) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440925)) (node (node (lf 9961448981879765196810) (lf 9150395804158429397038) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 67624193450011) (lf 9529622542) (lf 67624193450011) (lf 67624193450011)) (lf 14966972575) (lf 3359067)) (node (node (lf 50029859659787) (lf 9298140911126400680014) (lf 50029859659787) (lf 50029859659787)) (node (lf 9445588753034933305504) (lf 137447141163028) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 131957436039342) (lf 837755297094647836)) (node (node (lf 161631296618535) (lf 88521021095962) (lf 161631296618535) (lf 161631296618535)) (node (lf 5436448841) (lf 1107976775717404708) (lf 5436448841) (lf 5436448841)) (lf 115457138711704186097745982) (lf 7379535382582227583000))) (node (node (node (lf 110512261177481) (lf 7379535385880762466334) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538661834789) (lf 9127362568) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564270233) (lf 135253218738246) (lf 14564270233) (lf 14564270233)) (lf 3260711)) (node (node (lf 97316511015049) (lf 7600896326860307644468) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094074909) (lf 693632415725469710) (lf 4094074909) (lf 4094074909)) (lf 1810641) (lf 3178857)) (node (node (lf 8043618171440365453450) (lf 747686057956655112) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14362984647) (lf 747680004066017302) (lf 14362984647) (lf 14362984647)) (lf 2023543) (lf 6862891436130552741904)) (node (node (lf 828759099802173576) (lf 1157560355305472038) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1522266157846519874) (lf 852004) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 2105593) (lf 9297870667660967264284))) (node (node (node (lf 84671925944459) (lf 8043708244528061857822) (lf 84671925944459) (lf 84671925944459)) (node (lf 65424633258007) (lf 1107962482066096140) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241869909) (lf 15972860014) (lf 6241869909) (lf 6241869909)) (lf 3522871)) (node (node (lf 1243039680132513813) (lf 8043744285419708792884) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8523341871) (lf 9530310670) (lf 8523341871) (lf 8523341871)) (lf 1621357445551554600) (lf 3342709)) (node (node (lf 17044242358287) (lf 88520215904270) (lf 17044242358287) (lf 17044242358287)) (node (lf 972891882211819656) (lf 82471157268502) (lf 972891882211819656) (lf 972891882211819656)) (lf 139654554370230) (lf 7822230214356251344912)) (node (node (lf 1342104577880981514) (lf 137449758998596) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 64327135158293) (lf 91266444984358) (lf 64327135158293) (lf 64327135158293)) (lf 3514795) (lf 6862999529118679597084))) (node (node (node (lf 95118293082253) (lf 9297996775047603634216) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655861) (lf 1107962482066341900) (lf 3825655861) (lf 3825655861)) (lf 6376087639) (lf 3211591)) (node (node (lf 13745439023113) (lf 9298086856935755857978) (lf 13745439023113) (lf 13745439023113)) (node (lf 96718788214909369626001440) (lf 84664811470868) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1957999) (lf 3375485)) (node (node (lf 8191210140627843072142) (lf 10805084180) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 100949364644900102929432590) (lf 91269800181786) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139105067032763) (lf 8043483061248158040088)) (node (node (lf 7449468943) (lf 16510099574) (lf 7449468943) (lf 7449468943)) (node (lf 135804250415315) (lf 135247849619506) (lf 135804250415315) (lf 135804250415315)) (lf 3277077) (lf 9371783744745506291740)))) (node (node (node (node (lf 22541666230281) (lf 7379481342685233922078) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702673) (lf 675614713312362504) (lf 11879702673) (lf 11879702673)) (node (lf 5973401625) (lf 14093533252) (lf 5973401625) (lf 5973401625)) (lf 3408159)) (node (node (lf 113810124955787) (lf 8855337970971087274030) (lf 113810124955787) (lf 113810124955787)) (node (lf 8254873627) (lf 675618012786769934) (lf 8254873627) (lf 8254873627)) (lf 778321) (lf 3408225)) (node (node (lf 10404369013426366930954) (lf 9298239996915272777818) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1459208065542299714) (lf 1126008766681628692) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 13577380161132323012656) (lf 1116988373153112110)) (node (node (lf 11678318759) (lf 17248239642) (lf 11678318759) (lf 11678318759)) (node (lf 14027448525) (lf 6979731492) (lf 14027448525) (lf 14027448525)) (lf 140204310388959) (lf 9372080980121890029592))) (node (node (node (lf 900812294115631236) (lf 7896044219945569435678) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64324987297813) (lf 9224263824355973709832) (lf 64324987297813) (lf 64324987297813)) (node (lf 67626072694811) (lf 1107994367903989830) (lf 67626072694811) (lf 67626072694811)) (lf 3244331)) (node (node (lf 7674638256168252850312) (lf 9150422829054728552500) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107741) (lf 891790796242960398) (lf 8389107741) (lf 8389107741)) (lf 2105561) (lf 3342697)) (node (node (lf 33537051025429) (lf 17248092168) (lf 33537051025429) (lf 33537051025429)) (node (lf 40136939708425) (lf 1071939182068531222) (lf 40136939708425) (lf 40136939708425)) (lf 69826975031351) (lf 8043483056850111528976)) (node (node (lf 828759099802173576) (lf 1056818) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 120410953375891) (lf 16778215460) (lf 120410953375891) (lf 120410953375891)) (lf 3195139) (lf 7379454319987958022172))) (node (node (node (lf 24740957921293) (lf 9298140884738121613342) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407757334) (lf 82472767504396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369941) (lf 16778215540) (lf 8389369941) (lf 8389369941)) (lf 3440961)) (node (node (lf 47832447000599) (lf 9372026952319524274228) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325087) (lf 137448483930126) (lf 12819325087) (lf 12819325087)) (lf 1007723) (lf 3277175)) (node (node (lf 52228882915343) (lf 10805690382) (lf 52228882915343) (lf 52228882915343)) (node (lf 51132458639373) (lf 891795197376643094) (lf 51132458639373) (lf 51132458639373)) (lf 140754200477912) (lf 7527172381168909221904)) (node (node (lf 1417261) (lf 17248600134) (lf 1417261) (lf 1417261)) (node (lf 120960776315090) (lf 891803992664358950) (lf 120960776315090) (lf 120960776315090)) (lf 3293449) (lf 8043591149838238384156))) (node (node (node (lf 7526974222789667537028) (lf 9150485872852442087464) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120639513) (lf 891789699013197836) (lf 8120639513) (lf 8120639513)) (lf 8523604055) (lf 3391821)) (node (node (lf 84628054252200188107194376) (lf 9150566947541339553850) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564833) (lf 84669374873620) (lf 1564833) (lf 1564833)) (lf 62129856700463) (lf 3473789)) (node (node (lf 270361) (lf 10805379092) (lf 270361) (lf 270361)) (node (lf 122609439662223) (lf 10335322138) (lf 122609439662223) (lf 122609439662223)) (lf 1144052860663316666) (lf 7822131139562495524888)) (node (node (lf 105015105872015) (lf 16778535034) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804250415255) (lf 1126008766681628722) (lf 135804250415255) (lf 135804250415255)) (lf 3211543) (lf 8043708243428550230044)))) (node (node (node (node (lf 1188989886728962057) (lf 7379508364282998194206) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879653521) (lf 9127100424) (lf 11879653521) (lf 11879653521)) (node (lf 14564384981) (lf 16509747268) (lf 14564384981) (lf 14564384981)) (lf 3178789)) (node (node (lf 927837190414786698) (lf 8855392014166615818286) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 137451705696443) (lf 675618016410648590) (lf 137451705696443) (lf 137451705696443)) (lf 1056849) (lf 3514795)) (node (node (lf 120407060603019) (lf 9372081028500401651824) (lf 120407060603019) (lf 120407060603019)) (node (lf 47834058006599) (lf 950292) (lf 47834058006599) (lf 47834058006599)) (lf 1153054011731607728) (lf 1117002666804314179)) (node (node (lf 31338833174565) (lf 1318948) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027432137) (lf 137447141310500) (lf 14027432137) (lf 14027432137)) (lf 9445881521099197104318) (lf 6862900449926877265948))) (node (node (node (lf 1812045835) (lf 9297996769550045495326) (lf 1812045835) (lf 1812045835)) (node (lf 12617973941) (lf 135249057988616) (lf 12617973941) (lf 12617973941)) (node (lf 121510733439131) (lf 130855977467986) (lf 121510733439131) (lf 121510733439131)) (lf 3457325)) (node (node (lf 14161240211) (lf 7822347327737772490804) (lf 14161240211) (lf 14161240211)) (node (lf 16980091037) (lf 9530015758) (lf 16980091037) (lf 16980091037)) (lf 9445732885817342951584) (lf 3342703)) (node (node (lf 85837127537679366701088780) (lf 1107974028146950152) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729796874309) (lf 91269531746326) (lf 57729796874309) (lf 57729796874309)) (lf 1684415537855774774) (lf 7526983229984559317008)) (node (node (lf 7181033517) (lf 137449758998578) (lf 7181033517) (lf 7181033517)) (node (lf 119860996235410) (lf 91264028917798) (lf 119860996235410) (lf 119860996235410)) (lf 3260675) (lf 7822194192156302082076))) (node (node (node (lf 9887797112474236461066) (lf 9150368779262130241576) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 105015642742935) (lf 7305604284502109274124) (lf 105015642742935) (lf 105015642742935)) (lf 8389369885) (lf 3547567)) (node (node (lf 1252047979033116695) (lf 9298140897932261146678) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325175) (lf 693636807732150292) (lf 17114325175) (lf 17114325175)) (lf 16980517069) (lf 3449251)) (node (node (lf 86441664369572614550798350) (lf 88521021014036) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14027432077) (lf 10067279894) (lf 14027432077) (lf 14027432077)) (lf 69827377979483) (lf 8043681215233716191248)) (node (node (lf 4094009357) (lf 852001) (lf 4094009357) (lf 4094009357)) (node (lf 1761367) (lf 11140923430) (lf 1761367) (lf 1761367)) (lf 3244303) (lf 7379535384781250838556))) (node (node (node (lf 7527046286980976582788) (lf 9371927866530652176424) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16711622837) (lf 9396092940) (lf 16711622837) (lf 16711622837)) (lf 14967070935) (lf 3408207)) (node (node (lf 972878685320454294) (lf 9298276008120105762874) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548449) (lf 115454224138260) (lf 1548449) (lf 1548449)) (lf 13503521126143666798638) (lf 3383707)) (node (node (lf 1319065) (lf 135250735710228) (lf 1319065) (lf 1319065)) (node (lf 999913480378695822) (lf 10335617050) (lf 999913480378695822) (lf 999913480378695822)) (lf 14020102025499227422780) (lf 7379472332187444281368)) (node (node (lf 1071961176731410598) (lf 115459526393938) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 135804116164807) (lf 950322) (lf 135804116164807) (lf 135804116164807)) (lf 3424537) (lf 9150566931048665137180))))) (node (node (node (node (node (lf 1138821) (lf 6862945487022662680606) (lf 1138821) (lf 1138821)) (node (lf 3288703017) (lf 7305550239107557474312) (lf 3288703017) (lf 3288703017)) (node (lf 135804116066455) (lf 1126030756914511922) (lf 135804116066455) (lf 135804116066455)) (lf 3293467)) (node (node (lf 43433863553039) (lf 7527172396562072010796) (lf 43433863553039) (lf 43433863553039)) (node (lf 1531963) (lf 9076743917160580661260) (lf 1531963) (lf 1531963)) (lf 17114587351) (lf 3277139)) (node (node (lf 50029859676187) (lf 9371873840927309676616) (lf 50029859676187) (lf 50029859676187)) (node (lf 1450145) (lf 1107976775717404692) (lf 1450145) (lf 1450145)) (lf 140203773255855) (lf 1116971880478695440)) (node (node (lf 160532187676709) (lf 88520752922646) (lf 160532187676709) (lf 160532187676709)) (node (lf 5436465225) (lf 891803990382395428) (lf 5436465225) (lf 5436465225)) (lf 2089087) (lf 7822230218754297856024))) (node (node (node (lf 110511187370117) (lf 9150395795362336374814) (lf 110511187370117) (lf 110511187370117)) (node (lf 168228903354419) (lf 891787497708077064) (lf 168228903354419) (lf 168228903354419)) (node (lf 16711885013) (lf 13288407110) (lf 16711885013) (lf 16711885013)) (lf 3326245)) (node (node (lf 82209907429036952849072136) (lf 7896026217641687826484) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124061) (lf 7305604285601620901902) (lf 4094124061) (lf 4094124061)) (lf 2105567) (lf 3260771)) (node (node (lf 8043492070650799079562) (lf 725157614459142152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117661570236615) (lf 137447141703700) (lf 117661570236615) (lf 117661570236615)) (lf 1675407239156768820) (lf 7379382255796850196496)) (node (node (lf 57727112224777) (lf 17247928356) (lf 57727112224777) (lf 57727112224777)) (node (lf 12470404365078758056002) (lf 1107994367903711268) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 1056881) (lf 8043492070646436053020))) (node (node (node (lf 9597722763) (lf 9150485867354883948574) (lf 9597722763) (lf 9597722763)) (node (lf 34638307680279) (lf 891789696731086860) (lf 34638307680279) (lf 34638307680279)) (node (lf 999920078253867162) (lf 950376) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326259)) (node (node (lf 46732801187861) (lf 9150539922645040398388) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309023) (lf 9076689875064563744782) (lf 4228309023) (lf 4228309023)) (lf 62129453998121) (lf 3178869)) (node (node (lf 990895282853224602) (lf 88520215789582) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 972891882211819656) (lf 82471157121046) (lf 972891882211819656) (lf 972891882211819656)) (lf 139654621749462) (lf 7600833256674315042832)) (node (node (lf 7181131823) (lf 2105412) (lf 7181131823) (lf 7181131823)) (node (lf 51132995624981) (lf 1107976775717503014) (lf 51132995624981) (lf 51132995624981)) (lf 3350935) (lf 7527055294175667142684))) (node (node (node (lf 86321394720901) (lf 8043618178033072422952) (lf 86321394720901) (lf 86321394720901)) (node (lf 1107989974287311014) (lf 9076545758776975998988) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 14832804045) (lf 3293509)) (node (node (lf 963870386419859607) (lf 9150485882748046737466) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 516153) (lf 82470351585300) (lf 516153) (lf 516153)) (lf 1679533) (lf 3244411)) (node (node (lf 8191075032088930599054) (lf 3355713556) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 61029271330831) (lf 10335059994) (lf 61029271330831) (lf 61029271330831)) (lf 69827243499579) (lf 6641530511643681980440)) (node (node (lf 1433647) (lf 1319028) (lf 1433647) (lf 1433647)) (node (lf 65426781003799) (lf 1107976775718043686) (lf 65426781003799) (lf 65426781003799)) (lf 3490065) (lf 8855274910680699322396)))) (node (node (node (node (lf 9463472261) (lf 7527046288075924013086) (lf 9463472261) (lf 9463472261)) (node (lf 7583703057) (lf 9224011622776840503304) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061472918) (lf 108858631045188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473693)) (node (node (lf 9961593105863934074890) (lf 7896044228741662457902) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3959840795) (lf 945833992576466958) (lf 3959840795) (lf 3959840795)) (lf 17114587295) (lf 3391835)) (node (node (lf 50031738740763) (lf 9371927887421373104206) (lf 50031738740763) (lf 50031738740763)) (node (lf 565315) (lf 557076) (lf 565315) (lf 565315)) (lf 139654017433774) (lf 981870486714081308)) (node (node (lf 161631833489447) (lf 141297579343898) (lf 161631833489447) (lf 161631833489447)) (node (lf 5436448785) (lf 1125991174495322148) (lf 5436448785) (lf 5436448785)) (lf 115457138711701987074490430) (lf 8043618169236979400728))) (node (node (node (lf 110512261243017) (lf 7527109338470707314718) (lf 110512261243017) (lf 110512261243017)) (node (lf 29140480991253) (lf 108860778528776) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711884953) (lf 137452242026566) (lf 16711884953) (lf 16711884953)) (lf 3309863)) (node (node (lf 97316510998665) (lf 7822257255745224917044) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107765) (lf 9076491716680959082510) (lf 8389107765) (lf 8389107765)) (lf 2105565) (lf 3211625)) (node (node (lf 8043618172539877081226) (lf 88519813398536) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1646665) (lf 82466727821334) (lf 1646665) (lf 1646665)) (lf 69827109511255) (lf 7379400270195359711248)) (node (node (lf 101166882300070) (lf 10805084210) (lf 101166882300070) (lf 101166882300070)) (node (lf 120410953392339) (lf 15972810788) (lf 120410953392339) (lf 120410953392339)) (lf 2105585) (lf 9371657643955939688476))) (node (node (node (lf 1155085) (lf 8043744273325080887326) (lf 1155085) (lf 1155085)) (node (lf 65425170161687) (lf 6124994649384040972300) (lf 65425170161687) (lf 65425170161687)) (node (lf 6241869901) (lf 135255903092846) (lf 6241869901) (lf 6241869901)) (lf 3350935)) (node (node (lf 1237015) (lf 9150548929844295155764) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 130851414065166) (lf 8523341855) (lf 8523341855)) (lf 1621361843598065704) (lf 3162487)) (node (node (lf 34636696870935) (lf 88520216051726) (lf 34636696870935) (lf 34636696870935)) (node (lf 118761216090248) (lf 1125982378402545686) (lf 118761216090248) (lf 118761216090248)) (lf 2039929) (lf 7379517363785671557136)) (node (node (lf 1342130966160048138) (lf 13288128545) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 64327135043605) (lf 91267250290726) (lf 64327135043605) (lf 64327135043605)) (lf 3547567) (lf 7379508363183486566428))) (node (node (node (lf 95118293049477) (lf 9371783751342576058408) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825655833) (lf 9395798028) (lf 3825655833) (lf 3825655833)) (lf 6376087631) (lf 3260743)) (node (node (lf 31337759301641) (lf 9371873833230728282170) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 747682203089190932) (lf 1564861) (lf 1564861)) (lf 62129856929839) (lf 3391869)) (node (node (lf 1318945) (lf 1318932) (lf 1318945) (lf 1318945)) (node (lf 131405666967751) (lf 747682207518474266) (lf 131405666967751) (lf 131405666967751)) (lf 140204578660539) (lf 6641539518842936737816)) (node (node (lf 61026049777679) (lf 16509837430) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441748119) (lf 137447141310514) (lf 119311441748119) (lf 119311441748119)) (lf 3293461) (lf 7527172387765978988572)))) (node (node (node (node (lf 40133852274697) (lf 8043564129339985739806) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686383) (lf 675614714251886600) (lf 16174686383) (lf 16174686383)) (node (lf 5973385241) (lf 852036) (lf 5973385241) (lf 5973385241)) (lf 3440927)) (node (node (lf 113811198828687) (lf 9150485876150976970798) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001394393243) (lf 675618013994729486) (lf 138001394393243) (lf 138001394393243)) (lf 761945) (lf 3440993)) (node (node (lf 10404369013426501148682) (lf 9298276025712291807322) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1459212463588810818) (lf 14093533204) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 13577380161131920359472) (lf 837768491234181172)) (node (node (lf 12215189671) (lf 945844442769276954) (lf 12215189671) (lf 12215189671)) (node (lf 14027448521) (lf 108856349327396) (lf 14027448521) (lf 14027448521)) (lf 140204310388927) (lf 6346391615862070296604))) (node (node (node (lf 900812294652502148) (lf 8043618172535514284062) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 93091568025198314593337364) (lf 9127657480) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765696389844770185298) (lf 1126008766681907270) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3260715)) (node (node (lf 7674638256168252833928) (lf 7822320306140008218676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107357) (lf 9529868302) (lf 12685107357) (lf 12685107357)) (lf 1777825) (lf 3211631)) (node (node (lf 51129237069845) (lf 945844441561317384) (lf 51129237069845) (lf 51129237069845)) (node (lf 57729796874311) (lf 82471157006358) (lf 57729796874311) (lf 57729796874311)) (lf 1684415537923154006) (lf 6346391609265000529936)) (node (node (lf 101166882300040) (lf 2105394) (lf 101166882300040) (lf 101166882300040)) (node (lf 119861130461395) (lf 115456506216484) (lf 119861130461395) (lf 119861130461395)) (lf 3219847) (lf 8043537106642709839900))) (node (node (node (lf 42333143965709) (lf 9371927861033094037534) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107859607) (lf 7748308127873434304524) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 137455463252086) (lf 6241820701) (lf 6241820701)) (lf 3473729)) (node (node (lf 47832447049751) (lf 9372080995515052818484) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325179) (lf 945833994858676238) (lf 17114325179) (lf 17114325179)) (lf 2072817) (lf 3309943)) (node (node (lf 52231030431771) (lf 9530515470) (lf 52231030431771) (lf 52231030431771)) (node (lf 1495245659191222340) (lf 115458787917846) (lf 1495245659191222340) (lf 1495245659191222340)) (lf 1153058410315055288) (lf 7600959357463881646096)) (node (node (lf 3288702989) (lf 108862456528966) (lf 3288702989) (lf 3288702989)) (node (lf 14497259730) (lf 8781541983078813581350) (lf 14497259730) (lf 14497259730)) (lf 3326217) (lf 6863008536317934354460))) (node (node (node (lf 7527046280383705464964) (lf 8855364989270316662824) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639145) (lf 9076689873965052117004) (lf 12416639145) (lf 12416639145)) (lf 6376054815) (lf 3457357)) (node (node (lf 101715094462601) (lf 9298140900131284402234) (lf 101715094462601) (lf 101715094462601)) (node (lf 2105535) (lf 84670180179988) (lf 2105535) (lf 2105535)) (lf 69826438324303) (lf 3506557)) (node (node (lf 270353) (lf 17247830036) (lf 270353) (lf 270353)) (node (lf 131405532684431) (lf 108861986488346) (lf 131405532684431) (lf 131405532684431)) (lf 138555311210682) (lf 8043492068447412797464)) (node (node (lf 131404458746023) (lf 16778272890) (lf 131404458746023) (lf 131404458746023)) (node (lf 122609976631495) (lf 14093533234) (lf 122609976631495) (lf 122609976631495)) (lf 3277079) (lf 8043735265026314502172)))) (node (node (node (node (lf 84122371432581) (lf 7600869293167915466782) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174686377) (lf 1107960283042971656) (lf 16174686377) (lf 16174686377)) (node (lf 14564384969) (lf 16778215492) (lf 14564384969) (lf 14564384969)) (lf 3195173)) (node (node (lf 927837191354318991) (lf 9150539919346505515054) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 137451571470490) (lf 675618017215954958) (lf 137451571470490) (lf 137451571470490)) (lf 106390194915959185433296928) (lf 3539297)) (node (node (lf 120409073885339) (lf 9372081032898448162936) (lf 120409073885339) (lf 120409073885339)) (node (lf 1468216364308684866) (lf 16509747220) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 68727597867093) (lf 1117004865827602499)) (node (node (lf 22542605918217) (lf 2105380) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174948553) (lf 13288128548) (lf 16174948553) (lf 16174948553)) (lf 9445881518900173848766) (lf 7379409283991684235292))) (node (node (node (lf 106507) (lf 9371783745845017919518) (lf 106507) (lf 106507)) (node (lf 1507509) (lf 137448081276936) (lf 1507509) (lf 1507509)) (node (lf 138003542139035) (lf 14093811794) (lf 138003542139035) (lf 138003542139035)) (lf 3162419)) (node (node (lf 115459056910483) (lf 7896134304032744914996) (lf 115459056910483) (lf 115459056910483)) (node (lf 9298010295745849426076) (lf 108861181181966) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 876611) (lf 3457393)) (node (node (lf 85837127663781805736280076) (lf 10805673996) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259970569) (lf 8781397859094644441110) (lf 57729259970569) (lf 57729259970569)) (lf 140204444672215) (lf 8043492064049366286352)) (node (node (lf 3959791627) (lf 141304022384690) (lf 3959791627) (lf 3959791627)) (node (lf 119861130453138) (lf 891803990382493734) (lf 119861130453138) (lf 119861130453138)) (lf 3285391) (lf 8043555121041219354652))) (node (node (node (lf 95117487743115) (lf 7379508369780556333096) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802505322663) (lf 9395535884) (lf 135802505322663) (lf 135802505322663)) (lf 14832853205) (lf 3178821)) (node (node (lf 118209782210711) (lf 9372062982216054931510) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226783) (lf 82465788182548) (lf 12819226783) (lf 12819226783)) (lf 16980517037) (lf 3539321)) (node (node (lf 86441664369572614550765582) (lf 10804822036) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14832738445) (lf 135249997512726) (lf 14832738445) (lf 14832738445)) (lf 69827377979451) (lf 9150485859658302554128)) (node (node (lf 11068316686594672459788) (lf 1319016) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 48934106587207) (lf 130853024677926) (lf 48934106587207) (lf 48934106587207)) (lf 3293455) (lf 7527109337371195686940))) (node (node (node (lf 1171471) (lf 9372080988917983051816) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 130851279847436) (lf 12416524441) (lf 12416524441)) (lf 14967070927) (lf 3457359)) (node (node (lf 972878685320454280) (lf 9372062984415078187066) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105533) (lf 137447141048340) (lf 2105533) (lf 2105533)) (lf 13503584176538449985582) (lf 3473791)) (node (node (lf 1319057) (lf 88520752660502) (lf 1319057) (lf 1319057)) (node (lf 1071971074416623758) (lf 10335715354) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 14020102025498824769596) (lf 6715425574329711493144)) (node (node (lf 1071953480082833550) (lf 10805477480) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 118211661586583) (lf 16509747250) (lf 118211661586583) (lf 118211661586583)) (lf 3490073) (lf 9298140883638609985564))))) (node (node (node (node (node (lf 1204357) (lf 7379454321087469649950) (lf 1204357) (lf 1204357)) (node (lf 3288702993) (lf 78074452492296) (lf 3288702993) (lf 3288702993)) (node (lf 9076798002144061571270) (lf 135247850012722) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375389)) (node (node (lf 25840603750411) (lf 7379508373079091216430) (lf 25840603750411) (lf 25840603750411)) (node (lf 67624059232283) (lf 675618010907705358) (lf 67624059232283) (lf 67624059232283)) (lf 14967038111) (lf 3293523)) (node (node (lf 50031738724379) (lf 9150539933640156676168) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105521) (lf 108856349179924) (lf 2105521) (lf 2105521)) (lf 139654084813006) (lf 900803493190197272)) (node (node (lf 1368103) (lf 10805755926) (lf 1368103) (lf 1368103)) (node (lf 7583965263) (lf 11140382756) (lf 7583965263) (lf 7583965263)) (lf 69827243729007) (lf 7896017195049270280216))) (node (node (node (lf 110512261111941) (lf 6863008537417445982238) (lf 110512261111941) (lf 110512261111941)) (node (lf 168229171789875) (lf 9127215112) (lf 168229171789875) (lf 168229171789875)) (node (lf 14564368537) (lf 130855172161606) (lf 14564368537) (lf 14564368537)) (lf 3162407)) (node (node (lf 82209907429036952849055752) (lf 9371765743541136310324) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107771) (lf 84671925010446) (lf 8389107771) (lf 8389107771)) (lf 1826977) (lf 3309923)) (node (node (lf 8043618172539944263826) (lf 88519813005320) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 13826064583) (lf 693636809342795798) (lf 13826064583) (lf 13826064583)) (lf 1675405039931916340) (lf 5829873768000938803216)) (node (node (lf 97318121824393) (lf 141298384650278) (lf 97318121824393) (lf 97318121824393)) (node (lf 1522263958689046594) (lf 1126008766681628708) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 2105599) (lf 8855148809891132719132))) (node (node (node (lf 10403029131) (lf 7600977379558972555294) (lf 10403029131) (lf 10403029131)) (node (lf 30239992635415) (lf 9395404812) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967399051418) (lf 16509747304) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3391797)) (node (node (lf 1243022086335823893) (lf 9298113875234985246772) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8523341879) (lf 9224263827654508593166) (lf 8523341879) (lf 8523341879)) (lf 66527500509225) (lf 3277173)) (node (node (lf 990895282853224588) (lf 747686058359308302) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 114362699792520) (lf 1125982378402398230) (lf 114362699792520) (lf 114362699792520)) (lf 139654621749430) (lf 7379481334988652527632)) (node (node (lf 7181033483) (lf 115459526115396) (lf 7181033483) (lf 7181033483)) (node (lf 64327135158341) (lf 891803990382641190) (lf 64327135158341) (lf 64327135158341)) (lf 3449251) (lf 7600842270470639566876))) (node (node (node (lf 95117487743109) (lf 8855274917277769089064) (lf 95117487743109) (lf 95117487743109)) (node (lf 1107989974287310998) (lf 76970377756684) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 16980353237) (lf 3342661)) (node (node (lf 963870386419851410) (lf 8043699252721969889338) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499769) (lf 1071939182068416532) (lf 499769) (lf 499769)) (lf 16980222125) (lf 3309947)) (node (node (lf 8191210140627843104918) (lf 8657453076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12322848423588720590862) (lf 84670180261914) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 13946306040904549089338) (lf 6862891440528599253016)) (node (node (lf 3154436111) (lf 2105460) (lf 3154436111) (lf 3154436111)) (node (lf 65426780905495) (lf 108856349327410) (lf 65426780905495) (lf 65426780905495)) (lf 3522833) (lf 9150422815860589019164)))) (node (node (node (node (lf 9396355205) (lf 8043555122140730982430) (lf 9396355205) (lf 9396355205)) (node (lf 11879702701) (lf 74769206771720) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 108859436351556) (lf 1777753) (lf 1777753)) (lf 3490077)) (node (node (lf 9961593105864873598986) (lf 8043618181331607306286) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8254873651) (lf 78073110364174) (lf 8254873651) (lf 8254873651)) (lf 778333) (lf 3318163)) (node (node (lf 50031738707979) (lf 9150666037728258162766) (lf 50031738707979) (lf 50031738707979)) (node (lf 581699) (lf 13288128532) (lf 581699) (lf 581699)) (lf 1974385) (lf 810734798842003486)) (node (node (lf 161631833538599) (lf 88521021358106) (lf 161631833538599) (lf 161631833538599)) (node (lf 5436416017) (lf 108856349179940) (lf 5436416017) (lf 5436416017)) (lf 140204578889967) (lf 7527172385566955733016))) (node (node (node (lf 756688309946753156) (lf 7600896314765679738910) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 64324987412517) (lf 8781541966586139164680) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 945864781184254022) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 114908697043081) (lf 7896044232040197341236) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094009373) (lf 9529753614) (lf 4094009373) (lf 4094009373)) (lf 1810593) (lf 3260777)) (node (node (lf 1286173) (lf 891801246032773128) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 891795194289356822) (lf 44535120453701) (lf 44535120453701)) (lf 69827109511223) (lf 7600761199080276983824)) (node (node (lf 96768366002312) (lf 409633) (lf 96768366002312) (lf 96768366002312)) (node (lf 118211795902611) (lf 950308) (lf 118211795902611) (lf 118211795902611)) (lf 3162371) (lf 6641584557038233780252))) (node (node (node (lf 42332338626571) (lf 8855419026968287068190) (lf 42332338626571) (lf 42332338626571)) (node (lf 65424633159703) (lf 675616913275142156) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369947) (lf 137454926381166) (lf 8389369947) (lf 8389369947)) (lf 3375425)) (node (node (lf 30238650343447) (lf 9298122882434240004148) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325111) (lf 9530408974) (lf 12819325111) (lf 12819325111)) (lf 8255299691) (lf 3211639)) (node (node (lf 52228882915351) (lf 141296774184974) (lf 52228882915351) (lf 52228882915351)) (node (lf 1679437) (lf 108861718052886) (lf 1679437) (lf 1679437)) (lf 66528440393833) (lf 7896044212248988041232)) (node (node (lf 1342130966965354506) (lf 13288874054) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 120960776315090) (lf 1107976775717650470) (lf 120960776315090) (lf 120960776315090)) (lf 3178761) (lf 7822230220953321111580))) (node (node (node (lf 112711552835717) (lf 7600959370658021179432) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120639543) (lf 108861046964236) (lf 8120639543) (lf 8120639543)) (lf 8523604059) (lf 3293511)) (node (node (lf 84628054252200188107210772) (lf 8043735281518988918842) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564857) (lf 10334978068) (lf 1564857) (lf 1564857)) (lf 69826572574799) (lf 3416479)) (node (node (lf 270367) (lf 2105364) (lf 270367) (lf 270367)) (node (lf 114912858267791) (lf 9076545766473557393434) (lf 114912858267791) (lf 114912858267791)) (lf 139654890217690) (lf 6862900447727854010392)) (node (node (lf 97318524477583) (lf 17248993398) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804250415303) (lf 13288128562) (lf 135804250415303) (lf 135804250415303)) (lf 3326229) (lf 8043681221830785957916)))) (node (node (node (node (lf 40134926082057) (lf 6715425577628246376478) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686313) (lf 82472499068936) (lf 11879686313) (lf 11879686313)) (node (lf 5973286937) (lf 15972810820) (lf 5973286937) (lf 5973286937)) (lf 3473695)) (node (node (lf 783713206245908618) (lf 9371846805035894243374) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 138001528610971) (lf 7305586271203111387150) (lf 138001528610971) (lf 138001528610971)) (lf 761937) (lf 3473761)) (node (node (lf 120407194837147) (lf 9372063002007264231514) (lf 120407194837147) (lf 120407194837147)) (node (lf 1459212463857246274) (lf 851988) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 16175194321) (lf 900818886352986164)) (node (node (lf 12215238823) (lf 1157562553523453978) (lf 12215238823) (lf 12215238823)) (node (lf 16174948559) (lf 557092) (lf 16174948559) (lf 16174948559)) (lf 9445881521099734106334) (lf 6641539521041959993372))) (node (node (node (lf 1138699) (lf 8855274911780210950174) (lf 1138699) (lf 1138699)) (node (lf 12617973941) (lf 130851011411976) (lf 12617973941) (lf 12617973941)) (node (lf 12765696389844770185242) (lf 1126008766682005574) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3309867)) (node (node (lf 10403111059) (lf 7896107282434980642868) (lf 10403111059) (lf 10403111059)) (node (lf 16980091067) (lf 78073110609934) (lf 16980091067) (lf 16980091067)) (lf 2105553) (lf 3244399)) (node (node (lf 33537051025421) (lf 88519813693448) (lf 33537051025421) (lf 33537051025421)) (node (lf 57730333745223) (lf 1125982378402283542) (lf 57730333745223) (lf 57730333745223)) (lf 1684415537923153974) (lf 6862900443329807499280)) (node (node (lf 3959808045) (lf 17247928370) (lf 3959808045) (lf 3959808045)) (node (lf 981902380739747986) (lf 137447141605412) (lf 981902380739747986) (lf 981902380739747986)) (lf 3227907) (lf 6862963500321660567580))) (node (node (node (lf 42334217707533) (lf 7379481348182792060968) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802102669479) (lf 9076473701182937939980) (lf 135802102669479) (lf 135802102669479)) (lf 8389369933) (lf 3506497)) (node (node (lf 1252047977422454807) (lf 8043618185729653817398) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819292335) (lf 78073111052302) (lf 12819292335) (lf 12819292335)) (lf 1974477) (lf 3342711)) (node (node (lf 52228882882575) (lf 88520216346638) (lf 52228882882575) (lf 52228882882575)) (node (lf 1495245659191222284) (lf 10067181590) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 140754200232120) (lf 7822320286348798918672)) (node (node (lf 4094009381) (lf 14094180434) (lf 4094009381) (lf 4094009381)) (node (lf 14765695186) (lf 9224263840848648126502) (lf 14765695186) (lf 14765695186)) (lf 3293453) (lf 7379517370382741323804))) (node (node (node (lf 7527046286980976582794) (lf 9150512894450206359592) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416639129) (lf 9224263826554996965388) (lf 12416639129) (lf 12416639129)) (lf 6375989279) (lf 3539277)) (node (node (lf 119307280507017) (lf 9371927876426256826426) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548473) (lf 108856349065236) (lf 1548473) (lf 1548473)) (lf 69826438094895) (lf 3539325)) (node (node (lf 1319071) (lf 8657993748) (lf 1319071) (lf 1319071)) (node (lf 131406606491791) (lf 891797396399898650) (lf 131406606491791) (lf 131406606491791)) (lf 139654822838458) (lf 6641584554839210524696)) (node (node (lf 131403384938639) (lf 17249026170) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804653068499) (lf 852018) (lf 135804653068499) (lf 135804653068499)) (lf 3326231) (lf 8043744272225569259548)))) (node (node (node (node (lf 92918464454789) (lf 7822230222052832739358) (lf 92918464454789) (lf 92918464454789)) (node (lf 16174686353) (lf 7305658325498614562824) (lf 16174686353) (lf 16174686353)) (node (lf 16711885015) (lf 115456506216516) (lf 16711885015) (lf 16711885015)) (lf 3227941)) (node (node (lf 927837191354310794) (lf 9371900848231422787630) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 137451705688218) (lf 9076473702282449567758) (lf 137451705688218) (lf 137451705688218)) (lf 1827037) (lf 3162467)) (node (node (lf 120409073901723) (lf 88520082333708) (lf 120409073901723) (lf 120409073901723)) (node (lf 1468220762355195970) (lf 16778215444) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 68727597867061) (lf 1117005965339246659)) (node (node (lf 57727112241189) (lf 10805379108) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399313) (lf 945864778902454308) (lf 14027399313) (lf 14027399313)) (lf 1056895) (lf 7526983236581629083676))) (node (node (node (lf 1812062219) (lf 7527172388865490616350) (lf 1812062219) (lf 1812062219)) (node (lf 1540277) (lf 1125974681821446152) (lf 1540277) (lf 1540277)) (node (lf 138003676356819) (lf 135254024044626) (lf 138003676356819) (lf 138003676356819)) (lf 3195187)) (node (node (lf 29139004497941) (lf 7896161325630509187124) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341815) (lf 891790798524825614) (lf 4228341815) (lf 4228341815)) (lf 23757406274) (lf 3482023)) (node (node (lf 85837127663781805736230924) (lf 945844441829752844) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 114912455614601) (lf 10066739222) (lf 114912455614601) (lf 114912455614601)) (lf 140204444672183) (lf 7379454313390888255504)) (node (node (lf 7181131821) (lf 557089) (lf 7181131821) (lf 7181131821)) (node (lf 1744981) (lf 11140481062) (lf 1744981) (lf 1744981)) (lf 3293443) (lf 9297933718055750565916))) (node (node (node (lf 95118293049483) (lf 7822230227550390878248) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802505322647) (lf 7305658327697637818380) (lf 135802505322647) (lf 135802505322647)) (lf 14832853197) (lf 3195205)) (node (node (lf 819742003801809042) (lf 9372080996614564446262) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 17114325167) (lf 747680004065902612) (lf 17114325167) (lf 17114325167)) (lf 16174915757) (lf 3187075)) (node (node (lf 87421577519247) (lf 17247272980) (lf 87421577519247) (lf 87421577519247)) (node (lf 120960239378572) (lf 137449020801046) (lf 120960239378572) (lf 120960239378572)) (lf 68727732002875) (lf 9371846788543219826704)) (node (node (lf 11879686285) (lf 1056872) (lf 11879686285) (lf 11879686285)) (node (lf 48934106587159) (lf 11141021734) (lf 48934106587159) (lf 48934106587159)) (lf 3375377) (lf 7600896313666168111132))) (node (node (node (lf 17043571204107) (lf 7527055302971760164908) (lf 17043571204107) (lf 17043571204107)) (node (lf 16711622825) (lf 9396191244) (lf 16711622825) (lf 16711622825)) (lf 17114587355) (lf 3490127)) (node (node (lf 1269787) (lf 7600977402648716738632) (lf 1269787) (lf 1269787)) (node (lf 1515697) (lf 891803990382395412) (lf 1515697) (lf 1515697)) (lf 140203907735759) (lf 3506559)) (node (node (lf 29140078370853) (lf 1157516373765963798) (lf 29140078370853) (lf 29140078370853)) (node (lf 1071978771065200782) (lf 135250265948186) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 16980599005) (lf 6862999526919656341528)) (node (node (lf 1071961176731410574) (lf 17247928424) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 135804116164759) (lf 16778215474) (lf 135804116164759) (lf 135804116164759)) (lf 3522841) (lf 9371927859933582409756))))))
set_option maxRecDepth 524288 in
private def p21631 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ec22148d991b222442d488a711b2157446d49138b5a16a446989130aba23c2278c5ad0b4e13c24afc30f198a063a368c6d10d6d247636f861b0301243662c865e8dcb159c63186e490b316b42d5885891cb130c472487790ee25fc4c4824b134d228626184c5112921664508859098e224a485c0b702be039a482c243191123b61878c6e8d4b0c3c1f086a5075521de4c48249049e260a43ac629031921be43a8877098221ba27ec58709f923ae0af809e8d6b1b8c35a46a98d5212fa46cc5a9114e235c2ad88d8912315942b087928ec313dc486855d121513de2d485a711d223b42ad88ea89e713dc27988d28e931d243b080890e751d560418085102913c6448890509e224022edc8130ea916de0a5808f000616dc2ed4911802a081c02985e091ab11fc2ce453789f2130c29b43498742087c0594347868e12c41a4414782f2051a43ec2b30af51ffe0b882af00a604fa31cc22f04662c1a088c0030c7204422f1c273083212742f180ee8c1312b425b835f0c1118be317818c8f271ffc2d485a70b56247446984b3095a0c1c18182fd048225d446a84c310fa06d4016895f07b21e4c06189108fff16a42d385ab123a1ffc469497593fe26842d485a706060bf44ba496981761b6a4afc5a90b4e0c0c17e89790482257c46a822f12d1265e0608455123525d64ba8241046623524c6c6c10bcb1a6c2f24909841a0e4405147ff936e24223f5c3fd01c1183e34d860e8f5b26343ff87eb021a1eb24c6ccf9107a041447b486990d20a4c14689bc90d3265c147898c8a2b21a428a486d91a616ac2d388fd098621b267cc107020621521e8c3ad07a133a60248ce8934b05cc22d80bf19f5246e0b98cf8923302dc36dc047001517ee36d85fa91a716b42d385a9123616ac48c830305fa08dc4d288d28ca7194c17546dd836a0652325c3750a0d17860b980f3014e17362fd86db0bc1094e36e82530b9a192a324c6fb0c9116360b8810508e2163409e45fd8d3617f267dc2b3027d0ab628f82ac8d2b12742f1c5fb0db61a522e4c5c90bc5184637d861099f303cc2fc813e99ef14ec4dcc63f0d9f1b8c36749ab995208924c4c9b9131226aa67ac31719e723740c145e78b9a179a634cc69097d33c632e831699df1a7c25f46098b5216b467784e88bf3182437785f88d7b172435e4cef860e0bf40f14ced8b56169c2a34ceb801a002a674c0b70015339e63f866891bf08341c88514855b0ab42be46ed8dde1bb246ec6230ccb1a3c33248a78b4e16ac46e85a911be0c0c17e88a68bff17342ff4027804e002a4dbc4c113c1229e12088a7134b147c4d28979045a26da32ec4bf0cba339636f869e99c70a3c6554ce1809204b2342c3ab0b77000c34286b90b75337e0af812499bb12dc259800d0699336e31385cf8dbe173a65dc629031d320e2d485a70ade1104641462f8c5e32ec18f4cd9848e16d266bc3fd0655335605d8cd38092002a3dfc23303090ac615882a705461efa158c7b705621fa22e3c2eb0aa2171c3294cd187360d12667c58d027d05160bc8144825305e415a82cf0615049e0948009024d258e232835e9083257c4ae830a8ca3194417548139082021404188129083210404088908db3011c03846998b9a1a722e5c19104c5171e2e386d88b1b127430486ef0d2514ce2e58699093909ae135853305d6163432786f98df61be22f9c6e30be5191e17586470dde1942300c6d10c0125864b08963061533361678298996732cc2f946358d7218d20b1c17705a6058a665c6d10bb533262c7854a8b1b167c2c64cc78dde1822434c2eb0d7a1afc32a46798df619e2433c62903151a8635084be8c5718ac2fac6b90be9218e2d685ab10d2218c2608866998b32e418e466f8d1e19ba661c04103ce0742660cc910c4d241e2d584b3095a0f641e689068c7316dc30045c58b8a18e265fc5bf0c6d32f62e2862e9977171433845d98dc617622dac5b5031d32761248c9d192d32e6337868f0c5916f632085bd196f16ec0014cb586220f8419083ab0cd719ac659c6e30d0518ce18b85b18cba16c42d7c5af000516e631981810b72187a312c5c50c4932c62688c5e87530c441d44caf98fe1a0263ac00318ea06122f4c6df0bd1044e01d813102251a1e34786868d4b12fc3528cad8d721a12314c4bf0c521b8c3504cab86220eac1148ca98d0e1a3c3214ca783da063a641c5a90b4e320c2b84ca5833e0632651c249191312fc6448228994316ac2d3830305ea15142a383ff04c516d631485b50c7e08a264fc131019532760c78c9b98b218fa64cc5b50c5206324c4c2471311325e1248228992b1a9425f4c938c7a324636f861a991f323464484be991b08bc1134c8b897e089c644c6a5190f1ae432045b78da216da642c0a9008a026a641c2fd05ea0a62640c5b7000531fe36f865c98fb16ac2d383fb0a890c261468228812712dc25984a506120c0c05c83fd06520cac07180e706fe024c005802501f931ee0c78c6b98d618a22e0c4bf0d4e16fe2e085bf000531e60c18c77800631d630d86df0b5d31ce022800a98e3010c0e84c6f864231b63358c6b8b6a16ce2d9800298d31a84633c6e30cd5317e25f8c5f03a13196368863298c716e4351c6a3097d318625f8c5f8c66317636886a298b718c462cc6e30c51315e02181e909a207421d2c3110749) (ReplayFast.packedGroup 6 0xc52013cd5f096e12cc25684a5060e0c0c42d84f109e613dc0d5834d079e009c1bf8893108a226444d89c8804f169c2d480270ae215bc25684a509e6111408f8609008e025c034812089ef169c2d480270ae215bc25684a509e61114304800d024113ce641802689e3169c2d480270ade15c4304830706060bf40cb8193036a0034666812182421b6a013c02713ed08e60f4818a804f357c01389e280d318242d685a900d102d601080b481271bb432a406980ce01a427440279abe240401389ef19da090c4da89c5051e0c34644402785fa13c46af83030a56161c4f386090472009c0cb88a710ee024c2794027896e12cc252830305ea0994133819309e6335c05c83fd06fe0ca40228027069913ce3c9855905fa0bd414d85ab0b4e12dc25984ad094a0f3c221851d09e613dc1bf86b710d2234c47b488983d2063a291c6d31929147628e88891139147628e85231115226e4fc83c713fd22662d685a7113e226c27788989113147c4444635851e00f431a494999520ea244bcc990c39224e0f581e912911bf635e86fc89e312dc6af84a506f212cc1a1885b09e227844e983311389216e6af89e2908b2114279885a89e316b42d384f109e6224c2778896839b00f40e6469f83b21a7a6b0cce712e9357e2d685a70a113576282859c9ab7084c05888e50165356622e84469aaf07f40ff82110329253e16e8168805b00b413e80fc929b25344a784ba9a9b110405d83ba936f07944db41b783ca06dc6a648a191420892686c28d1a19355619683289aa71bb43284d5184860652320c1e5048619026a7c2490319353648281969a970f6c6a4c3bf0771351e1ed8d45888202ec1de4d43849608a26a0c54f099934fe1e385288a4b153c2924d3d81be10842034d3b87c20c7a69cc3a71a6f0cb41ed832880f70f6c190407780f6001403b4d3587760ee41f48d249a6731dc0c04d31801a00d2697c2790aa934b646e81809a57187c63281ce9a530a3464b4d2783420632692c439087e12ea691cc911a2134862d883129a3f19bc18f4d1d8b0a14ea68dc12502f2050c25d4d1987960e9a2eec5dd0c6d345e1258d049a2b084c0fd4d1384e61962688c19d0301343e2f980da9a1b09243204d0b8c320baa35fc6bf0da934260f3818e98d331a418f4d07885e05ba682c22f0449340e0f381cc9a030cc418f4cff815200ca67ec339063d33ee1218cf983320652672c54f0a4d338635f84be8cd719ac1d34cd181b217d465b4ccf8b7e190c1124cc582be025a649c1970326058413a826698c70a546314c6f84620892631c297061531763228224960f0ccc18f49bd834a06024dbc243032d26ae1ed83610655269e3438622934307dc0c94997879608c44c4c9ab074d16e60cb819503ca06642dc81cc93070794287850a92c708bc488c22510fb324c0c246fb83021bbe0e686e3833207940c946df8a9e1a8436785388d8f0f1c1d346c58622000a35fc687074d1ae62d986ad98ce0c7a355c3110b810b1e28986bd0cad09ae163826a8d4f05c4667469b871e24422f1c1730bc51636228858c8d1f10544cb467f8b4221f2156c5a30559172e13a85ca862f0c3418b45518b46154209ec171027904ee0b8813a827f05c409f45898b3e16222c5c59f0b150c56186831486270c34189431f861e0c7a053c175014d028e0ba80a281e705cc07940ef82e603ba078c17301e115f62d0857c8af716842bd45138b4a144a326c69b0cfd186634d86188007193400146458c9a19122fbc64d0bed17be32685ee8bab19342ea46058d1e18122f6c68f0bd9175e34785d68ba71a3c2e9467d8d7e19f233ac6bf0ce918ee35f863a8d1b1bbc34646738dde19ca345c6fb0d151a7635c86c68c071ae430145eb8d7217aa34bc6e30d59174637185d08d271b7c36246918dbe1aaa25fc6a7097d127634e849c8caf1a5c24e46558d2612722e1c69109390bae32b82ea8757195417540038b86000a1d3c311074d05be18883aa82b305bc0ac415b82de056a052c17501490c86187832082bb05bc0ae48d58b4e2352484c1751211237e2d288de8d33108c668439b8736258a05ac17d016902ce0be80b2816305f4058416b82ee05aa0b3c17702cd146e2d6851a81fb05ec07e40f982f603e207dc17b01f5155e2d585568b3b169c2ce45558b5615522a9c5ab0aa505960bb816482d305dc0b4459b8b4e166a2ccc5a70b31165e2d385968b0716a42c1434982fa0d2231ac2290c6a073a32cc2eb093a1a6432c497f828604aa34fc4bf123a1a7a327c64f05d5196e175865b0cb1190611481d10c6b18d4320497982be0262487c375065523ae02280a900e91ade05b815f19c10e0602488ea86fb12fc62e86b684030e04251837c83fb07f4178820089fb133c27e462f861e18ba481cc670c391b9626785870dc9240626789e28ec316a42d3857089ef13dc44885a90b4e1d82472c00d12312286633863e863b31b418e45dd8d1e17722dbc03f0b6d22562a7853890b716b442d8895098e130c48048958b5a16ac48784c5120521be187832110c714e433686d38d721b4a422c5ab1089216e2d685ab10dd21662d588e510c5215e6308cc2908b2164450885b0982215a3aec845112a02043ae4975861e0c7230dc4bf19ca186a469c9d90866264a43dc5ab0b4e234c48b84c310f5236e25684a5088e)) (q (ReplayFast.packedGroup 6 0x343c5817b02f21da43838237018a23f211bc30105f605ec11b47cd8b5e32440be81791a4206141a787c383a601da3c5c17b0e0e24b44cc878b050a16fc32185af0b9e006c0cc819d1352065412189ad045a088a3d9c0c5046f08dc3c0478b82f605dc3b881790ed2048c3c58103131d1c5e49e800d000e001444387b3125a03ac4c287c30e2e08b44d6471782f605dc06f824306020bec4d682370e2e333a3e1c00702f605dc3d9893d001a24b4075898501be004c0028887096a129c180817d05f612e42578807135a08dc116881b10ba01fc0c8809712991ece0028007127a00343d9801312611ece443830102ee05e417d830502f621c43ce87b303561f0c0c880df0fae033c11b81790f9a08b44c047c382f205dc3ce8887060205f417d80970f8602044a58237045a1f32443c30102fa05dc0bc830502f624a4075801312fa037c443879d0f6606ac0c880971ad21f0a443c17b02ee24a4075897d01be004c180817d060a02fc6b3885d103606ac0c88097110e35a604089449acf0c0417d82368b5716ac3214d658b7a08a2438c0c1017e23aa1e8c4b5095e0f42403c007006e12d4180817702f212bc182817b135224b44cc81ab12d606743d988070ef2040407580c1131e2614438812507a20382497c33d066224ba696c33d0a9e0c5469684cc8b9b09cc20c80f10b9a02926b1c275042206440d9448d891a05aa6afc30d181534de211841b065134d61e38d2f874e32be65783149a5b19943584d25883a0d32691c25b032d346e1f183a69a230f3418a80c919ff17bc3334cf384ee0652676c34d0651337655a8cc197f20d8c5f74cbf88fe15b42cc448985be1222655c2db0b3132a62bf856e9943121c4a74c998cbe0c52189c33d06252a8e0818aa2990710a42ab4c7d83ee065a631c40501c527fe1c9837e93f317543334489891235724fbc27d01bd27be075801a934f269c266402d885600b24f3c3310629278e2a188d493c30b6406e848702d527661e6831493a71a241d349c98082000a4e2c29b024526d60ce818b1a46189a10ac3970a06085428d49a78cde1ac24cec48702c90bf626982fc9327163c2a24979800e319c2e88c59063e006c0c683db01d2090c071453198b2319c18f8531031925be13c855692931504697493381720ffc1dc491784fe155a376c45b0dda331c2bd829302791ee624287b8813b027404d848701ba0b6402481668f730b6c2a18598885b10b414080fc8e871ee402a80590e851ee63dc80570e59245621680fa9227101419545f98bf203ba3d7c42d0aad11963bb885f01821eba22fc45f08ca0eea10cc07900e6086405949078bb217cc04789ab01b5241612b8194804f009c68d4901804e34d225dc0271a490c2e0138c628253009c094429f804e12ea14ec027061508fe14e82ed053d08f611f82f7047923f62d8831490b7216c42947e9820a1fa247dc0390b7d23e60c289a7075123de322822691d733cc18a48e386c225d246dc30d0b81236611888c491a70b342c548a78462177244fc24307b6265a3f8c7f11092040c473480f81761104092480b8f2a203c083880a913b02a4018489b827a242444cc5c90c19224e34b86cf099a33ec29c48918342062a445c00d12d121ee14981d090f3091c11248778b8a073a436cc771a2121ae024897890d30c34354485b91ea040c3fe485987fa0ef241ec14500ed1d8600688ea8c37147c30d818286fb0df427e4609865a0c52291c3c70629048629181208bbb32542d6cc87044916ae33283148b5334b418a408d808202322d3c629194d14d618785c08967177404744ad8ab620f2181c3bf06290bf61478c8885eb14ac2c441218b0e14d2013c5a90b4e0c0c4fb857105fa0bd414c830313ee16a42d3856f13c2009c4e28609067a12cc0904303895a0c0a25bc00d19fd0c0e26986a90c8a0c0a259c00d12650c0e4da828f06062672256c30d138912960cf818a860f32fc0e641fb8466060a013c9e103f612dc25984ad094a26d442d876113ee0a3c01383070b5a110c63e8342804f009c2d585a710b2276465081910a8d21663b089f709a60a3c2d585a70a8e0c4448245ad8b5a2164471485b8b5616a42d382fd05ea0a1414d82990ade15142a3842f08820f6c1218cab13b121164a482268f27067c0c08cc10315192e3228c8c83f707ec4fb864b19062762325c9c5133a192c3338645136a16a42d38303050a15c2325c315078e279a181cc8d13cd07ee3c98559004e12dc259834303f60c0c46d8845060e064446c864b10d6216c434486b8b5616a4448855b11f6216e29789ee8c9715643c9830311b6211442d89e70a9e27ba183c86b10d90c0e25984b70686009c43b800b006e134c2ac81e50b5a169c25684a5060e0bd43048045008e07fc223850706460ef446983030c6e074414989928607279c4e2830313b107ee01385ad0b4e0c1c17a81fb0c9607e243bccdd0c1121b6436889110f521ae2d685ab0b5221dc448855b11f223ec261886a90ef16a44898869098621e42ae886490d316ac2d489150aba23ca42dc5ab0b4e245c44888fc908b0bf417a829a8f27279c4e289ef0a9e241c4b746fd8dfa144a32ec66b064114762a7853489ef0f641dc44f38376188c0c044f183da062a1d2c03f0b7d0c0e3438665078e0c0c69b831486070f1c1d240698cba) (q (ReplayFast.packedGroup 6 0x3bc099817d0ea205dc41a812702da05e410382031106223c05f84df0a02216c47387ad08b615f41c6847901250ba60bd878d04e61fac13687d5096a25ba077c17b0f1a12d4077826d04e61f54145c96f0fd503be257817b0f1a12d407780c107b223ba077c17d0ea20a2c4418207026605ec3c6812702da03bc24c849508321ffc3f5860f11fa0baa077c17d0ea20a2c4418053040e05ec3c684b509721a6c47080ef092e1784173c011069903be0be875102f61e34145888300a6081c0998177106a049c25a816d0ffe246c305860f002617ec43280ef122e05343f585a305d50aae25a83010aad0a2e25a830105f602fc42d85570fd6147c145413f817e216c0be875102ee20d425384b9027e23c426f88e7071a015415585c9014601f40408083111e23a4281837e855705f43a880bf10b604fc47884df11ce01540bd878d06020bec30689a5051708ec458413f8b4205f43a8817b0f1a05dc41a8127096a0c040b6828b0aae1faa05fc13302fa1d440bd878d09ba139c47888e700aa1164155860d027e359c05f88b0855705f43a8839104f719d41ab4133824e0b9c17482af026e0aac09982b3110622c447a84dd11e2235c0be8751072205ec3c684b50bc2106413d87ea91af05f43a8817b0f1a0c041828011002606d44324515841a0e4428a484f8caa19cc1ab47f982ee05e43fc8103109d1fae09387eb11e5216e093817702f2216a413cc9f0bd216ba3e9c1030fa51fae0bb81790fd51f56093817702f2235c41381050fa9224e2a78892925b13842ba475b8d4631943ad492187f60ef242ac20d0a250b1e1068391058d171e20c8d128a77161c29d412782ee05e409389908ac309cc20c85c6895b12b42b0855d10a912b62568834907717fc2f3883a921305dc191882b09822772469c4a709720de41fd89d68bc711e4469415582aa0e44106865905d604d409c85e50bfa24240a580ee82ab08340aa428b841a106413982b30bc605560aa8153029e0bac2f285fd0515178e159845b0722083420c82730cb212740a8814d0bce242409885e291fb05dc41a8179059a0b143d6853f11ad23e62fe85e5082e2102404c4b502ee09c448b8808913312d41808701110f16242958554901f12d4180853d0aa90b96138820900260bac17285e5101d214625a83010aa914fe25a83010a7e1552420c015071e20ee079880f8262029a172c01304120b94079480780220d2a3fec17702f2043408385610f551fee0be81770e6e083441b47e782ee05e441c81050fcd1ece0bb81790f651dbe0be81770e6e0e441c4883709fe20ba3b3c17702f205ec3b381050edd0a2e484813101dd0a1e0be816d02f205ec3f187fd0ff61ccc3b587f9050e0a2c2d08273041a0e4432d86c30a251fae3fd810310a11fa6081845b10a51dd60bb817902f61dd4081876a8faf033c1368d0b02b91f360bb81790aca157442d47c382ee05e42ad87b38fd220ea3c7c1e91a191e2e1f08d188ef70c9c1958771865a0f6c697476983b206023afc72519d91d6e0208d028eb30c3c1988c6889f7109c07e448783d6134427d40dd81ba121c0b34757816234c4059427b84f6155a3a6c03f00051cfe02180028e5b098463e472586520e5419544b38966074238bc6970c3917ae65b85eb190e032c08382268e0f001c0028cde8e070f1c672465389a212fa30ac3c9075117e60068c7288ab0c3467840c5885e12bc25380c507461114043817d02ee05e401b85f900e2001c09182851362266c4e0845512d917e60e989b1133627042fc896c8c0f001c03945f9879208b447c4455845a0f2442244158b1e141a1e8c4af0972129c25a894d009a00341a68925067a01ba171c17d02f608de0068030835708bc47541a387c6091c4cb415990fa089a062c03702ee0bcc062817905f6275c09dc0bb101e2712080c22d044d03b60bb817b01721faa062c0431321021e01e893c80df12d40be8179095e05ec037872d0e4a021c06083d90ead021e0be817700de1ce40bd872502f21cb449e800d000e001418082fb060a0bcc493892112d6210411b80ed07a2021c3ab895908aa105406f813b05c603140ac895b08f2048c0d5875e818b05f438181770e7205ec39281790e5a05b408080c50f9a09c40d182ab01de0b962fd865285c7184c30a8cc70bf604fc17380ee8357150c65f413b85c60b942fc813e81db05f40bb873902f21cb4092875b020a256a043c301127a0bec179830510820034493800500de25ac043819d12c206640c981e5034605f40bb873902f61c940768007046e248438181790e5a05b41e8875708aa04ec64087cd18ca0aac0bf813f0c1e0bac16081ca827705e40be806f0e5a24f4003823707a21d5c22a830105f60bcc1828841001a249c002896b010e06744b08199032605dc39c817b0e4a033c3a681010276181c3088041128607dc4f1875f02b711e4166815a810f05f40bb873902f61c94067874d05f60c0418282f310821cfc06281ab0322025c3a38087128508de0be81770e7205ec39280e10eb203444ac40c5861a05f40bc85af1a4232441a787c3030101fe18688fc80df25b44e0899b127a0034498817b02ee1c5c3b881790ed224f4062810100fe0c0417d87b3062a197c33385d10bde006c0648209055605fc3bd806f0f1e11641c6813d1132028a062c005000e) (ReplayFast.packedGroup 6 0x1274236882f027e04d441b413f8986237a05fc17702fa1cdc093817909720c1409f87fb040e080c405881109be20b41c680bf01e504fe049817702f21e6c228817d0e6e03bc093876704e6168c0b6813f0f5a053c079838d07220e244168837105e137c26d821510161ecc40882af0af60b2c6a940f3824e024c0bb81790f5a053c237879b08a203bc3b384190b4605b417d84af0a661bd433f80f30f65053e17d84af0ab2160c3e1413f812605dc0bc879b08a203bc093876704e610642d1813f02ee05e43cd817d0e6e12d40b684b9060a053c41b851b026a13ac3b78501105e170c24e88110cf2179c2ff883b010a0dac420801106320d2c415414f860205b41828391093a20ec00881b4827f05dc09380930ece03bc25382f3092610c4236846b105e20cc09a8837027e234c2ce413f82ee05e43cd817d0e6e09cc20c84b5097213ac48488550d821b0c47c883b100e20aa09ac4b9060a13fc28d40ef824e024c077810702ee0414155883881df024c09384b50602155c0774133880a0ca2077c17702f21f9c08687a88127049c0be817901261f8c39980ef040e08343de84d90ff104260a581530d2a03c2077c179012603bc084807d02ee1e940be873301021f2404187f302660c14179850503fd042607782fb095e04242ac8582821305ec0bc80930ed605f4399810900261ed40088301060a06d2084c4b506020424143817902fa024c399813502ee1e940bd876b06020bcc2e680cd019e099c3ec410982f205f40498733026a02942ef86f90bca1f8c0bb87a5058205ec3b581270a5604243f585cd019e03440a787d90fee16242a187ac821303bc0bc80930fc605dc3d282c102da042409f82eb0546138c3de413f82f2024c3f181270b4a13543fc410982f605e4049876b04da1f6429f813281df04d40bc80930fc6049c0bb87a502120b040be873310b603bc2478457027e05543d6857303ba0b9405285df05161be417a42e582f605e43b5817d0e661c3400a8d2113950a2e0bc80930fc6216c15385a102ee1e94160817b0ed612d4180816d0bca0bac13982878aaa1faa0eec17702f2024c3d2817d0e66129c25c807d01061fcc1bf809302f205dc3d2817d0e66020c3f980810f92049c0aa87ad027e04d43f184eb0a06178c37e87f882ab05e40bb812710b603bc22b87f101261e940be8733094e0bcc0aa87f303ba02043e48505125a166a0eec09302f205543f9885b01de114c3fa8177024e115c3f8848f0fc60a9c2d081350f4a0b040bd876b02fa1ccc0b687d70fb214fc3f5827307560bac2e48619014a0574008801501a21fbc3fb83230d3105560bc809310b603bc22987f502ee049c22b87f1091e1f8c15385a1026a1e94160817b0ed605f4399816d01061f5c3ec853f0fd609cc1d585c9014a028c00a804d07361fba09fc17901261f8c149812681df05e404987e310b60a9c2d0813502ee1e94160817b0ed605f4399812702da04fc2ae87ad01de1fcc04184770fae171c3ec853f0fd503be2ac84a705e605dc0bc812710b6024c3f1855d0f5a166c27584b5060203bc2ab8286827f05e404987e3054e16840bb87a5058205ec3b58127096a0c040b6857b0dd61bdc37c865b04da09cc3ec87eb0a7e1eb423c8886826b05e404987e302ee1e94160817b0ed605f43998127096a05b424d8497071a0e441c487f10ff21fcc26f84db10b60ac4077857b0dee196c136827305161f62077c127094e05dc0bc82f30ab215743d684ff0b35024e0938093026a04fc14480ee827f05f40bb81270126040c39e81790b4a16843fc885309b61374424807700aa247a09ac17d02ee049c04981030e7a129c0bc82f3040e080c106880b102a1fe426e81350a0204e62ba859a826b05f40bb81270126040c39e820d0ff205e4103880b09ba216c2b984ad051a26ea077c177024e024c08182a50eea05b40bc82fb095e03bc2488413083221343f5880f10121eb432d88990ab2160c3e640ef82ee049c04981030eea05e4077826d04e620a43f5853f0f5a04cc42d87e90f9a19fc37586f9026a11cc426854110a104d62c4852b10a104ce17d84af01e715dc2c140ef82fa05dc093809302061cf41528775096a05b425c83ab0cb61944175863b0cea1af437b8cc70bfa23e4421813305ca03bc09c8659026a0b9c0794139824e024c081817702fa1cf415284b9060a123c09c85130ff2146c09f885b0af612b427f85010eaa212a09fc17d02ee049c04981030e7a0a943ba817909ba136c405884900a607743ff887106b104e603e8177024e024c08184a7097213ac1b2837f109503be0b68093054a1944099865b0dee0eac35e85c902fa05dc09381030e7a129c0bc82f301de028c247805300aa202c3f884e709be216c3fc857b10aa156425684eb0b3504ce0be8177024e024c081873d054a05e41c683910fe21fe426d84df10b6202c02986ec81df0eac32c85c90272028a049c17b0f1a0aac3f584190b460ba4099817d0ea205dc41a812702da024c478820d072205540a8814d05920b142e6888f0faa00440098d6310c9024e0bb8835024e05e425c830501260b3416487ad111e02fe280851a81270aac3f585a305d203bc099817d0ea205b40bc84b9060a146c049865b027e1bdc4418053128201dc26d885b08b615f2049c17b0f1a0aac3f584190b46)))) (q (q (ReplayFast.packedGroup 6 0xcc456544919a3612445654493992231fc3498183062a131c2934491866232ba247c22f04662a22246c58f0a8d11e6311864308e3060c237c1991aa2089222dc33f064d114e0f484a488a30ccc18a438d865a0e34194444f87c20aa2158c62303050aae15882ab15a90ac61e382b086970d2c567444b81d2006a21acd610629104e18a8ce7063d0d96332838d06c90f5e198812687370e6c5574391861a0e4443343d588ba0a7a1cdc39b15610eae2a6899287372b2c1c7c19f061a0e3c1c881bb038e34ca1c8c6a90b8218940dc8180871f067c25288670c5a189c2df8c91038206021c6c3db05510dae648863d19190d966aa831486b308bc43c435787ae12a41ea434b879a2a2a17fc1830a42133217ac22f03050ba61f1875885cf0f6c66442e580860a34170c5bd19190b360cf833111d50b2e1ed82430a9a1522164c28d19190b1e15b84e885870a44219884485630f3454642af87c61cfc4e9412f81961efc09782ad83a601e2155c3c707922a3a154c31119c10486267812085170c34690426b8b3e09aa0bac1750a290a260b98560850f0b3c1334281808212ca013c047004d09b6021878e84a30c34640420d861a33d2051c20d0145083e18780028363003444e41af83620bfc0d7420981722162101c2df1ab907e622d867e83bb0b5c2e540a585aa029206ec2d901b906ce170848c82ab0c3c6af41538852245a0a8c2810f5d053e20f8948827f0a0448a413985aa32fa09ac5310999049e1e3810f9a760f843354109867a0c52079c27d01f5028e1c880a3131a2152077c3e7063d02fe1308196814f083c0fc40a58ada11fc2cd4093894e05dc0bc82f3024e024c0528107021a029c3d680f3017e123c249846d0f4203bc3d582a70af61bcc35e813902f205f40bb872709d613fc42a87a681df05dc0bc812701260294086810701e602fc249848f01de05ec3b1827302fa1c9c2d1816d09c21e7c271880b00ae0d5c33b8289021103ce17d84af0ab2160c3fe40bf824e0294144817702f2049c0778093014a041c0bd810d0ec610642d180f3021e202c15180bf089e11343d584e10f3d02fe37b817702da05e424e857b017e1eaa087c17902fa05dc393816d021e12741c683910f3e137c3d3410f82ee05e408740f381de049c04980a5020e05dc0bd8179021a1d8c139817d0e4e168c0b68109101603cc087c44f089a1eac273879e81e7049c0bc817701260294086816d01de168c083817d0e4e05ec3b182730212202c07984e30f55042615182070cb503ce077812701260294083817702f605e4086876304e610640be87270b4605b4153857b0cb61bd410682070a661e9c405838d09be1e7a053c0ef024e024c052810702ee05ec0bc810d0ec609cc20c817d0e4e168c0b6856508de0b0c05387ab089e0a9c2bd86f50dee14cc32d838d0722081c3cf87a709be202a053c0a50586024c237856501de049c083817702f605e4086876304e605f439385a3096a05b425c80a7089a1e7c26d84e70f4e202c10682a30a2a196c26087010f3a162c2c484ef0a5a0d0c3d083230f45029e0938093014a041c08680bf058611bc2b280ef02ee05ec0bc87630832043c2d1816d014e1e742e186f90d16162c2c4852b0a5a1e8c07983a3086903ce0bb81790e1212d4253840706461e8427a85c0817f05e40be81770e4e0e341c8879f09b61e9a053c0a50586024c237856501de049c083817702f605e4086876304e610640be87270b460c040b682f3002a0e3c2e1849d0df217fc2c480f10a5614bc06682670f310296077812701261d9c13984190b4605f40b68179017e11c4082872b014e1f941068391014a1edc079813f089e11343d984e70fb903ce0498127017e04140bc876702fa03ca052c1270126029405f810502f2112c3f084b5095e0f62079c72b096a12e40a740a582fa05e40498127017e041439580a70fca0e44106870b08e2042c077876704e610642d1816d02a60b1c2e1849d0a661ec432485e701e60bac15480a5026a1f0427685c0814b0424052413582f2024c09381050e16042c077876704e60c0418280110366358c2df81870faa190c067822704a103ce077812701261d9c20c817d02f202fc082872b014e1f941c885a308e205b424e85e704e6054c3d8820d02a20b2416280a50f821f540088d62814f05f40bc8093024e02fc082872b08e203bc3b382730832168c253817702da0bcc0aa80f3093a14cc2f386f503ba1edc10380a70fba136c09a87b3056215642ad86590f5a0b242cd85010f8107760aa817906020bec26e87b3055a09043e540a782fa05e439584b50972081c02b80a7029f004400a834d0fb504d60aa817909be136c158857b0f6503ce0498127017e04140bc817d0e5603bc3b382730b4605dc1c683890fba1f7c26f87b7026a081c3d682cd029e03ca0aac179089e11343d984db0fb9054e0098209027f042424e85e7014903ce0be81790e5605b424b838d0fba137c26d82b10f66196c37b857a817f03bc09380930ece09cc25a817d02ee05e425787370f3602fc4028013027e03cc1c68391105a20dc26f880b055e014c34783d9106104fe0bb80bf100a05f439b80ef0126049c25382f3027e0e341c8876f105a20dc2cd84db0ae904fe3b3817702fa1cdc009820902f21e6c22882730832168c0b6883b0d86) (q (ReplayFast.packedGroup 6 0x321c55a8a8b044a034c064411d891e04741d7841b03660f6422f846908ce02b428d84e903a6061431186210bda321c55a8227050a04fc023812a827f267415084ed1516032c0648ab5044a033c4118107154d02b60ef807709d202b41a4411d84020eec46088bb01763374553899d051a207c11381050c8617b40658a8a81a301ac1cd8215155e123c08e83bd076a002400380bb03660a0c1bd80d105b604fc14c82f703c20ad41338079032a08661a78199041904fe141816504320f642118427084a04fa16dc1f5032e0b6c286421986ba11a423380790aea1364285850703ea1662068c1b305060dec068823f0b1e136a068c1b305060dec0b2848f061a024c10c83d90846109c21285150a92264c27682430a5a14cc052831b103603443c040a5891e208405288ca843313741ae846908ce086420782bd0b2a0e1414e4283893e12841ec41b3895612c41ec411d873608540358aaf091e04741d7841b07b2127c25584af08be11a4233840d06f606cc0138283047e10762c7856e8507137415084ed1516103c2a185950a7a0af414e828304fa0652141c283033206a40c186230bda03240758a06857b078415e440f89ba143428381f509b20af403b829d06920e1612b82c783520652150c81911621f2c0828aa6823b08540358aaf091e0eec46080bb133a207c05288ad047e047416388bb09b612142c88569081a0a64463840f083a0a8415a85a1116a1f3c1c2858c89b7141c26a856e858f120c27b411d877602ec11f83eb07ee13dc16382e30b1e32a2052c10d154d01ae1cd8215155e123c03580a5023a136c1d884b30846109426fc4df1532138455e44db8402123c18683b9117e22ec05d84e7154e0c6c39f846f8cce0c5208ec48f061a0eb423d840d09ce2b2c20e833111690296247846f09de0ec422e84b3096212842118427084a0dec26e80a51a8a222c05981b309b604e408e850709af135c26c8076836705ac0d982dd0a19136e023848f024605042c1851509b62a4c1478aa089b70c3429684db0a6614fc4528cab0a6114fe18d83e711d62b640d28a0a8a672acc17e8ac68a631e1c4678a8b11a203ac2ae8a0c8a2b22bc45588a90a2a0c6c54b40a586f6137422e848f1ab2126405282850272143428381f509ae136414c82b500ee1d5c0cc81830a3f18846438227156902960528591027f04fc54e8a9b153e13b42a788b2827f14b426d8515027e229440b80d10ef904fe13382f704ea051428f813f1006206c41284c706362afa09fc0d10eca1e243c0813f0eed147e45b8821119a218409f87d08a2b22bc40c80d10efd13be1dc84f50012001c05d84ef0272143428381f509ae136414c82b500f113be24c88bf115a13b426184ef01f6228c25484a104ee111c13382db01491266240816481f722b427688bf098613bc07d446f875a11ec27a840d0952103c20e841f084222d446287850932222c27f846f157d12660b985a3075a22ec1c283b309d6267424c881f0ab211dc28a81390ad6232428388c70bc6135c37f88b908ae14ca28ac8ad09da033c45180a50b22099c17b8275028a217c3e7813f898e040c55440a58a0e13542b8406b87360854557848f00d604fc1d8845d096612c425a84a10846109c212837b0a92151412e81b30a2a02942cd8d450a3e14be276852d19ba0a34553452d917a207406887828a3f22bc40c877f11522b2c0688331152d14562a4825704ba090c4c984471116137414e80b303c2050403b8513869e0c5c3338c5d1569137628c81f10a1504fe18683b90012001c05d813f040222ec66e8aa700860a3415dc5bd044d04fe27a8513027e08fc2c78993082a332426e827909ae136466682bb00f104fe0b288bf115a13b409f84ef098612a407dc0fb1145144e25085930a0b152c4b78544827f22fc0b28447098604fc4c944f588fa13da035c215155e123c18683ad00d6080445d8cdd159613fc4458aa7051a22b411380a5190e232464a84f5159913fe1a388b506620cf4502406b87d611ec1d684f700d60b1c171843b087208fa163c35b0a2e141c20a859505360784163406b87d60ecc23d83ad115a01ac255843b08c60d0c0b287cf116a207c0818aa906622a92035c4f709d60b8c1ad85170a0e105446181b3088e028c023874b024601ac0a0858309d113de275837b0a2e0e6446180a30e95136e26d8821019e1e1a277c8bf103e22b406a84ed95260a3454842e386860a7c17188b5125e255a273cac515822afc2688c9515861a7467244e187ce2b4226fc8b7119a2b2c1988ac30a9e2b1226ec5190a0d03ee13b80fa89b70354069876c80eb01cc15c807489871e14068881e89670ee425983bc8983267440f42df85be07fa247c48f151e08b455b44b388ba0f62256c1d300e912760c1849b8b5a188215dc2bb025215c224cc447094211ec27b446f8666282210ac39b08de2b2410a8ace892f199c238c6250c8a11c210acaaf091e085433386250c8a060c0cc81950486089455a4215891e0c5c18a834f065a0ca419383db042a1a041d3421599221a4c0c181850a5206640e98579032608542744491845e11c2237cac907362abc2488ac3151e2b5c1988ab7062a08b433388eb0c8a11ba248c39b155e2af4248848f1532125418a88eb0cce198c0cc8645195a06541218261044a2a243c58ab8892b) (ReplayFast.packedGroup 6 0x15f64718c848adb30f458d8b5b041a31122b5c3cd0c6503be43180ee8ad30f342494565807a076463a456195c602dc57841678916059a03dc36100f515761d8819f0c4e156e64884e080a308cc1e680cb00a20c5a2a2c58f0aed15060cf87688a7f07643df453d878e346a299c03b0466209a10ac30f042914c601e85348a5f17a431e427984f2098a296c28d0a3f07640ac4515816e2bb2289c3cb1a35140e1e389e6869308bc1a4450186b2326c1d844ff8c86089a052c231014913de33386250c8a061464684f5837a000a277c1e719b113b644b84e089cf1a4426644e1845a060a26fc8970305137601f85c089b301042e0408f9996023a26bc6430149130e14688f68637010c18d43a5861e0e92260c19f030512ce11684788763067c1d844b1832e09d40c944ab84360e0a24acd0f0c7d1176187874c881f0a340e743d1832a19040c943b3816e2baa1d8c24703190ebe12b8196875b03a4064439b95ca02dc5794385833200ba1c1c193032e09d40da4369972606845c042ff834a0bfa167c0eb059d0d761258cf6869709840ca42e784c20b9a1a4c62303090d061e385a88637000c2f5868907510bde0d28c7884330ccc4ec41e186660f1c0f040f38432128c25083430152001c07942e3866625d2167c3331a210b061e383c9163503ce0d880f300650af624f84ab06f10ab611983cd019233fc18b401b87920694075833d021227e400d421980120862152c339034a27ba150c3e3064104be0038009046604ba11fc5b1021108660548c8501320b740b342158b76346a106c3c9040f0cc40f0c31519ce077e1f1831e82bb127c254840882b70d7414f41459a720c5202ec23d00b904e619e8138827f134c5694139834a23aa038c17902fa01c208fc41b07b1043668d8333195d04161988103861a01a207dc33311d501761a5805c819f1cfc056c4d10d5101e668b89b9112901b612e81f5032d01ae39f867080cf0cfc018405d873601ac10a8aaf091e01e41008139096601741fd83f500c205ac03382f703c20adc1338197032a355c0cc88eb041a0cb41a783270a0613a2033c06103be0a6c2208d4d00c706cc0134061859e04fa02fc2ed05f20bdc13386dc80bb0854035839b155e01e41008139091e019c02384b307f626742a9805d00be0eb42348aa700c2018c3cb81071045018e08687d280c31f2c45881051031017e1dd88ad118a207c231806080bb12cc1fd8553008e26741fa83d9077622b4462881f088e017402f80618f9e040c5558aa90a9e2ab202fc04700c2051417682f70b02099c2b884e9032e140446a405d80c6136402f805d1172230c3e7874b054a1164081889a80cf0e6c10a806b155e01e410c8139042a01ac1cd8aaf00f2086425983fb0016003424780ad023e019c21d897e80cf03fc005800d043203e425983fb0aa60fd41ec815d1a9a22b43c288c506b605cc13985a31172019c440806d032e06544518211019e06d440f82ef02d501b645682a301fe27843dc8123103e232403282c102b61d2c30882070c9d019e26c84e300da019c46188c70f9e1d2c22b82a7113502b60068079091e0c3425980f907f6267408f80fb03660f64233846908be02b40598ab500ee074c0c289110c46092c3328ad90212282a07dc8ad0f0a207c06780fb110206f465b85ad156903ee0e9806d12222a8c3e74079891e002400380bb01722a9c15680fb054208fc0b1881f03be0be415a807900e20af41ad80b307d20b6e1a08328857b01e403887cf06b605f408284bb118103ee05c80bb01f60af2156c00700120ebc194832d062a199c3128d3707b211a40c2835d05590af645683b5118204342604219895212c4250815d8016057414f820187d234dc1dc415d87a2255a07dc49907660ec419488bf01f622b421584c309d904e605c83fd0965047e54e8a9b153e280c08ec1a51a59045e2688acc814b0a34113406b842a0e6c557848f00d602e4052811d077a0ee4259845d03660a0c25a842701c2038c121825b04aa05a46a288e5022e047c2898139015a0af414e413989c6160c03b82f90165047605c848f061a0ffc1f6811d03660f6422f846908ce02b428d84e903a6061427386230cca125418a411d84020c3445d8cdd159613fc4728aa709ce0cc414685ab044d029610a806b01720e6c05283bd077212cc0d98283084e0384071826104b605a46a281170b320dec28685071ab6135a052c39b042a01ac05c80cd155e123c1ff83ed07f202941d681b307b20dec257845f08d2119c26e811d008e239409580b3050a01dc0e9851f0309047616d84dd02d2034414e81e1057a13a4142823f09b614040cb8193048606640c18621190e088c55a40d184aa27dc0ca40a5877613d416d80a51a9a10ec2cc82e30a2e141a052c3bb09ea05a440f80a5027208fc28384390a2e0b8a052c3bb09ea22ec23b88ad058205743098617198e19f4052844908c2118c46387cf054e040c09e40a5917613ac171838306d101ae1cd8215155e01ac068811d077a0ed4004800701760294150821907b20d74234807884330a842478423084a137c2a4825d199a0be415a81ff00f208640c942a183c2077e6668299027f0b440cb40a585060594100848f014a0f6421184270a5e1452052c28302ca123c1ae846900f20a840e984ed014a061431186210bda))) (q (ReplayFast.packedGroup 6 0xa3402180cb861a0aea064c3c9175e2eac1188d3f0a4e0b0c06480cb044e09cc20c810703f2185437886810bf631fc08480f0805b09842028133032a00b40724289879216c2069c247199d00d6069803515f108560218205851a03761238d6481a700d4069821501ba0a24123803501a60c342df864318de081210ac04304290a2601a8b90840b0c242c541538652054c2a4415b861a16f206ec20502b600d45c380bb006a034c05e830d042a2e745c88aaf01ba180c5d64205840a056a111c14b051a088a140c4d111b50816020803501a60c3410289c90b7e320433386430c0208545c8814b051a350c08a8bb1085e0fec19483b5065a0c0a111c1eb09a20a02102c035017a2e720adc03501a62ea2097c35b02b501463778768806b081402882231612010c1e6830d0a660f34119830d000e16fc00185af0c66188c33385e9069e07ec18a80c9025e066419680e901d600d4500420581a60354028c051044604f618682e480a3088c069805106b218fc62c83b10b3d0146069805117b202ec5b5405184460914365822f08f219942f680d3040a160c1e6805101960c5c18a852908b20e2c159813d04f61832102c2050445091631286450921081611780d3061a16fc2d78c750c46190c36484790bd2060c11382251a2e165410282a3048a0f3424980c90a52149c2d082888c1f0f3464f460b879a172e07580c88447088c5fd44f1867a27ba111c60b09e2010c123830d0b7e18b432183b1164608b4146822289e32f7c30580ff09e2172c567830d0c1d0f4611383d10c7a06642ad45cb861a00fc0a585af0b66324458d84e103322f7c0ca81930486172a278c0bd185112ce2df84b286e731ac278436f86e60dbc14f461186e60caa305cb7d01a602ec61e446188c211122f2c30d0bc917ae0f384a4880318a4684436588020dc419542ab8b1e136c2b7837106da15fc14f40d381a60c342f582ab175e2abc1e3877b06ea2eb43058af88557034c2f5830d05560b043bd85b106ea189432286110c26185c5fc84d106ca194a30bc30d045e32340c28493037e33ba309cbf7045e0d640c1822519f62f6a308cc4b09a201a458d460f96fa03743018c4a85570e8c55a82ab159e16c411786250c8a060c11283590332090c0ca8ab08c1716b432945eb81a60b042f5437d899e0df2069c0bd173a2fbc05e8c29078e309411784930c7a1a041ac8225074e2f4406984790bda0324587460389a213722ffc03d14d117f63a685b08bd70c344e485b08bcf0c344e445e5800616c22f1c03f05151786186863289570a3c114409d921e0dd40fb8c7d1342177c255809c8bbf243c1ba81f718fa268404e802b064d173630181148b97079448345c987ca092c35f88948b8f1a1c36a45c3851a315a1f7c3ef05b516c63448667028916b61e4838d8cca1a1c0a2406987920c341c6806881bb002448781f718fa0dd406e809e8b47091c653451583ce16d226ecc61051a103c0db8c70866b0c3426e42cf83d216d2079c24b0a7502f607980bd172103ce07982cf017a144a167c0f3017a2fa405e82cf07922cfc5fb8bfb0662140c1198663059a23ac6568bbf03321e2c0ca826117f90b3e05e8b0881e70cd428a80bd01aa03fc0668319061e2fec5f48b0904660cc41e682cf062a10d42998a270cce0d84534845d01e62ad228ac0bd17ed0cd605e8b09066a2fa2289cb3f0a0302e45fa446d967e02dc5b843c5833e34ca19bc2331611035606a8bf4866b08345fb40d581762dc205ec0d5017a2e5a150c3cb161902f605e80b70542035418782e516e502f605e80d516910a8606a8c18837b19d432b41a38a2a2b7a05ec0d5061e16b411680bd03460b942cf8501179212cc2df82a1030a07040de8c8e854318846488c870b45068e05e85ad045a03541878c45183e02ec2ae8b7d17be010c14685bf018f188c321818319f6088a05ec5ad01aa02f40d1851317921a1c25940bd8b5a03341d180bd01fe0f8c11680d5061e31144e1855d17be12cc33785ed0d0e0a8418f80c71a3605bc2368337066a0f142e1868b086e0a3c2698c8a8b5b03545864595960602ec57640d5861e03542ca83310b5a2be41e68231062a199c3328645097e089c0e4820e8b5b03545d7459581aa2eaa2b6cb31016e2d92034c3c900d108565d480bb16c905ce1e482a881ab165410a80d5045a05c414681730ada0f3464685ab892618f22b6cb5b017230f20b9cb57017230e20b8c171017602e4594417196f202dc5aa40c782e205cc063440f8086103a06ac0cd0b2a08b4187856d01fe010c146873f05ca02f42df8cb70ce2199c62286430c060cc4111831f062a0f6c06a83bf022a10bc1da456d819a16541168215061e15b41e6859f092618f42d785a399de0724646459f96f602ec61c456d96fa02ec2b6459b964202e45744599962a02e45704595842a0c3c2c182e51635160e58a80bb15dd08561878583045a0f2410a8331062a199c33286250c8a12fc18dc185037e089a10ac583045a0f2410a830f16ae02dc18d8b7a8b07165458b8b1b078e08bc249863d191a0a342c1459596360f1c1178215842a346c3408689192219140c281bd044d164e56e80b915f5164619881de8b1b2ed405c8b348b172ed405d8b668ac3162c2b080b915b5162e07f80bb0ac116261878c6d03bd160e57780b715c1) (q (ReplayFast.packedGroup 6 0xc1417d81e3006e011c02284fd040600c422384e3094e12e4257846108e60c9c1bf80a70816111420e40a7865205f40bd8031088e138c0e982f301960fec0538385067a24ac0f38792870b16a40d28550840712d40be84b902f60cb41a683850b51032e253817d060a05ec018832706520e0c1fd81e5040615c414280cb039511ce25a817d097205ec1a18031092a16a40d2893088c3074c18282fb03c627040028037008e011427e84b5094e05f40bb84b902f603841ed846101da0ffc1a1837b006212542d48315034a11cc32f8939112624ea230c4a7095e111423044fd933e25144d1895d079a0c340be817b047e272449486670c1200c2223c4a7095e111c27e459b8532166a2d8cc77137915ae186856a8b4b08840c7428b869e0a2a239c2f3014e11cc4a3895703422492239c17d02ee11ca2a8c4b50602155c0be8177124a24dc49d89390a9e1d722a5c17d02f600c228dc1e7031513f604982fb05e60a6a24ac92f126e0ccc4ea4473902611cc3a380890e7111ce0be81770bb5118625a84a702ee0bec25c82f30126009c14c425384a6154221bc331082510c621283b88423065410881968853069c0f781928843108421383b8883f106c233829e8833011c223416585b2038c0b2411b8caa1a3421b41198236046400542638326098a207c3110b7d102669381a119b613c208ac03f02290f0e5b28bb308662ea21e0c4a908850e8635a84fc82cf025c0b3809a87130e8428d435b8852154a18ec30d03450c2601c85e88223091c08886290cd50176026805c84d711cc13542c9861e16fa15bc3110d0905d62d2817485670c3c18e42af89a618d2102c4d3083107d60f484d1197507160f38041019104462e080dd038a0322035c30d022201ac088830d03ea0aba035c06b0b2106de1258494822304440db413d88c215c2088c205027a0c3408883c70bf60aca088c13d040a0c345678baf0e9a04442d84205827a0c3404e8603061a1cfc1448b1883eb0f2458b413d861a19fc186813d040906de0db8c2518560b2461441b786120c340db803f196e321c1ad874d01fe03341d18c2d051a02b41ac8229184e10bc121858f0aee15bc2a58547056e107c14c840903ea120c28641b786120c3455e8043051a0e2461384d1015a06dc207438998fa090c3094309861a08545e8422b878e1792088c30d007e16bc6488c8119960f041e1874d0512052c2fd83090486065c0ca81e5033216dc045818103060e24115822106b20444218897700a61a9a184c03f0611103e26880ad0b8a103a33fc215170d0c262df8643061119f61e48b008b130ccc2c44205808608145ef42cb878e08bc29383a70596089233cc2491a1119de2688c26848b0f1c12289d28b7b010c2de8d288ceb0c34067466b848e1a842e08c8918b2070c0c7465b8c46190c18d4495892a350a32cc9b90a71195e12e81f3032d077e19681de8ca30f841d3446f841e11ba327c4d311b519262698c2c8c8300e4534463b89a2134c62740b3843602ca2cbc4850b2d01a6034863389a22fe2034c069161118a60e481c70b690f4611683d08c330f3467243d180860a341e846178ba227ba0adc28d02b6350a0d1c4d10345184e1868d6485ab133c16a460d990e134464a45fd89a201a22fdc3c7048a16c22e6c28d0b9909b6268826c8817129c25a840b0ebd17d61248ca68bd331ac65345cd849214522e4c4d1189916b61e38c508b43052c483459f89a22f722cec0eb01b1166e22280928b2b134c5f14593848e163611682250c8a0a222c5c4d3188104560a58114836f17140db4583878e323432285b08ac307ac0e8455b89a62c7a167c247059d05161e38144859f0a3c167453b833e156a299c3cd187913d63128645030a13d41134501845a11c414444c389a60a3c42b449b89a62d7a245c645051e089a236cb5f099e2d6222cc4d116b106de0db81d08833010c43d43b3893613821cdc22d061a0dce23886a8860700fc0a58303196d0d6e219829106b300fc0a585cd196d0c0e2fa80da85ab3254369853a85930f1c2e442b38bfa2aba128c5bd1a85068e350824f18b2222204ac2d50b3900b601680bf012a244c245894e82e30a3c6a140cb98ca0942064c24718f500d605e80c9161e032405e80cb006a02dc5ba4035817a00d40648b4e819702f406580c917dd032e06480bd02e2032c6184171856602e406480bd059208b40d183c902e230a20d1c22d034630ba164c0c9017a0b22065c043051a032a164c043051a032c5d142bb84622e8a159c0c9006a02f45a880c9006a02f45978b53045a068e1e68171892618f416440c981922c24064803508da010c0d18170812b244c0168095017d0a8e202890e82e30324280817084e70f2408486c50ccd0956312828883f3067c1b941a3879217920b8c0c9006a2cfa064c035019205c42b081f9016e0ecc57981a315e907e601a80c902e215840fc839b15d2068e1e3822f0b6218941228183033e068a0fcc03515ba05c60fc822d02e20a2432282270c4a06140df806882e3032401a817083f3032401a856c820f10142a440e5861a194a064c0e5020e0f1c0648af9045e130c2d8410781922c6a078c255058d03960648035061a164c172859a819300d4021828d0196039414485ad0bde19143648227045a0322065c2310195039601a858d045a) (ReplayFast.packedGroup 6 0x111e19883691a0110b615c86b7028f0ad40a3437181c610b42a4429f86e20a7a212c5cf0be10c861f0886f0642197429088a081b7225406d841f8bee1b5a20cc1f31a4503be2a783e7049603ba1f9c3311a75075612781d481fb037c1f980fc88170e0403d890a87e30c3c19886b887bf001c1eac3fb02150f4e2dd83a6873b089429785ca86f701042b042dd845e0764488425b9a46096c16e80de86df067c12484de82d704940b5812a86db351c5d9436987b6352418a42db87e20b6a1afcd4b112903061ff80c112650d761fe810a84eb09d45ae83fd185509d61fd83ff169d042e08583bc843b087413a811286a7163c28442ed85da0be40ff40b1842602c21a8c47d06fd0d1612484ec86170a3c60842d38c220d120b4c48102d105ae169816a85731c1c6744073801a01143b082b900e50c1e1ae8d4285f72d6c598822f167d0bce1b4819d034a2f02156ca2306622892155c339067a2f9a14fc36d02610a760ce82408517076418340a383ce07a4051427f830a237418a416582ca05a213dcb1b045a2fea13bc27b0de509ae585822f1649080e306822684030a142ba40518cce18943308c65006e0764028405781c2039c213805683b7057c07041d5831e18ac06d41a9899e169a0d3c1a70352044a0e8c42f076d06460c58cb9064105f61ca839d0829005600a841e825f0054097417b802a0dba0bcc015055505de00a890082db005425d413b802a0c2a098c015053d044e00a829c82170054195847d0e4a0ee410083d4818b10940a8855704b2038a060c261032a152413f84250aad021e68e8576810b003436d407182be242c02cc0e100af09dc07e405387f6351200bc58f091a0644284401592da015c02c80c5002e24c44e084af00a612d44f283d9069e00540bb817b079a03ac15687910ee6042c4c5405993822794029834f0ad625b202bc4b902fa12bc029835f001a05ec0388031065a00dc4e0828b00a5005e02984b5094e05f40bb8179097212bc1af8017004e001c36c405380a6270202ac1990ed1014e060811300aa0c340428559002a12d40b684af08160d441a98923132225b400b805300060f644f286891a9a0f344eb83a70c2a11d41ef811a80ab0134043405380aa05f40bb817900ae1e7c029873a80af05f40bb817900b2015c3934113802e030425a84af07b200ec0be817912da27942058131079a0f4c398405582fa05dc0bc880d0f2a015439a40ed807a07646958768818305f40bc801700ee24f2049c3e3056d021609d82fb05e60a6c04984a702ee05e42578203088e048c0608419127a26c400b89f308c2254c269828f002a024c062842f094e05b425c85bf0c6e190c37381cf03a212ac6a182270ace07540ed81e503d609ac04280ed13d60fec1bd4071801a01c40894015802a261a1e9c0570f7501c62728070879f08bc24e43b386c223b21c2c19d03050c160c78cb9063d090618781e398d6062a089c17d02f2003403940ed82fa05dc446883301021d3a042c17d02ee05e40f18749010a21fc02987c4810b0204042884681970c14661406f822618046404015936201bc00a80ed139d030602480ca80df12e425a801501da0d0c037854b04820e1406280b902ee05ec06080e080df00540bb817b0172037c1218385018a0c3c037896d199e0f3c1168331133d01be00a80ed097212d41a184af00de01341af801702fa05e43a187ed0ea6014c442438585f60bcc049829902ee05e400a80b9024a00140be817b01da0ecc01880170972129c25a8027009212e4253837b0482254c25784b906be05f40bc83850e8624f21d9c4b509720d0a180c6ad0c7d08ee11683b281830f6c053c30f0d710056053817702f6030405b80df04860052060c0a7095e12d41e982fb060208ec0604237833a31e207dc3c701f5029e05389e5046e25b2060c9fb018225c21e7c96b045a266211bc17702f6037c44f80e0818308c44ca817905f60bcc0bd8299051a1dfc45680c10f9500564e384b5060205f40bc82fb095e05ec4fd83cf12e208ec6378231079a190c3e7874b0f0a199418b831500aa0cb400a893f046e24d2230c30d1381102e4f2896d0ad627020f1c17d02ee078c205846100b21cd4044874088c305f40bb81790e520224393440b82ee05e402b808300aa1e520f1c40b00aa078a205c17d02f21d1402c872e870b05f40bb8753107e020c47f42038012080a182cc5b1a11090624a89c08407111c065813a83c705dc0bc87c701021e8209dc4a705f612bc179829b0886024a065c17702f20bec179813a814f129c17d84af05e602dc2cd401785f60c140f184e5002e05f40bc80090c0d005e4e084e5060a0bec0f1804d096a0c040be8179097212bc0bd8557014e01cc00681b5069a0f64120806f0196267c4fe893712e608cc1e68785002e1192065c30105f609040bc817b067a24a449c8927019608cc46284c708c9029e4ee81d3060a0bec0f189c1000a00dc02284fd096a0c040be84b902f6029c1df8203065a0d341a1802f033206b40c0861d13ca0f341e3897107720f6c1fd889312f5080e18082fb048212d42ab830d02fa0c140bd8031036a032c2d8893881970f3449381a5067a21742908872814f074c18282fb03c627040028037008a13f40be817b040600c40538925034a0cf42d440a7800a05f40bd81d31382))))) (q (q (q (ReplayFast.packedGroup 6 0x2aea009c30d02aa124c1fe8b4907f6306c20f821307b600441a6830d18320cb460d839f182a0d6c2a7889501b21c14366801309cd107e186824b17d106de14681b681b3036420f853884270c34188815507d2304a05acce900920e0404c821301691526098816d07f20ef20b7c16f19661672294c86719de06e448e405189a60142292c89113061492277c28f09dd14761e485e08813093c20445078d9e1a5c2a7851d0992161428785068a4b068426544f7845a1592257c1d9007a18942e286fa80e702a403944938622304a241c483013112262698a828603153c18084cc88af058c085438985a60d7e4818cfc8677058c337866506d20c7a0a9c15314d10c060b186b10d5e1994369835f06290b2e0c783610ac10a9e36385c71129054e536815314fd09de14684ae82a7297453d822f0602054c682863f0c7a1b3c2498569077e0f1c524816307720f6c44a8a4502a2292a0a9ca7b14ba054c0cf8199045e090c0ca82770ad2290a13bc30114f629740a9819f0332090c0ca8a5f0c7a1a0413b824b14ca054453184810d920b2a13bc30114f629740a9819f0332065452f830d149a0d7453184f70289054e0a983bf054d054e53d8a5d0602054c19d822f093a060c3108c87191a1a7431186650c3a1b3c648830d02c6115c1d183b9071209dc0b183b9065a0f3452283db04860c340cb83fb06ba0c9c2448a4b050a092c28e852519de158c2bc857114b1115e2a482a794f629741808153067608bc0c18621190e323434e86230cca0c3413bc3170a4e14a4153861b0abe115c13b857a8a930f341e38a4882a708bc0c186230cca187434b849d0486058c4758523077e15242bb83db077229c40ca81531a822a122bbc22f093a060c30e86970c46199429188eb077e15244ec8a4914de0efc0b183b907f6224c52545498486058c1c483b914c60924266854d0a910e261c482470496297c53183fb14c90e26121838914e2298c52a8249020e2a121c4c38906ba24cc52f824914e90e265268a5104920fec1c4430194ba08bc1868a7b066213dc2918473062a0efc180859b048615dc0cf8a428b3708bc0b18d05093a18fc0cf8c670b36298a180ca5d14f60cc418684f7062a0efc239852302c6168418083db07722922180c3011a09168652e8a7b06620c3427b8315077e148c117824319f215de0c1861d18ce1a5c266854d0a9e15dc2a4c1630a920ee4542459b877215de1ed8d0089ef297411784f68ac307941c0415182c60f52083c16318c605440834551865a04ca2a2cc671a01145e1e4822d11d504ae08f8469025513d61ed890a8197134c124828f019507560a581d489b7110449042ed861a13d215fc4650b1e10541f584db0a2e05b2137c3330a45094e29382bf04de094a12ac25509c10a6616882ed0531139601480de813f012404f436b86d6139229dc1a70325078e02081e703c514be01e85c08a430c34056448d83d60dec24686308a2b0a4c1d04239834208e202ac0550325142630b861c897b010455a427d84fa33ca219c43317fd0bc60cb84b107060bc413344b38a9e0f9412586591a2d08c600086a902b307240e0815882c700d425980b90a5e14842cd8509052e15745e48163052e14bc2908561097a0f420b1c163096614bc05c853b0aa200d42b08231051a14541238b4a846300d40b18bcd02c600d45cc852f0a76154401f857682c712cc2978521046202e405d853b0aa2151414b823d0ac2052c14682e50e1e058c38a4561896602ec01a8b728a8b12cc05c859a8967142429784b30a8a158418885210a76154401a8b97033e15742708b490c4602dc2df803f16e5152e0cf854a896714bc01a8c13062214ec2a88041006a12cc290459b806a2d22259c4b3172d15de25985208ad7134c60e4561806a304a2abc0f10225152e63b84e08a8b00d45e4453b8a7614ba067c311019d14ee2908035172e152c01a85450a762dca2a2c0350aae305c05b80bb17d22c345a48c130a120c4414b822d0aba15145e445578a9600d42ab80b717d22c345a48509013a2f242ae82968aaf152c01a8b730a5e2e5c29d85208a9700d405e8c0a8a7700d429d8c1301722d24284855d179202742a58c168a771424188822d006a0a342ab8227179214ec31e4557813a180c60b4551806a2aea2a5c4d107a1151623880ac852f00d45cb42798a8a33244c9829704f114be01a8be8887b10f420e4521806a2c3209ec3650b1e04f42a24509806a305227ec0411961139611782d28947098407342d3834a060a156c4a305a50a2e01e828a85570aac1564071816e01c211fc30d047d0dee268837a83b702dc0ed40b386ea0c9a015c39f005602ca1e9c31107a5137e0218b7a898f010c5b544bb851a317a13dc22f04f512e61e4844e85770aec5f88639171d12d62c085708713295c1238a6a843f087c1c442bb857608b41178b1085770aec57b44af8452103c32144a7845a2c72242c16d07790256242809484bb21f4646414f9a3e053a12bc25d04ae044a24ac0a70cce0da2246c03f0b410e86267837b03d60e8431844818cca1a1c0a24167808a02a40b341fb843223740fd447d852a15c223acb8317120cc45c2447386622762232c99300de3322218c00704c20dc21aec0b906b9053e18784be80df053c218896e807700ec0374395872a0e7c04c4461806a) (ReplayFast.packedGroup 6 0x79c2528bf705ca31120fcc5b1184906de69482e518a1066e2918c2882eb0f6c6aa8d40811f1344297408d86c613440f48041097e023c21181e3079a07e40db81d7058a1aec0cd85d9090e05d404644cd807a076426a81e70c5a18dc0c781cb0442116a047c04103ce023c1ce43ab875613320c8c36103ca06422eec22d0bb7092426e45c783d2171a051c4cb014600622e5c28d0b95175e1e38650826b083c1e686b30269172e11481890395171e268828a8b8312940dd80e6826f07a426881368b7f07641e240eb81d60ea22dec423015916ee021828d04b116de01f81f88b6700fc0db45b1833e078a1dac3f705060ed2184c249061116be26885a78086039a2d0c249045e13722a4c0b90a91167612484008b3707a4064427d84fa06d22cbc16319d5164e14784d902f5161612583548af7092c0bd435f86be26f22bcc3ef02f115de1178569861e11e22b2c4af015913664db84d88ac70e5c3128387190e12422b0cc7d048605ea138c22d04e1019e05780668abf0a3c26c4553861e190a2a5c24b09b901ee62c8c670b1e06340c5824303ca332403d850c88ff11fc28240eb995a0e62058c0eb01621de2112c22d0449114e2298529861e18b2273c0030ccd09660f484e6820f10140998107132609646414001800214a227bc00109ed14e6000869e8a5f00042974537800221b2292c0010a95078e00081e28803000420042f780020bda27ec0010dbd12ee00084ba8077000401d44e7800232c2128c00104a106a600081a88517000414544dd8002333a26cc00118bd0b8600082e089ab000447d44c9800216f2262c0010c050d6600083588193000406440d38002034a184c0010611071600081c4815b000405642d580020b5206ec00101b9085600082148987000426e41a38002068a25fc0010eb507e600081f889270004261430380020c0a23bc001114d0f1600083c488b7000463a444b80021592172c00105c91126000873e884f00043a644258002194a211c00113910df6000837c82430004090441f80021b9220bc00119a10f3600085b2873f00042d7439d800232021ccc001196d0e5e00086a8870f000464a4385800233ba1c0c0010d450dce00084be86cf000435040038002000a1adc0010b6d0d560008c88869b0004651432389aa0e5c0b6856e857f058c15f42b787c20ada11bc001046d0c3e00085be861b0004647430186620c02105c33104150a9e12481dc842f0cb425b41ab912a06161ed845680f32dcc03c8b7d078e2d9410b82a716ea06145bd8331040e2ca41a5819903562dc2153c30d16f9085e03c8b7316ca2dfc187824316fa085c5ba83e1054e2dea10bcb7d16fe01e45bd84810d92085c381430f96e62d9403c832303322df41878b75024e0cc45bd40e381be32840714323832a0612188c34b04c2038c0cc844a861f01e41588b70861b01e40c284810c46190c2488b7085630f1c117838d05610c1e0008193032a0794121837d13560b5217ec00109b10b361f08b06846706640c9819503ca090c29b4111800204420c2cb6b030a2dcc5b282fd16ea2df45778079078e08cc1668b7a85fb2dcc03c803516e22bbc11683c90b2616341448b29048617bc1d68c6285f308b41e4898885d7000443a41f58666049a03cc07916ea02f40fa427180020dca0facb7116f22d940fa807916ea0ee41df8b7b15de08b45b982cd06622dac24b8314830b2dfc5b28b6b16e209240008aef045a0894667863f18b2063c112863d192206e40c241f583ea2dca10bc22f16e107d65be807916ea2dec1ed81f4842700042ee420b9a821c5c0c14203877e040a0fac3311a0219a463f89d915dd077600081f4837b2c1c4818384836f00042f4417b80020bf203ccb7116f2115c5bd8b6507b60ff41fd8b2916fe092c03c8b7c82130424486889082cb0f341ce415787fa243a098c131053e116a0aac3610a4905360f5800109f900c62138423006105263258688826f000443340f98002080a070c16501c1039e00085c081b70e0468a886a81b30d441de40b1884203e2044c1b505de355a041c1eb03d22ac202cc05901cd0006186830f1816000418884571825020617c8217107901f62ce842513dd016e0a581b68043067c1a24001861a30541ed8155061a124c1fe8b4907f6306c0008c190a9e107c06c4001861a30541868c1902aa124c1fd82130aa601f4010830d000205540598abb09260fec60d854f0e36105c02d844907fa2d244df89c307b6058c22f841f0e3a036c1c58157037a0d5203ec05b061a055424983fb18360ff45a483db087215fc2b785750b0a0a141838be880b70004186815509260fec60d83fd16920fd410983db0262306460a85530a9e1c6c193817b072e0e6420f8abb0e421c1406d8719098a020438881dd0e2500861868c1d1832055424983fb1836084c60b85970b0e153c2a9872280270a3c1d0400182aa0c3424983fd16920fec60d841f06460cb41fa821307b630640098a2b067e30541ad81310a9e036c44a84490e3e03640a486d50d9a03a42eb8691099a13240cc8271070e082c1a680010e0a00bc041800501322aea000c30d14da0284010800100fa02240588712800311dc18689bf1386124c000830f15760d9c66a867b0c9a2dcc339814d06aa0bac09b805a869b0c34249800d12d200bc5b980a90296)) (q (ReplayFast.packedGroup 6 0xbc4139830304860844044819480cf25a403c835d04e6019c55a84c51599019e005803702160fd41f483db12d2052c18183cd048617cc108819701ae0a6416f80e900ce05dc0b680150ae509ce5ac84c5167d075603d8bad17622cc40f681d484db092c246426b933a12641de4241849205ea119c46d01cd07c608981f10a750776194832707d20a7a0e8cd4d008e047a0bac315084e199a090c3810da2153c2c38121046605d20e5c88b00f106ee1df81d08103086c040419b89420ab2037c16300dd064602184ba81b30ff4195872501b105a6116826a81a712bc1cb4047808e02ec24f8143087605aa067cce9080a04cc0ed8025085601c2051c1a1067a028c44840c5848e0772061c645192d02c61f2824701a6105c06183d280f7031403d8c390162072c58b822d019e351405d816916ae0ffc623842d182905a612384ed033a13dc1a040cf816208b403d807909be0c3c26b407b819e09b40cd807b02c6067c0e58191033e010c2248535048219c40dd81691619033e03d80cf15c109b6067816300f6066c57081cb01622c3c10483fd07aa11044878b1d00f209b458c419b80f6066a0fcc28d00f102ae055809680f7033c0e580c50162067c01084e10c3a09cc03d81f918b2319c2768525094a090c02181e500f2102c13a8d4480f731645ae81b700f60a745a741f996aa30fc0fc8c3a84e7189405641f980f60a8c611419b818a2c52067c11101632fdc05880c517ea02ec03c8043078a0c3c31685c081632fa4084819b03f20c6406781cb030e2fdc0cf833114d217e40d78347144e03340588b0883f3066c5fb80cf039604245f7838b14d231cc58483df17d210245fe4109826a2fda067c0c50a262cfc0cd80cf03962fdc0cf8191019e066c5fb8135039607e40218135033e072c18c8a67008a17e400582ab0212288a0fcc04314d217e41778a2682d3067c19881690b51064603c84411a8a35341ed8190838f17e451341b1888210446a6419b818a2fd205ac3950169033e06281cb019e055e5fa8b3f17de055c5fc40cf97ee0314067807917ea2cfc1d28bee819f010c22940c582c6033c08884d5019e072c27d8137018a29b40fc800d14562c341168236818b04dc0cf80c50d56090418784f2826f067c00081c1038e1e4a062c0cf033e072c0d8819b062e09cc09b80c515c20a8c58c4317942e284411683c9068a23ac2a884da833728b419e839f18fe066a0d8c0cf039606c42fc8a53148e067c11683c9068a23ac2a88a80836300440cf8a6f008a0c5c11683c9036113ee26a80cf039630545ab84fb184a09741a044fb86822c5c0ce822d07920d144758551188d135609a80cf09ee2c5a1a0ca7b0bf228d211ac23512ce259432340cf819e072c5f48bf7026a0e2c00d8b08826b00f42df410992f20f32067c10903962cfc5fb8be9033e0cc41a08a69019e17e45138ce9161225e41e4865f08a1033e5fb819f00f2010c06783cd026a13545fe434197d207641a08bfa8797010c03c410982122fa20dcc3cb1831042658481cb07922fbc5fb819f037204241c541b98a820e343114109867a042413981b90b51136e51d85f915010e2e1c58a26899b0b8462844c18592190a216c2310bb50646024815f19d20ae42088065012e064404c4411857211a4216425d8822097205ac15f016910460ce8001038e07044da43b38462236c1d6c30f08b606fc27f423185da08c21c5c5f914d10c5e1d98a468363060c4758623065a17b41d681b0858b29a429f8bfa84bb097407342178332085a04ac56f012a15d214ec90f04ea2d541518c3e84bb14dc0dd829c844308bc12e41f998e629b20e5c163011906f65368085145503262948678811b023403c82c501922aec0fc8abd062e2b246a283db04422904545822d037a281c47281ca862f25544a88559151608b41e482ed0236196c434422189ee2a2a0fccabb159607e456484410412072a0fcc19f03f229040238ceb140e2a2c19e851683f3150431186650d0e051456741cb82222a620bfc11b0c450326162808d00f20e2c0f3804102fe032414e8241033e2d5c4728a3482ff05fc0f38041061e18b433c84a503f2311c26d8c3882ff010418786430c6e18b431181e709f6146c0c7831b02fe08840e5411b8cca1a1c18b8315074e046c1d443b399d628421c5c2c5076608b402084cd061e188c2608a7a823711ac22684110716046a27dc0410d550ece52384cd05890e961fe8d44858b2ad42d88bf6811b058c04682c485df0ccc00180a70cce0f6c6a48450842b0f6c1d941699a96340202bc20907fa10fc1dc80e100ae13ec1778168836f2d641d88c42818b0f3462c80c5033e353c2928b1c818b2c5c2ee8c46811b0e940db8215007e0f3404685d90bca01ec062819f16ae079c06440c587fe24cc06289928bcb00fc1e68c5903ce17342f0c4a5188d08561d281b703f2042c2e6821504e9172e142842f06b10e9601f83cd18b2172a0dbc1b7058b2b2c55a80430a4a2a2a0dbc2c5074a06da26acbf717f2067c03d43a5874a190c31b862d007e0f342e5808d0bb2135403d45d98b62310a2e5c5eb17ed06de1d286430c5a079c0db84a517ed13562e5828d02fe089a25fc2e518950b1625f82c5159112fe16285b11871121e1728c3c858b0b1455e8acb033e2aec55a82b1159d0b1601f840f0c5a) (q (ReplayFast.packedGroup 6 0x31e2118666811b02345ff4083851e134c186403189a613f2004c4d301cd001e1ae8031000e020c05d800907aa2ff2004c031167e2e440038bbf00f62ffc0048ab481072cfc5c88bbf156a01e4041815117f9020e01f830f0c5a093c6528bf6800f00c455a800700822fa45c8805b156a01045fb8d4d077e0c3c11f8623144e222c023c2c51611001e003803102a22ff455a807906ba011c59f405b8c9e2ffa023c03f079a115c1ed80d706c20c9c1968bf70a0e2fea018c35d006205445688abb1532092c557805d159e0b7452040318062011c1ae8b30808f011c05d83d50062016c0298083018e124c5f040c7818e0ff4194832d008e02ec018805b00a6020c14780410199031e01880470176016c029808309262cea041cbe318a608bc1ea8c5506de312202dc05b0082020a02dc031008e0d745af8d45088235341fa8b5b03a2294c0ec81b3044200541004047806201e401f80470522016c06383fd01720ca41ea832d099a033606680d917be3234321866513b22c0206cc553192d033660c85a11791031e1878643044e08b4570405b80f2011c01f8082808f00c403c803f008e014c5af8c5317c602e411783d50bb63152029c35d0065011e03c828d007e0c3c063835d05f500c6003804700b60f7c0668053176200c45d940cd87be033407084ef01b103861ef828f008200c418784a7018d03361ef8005017603340708c551a8a11046a683f502d611a408f40e18496010413d84dc815f08b458d405b808e001c02d8053176602ec1ea80311761014e5cb84411a9a014c1df8bb10082108c1288667050a0c542ba832d08ce077202dc1c5008e02ec02d83d5015e03660188be0815f02ec0058969006e00c401c8a8080b702ec1ea805b18aa092c4b48a8305ba314a02dc05b12d22a04253844a80b735141ed84410176092c0058037061e094436a8285010d011e023807908ae05441ed805b1761011e03c8047015e01ec01f830f0c5a0ec4624404780f2058c1ea8047030a0c0a023c03f061e188c121824b17c206540cc84e11639001e0038ab5000e00ae2de8bf88013093c2698400800f00ac566802b175a00ac0048007008e03645ac4047801200ac1ef8c4d0082152c1178c4a805716f455785bd0012001c01580d9153100ae2de800907be2b44125802b008e2b4c267821301bb08b4545402b822e00aa065c4d10025030e1388b1c815f00fc14880dc8143089c64383868117134c069408389a6164a01cc4d3007101462688564807307642dc8243055d00c6147804104a100260188009007202ec05c807900a22efc5fc8ab5172216dc5fb405180a22a642368335169101460508083175a2e1c0288bb2810700fc1e6839918b2321c041829101ba023c113408397c6168c62740398012022c01c8bad172229745578b8707aa0c245d84039801200c4057808b001200e45588acd0b8e290201cc08b001200c4061803917ba0f540658c4c80730f542678397197a00e40f685f50bc100e62678a610072020a061cbe3189e2a0c1ea830918a9022e0048031011602be5df8bff17f22ad40f683d517fa0df4057836119ae2cfa057c24f0351022e0048031011602bc5588a9915a62b3448c84cf07aa01e41cb8ad10522030a057c3d5011a02ba041cbdd0106157a057cbe3189e31545af8249123216cc03c408b801200c404580a195622b4c1678acc811700c4004808a811f08b4580408b8116023626982fc811704445f14051848e06a2015c563159d004e1388ae08013058c004803107aa002c01b802b00262eb45c88b31155e2ecc5d88cd7051e0d841d0401387aa019c045832906561c94196836106a20edc1df805100262aea028c3150cca1094627805114f9004e60b8c1b00263072045c3fd14a611b42b28b58805700ac5d68b91155e2ecc044c28f029900ae03383d5011600aa033ca6917fe2fe4267856480570c3c32186d5005631340b88c4e805700ac26780f30a5e2a02015c08f1505002604680b912d201e401883a30012144c2cc846d07a22cc2004c9690062023403c806706520cac392836106fe0d441da8009011200ac55a813f07a22a2a015c32d008602bc1ad830f0bc60794311834f0326066401584ad0301019e02183db07f6019a046c96900f200c41ea800b006e0234050832b0e4a0d441db83bf01420cac1b08329065a038455a8ad3027e164a070c175015f305c60d8515183902861fe8232811b0f54033808b87b6042a044cbad17222ec4146826d155d019e0338081827e039a033c303061e090c31b819703ca019c1028bfe80cf092c6268c5505220dea025c4cf0b2500c60b1800b02160f54018804b1a9a11041f4805787b2119c04a4047956201ec5574033966201ec59d403182c60f54033803107fa082448c843f08720384210854900ae24641fe80f5067e02bc192803313fe02040d6403180ce02240188d4d1a8a011c1f483d881132ac40468aae806301e4033808b01120f6c1de842f06b200fc187862d029609ac01881fd035e03a40418801051a0bcc513408b9662023459d4031877200fc0a5830f073a18b466580e901060d6c045836101420c94018833f090903a65ee8bf9036e2eb2044c30303aa2f841258bbe80cf25a4005803700ce022455d82811599022603c810b06ba0f5404440d7860626dc1ad408987b6) (ReplayFast.packedGroup 6 0x2ec408181b11765040e19984d1051e053c081841f07b606ea06fc3ff0861036e5d68b970296036a011c261017e0d2c06f82110046096c0af81fe82970a0401b803d0b2e297206fc2610696008c06f40db81b62eb2078c3db0621036e06d80f1172e2ea450d83cb0b122cc2078c0db172e2ea450d807907960ccc20780a7079a18dc1ed83e10ba22ec41888b8701e22e4206dcb971752286c19980b1155e036c598810b0219036e5cb8a1b06662ea406d8a1b0666053206dc15f07b60f840a5890b17622e1c121825f03d2257c1b080da829b0c7c3368cad02160e9a0a5c3db07c2128c5d8413d848633e44f7413382be34f448541318cde1092095c24309e904861ff83bc822f09841ff8370821f088c084c079008202241b688ec81eb131403c40ed807a2972074c48b072d02c61b180410565020619883c9021d017e19c815512e900e648780b307921dc2016c0490d6e017a012c44308c6048a010c22d0ad100760b18021003a2e440168079010a0094534402182c60082012c01d0211008600e8b91177e00b403c8085003a29a401080cb01a5008600e8be9135e26cc0038bf5005a15645fd83c702fe011a00ec02d00f200e40748021172e0094557801d1762033c0888b30803b00845cb802d00f200e40748035010a29740128aaf15f200f40c3852b049202c4598801d07b6265c5d7402588461a243338145175d00860168079007203a40108035010a009458b84f714f50096040807b033e04dc088802501da033c12a8ae081db2a0462a84d30a71020603d824902f6163458f402580f6067c0f18080804300e403d802d00f230740108c1b09262aec024802481d3001c6098ba9006a01ec0428c410b1629e414780ed033e30e2012cc15161a067c2ae823b1692090c09980b718c600940054021804200e601c802d00f2058c04280e901ea2e5c57c83c905120e3421180e5155e177c5d640f581c2058c00881bd09ee2c32074cbc9170e29840ec8bdf09020d22070c501014b17ec58d405183722c3201cc02d00f2001c5ec800718262ea40288c3b187200d40428a79007a00e462080a5187e0fbc1b281310afe10f2052c007187a08bc23886cb0c322c52028c007006a02140288a7880af07640e7402d814a00b45df8b910086015a016c0a501c203fc0168b3f07de001c2d380cb09a22fe404e813d02f2172c55a405780f6015a070c0a517fa2fdc5c880a517d203845fd83c70902153c36483370a4d02962d380e901c203d408b8baf0902190c0528af8822f01ec08a83c7056208bc0cf82c3189104562698c5281eb2e5c03d856a81e3170c5d640e981c203d40748b8717920a342c18bde81d303a40708b9700d62cc407882db01fe00b42aa800717562ec45d783c70a9e2be411e835711b103a607080e90bf62c6c144822d0c4a191418d40e981d2177c55d8c1501fe03842b5828d183208bc64686430c7a18143498115169200b460d82a119c9045660c84b3022a306c217857881d3038407485fb098a312a07ac0f509862e1a089c38d02170f2457c40f589860a341868bde81d3131460b40e1800e2ea42438bf481b309c458a40a1845a0282010cc1517d22e5c0108b0c803b057c0248ce903b6242c07a801d04ca0b5c04b400786ba054400340c389a22f2404e8c16810f01ec5cb406790ee0e5a02bc0cb01cd014e31d80318796039a003c00707460c6403384eb00a6055c0298bfd00ce014c02b8087018600c45df40cb89a62ffa018c24f000e243c1ed8bf717fe00c45fd40c3800e243c1ed80b3065a0dd46a683bf018601ec5c840c3978a2eec5e08bc3062a141c32f408780ce014c1e58bfd000e243c1ed80b3065a0dd45fb8bfb0a0e0f32029c06700a6021c061800707460c6414e824902f62d7a061c111010f014c02b8b3b01862f82029c06700ae021c0888052810f001c059832d1676021c0248d4d018a0efc1428be11a86190c33283151791021e0038be1098e243c1ed80b3065a0dd40438bcb02b62db2043cbdf00f2141c146863f1a85019e02b8067010e2d0c59c8b41019602ec0568cbd047228540428a4f0b8e2cb2065cb43164e010c12c8293168e01ec596408780ce2fe4033808700ae019c5df4087810e0c745fe408783462faa033c05700ce021c59e8b6316c22b9c0108b32810f019c5ae82a7010d031605d8d45088204ac6a6408780ce015c59d406780ae019c0888bdc80cf015c043811117c2032c6a2844107b61344033408780ae03140438be516de2f3c2908645014a2c12043c1a3010d032e0d180c384960362043c4c7010e0a045b4408789a20382033c24b0b0a0e1c14286d3010d015e003809d00ae2fe4003809d00ae313402b8007013a2d6402b8007013a310c6258bad0496345c31f86cf0355017e13381610259015e02b8b3f0196015e0618bfd0186015c08580e917d2001c03382f100be07940f781f3022609a45ff8587060e02b41be838706ce06642ea862506c21b4c34b86b5065613e41ed82d5049a2fdc5138b910242144427889bd0306075c11a406789d6222c03340c380ae045c02b80e901862ec208bc0e9049605ec5d9856318a5042e2d780788197032c59840578b5e01e46a68d4507d21104275805681e713641aa406780ce2e42074c4eb0c750386146858481b305ec5f140d789a6157a066c3bf00fd)))) (q (q (ReplayFast.packedGroup 6 0x309c26889cd13a203fc2ac8c0b06e6046c1e38c288143146410e813b096901d614a813b04ae0b1a02bc4290832155a016c02d00ae01d403c809f9342066463e8243051a08a431e8c9104f6060a03ac057134231f40fb801300ea195c1a9858f043a02662c0847c80eb015c04c802c80af00b402b8079098a12fa02bc01300ae014407f855900ea027c2688c430662081c697845907b6057c251409f86e604144ed89df023501d660b84d1084a0aa434383e300ea2d2202bc02d00ae01e414684c30b9213441f08c17189605243634057805a015c00940518582014202bc0a100ae172426883e1182e0914625405781fe156404f8271072e191402b85ad1835015e21486a5085e015c58d83c71a2e2d22050c0a10b92134460b8a3703ea312a050c3730ac619bc51c8c51059a306204fc44f13d227b460d8c4d0236109204cc071134231f40cc8243047607dc258804918fa268404b821b025210bc04f8361196a2c7203ac26102be128c10883db1a0e015e0af80750d6d00b600980e518fa26840fb802d0cae1cb41a9858f043a160420e8571085e0a541e58056805b31f41218099005a01e414682290c7e1b3c5d88bab175e0f8444a402d885207dc25889a118fa012409d802d00e2025c091801f023101c60fb8070813331f412181f7096226840da85190a160d845d88321175d024e26180788103087c03b405583ca015203ac0d1027501c60af8c9280cf0efc228401380ce004c01a8be9002600d42b58c1d051e0c3460c4067852e004a032c52f1505018607682c880b30a3c269802280af024c598403b851e015a00dc0e5173d004e00d8013013a30ec009809d00360184081401b8036004c04e803a8037006c584801b002601640528b0c804700f4033401b80260124005809d00ca008c02c8071003a289c5f48b3f00362fda038c01300b21404116801d1456307414782270c7a32441698c1480cb01c45848013013a18ec038801d163a2c6458f828f0b0a107c570842f00c901c6009801d013a18ec03a80a10132066c040807117fa0f9459f407180ca0f0403840a1865202661ed808182e62fa203ac013013a18ec1388059802600a604e802582062eb2009c013161e00940098649173a02045f74025802619245ce8b1304e22fca009c0131752162c03a40138052004c1e5802500b231f4121809909a61aaa04ccbff163e13041124059802600ee31d83cb0d55009603c865701ca0f0c0fb8c7d0e5a090c0124029802600a42c580308053004c1e5805300f231f4121827708660adc5fe402597662be4598829301e6286c01d816714b9004e014805918fa26841218199004a1cb404c824301420f8c009856b0196134c17c8b1e8143126c0094025804a016204ccb1504762fd2040c28f014101d658a827117e9016602c802900c330ec6208b1517ea08b414780f880b318ec014805900c2004e009807517ee30541cd8b1680eb0ba45f482711619004e0098b3e80c3195c024815f01fa09841a580230946069c272840301320de415e8393088601d408b405980b218ec030814b01562d5c5708b5d01022d22055c3e30af6311c3ac8c1a80b3057c31d80290092016409081ef01550486024815f01a204b4099890b032a139424140619892315460e8081163d01660af804900b2048435b8117024a0504030402f81520034017414b829a2fa2096c243025210bc096814b02f605365fe84b91611052e58f839b17fd04b660e8be919c60f8460d402980522ea2079c3e302dd00a60728025172203943968c7d048605ec57e8b9b176e083459b402583ee12c44d08c7d0092051c2148029025a099c143837705b20092014c04902be04a404b80f30052076a0a3c9a103ee01241c182f10436331202bc03d00ad019e0ec8066827b134c6024023804603f204dc657075e065c13183830436026a098c21306aa0a3c0b4412d9926027a030c061053504a60968129024904860798443094201c208bc15f00921adc0a3812480b3127c254840700b1040e2758103000e038a087c0b90241042605c81168207038c5d48af90bfa2e5a07ec15f04c2128c06880fc81eb001c5ce40e381ca2e72012c025005902fe13080bf0696084413e80e281e711ec22184a9080d039614b804b80962eb206fc33301b70d9c63380df063d02c66a3807880cb33a4032800e8097036c5cb804b166202c45578b9106c6043a058c0b1172203cc50d85f914ba00f42cd8b8701ea03941988baa81e70ccc07280790796112424a40e59a8a0f6c098831e81632e440588a1b0bf2297401e82c901c902c61998bb309a202c406fc3db04060ee2058c333059e2e1c18f86690cda173c6438af9027a12aa025cb9100962abc0f5836309a2036c0c8810880972e4405885f914ba00f4268804b00f20a342dd80f3170d012e06d80b10bf2297401e84d103622ecc0258b8703d2040a058cb9714360ccc06f80b1155d037e5cb80db01be2e1c5c881e914360ccc268819100f2040c0a68bb28207064403c828f0b6a32741218bb107fe242a06fcb9714360ccc06d8b9101be011408b800b1762052c081814d9a8a35341ed83bf0825052e5c884d117660a3c2c3810300ca10bc2b386e10dd2319c3228b07025608a2032c15f008a1adc15c82b500ca0a6c168809681bf037c081c67500f1037e50d8cd501be) (q (ReplayFast.packedGroup 6 0x19c4034805b00460b9c03040698006199c344867100c901860308b450a062d02032c0651806175c60040658a060fcc60340618b2214f4600402b8056015e0108041059211e411686230c86124458d4055807e072c32040358006199c0b18c4506620da4053402980ae2ad4010805700c200d405d8029144e2fa41998bfb00aa2fdc0d2833b0c461ac417f84cb01be10d42878361082a032a02acbfb17fa02346a68bf7077e0472014c061006a008402b8319144e2fa41998cc117f2015421a866f077e35340148372806b008402b8a2717d22fd45fd8065006a0f1c0fa865f012e2ff2033c4e708a1015e02b806700c200845038acf045e01a40418ad280d335141ed83891595015e010804108460b24333864300ae019c03080211472306422883bf1a9a04540734067804201a40c38a07159e2b240338aba80d3008402082c90c86015c2118667183230f451c82c108a1015e11780571919019e199822f01f609bc1e381e103ea34d40d286670cc60f74322869d191a094c682406180f2018455a80610042289c22e866717f62fa410c8b0880cb2fec5fa826f17d1018e273852280c301e403083cb0732321c14680dd044d01860108079007e018c17280611472058c1774063804201e403182e5187a01e417284270ce201e401a806b14722d6c16680bf18a1018e03c806185ca306202bc45b037e039a02ac36305c5014e26980e8809f00745134019867a174c3328019009e0c4a010c05300422e42029c05300422fba029c021156a2fec5fb8041003a289c19b82f6804300845ce8021157a008402085771851011e0d3890503e10086003802115922abc55d850115150086010800717520104023402180420104001839f18fe1a245d78145172d008602085770041011e2bb8c3c804f00fc1154023874e2fec1e38be88043008458d401b82c6004c01680270046006c319804700c629a2023c01b005a004c01380230c66034c072402782c6004c016801b004e032c5c88be901822cfc4d0819918fa090c5848047007a29a42fc8a27066601f44f783db0ba20ee432f8066804f006c072801317d200a4013804785920bbc3118a270bf229a402a828a804f00f404e401b82c6006c0168013004e01e41e5802301ca0a3400980c10046011c17283cd0ba2311458d84f7054a29fc2fc8a38808f11641868b5a804f004c016801b1a8a0fdc1f583db009211046a680c100460394003804707b203140d985f9025e15fc15e8143050a009c2b7809b0a8602440ca80770332074c0c082210c3a3114633835f1a0228aa023c013001f3354024800f085201d4062402383ee0d4c2c780bd0a1a11941f58322803702f400d85610045006e01180530bf226840cc8c7d0486006c023849d045e0452029c013005a006c01180571342066451e8c1d163e0ccc02940478a5e054a011c061008e006c31d828f004617e41388a4680c3011c2fc863b00c9015e0608b5e80a7142427040478036004c31d8271161a037c508401b805a039463e824300262ecc14782290c7e190c2e880470176006a023c0e50e5a2cc44d08199172e011c50d85f900c1011e19989ef15f100ee0038b12805b058c0168bfd00262e445fb800717de2fec01d8c7d1342090c0cc830117d100ee5fc8633015a01a43128046805b058c01d807900a6027c029803b00f201cc268828d1886312c1b58a370bf200b201dc01300761104024805703ee31f40388147096210a40944073872e1914146830d015e089a02bcd451a9a110404a841b0afe0f62029c03b0026001c5ce8bb101c62eac63e89a1017a090c0cc8b97175e0cc46a080ef0d662cc4322801f03f208a201dc013007602ec02980cb0061014e009803b00ae014c63e89a10486066411d855b0261014e05d805280af004c01d80b917622cc412580568077004c01d8b9100e6268406581990a7202760348a6880e7004c01d8b9117f22ffc26780ad0b8a0294034c00717de018e2fc8a2701be2fa201dc013000e00ec63e89a10486066402b80630c92045411784d30ad631541058c4880c708ec109822f1635015e5d78bb309a611dc57c403b8026001c071863b0ac618ec009800701c600ec2fc83970c8a001c02b828f02022c3450880df161d015e0038c2d183a037c51e403b8c76004c00380e3072e1714629803b14fd00a6268813c803f35146a6844102be06c41fc83ed00c5004e00980291752027461d801f17e900a6009809d0052015c070806880af2fa40148013030e30640618562805b08840ec8a7c805300a4009401b87960c3a009c16300262fd40168013003626840cc8c7d04860f3c61e402d80262ea200dc01317ea004c00d8c3b003f134406c40138026007c016807300ae2fba039c9a118fa07dc32b872d06a6163c050821d0a1a16041bb856f088a12a40ae850480af2fa45fe8bfb024e0cc45fb402d803e00b45f78bf909a22fec1b983970cca1a1c5f483c708aa14f4228834f167e289c02b84af00e629a2052ca6903b214e437181cc812f17446338333021a0c7c0788b3e805b03945c7401f805a007c04b89a1033231f41218079173a0a34114863d19220bd46144097803e01e40168b9d184e0a34268830d1851007e0098049014a07dc4d080a100e2025c0a3801f001502860fb84b1134231f432b83530b1e0282052c02d0026) (ReplayFast.packedGroup 6 0x4c01580bb1a9a11046a283eb001a0f64274841d08d2020203bc013007d01c657f822d177900c60148bbc8007000c018405d80060172037c0030a6101ae00186aa8003000c000406980060ba2033c0030619017e00185b880af000c1c34051800631c2027c003069900fe5e48b87177e00fc1d9404d80060e5a024c3cb0029010e0208014807f023c5df40398006236a01ac00306cd00be00183728053000c0274025800614d200bc07b004d005600180e68023001c0094003802e00440018bbf00062e1c001802f17be06fc170401180062e1c0e481c10029000e001801100f6156a001c003002300440888b90802300445984003804a000c0ce807b0b1618ec0288649007215aa012c025000608b40ac8236804b001c012807b00e10096001819d00f6134c5f681fb1811004601280110006058c03c84d3008600d402b803f00be0134003806717c600a42c5819d007300e40244067806a058c00880790086015c01f805f009a001c031806704562f7a033c07b04562eba031cbd900f62ea202fc0030666018c02f403f806a156c01f8b0080c7000c19980631a96029a031c0670005015e01a805680bf01fc1e48532804b009400b859e804b009403d863a80af15ac0438bc880a30974001404d80d22f4201fc07b15f100d600980c1005500be5ef8015045e072422d401180060044017803f006a2e1c03b8b00806b013403d8027000613445d6801f175200d45ce8b9700a20ccc02a8c98809b000c014804d04ba1922026c0030052067431d80350093078c09f403f80260424015402f805e18ca01ac04902be000c008805f00ad00be065802f172201ec5df872d005500be0658021004e01ec5df4015977e08845ef400d801a06cc1dd400d87760ef41418014800701bc001807b001a2e7400e8a1a801b01bc001807b172201bc001807b14362e5c03d8027030e00345d88111099200cc2b680790bf206c40268ba8801b01ec036833101ca02f40068ba9006a066418c8027030e0444019804d005e12dc07b803e809b01b4198807b00c2018c5d7400d80f6039401382bf0bf20d8403082b28007000c2698a3d0ad604540038649009a12240068083041e01f4035408380820f2c66a813e80fb199c3388460809b00a4225822f0195000e269806f147a00a42c58003091204d40354003800600743244003809a134c60e855b0052134c4f889f5000604dc03540038792000c28e80eb0d12199c22683a7062a11ac1ee832f109d01de1168159075901be03b80178056004c01080070036058c33b864908ca0afc63e89a10b1e0fac191806f002d01de2cf8a2100ee01f45108bd917b62f2433e8083074e0074341854517a1020e2ca8bc907b633241218bbf17be0f1c5c38bdb1a0a08bc2d5407d97c22f645ed8bc917be0f5c00e8bd080ef2f242ca80770796020c03e8be10117058c232407d8b2a01dc1e58083000e2f445ed833100fa0f9c59d80b9019a0ee2041c3db00fb001c5e883f117b501de5ed8bc91a8a0f6c6a683bf000e10dc5e84073833e067451f407189a62fca036c07b175501ae2698c4880d31924032c07b1739016e5d0807b1869002609b8008809f2e445f4803100b6013a02fc0450166243c1ca8d2480b706741c8403197de2fa45c8806b00da016c018836704ba236c5fa8a27000201a40548065167e0624435836100bd01ae5f4806b00db12f446d406b97220e8c1cb852f04ba112453480d5038d01a600083670332319c0ef84b680cb0d9c1758c6718b206640c784b703ca0cb42be406181da00f409b8a7a80ab319c02a812b160d017e62c8c6712ea085c0c5405d872e0e141b38cbd0d22319c02f405b8bfe14d202bc15f01660dd405a40198342006202acc6718b20b2c1714047821e24cc6ac84a108f611fa01fc17d068500d6198858f006a090c664854707b615344d38d00806b0634317862707b61a441d5402d807a083a002c0050189007e05b801e8037006c010402b805a0082009c0130041009e5578035175200845c3803f173a00ac5d78b97078e00840208b9101920c3c0018bb1084a1a245d683a9074e009c21783db00f2041c13c403f806a2ea40208b97175e0f1c5d5833108dd00d600380e30042001c5ce803502c6010401f8465042a0afa01fc163008200fc0f38b9101ae2eca01fc007171a2e0c23a84d301b500d60038b9d006a2e1c0f38b91172e2eac5d88331049217340588304806b00a45c880350082079c2ce80d7177100d61cb8645000e2e445c68b83171611d41478d43165602e406d4023800e2d3a010c02100462aba015c02905f900860158021004600d405e8bab0846199c3388446806b008c5cb402b80462eac0108023172e2ea4063833102160c52014c4d31765008e0118ab5006a00a4011802b007e222c569808b148100fe09f80928057008c55a802b006a008c010805d02a6011c6a683bf03b22b3c565822f007d011e0118079091e2a2c23c85ed0c1e2b3a01ac023156a008c5648021004600ac5678035159500fe198827e806b08bc24b850280572aec011c02300ae00a4010802b00aa00d45fb80030cce11cc584402b80ae2fa2011c05717ea00ac014802300ae008402082c9000619c4344866717d200fc0658372807f01942c7809900da011a011c02b00ae008403c8bf5007e000c5f486670d12))) (q (ReplayFast.packedGroup 5 0x1d45d54009822600ba003c005184a2e7403d80091859001601f80130007000c008800d000e00146088c0d172a00245e3400580060044018800d000e001400d800b00322f5a005c00f0016016a007c28f0012013c6194005800e000c5ce8003002200c40068007000a0164616400580060044018800512660efc1ff800d000e00740108bd717a6008c5588041047e022450f8bd50096003a011c0070066287c03881388043001c0068003002200c400e800512660efc010805b00862b1c019803b146608b409c40218006001c0048c24803b297c53b800914e5006e5c28ba704822e92008c003000e00ac060800517dd000e00d8003003a00fc5cb8035004e001401280ed079600cc02a8a1a8007001c0018010803b00440148011002e0074010804d007232f417681c30b4900860068c1c803b019c00b800d188a0e3c6104017851e00240338c448023006c01f400d801a0122007c08b008d002e09b8014800b005c00d80f5000a08b40038b0e800b005c0108007001600f40ec851f0a5a016402f82850486258c5bb8c37000a0142005c0071852005c010800f003a090c0ca81970332079401180450066002c0c186230c3e18842f68c65190e00446468285051e00b40028078805b001c519830b0c162c4a011c0070042060c30f862118ca321c0088c8d14b60a141478051000a29da00ec017004200740198152803b341432280170042003c003849d0332268400e8a290a4228ba00ec007181605945874017807e00b4007c00f0046285c00b803f04ba2cc200bc01b0045003e011801b007e003c013801700a62d3400e8a94801f00cc007405380720104118822d150d00c6003803080a3058c669404b82c60212019c1630bf1002e0b1800a805b0444014401f80f601ca00ec49300510066038805280230a34028400f80de294a006c03300f62eac008800d000e00cc031801f001e01ec00e80191432015c0888c87195a284c0678a1d192e0a1435b842f0c2a283a00cc03300f62e5c0198039006a00bc00c85d118b21a5c051401f805200ca007c0170022003418c800f17762ac42f3804c801b004401f802d017601ec00b8b9d0096007c6a28d4d083602ec220800d05061074206402d802200b4032803e8067004401f402d802200fc0088063010e01ec072801100da0174034804d005a00cc52e88e5143501d6072805d143500460c380130036001c5f7800f801e004401f400f807e004c05d807f00ea003c22f807c80eb074c2718013005635342208d45077e15d42b7841d050a150c10880750576038c1108c0f146204e4618400f802600ac007802080ff353408f8d4480fb) (q (ReplayFast.packedGroup 1 0x12000c015000e000c002801f0001001e0038003002e0012003c0290009000e0018077000e000c5d44007972e009c003803301da01aa003c009000e) (ReplayFast.packedGroup 0 0x40018015006e165a001c01500c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21631 : (runProg 6 (evenMask 217) (s21631,get4 s21631 0) p21631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h74 h85 h89 h101 h114 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s21631 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z5194,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1200 u85 85),(R Z6720 u89 89),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2232,(R (R (R Z7720 u89 89) u116 116) u122 122),Z2232,Z2232⟩,Z3445⟩,⟨⟨Z308,Z5436,Z308,Z308⟩,⟨(R u96 Z1458 96),(R (R Z7014 u37 37) u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2431 112),Z3697⟩,⟨⟨Z620,Z5764,Z620,Z620⟩,⟨(R u96 Z1653 96),(R (R (R Z7219 u37 37) u74 74) u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2822,Z3886⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6250 u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z2029 u101 101),(R (R Z7490 u82 82) u89 89),(R Z2029 u101 101),(R Z2029 u101 101)⟩,(R u118 Z3193 118),Z4981⟩⟩,⟨⟨⟨Z180,Z5241,Z180,Z180⟩,⟨Z1255,(R (R Z6810 u37 37) u101 101),Z1255,Z1255⟩,⟨(R u112 Z2275 112),(R (R Z7767 u98 98) u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3493⟩,⟨⟨Z353,Z5581,Z353,Z353⟩,⟨Z1519,Z7067,Z1519,Z1519⟩,(R u112 Z2473 112),Z3767⟩,⟨⟨Z663,(R Z5887 u74 74),Z663,Z663⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7275 u74 74) u122 122),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z2962,Z4711⟩,⟨⟨Z999,(R (R Z6380 u82 82) u116 116),Z999,Z999⟩,⟨(R u112 Z2076 112),(R (R Z7533 u82 82) u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5065⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5269,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R Z6893 u37 37) u101 101),(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨Z2340,(R (R Z7802 u37 37) u101 101),Z2340,Z2340⟩,Z3559⟩,⟨⟨Z472,Z5633,Z472,Z472⟩,⟨(R u32 Z1575 32),Z7141,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2645,Z3831⟩,⟨⟨Z705,(R Z6090 u122 122),Z705,Z705⟩,⟨Z1853,(R (R Z7347 u89 89) u116 116),Z1853,Z1853⟩,Z3035,Z4799⟩,⟨⟨(R u21 Z1052 21),(R (R (R Z6538 u37 37) u98 98) u101 101),(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z2138,(R (R Z7582 u89 89) u116 116),Z2138,Z2138⟩,Z3326,Z5104⟩⟩,⟨⟨⟨Z282,Z5346,Z282,Z282⟩,⟨Z1406,(R (R Z6963 u37 37) u101 101),Z1406,Z1406⟩,(R u112 Z2377 112),Z3635⟩,⟨⟨(R Z560 u67 67),Z5712,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1608 96),(R (R (R Z7180 u37 37) u74 74) u101 101),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u118 (R u114 Z2777 114) 118),Z3867⟩,⟨⟨Z764,(R Z6182 u74 74),Z764,Z764⟩,⟨Z1977,(R Z7384 u116 116),Z1977,Z1977⟩,Z3115,Z4868⟩,⟨⟨(R u118 Z1141 118),(R (R (R Z6608 u37 37) u101 101) u116 116),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2203,(R (R Z7610 u37 37) u101 101),Z2203,Z2203⟩,Z3394,Z5141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5203,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1218 32),(R Z6742 u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2237,(R (R Z7731 u89 89) u122 122),Z2237,Z2237⟩,Z3452⟩,⟨⟨Z320,Z5514,Z320,Z320⟩,⟨(R u21 Z1480 21),(R (R Z7042 u74 74) u89 89),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u112 Z2435 112),Z3706⟩,⟨⟨Z632,Z5788,Z632,Z632⟩,⟨(R u96 Z1657 96),(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2835 u115 115) u117 117),Z4123⟩,⟨⟨Z941,Z6288,Z941,Z941⟩,⟨(R u48 Z2039 48),(R (R Z7495 u82 82) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3234,Z4988⟩⟩,⟨⟨⟨Z184,Z5253,Z184,Z184⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6839 u98 98),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2285 112),(R (R (R Z7773 u37 37) u101 101) u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3500⟩,⟨⟨Z380,Z5598,Z380,Z380⟩,⟨(R u32 Z1530 32),(R Z7076 u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2477 112),Z3774⟩,⟨⟨Z668,(R Z5974 u82 82),Z668,Z668⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7299 u37 37) u101 101),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R (R Z2971 u50 50) u57 57),Z4754⟩,⟨⟨Z1023,(R Z6410 u98 98),Z1023,Z1023⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R Z7539 u37 37) u82 82) u101 101),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R u112 (R u96 Z3306 96) 112),Z5070⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5280,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1375,(R Z6910 u74 74),Z1375,Z1375⟩,⟨Z2348,(R (R (R Z7807 u37 37) u101 101) u116 116),Z2348,Z2348⟩,Z3572⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5637,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1580 32),(R (R Z7145 u37 37) u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z2649 u50 50) u51 51),Z3848⟩,⟨⟨Z724,Z6120,Z724,Z724⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R (R Z7354 u37 37) u98 98) u101 101),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R (R Z3049 u115 115) u121 121),Z4817⟩,⟨⟨(R u21 Z1062 21),(R (R Z6548 u98 98) u116 116),(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z2145,(R (R (R Z7589 u37 37) u98 98) u101 101),Z2145,Z2145⟩,Z3335,Z5110⟩⟩,⟨⟨⟨Z286,Z5370,Z286,Z286⟩,⟨Z1413,(R (R (R Z6984 u37 37) u89 89) u101 101),Z1413,Z1413⟩,(R u112 Z2387 112),Z3642⟩,⟨⟨Z565,Z5727,Z565,Z565⟩,⟨(R u32 Z1633 32),(R (R Z7185 u74 74) u122 122),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u118 (R Z2784 u117 117) 118),Z3872⟩,⟨⟨Z774,(R (R Z6192 u74 74) u89 89),Z774,Z774⟩,⟨(R Z2001 u37 37),(R Z7413 u98 98),(R Z2001 u37 37),(R Z2001 u37 37)⟩,Z3135,Z4911⟩,⟨⟨(R u21 Z1161 21),(R (R Z6621 u37 37) u101 101),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2217,(R (R (R (R Z7689 u37 37) u89 89) u98 98) u101 101),Z2217,Z2217⟩,Z3412,Z5146⟩⟩⟩,⟨⟨⟨⟨Z141,Z5224,Z141,Z141⟩,⟨(R u96 Z1232 96),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2247 48),(R Z7740 u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3460⟩,⟨⟨Z334,Z5543,Z334,Z334⟩,⟨Z1485,Z7053,Z1485,Z1485⟩,(R u48 Z2457 48),Z3758⟩,⟨⟨(R Z639 u9 9),Z5852,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7262 u74 74) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2847,Z4303⟩,⟨⟨Z967,(R (R Z6318 u37 37) u101 101),Z967,Z967⟩,⟨(R u48 Z2050 48),(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3252,Z5037⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5261,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1317,(R Z6853 u122 122),Z1317,Z1317⟩,⟨Z2308,(R (R Z7784 u116 116) u122 122),Z2308,Z2308⟩,Z3519⟩,⟨⟨Z403,Z5603,Z403,Z403⟩,⟨(R u32 Z1534 32),(R (R Z7099 u37 37) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2481 112),Z3799⟩,⟨⟨Z676,(R (R Z5998 u37 37) u101 101),Z676,Z676⟩,⟨Z1821,(R (R (R Z7312 u37 37) u82 82) u101 101),Z1821,Z1821⟩,Z3009,Z4761⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R (R (R Z6502 u37 37) u89 89) u101 101),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z2116,(R (R (R Z7544 u37 37) u82 82) u101 101),Z2116,Z2116⟩,Z3318,Z5077⟩⟩,⟨⟨⟨Z256,Z5304,Z256,Z256⟩,⟨Z1381,Z6923,Z1381,Z1381⟩,⟨(R u48 Z2352 48),(R (R (R Z7815 u37 37) u101 101) u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3615⟩,⟨⟨Z519,Z5642,Z519,Z519⟩,⟨(R u96 Z1600 96),(R (R Z7150 u37 37) u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u49 (R u21 Z2694 21) 49),Z3854⟩,⟨⟨Z738,(R (R Z6137 u37 37) u101 101),Z738,Z738⟩,⟨Z1937,(R Z7364 u116 116),Z1937,Z1937⟩,Z3077,Z4854⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R (R Z6571 u37 37) u101 101),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R Z7597 u37 37) u101 101),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3352,Z5121⟩⟩,⟨⟨⟨Z294,Z5375,Z294,Z294⟩,⟨(R u32 Z1430 32),Z7002,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2405 48),Z3651⟩,⟨⟨Z590,Z5743,Z590,Z590⟩,⟨(R u96 Z1645 96),(R Z7195 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2796,Z3876⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6206 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2020,(R (R (R Z7436 u37 37) u89 89) u101 101),Z2020,Z2020⟩,(R (R Z3153 u117 117) u121 121),Z4927⟩,⟨⟨Z1181,(R (R Z6625 u37 37) u101 101),Z1181,Z1181⟩,⟨Z2224,(R (R Z7702 u89 89) u122 122),Z2224,Z2224⟩,Z3422,Z5160⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5236,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),(R (R Z6796 u82 82) u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2261 48),(R (R (R (R Z7745 u37 37) u98 98) u101 101) u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3465⟩,⟨⟨(R Z348 u67 67),Z5559,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7060 u37 37) u101 101),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u48 Z2466 48),Z3762⟩,⟨⟨Z651,Z5870,Z651,Z651⟩,⟨Z1765,(R (R (R Z7268 u37 37) u74 74) u101 101),Z1765,Z1765⟩,(R u118 Z2870 118),Z4503⟩,⟨⟨Z989,(R (R Z6362 u82 82) u98 98),Z989,Z989⟩,⟨(R u112 Z2065 112),(R (R (R Z7528 u82 82) u98 98) u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3260,Z5061⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5265,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z6860 u37 37) u101 101) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨Z2327,(R (R (R Z7797 u37 37) u101 101) u116 116),Z2327,Z2327⟩,Z3525⟩,⟨⟨(R u65 Z447 65),Z5618,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1559 96),(R Z7126 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2485 112),Z3823⟩,⟨⟨Z680,(R Z6018 u122 122),Z680,Z680⟩,⟨Z1828,(R Z7321 u89 89),Z1828,Z1828⟩,(R (R Z3023 u51 51) u57 57),Z4774⟩,⟨⟨(R u21 Z1045 21),(R Z6528 u89 89),(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7566 u82 82),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3322,Z5092⟩⟩,⟨⟨⟨Z267,Z5336,Z267,Z267⟩,⟨Z1396,Z6931,Z1396,Z1396⟩,(R u48 Z2363 48),Z3619⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5661,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1604 96),(R Z7161 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u118 (R u114 Z2773 114) 118),Z3860⟩,⟨⟨Z747,(R Z6170 u74 74),Z747,Z747⟩,⟨(R Z1950 u54 54),(R (R Z7373 u37 37) u101 101),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3105,Z4862⟩,⟨⟨(R u21 Z1101 21),(R (R Z6604 u37 37) u101 101),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R Z7605 u37 37) u101 101),(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122)⟩,Z3384,Z5133⟩⟩,⟨⟨⟨Z298,Z5410,Z298,Z298⟩,⟨(R u96 Z1446 96),(R (R Z7009 u37 37) u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2411 48),Z3680⟩,⟨⟨(R Z613 u74 74),Z5748,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1649 96),(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2809 u51 51),Z3880⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6224 u74 74) u122 122),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z2024 u101 101),(R (R Z7461 u37 37) u101 101),(R Z2024 u101 101),(R Z2024 u101 101)⟩,Z3158,Z4942⟩,⟨⟨(R Z1195 u85 85),(R Z6632 u116 116),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2228,(R (R (R Z7708 u37 37) u89 89) u101 101),Z2228,Z2228⟩,Z3433,Z5183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z5195,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1209 32),Z6732,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2234,(R (R Z7721 u89 89) u116 116),Z2234,Z2234⟩,Z3446⟩,⟨⟨Z309,Z5459,Z309,Z309⟩,⟨Z1463,(R (R Z7015 u37 37) u101 101),Z1463,Z1463⟩,(R u112 Z2432 112),Z3699⟩,⟨⟨Z621,Z5765,Z621,Z621⟩,⟨(R u96 Z1654 96),(R Z7220 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2823,Z4011⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6252 u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2030,(R (R Z7491 u82 82) u98 98),Z2030,Z2030⟩,(R Z3207 u122 122),Z4983⟩⟩,⟨⟨⟨Z181,Z5242,Z181,Z181⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6829 u89 89) u98 98),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2279 112),(R (R Z7769 u37 37) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3495⟩,⟨⟨Z377,Z5591,Z377,Z377⟩,⟨(R u32 Z1521 32),(R Z7071 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2474 112),Z3769⟩,⟨⟨Z665,(R (R Z5923 u37 37) u101 101),Z665,Z665⟩,⟨Z1796,(R (R (R Z7280 u74 74) u116 116) u122 122),Z1796,Z1796⟩,Z2965,Z4727⟩,⟨⟨Z1001,(R (R Z6390 u82 82) u122 122),Z1001,Z1001⟩,⟨Z2083,(R (R Z7536 u82 82) u122 122),Z2083,Z2083⟩,(R u48 (R u32 Z3283 32) 48),Z5067⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5272,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1360,(R Z6904 u74 74),Z1360,Z1360⟩,⟨(R Z2342 u101 101),(R (R (R Z7804 u37 37) u101 101) u116 116),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3560⟩,⟨⟨Z475,Z5634,Z475,Z475⟩,⟨(R u32 Z1576 32),(R Z7142 u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2646,Z3832⟩,⟨⟨Z706,(R Z6102 u74 74),Z706,Z706⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z7349 u89 89),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,Z3044,Z4803⟩,⟨⟨(R u21 Z1056 21),(R (R (R Z6539 u37 37) u98 98) u101 101),(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2141,(R (R Z7585 u89 89) u122 122),Z2141,Z2141⟩,Z3327,Z5105⟩⟩,⟨⟨⟨Z283,Z5363,Z283,Z283⟩,⟨(R Z1407 u89 89),Z6964,(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u112 Z2378 112),Z3637⟩,⟨⟨(R Z562 u67 67),Z5713,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1627 32),(R Z7181 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u118 (R u114 Z2778 114) 118),Z3868⟩,⟨⟨Z771,(R Z6184 u74 74),Z771,Z771⟩,⟨Z1996,Z7393,Z1996,Z1996⟩,Z3120,Z4904⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z6616 u37 37) u101 101),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2204,(R (R Z7611 u37 37) u101 101),Z2204,Z2204⟩,Z3395,Z5143⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5211,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u32 Z1219 32),Z6746,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2238,(R (R (R Z7733 u37 37) u98 98) u101 101),Z2238,Z2238⟩,Z3454⟩,⟨⟨(R Z321 u3 3),Z5518,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1482,(R (R (R Z7045 u37 37) u74 74) u101 101),Z1482,Z1482⟩,(R u112 Z2436 112),Z3733⟩,⟨⟨Z633,Z5830,Z633,Z633⟩,⟨(R u96 Z1658 96),(R (R Z7247 u74 74) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2836 u115 115) u117 117),Z4147⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6294 u82 82),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2041 48),(R Z7499 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3235,Z5002⟩⟩,⟨⟨⟨Z186,Z5258,Z186,Z186⟩,⟨Z1312,(R (R (R Z6840 u37 37) u98 98) u101 101),Z1312,Z1312⟩,⟨(R u112 Z2286 112),(R (R Z7774 u37 37) u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3503⟩,⟨⟨Z385,Z5600,Z385,Z385⟩,⟨(R u32 Z1531 32),(R Z7079 u122 122),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2478 112),Z3793⟩,⟨⟨Z669,Z5978,Z669,Z669⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7307 u82 82),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2999,Z4757⟩,⟨⟨(R Z1036 u82 82),Z6444,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R (R (R Z7540 u37 37) u82 82) u101 101) u116 116),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R u112 (R u96 Z3309 96) 112),Z5071⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z5287,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1376,(R Z6915 u74 74),Z1376,Z1376⟩,⟨(R u48 Z2349 48),(R (R (R Z7812 u37 37) u101 101) u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3579⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5638,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1581 32),(R (R (R Z7146 u37 37) u101 101) u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2651 u50 50) u51 51),Z3849⟩,⟨⟨Z735,(R Z6126 u89 89),Z735,Z735⟩,⟨(R Z1869 u116 116),(R (R Z7359 u98 98) u122 122),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z3051 u115 115) u121 121),Z4831⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z6566 u98 98),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2146,(R (R Z7591 u98 98) u116 116),Z2146,Z2146⟩,Z3337,Z5116⟩⟩,⟨⟨⟨Z287,Z5371,Z287,Z287⟩,⟨(R u32 Z1414 32),(R Z6990 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2402 48),Z3644⟩,⟨⟨Z567,Z5730,Z567,Z567⟩,⟨(R u32 Z1642 32),(R (R Z7188 u74 74) u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2787,Z3873⟩,⟨⟨Z775,(R (R Z6194 u74 74) u98 98),Z775,Z775⟩,⟨Z2002,(R (R Z7415 u37 37) u101 101),Z2002,Z2002⟩,Z3141,Z4916⟩,⟨⟨(R u21 Z1164 21),(R (R Z6622 u37 37) u101 101),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2218,(R (R Z7695 u89 89) u98 98),Z2218,Z2218⟩,Z3417,Z5147⟩⟩⟩,⟨⟨⟨⟨Z158,Z5225,Z158,Z158⟩,⟨(R u96 Z1235 96),(R Z6765 u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z7741 u37 37) u98 98) u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3462⟩,⟨⟨Z341,Z5547,Z341,Z341⟩,⟨(R u21 Z1486 21),(R Z7057 u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u48 Z2458 48),Z3759⟩,⟨⟨(R Z643 u9 9),Z5864,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z7264 u74 74),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R Z2864 u54 54),Z4411⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6320 u37 37) u101 101),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2058 112),(R (R (R Z7516 u82 82) u89 89) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3254,Z5056⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5262,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1327,Z6855,Z1327,Z1327⟩,⟨Z2314,(R Z7785 u116 116),Z2314,Z2314⟩,Z3521⟩,⟨⟨Z404,Z5605,Z404,Z404⟩,⟨(R u32 Z1535 32),(R Z7119 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2482 112),Z3800⟩,⟨⟨Z677,(R (R Z6000 u37 37) u101 101),Z677,Z677⟩,⟨Z1822,(R Z7316 u82 82),Z1822,Z1822⟩,Z3018,Z4763⟩,⟨⟨(R Z1040 u116 116),(R (R (R Z6503 u37 37) u89 89) u101 101),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2122,(R (R (R Z7545 u37 37) u82 82) u101 101),Z2122,Z2122⟩,Z3319,Z5078⟩⟩,⟨⟨⟨Z261,Z5305,Z261,Z261⟩,⟨Z1385,(R (R Z6924 u37 37) u101 101),Z1385,Z1385⟩,⟨(R u48 Z2360 48),(R (R (R Z7816 u37 37) u101 101) u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3616⟩,⟨⟨Z522,Z5649,Z522,Z522⟩,⟨(R u96 Z1601 96),(R (R Z7151 u37 37) u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u49 (R u21 Z2699 21) 49),Z3855⟩,⟨⟨Z739,(R (R Z6138 u37 37) u101 101),Z739,Z739⟩,⟨Z1942,(R Z7367 u122 122),Z1942,Z1942⟩,(R (R Z3099 u116 116) u122 122),Z4859⟩,⟨⟨Z1095,(R (R Z6572 u37 37) u101 101),Z1095,Z1095⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z7599 u116 116),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,Z3357,Z5122⟩⟩,⟨⟨⟨Z295,Z5379,Z295,Z295⟩,⟨(R u32 Z1432 32),(R Z7003 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2407 48),Z3672⟩,⟨⟨Z591,Z5744,Z591,Z591⟩,⟨(R u96 Z1646 96),(R (R Z7196 u74 74) u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2797,Z3877⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6210 u74 74) u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2021,(R (R (R Z7445 u37 37) u98 98) u101 101),Z2021,Z2021⟩,(R Z3155 u117 117),Z4930⟩,⟨⟨Z1191,(R (R Z6626 u37 37) u101 101),Z1191,Z1191⟩,⟨Z2225,(R Z7704 u89 89),Z2225,Z2225⟩,Z3424,Z5167⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5237,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1244 96),(R (R (R Z6798 u37 37) u82 82) u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2269 112),(R (R (R Z7746 u37 37) u98 98) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3488⟩,⟨⟨(R Z349 u67 67),Z5568,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7062 u116 116),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u48 Z2468 48),Z3763⟩,⟨⟨Z653,Z5871,Z653,Z653⟩,⟨Z1770,(R (R (R (R Z7269 u37 37) u74 74) u101 101) u122 122),Z1770,Z1770⟩,(R Z2891 u116 116),Z4579⟩,⟨⟨Z991,(R (R (R Z6370 u37 37) u82 82) u101 101),Z991,Z991⟩,⟨(R u112 Z2067 112),(R (R Z7530 u82 82) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3261,Z5062⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5266,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R Z6861 u37 37) u101 101),(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨Z2328,(R (R Z7799 u37 37) u101 101),Z2328,Z2328⟩,Z3531⟩,⟨⟨(R u65 Z450 65),Z5625,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1561 96),(R (R (R Z7129 u37 37) u98 98) u101 101),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2487 112),Z3825⟩,⟨⟨Z693,Z6022,Z693,Z693⟩,⟨Z1830,(R (R Z7324 u37 37) u101 101),Z1830,Z1830⟩,(R (R Z3025 u51 51) u57 57),Z4775⟩,⟨⟨(R u21 Z1046 21),(R Z6530 u89 89),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7578 u89 89) u98 98),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3323,Z5095⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5337,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1403,Z6937,Z1403,Z1403⟩,(R u48 Z2364 48),Z3620⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5700,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1605 96),(R Z7173 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u118 Z2774 118),Z3861⟩,⟨⟨Z748,(R Z6174 u74 74),Z748,Z748⟩,⟨(R u118 Z1966 118),(R (R (R Z7374 u37 37) u101 101) u122 122),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z3108,Z4863⟩,⟨⟨(R u21 Z1103 21),(R (R (R Z6605 u37 37) u101 101) u116 116),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2189,(R (R (R Z7606 u37 37) u101 101) u116 116),Z2189,Z2189⟩,Z3385,Z5138⟩⟩,⟨⟨⟨Z299,Z5411,Z299,Z299⟩,⟨(R u96 Z1452 96),(R (R (R Z7010 u37 37) u101 101) u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2428 112),Z3682⟩,⟨⟨(R Z614 u74 74),Z5750,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1650 96),(R (R Z7208 u74 74) u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2810 u51 51),Z3881⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6226 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z2025 u101 101),(R (R (R Z7462 u37 37) u101 101) u116 116),(R Z2025 u101 101),(R Z2025 u101 101)⟩,(R Z3182 u54 54),Z4956⟩,⟨⟨(R Z1196 u85 85),(R Z6642 u122 122),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2229,(R (R (R (R Z7709 u37 37) u89 89) u101 101) u122 122),Z2229,Z2229⟩,Z3434,Z5184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5197,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1212 32),Z6739,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2235,(R Z7729 u89 89),Z2235,Z2235⟩,Z3447⟩,⟨⟨Z310,Z5464,Z310,Z310⟩,⟨Z1466,Z7020,Z1466,Z1466⟩,(R u112 Z2433 112),Z3703⟩,⟨⟨Z622,Z5767,Z622,Z622⟩,⟨(R u96 Z1655 96),(R Z7225 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2833,Z4039⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6254 u98 98),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2035 48),(R Z7492 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3211,Z4984⟩⟩,⟨⟨⟨Z182,Z5244,Z182,Z182⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6830 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2280 112),(R (R (R Z7770 u37 37) u101 101) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3496⟩,⟨⟨Z378,Z5592,Z378,Z378⟩,⟨(R u32 Z1522 32),Z7073,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2475 112),Z3771⟩,⟨⟨Z666,Z5958,Z666,Z666⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7291 u74 74) u122 122),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R Z2968 u50 50) u57 57),Z4741⟩,⟨⟨Z1005,(R (R Z6392 u82 82) u122 122),Z1005,Z1005⟩,⟨(R Z2105 u9 9),(R Z7537 u82 82),(R Z2105 u9 9),(R Z2105 u9 9)⟩,(R u48 (R u32 Z3284 32) 48),Z5068⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5274,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1372,(R Z6908 u74 74),Z1372,Z1372⟩,⟨(R Z2343 u101 101),(R (R (R (R Z7805 u37 37) u101 101) u116 116) u122 122),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3561⟩,⟨⟨Z478,Z5635,Z478,Z478⟩,⟨(R u32 Z1578 32),Z7143,(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2647,Z3842⟩,⟨⟨(R Z720 u74 74),(R Z6114 u82 82),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1866 u98 98),(R (R Z7350 u89 89) u122 122),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R (R Z3046 u115 115) u121 121),Z4805⟩,⟨⟨(R u21 Z1057 21),(R (R (R Z6540 u37 37) u98 98) u101 101),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2143,(R Z7586 u89 89),Z2143,Z2143⟩,Z3328,Z5106⟩⟩,⟨⟨⟨Z284,Z5368,Z284,Z284⟩,⟨(R Z1408 u89 89),Z6969,(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u112 Z2385 112),Z3639⟩,⟨⟨(R Z563 u67 67),Z5714,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1628 32),(R (R Z7182 u74 74) u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u118 (R u114 Z2779 114) 118),Z3869⟩,⟨⟨Z772,(R (R Z6189 u74 74) u89 89),Z772,Z772⟩,⟨Z1997,(R (R (R Z7403 u37 37) u82 82) u101 101),Z1997,Z1997⟩,Z3121,Z4908⟩,⟨⟨Z1148,(R (R (R Z6618 u37 37) u101 101) u122 122),Z1148,Z1148⟩,⟨Z2205,(R Z7630 u122 122),Z2205,Z2205⟩,Z3397,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5213,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1221 32),Z6747,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2240,(R (R Z7735 u98 98) u116 116),Z2240,Z2240⟩,Z3455⟩,⟨⟨(R Z323 u3 3),Z5536,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u21 Z1483 21),(R Z7046 u74 74),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u112 Z2437 112),Z3735⟩,⟨⟨Z634,Z5831,Z634,Z634⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z7249 u37 37) u74 74) u98 98) u101 101),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2839 u115 115) u117 117),Z4171⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6308 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2045 48),(R Z7500 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3236,Z5007⟩⟩,⟨⟨⟨Z187,Z5259,Z187,Z187⟩,⟨Z1315,(R (R Z6848 u37 37) u101 101),Z1315,Z1315⟩,⟨(R u112 Z2287 112),(R (R Z7775 u37 37) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3505⟩,⟨⟨Z391,Z5601,Z391,Z391⟩,⟨(R u32 Z1532 32),Z7080,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2479 112),Z3794⟩,⟨⟨Z670,(R Z5990 u98 98),Z670,Z670⟩,⟨Z1818,(R (R Z7309 u82 82) u89 89),Z1818,Z1818⟩,Z3005,Z4758⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z6494 u89 89) u98 98),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2110,(R (R (R Z7542 u37 37) u82 82) u101 101),Z2110,Z2110⟩,(R u112 (R u96 Z3310 96) 112),Z5072⟩⟩,⟨⟨⟨Z247,Z5298,Z247,Z247⟩,⟨Z1379,Z6919,Z1379,Z1379⟩,⟨(R u48 Z2350 48),(R (R Z7813 u37 37) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3613⟩,⟨⟨Z512,Z5640,Z512,Z512⟩,⟨(R u32 Z1582 32),(R (R Z7148 u37 37) u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2652 u50 50) u51 51),Z3850⟩,⟨⟨Z736,(R Z6130 u98 98),Z736,Z736⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z7361 u98 98),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,Z3052,Z4839⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R (R Z6569 u37 37) u101 101),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2156,(R (R Z7594 u98 98) u122 122),Z2156,Z2156⟩,Z3339,Z5117⟩⟩,⟨⟨⟨Z290,Z5372,Z290,Z290⟩,⟨(R u32 Z1419 32),(R (R (R Z6993 u37 37) u98 98) u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2403 48),Z3647⟩,⟨⟨Z573,Z5731,Z573,Z573⟩,⟨(R u96 Z1643 96),(R Z7189 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2791,Z3874⟩,⟨⟨Z777,(R (R (R Z6202 u37 37) u74 74) u101 101),Z777,Z777⟩,⟨Z2009,(R Z7417 u116 116),Z2009,Z2009⟩,Z3147,Z4924⟩,⟨⟨Z1167,(R (R Z6623 u37 37) u101 101),Z1167,Z1167⟩,⟨Z2219,(R (R Z7696 u89 89) u98 98),Z2219,Z2219⟩,Z3418,Z5148⟩⟩⟩,⟨⟨⟨⟨Z159,Z5230,Z159,Z159⟩,⟨(R u96 Z1236 96),(R Z6768 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2255 48),(R (R (R (R Z7742 u37 37) u98 98) u101 101) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3463⟩,⟨⟨Z346,Z5548,Z346,Z346⟩,⟨Z1502,(R Z7058 u98 98),Z1502,Z1502⟩,(R u48 Z2461 48),Z3760⟩,⟨⟨(R Z644 u9 9),Z5866,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R (R Z7265 u37 37) u74 74) u101 101),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R Z2866 u54 54),Z4427⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6322,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2061 112),(R (R Z7522 u82 82) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3255,Z5058⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5263,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1330,(R (R (R Z6857 u37 37) u101 101) u116 116),Z1330,Z1330⟩,⟨(R Z2316 u37 37),(R Z7786 u116 116),(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3522⟩,⟨⟨Z405,Z5610,Z405,Z405⟩,⟨(R u96 Z1548 96),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2483 112),Z3820⟩,⟨⟨Z678,Z6002,Z678,Z678⟩,⟨Z1824,(R (R Z7317 u82 82) u122 122),Z1824,Z1824⟩,(R (R Z3020 u51 51) u57 57),Z4769⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R (R (R Z6504 u37 37) u89 89) u101 101),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7549 u82 82) u122 122),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3320,Z5083⟩⟩,⟨⟨⟨Z262,Z5306,Z262,Z262⟩,⟨Z1394,Z6925,Z1394,Z1394⟩,⟨(R u48 Z2361 48),(R (R Z7817 u37 37) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3617⟩,⟨⟨Z531,Z5652,Z531,Z531⟩,⟨(R u96 Z1602 96),(R Z7155 u122 122),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u118 (R u114 Z2771 114) 118),Z3856⟩,⟨⟨Z740,(R (R Z6139 u37 37) u101 101),Z740,Z740⟩,⟨(R (R Z1945 u37 37) u54 54),(R (R Z7370 u37 37) u101 101),(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,(R Z3101 u122 122),Z4860⟩,⟨⟨(R u21 Z1098 21),(R Z6578 u116 116),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u122 122),Z7601,(R (R (R Z2186 u74 74) u98 98) u122 122),(R (R (R Z2186 u74 74) u98 98) u122 122)⟩,Z3359,Z5127⟩⟩,⟨⟨⟨Z296,Z5393,Z296,Z296⟩,⟨(R u96 Z1444 96),Z7007,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2408 48),Z3675⟩,⟨⟨Z599,Z5745,Z599,Z599⟩,⟨(R u96 Z1647 96),(R (R Z7199 u74 74) u122 122),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2801,Z3878⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6212 u74 74) u116 116),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2022,(R (R Z7453 u37 37) u101 101),Z2022,Z2022⟩,(R (R Z3156 u117 117) u121 121),Z4932⟩,⟨⟨Z1192,(R (R Z6627 u37 37) u101 101),Z1192,Z1192⟩,⟨Z2226,(R (R (R Z7705 u37 37) u89 89) u101 101),Z2226,Z2226⟩,Z3427,Z5173⟩⟩⟩,⟨⟨⟨⟨Z178,Z5239,Z178,Z178⟩,⟨(R u96 Z1245 96),(R Z6804 u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2273 112),(R (R (R Z7747 u37 37) u98 98) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3489⟩,⟨⟨(R Z351 u67 67),Z5569,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7065 u122 122),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u48 Z2471 48),Z3764⟩,⟨⟨Z654,Z5872,Z654,Z654⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R (R Z7270 u37 37) u74 74) u101 101),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2958,Z4611⟩,⟨⟨Z992,(R (R (R Z6372 u37 37) u82 82) u101 101),Z992,Z992⟩,⟨(R u112 Z2073 112),(R (R (R Z7531 u37 37) u82 82) u101 101),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3262,Z5063⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5267,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R Z6862 u37 37) u101 101),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122)⟩,⟨Z2331,(R (R (R Z7800 u37 37) u101 101) u122 122),Z2331,Z2331⟩,Z3553⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5626,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1570,(R (R Z7137 u37 37) u101 101),Z1570,Z1570⟩,(R u49 Z2500 49),Z3829⟩,⟨⟨Z695,(R (R Z6070 u37 37) u101 101),Z695,Z695⟩,⟨Z1834,Z7328,Z1834,Z1834⟩,Z3031,Z4779⟩,⟨⟨(R u21 Z1050 21),(R Z6532 u89 89),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7579 u89 89),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3324,Z5097⟩⟩,⟨⟨⟨Z276,Z5342,Z276,Z276⟩,⟨Z1404,(R (R (R Z6951 u37 37) u82 82) u101 101),Z1404,Z1404⟩,(R u112 Z2375 112),Z3632⟩,⟨⟨Z557,Z5706,Z557,Z557⟩,⟨(R u96 Z1606 96),(R (R Z7174 u74 74) u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u118 Z2775 118),Z3864⟩,⟨⟨Z749,(R (R Z6178 u74 74) u82 82),Z749,Z749⟩,⟨(R u118 Z1970 118),(R (R Z7375 u37 37) u101 101),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z3109,Z4865⟩,⟨⟨(R Z1121 u54 54),(R (R (R Z6606 u37 37) u101 101) u116 116),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2191,(R (R Z7608 u37 37) u101 101),Z2191,Z2191⟩,Z3388,Z5139⟩⟩,⟨⟨⟨Z300,Z5417,Z300,Z300⟩,⟨(R u96 Z1456 96),(R (R Z7012 u37 37) u101 101),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2429 112),Z3684⟩,⟨⟨(R Z617 u74 74),Z5751,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1651 96),(R (R Z7214 u74 74) u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2813 u51 51),Z3884⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6238 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z2026 u101 101),(R (R (R Z7465 u37 37) u101 101) u122 122),(R Z2026 u101 101),(R Z2026 u101 101)⟩,(R Z3184 u54 54),Z4979⟩,⟨⟨(R Z1197 u85 85),(R (R Z6662 u116 116) u122 122),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2230,(R (R (R Z7710 u37 37) u89 89) u101 101),Z2230,Z2230⟩,Z3437,Z5185⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5198,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1215 32),(R (R Z6740 u37 37) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2236,(R (R Z7730 u89 89) u122 122),Z2236,Z2236⟩,Z3451⟩,⟨⟨Z314,Z5511,Z314,Z314⟩,⟨Z1476,(R Z7037 u74 74),Z1476,Z1476⟩,(R u112 Z2434 112),Z3704⟩,⟨⟨Z628,Z5771,Z628,Z628⟩,⟨(R u96 Z1656 96),(R (R Z7239 u74 74) u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2834 u115 115) u117 117),Z4083⟩,⟨⟨Z936,(R (R Z6262 u37 37) u101 101),Z936,Z936⟩,⟨(R u48 Z2038 48),(R (R (R Z7493 u37 37) u82 82) u101 101),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3222,Z4985⟩⟩,⟨⟨⟨Z183,Z5247,Z183,Z183⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z6831 u37 37) u89 89) u101 101),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2281 112),(R (R Z7772 u37 37) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3498⟩,⟨⟨Z379,Z5597,Z379,Z379⟩,⟨(R u32 Z1523 32),(R (R Z7074 u37 37) u101 101),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2476 112),Z3773⟩,⟨⟨Z667,(R Z5962 u74 74),Z667,Z667⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7296 u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R (R Z2970 u50 50) u57 57),Z4751⟩,⟨⟨Z1021,(R Z6408 u89 89),Z1021,Z1021⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z7538 u82 82),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R u112 (R u96 Z3300 96) 112),Z5069⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5277,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1374,(R (R (R Z6909 u37 37) u74 74) u101 101),Z1374,Z1374⟩,⟨(R Z2345 u101 101),(R (R (R Z7806 u37 37) u101 101) u116 116),(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3564⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5636,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1579 32),Z7144,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2648,Z3847⟩,⟨⟨(R Z723 u74 74),Z6118,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z7352 u89 89),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,(R (R Z3047 u115 115) u121 121),Z4816⟩,⟨⟨(R u21 Z1058 21),(R Z6542 u98 98),(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z2144,(R Z7588 u98 98),Z2144,Z2144⟩,Z3333,Z5107⟩⟩,⟨⟨⟨Z285,Z5369,Z285,Z285⟩,⟨(R Z1409 u89 89),(R (R Z6982 u89 89) u98 98),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u112 Z2386 112),Z3641⟩,⟨⟨(R Z564 u67 67),Z5720,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1632 32),(R Z7184 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u118 Z2780 118),Z3871⟩,⟨⟨Z773,(R (R Z6191 u74 74) u89 89),Z773,Z773⟩,⟨(R Z1999 u37 37),(R (R Z7408 u82 82) u122 122),(R Z1999 u37 37),(R Z1999 u37 37)⟩,(R Z3131 u57 57),Z4910⟩,⟨⟨(R u21 Z1160 21),(R (R (R Z6620 u37 37) u101 101) u122 122),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2209,(R (R Z7688 u89 89) u98 98),Z2209,Z2209⟩,Z3399,Z5145⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z5217,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R u96 Z1229 96),(R (R Z6750 u74 74) u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2242,(R (R Z7738 u98 98) u122 122),Z2242,Z2242⟩,Z3456⟩,⟨⟨(R Z326 u3 3),Z5537,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u21 Z1484 21),(R (R Z7050 u74 74) u122 122),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u48 Z2456 48),Z3756⟩,⟨⟨Z638,Z5832,Z638,Z638⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7257 u37 37) u74 74) u101 101),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2840,Z4203⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6310 u98 98),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2048 48),(R (R Z7513 u82 82) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3248,Z5012⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5260,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1316,Z6852,Z1316,Z1316⟩,⟨Z2295,(R Z7779 u122 122),Z2295,Z2295⟩,Z3506⟩,⟨⟨Z392,Z5602,Z392,Z392⟩,⟨(R u32 Z1533 32),(R (R (R Z7087 u37 37) u82 82) u101 101),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2480 112),Z3797⟩,⟨⟨Z671,Z5994,Z671,Z671⟩,⟨Z1819,(R Z7311 u82 82),Z1819,Z1819⟩,Z3006,Z4760⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R (R (R Z6501 u37 37) u89 89) u101 101),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z2113,(R (R (R (R Z7543 u37 37) u82 82) u101 101) u122 122),Z2113,Z2113⟩,Z3317,Z5075⟩⟩,⟨⟨⟨Z251,Z5303,Z251,Z251⟩,⟨Z1380,(R Z6921 u89 89),Z1380,Z1380⟩,⟨(R u48 Z2351 48),(R (R Z7814 u37 37) u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3614⟩,⟨⟨Z518,Z5641,Z518,Z518⟩,⟨(R u96 Z1599 96),(R (R (R Z7149 u37 37) u101 101) u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u49 Z2692 49),Z3852⟩,⟨⟨Z737,(R Z6132 u98 98),Z737,Z737⟩,⟨Z1924,(R (R Z7362 u37 37) u101 101),Z1924,Z1924⟩,Z3054,Z4853⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R (R Z6570 u37 37) u101 101),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z7595 u98 98),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3351,Z5120⟩⟩,⟨⟨⟨Z292,Z5374,Z292,Z292⟩,⟨(R u32 Z1420 32),(R (R Z7001 u37 37) u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2404 48),Z3649⟩,⟨⟨Z588,Z5733,Z588,Z588⟩,⟨(R u96 Z1644 96),(R (R (R Z7194 u37 37) u74 74) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2795,Z3875⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6204 u37 37) u74 74) u101 101),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2010,Z7421,Z2010,Z2010⟩,(R (R Z3152 u117 117) u121 121),Z4926⟩,⟨⟨Z1180,(R (R Z6624 u37 37) u101 101),Z1180,Z1180⟩,⟨Z2223,(R (R (R Z7697 u37 37) u89 89) u101 101),Z2223,Z2223⟩,Z3420,Z5152⟩⟩⟩,⟨⟨⟨⟨Z161,Z5235,Z161,Z161⟩,⟨(R u96 Z1238 96),(R (R Z6771 u37 37) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2260 48),(R (R (R Z7744 u37 37) u98 98) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3464⟩,⟨⟨(R Z347 u67 67),Z5550,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1508,Z7059,Z1508,Z1508⟩,(R u48 Z2462 48),Z3761⟩,⟨⟨Z648,Z5867,Z648,Z648⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R (R (R Z7266 u37 37) u74 74) u101 101) u116 116),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R u118 Z2869 118),Z4431⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6348,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2064 112),(R (R (R (R Z7523 u37 37) u82 82) u98 98) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3258,Z5060⟩⟩,⟨⟨⟨Z194,Z5264,Z194,Z194⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z6859 u37 37) u101 101),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R Z2319 u37 37),(R Z7795 u122 122),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3524⟩,⟨⟨(R u65 Z443 65),Z5611,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1549 96),(R (R Z7125 u89 89) u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2484 112),Z3821⟩,⟨⟨Z679,(R Z6006 u116 116),Z679,Z679⟩,⟨Z1826,(R Z7319 u82 82),Z1826,Z1826⟩,(R (R Z3021 u51 51) u57 57),Z4773⟩,⟨⟨(R u21 Z1044 21),(R (R Z6524 u89 89) u122 122),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2131 u97 97),(R (R Z7556 u82 82) u116 116),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3321,Z5091⟩⟩,⟨⟨⟨Z263,Z5330,Z263,Z263⟩,⟨Z1395,Z6930,Z1395,Z1395⟩,(R u48 Z2362 48),Z3618⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5658,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1603 96),(R (R Z7160 u116 116) u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u118 (R u114 Z2772 114) 118),Z3857⟩,⟨⟨Z742,(R Z6146 u116 116),Z742,Z742⟩,⟨(R (R Z1948 u37 37) u54 54),(R (R (R Z7371 u37 37) u101 101) u116 116),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,(R (R Z3104 u116 116) u122 122),Z4861⟩,⟨⟨(R u21 Z1100 21),(R (R Z6602 u37 37) u101 101),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u122 122),Z7604,(R (R (R Z2187 u74 74) u98 98) u122 122),(R (R (R Z2187 u74 74) u98 98) u122 122)⟩,Z3378,Z5128⟩⟩,⟨⟨⟨Z297,Z5394,Z297,Z297⟩,⟨(R u96 Z1445 96),Z7008,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2410 48),Z3679⟩,⟨⟨Z600,Z5746,Z600,Z600⟩,⟨(R u96 Z1648 96),(R (R Z7206 u74 74) u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2807,Z3879⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6223 u74 74) u122 122),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2023,(R Z7458 u122 122),Z2023,Z2023⟩,(R (R Z3157 u117 117) u121 121),Z4939⟩,⟨⟨Z1193,(R (R Z6628 u37 37) u101 101),Z1193,Z1193⟩,⟨Z2227,(R (R (R (R Z7706 u37 37) u89 89) u101 101) u116 116),Z2227,Z2227⟩,Z3430,Z5178⟩⟩⟩,⟨⟨⟨⟨Z179,Z5240,Z179,Z179⟩,⟨(R u96 Z1247 96),Z6809,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2274 112),(R (R Z7751 u98 98) u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3491⟩,⟨⟨(R Z352 u67 67),Z5571,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),Z7066,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2472 112),Z3765⟩,⟨⟨Z660,Z5879,Z660,Z660⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R (R Z7271 u37 37) u74 74) u101 101),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z2959,Z4639⟩,⟨⟨Z993,(R (R Z6378 u82 82) u116 116),Z993,Z993⟩,⟨(R u112 Z2074 112),(R Z7532 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5064⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5268,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R Z6873 u116 116),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122)⟩,⟨Z2333,(R (R Z7801 u37 37) u101 101),Z2333,Z2333⟩,Z3555⟩,⟨⟨Z471,Z5632,Z471,Z471⟩,⟨(R u32 Z1573 32),(R Z7139 u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3830⟩,⟨⟨Z697,Z6074,Z697,Z697⟩,⟨Z1851,(R (R (R Z7345 u37 37) u89 89) u101 101),Z1851,Z1851⟩,Z3032,Z4789⟩,⟨⟨(R u21 Z1051 21),(R (R (R Z6537 u37 37) u98 98) u101 101),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2136,(R (R (R Z7580 u37 37) u89 89) u101 101),Z2136,Z2136⟩,Z3325,Z5100⟩⟩,⟨⟨⟨Z281,Z5345,Z281,Z281⟩,⟨Z1405,Z6962,Z1405,Z1405⟩,(R u112 Z2376 112),Z3633⟩,⟨⟨(R Z559 u67 67),Z5707,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1607 96),(R Z7175 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u118 Z2776 118),Z3866⟩,⟨⟨Z761,(R (R Z6180 u74 74) u82 82),Z761,Z761⟩,⟨(R (R Z1972 u98 98) u101 101),(R (R Z7376 u37 37) u101 101),(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,Z3114,Z4867⟩,⟨⟨(R u118 Z1137 118),(R (R (R Z6607 u37 37) u101 101) u116 116),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2193,(R (R (R Z7609 u37 37) u101 101) u122 122),Z2193,Z2193⟩,Z3392,Z5140⟩⟩,⟨⟨⟨Z302,Z5422,Z302,Z302⟩,⟨(R u96 Z1457 96),(R (R (R Z7013 u37 37) u101 101) u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2430 112),Z3686⟩,⟨⟨Z618,Z5753,Z618,Z618⟩,⟨(R u96 Z1652 96),(R Z7218 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2821,Z3885⟩,⟨⟨Z894,Z6244,Z894,Z894⟩,⟨(R Z2027 u101 101),(R (R Z7466 u37 37) u101 101),(R Z2027 u101 101),(R Z2027 u101 101)⟩,(R u118 Z3192 118),Z4980⟩,⟨⟨(R Z1198 u85 85),(R (R Z6664 u116 116) u122 122),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2231,(R (R (R Z7711 u37 37) u89 89) u101 101),Z2231,Z2231⟩,Z3439,Z5186⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21631 ok21631)
