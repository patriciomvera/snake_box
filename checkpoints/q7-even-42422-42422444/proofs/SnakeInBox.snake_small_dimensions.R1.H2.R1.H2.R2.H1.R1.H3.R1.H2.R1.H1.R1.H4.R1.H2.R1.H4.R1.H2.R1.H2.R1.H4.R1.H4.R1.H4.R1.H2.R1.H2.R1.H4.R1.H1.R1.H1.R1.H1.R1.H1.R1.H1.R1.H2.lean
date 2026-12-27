import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s21426 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 7896107267041817853976) (lf 1589410) (lf 1589410)) (node (lf 138001528610971) (lf 891789696731217932) (lf 138001528610971) (lf 138001528610971)) (node (lf 1639371844329504812) (lf 909835981346619442) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 963859940119330832)) (node (node (lf 46732801155093) (lf 9371756731943835041836) (lf 46732801155093) (lf 46732801155093)) (node (lf 178126521434181) (lf 81370840072212) (lf 178126521434181) (lf 178126521434181)) (lf 1144050661371822294) (lf 1134996726899245086)) (node (node (lf 104464276209806) (lf 8043735291414593568844) (lf 104464276209806) (lf 104464276209806)) (node (lf 5436465229) (lf 1125984577425588250) (lf 5436465229) (lf 5436465229)) (lf 3482023) (lf 918833290969448500)) (node (node (lf 11879702701) (lf 666607514191822856) (lf 11879702701) (lf 11879702701)) (node (lf 67626072694811) (lf 108856349114406) (lf 67626072694811) (lf 67626072694811)) (lf 3408215) (lf 981901277938794580))) (node (node (node (lf 42334217707533) (lf 9298113862040845713436) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685107381) (lf 8781713105571002810380) (lf 12685107381) (lf 12685107381)) (node (lf 140203907735759) (lf 1108019656671526962) (lf 140203907735759) (lf 140203907735759)) (lf 837759151089598488)) (node (node (lf 14362787998) (lf 8043699245025388494892) (lf 14362787998) (lf 14362787998)) (node (lf 40136939708425) (lf 882786895388885012) (lf 40136939708425) (lf 40136939708425)) (lf 69827377979451) (lf 927833893154439208)) (node (node (lf 89464347826477860678565896) (lf 2818867233) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1744981) (lf 9076743924857162055706) (lf 1744981) (lf 1744981)) (lf 3391773) (lf 954863187500105782)) (node (node (lf 64325524299827) (lf 891787497707962376) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389369947) (lf 945864778902454310) (lf 8389369947) (lf 8389369947)) (lf 3178861) (lf 1144050655733727352))) (node (node (node (lf 96217938927759) (lf 7379508369780556333096) (lf 96217938927759) (lf 96217938927759)) (node (lf 8523341879) (lf 882783596853903374) (lf 8523341879) (lf 8523341879)) (node (lf 16175186096) (lf 1071972167417921618) (lf 16175186096) (lf 16175186096)) (lf 878294296783290396)) (node (node (lf 3959676955) (lf 9371846808334429126708) (lf 3959676955) (lf 3959676955)) (node (lf 119860459299010) (lf 9002902902068126203924) (lf 119860459299010) (lf 119860459299010)) (lf 68727732084797) (lf 900827139401121836)) (node (node (lf 59926403915789) (lf 115454224187425) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098995421161226388) (lf 6979665956) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244331) (lf 981886984287633466)) (node (node (lf 16577405111) (lf 74770146476040) (lf 16577405111) (lf 16577405111)) (node (lf 8523603999) (lf 1126030756914511910) (lf 8523603999) (lf 8523603999)) (lf 3187075) (lf 6346382606463792283672))) (node (node (node (lf 79724123619464) (lf 7896125290236420390952) (lf 79724123619464) (lf 79724123619464)) (node (lf 1056825) (lf 8781559984283183562766) (lf 1056825) (lf 1056825)) (lf 9298276040563618513108) (lf 1134996726765027356)) (node (node (lf 85837127663781805736230924) (lf 9371846809433940754486) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 61028197556295) (lf 909811792090529818) (lf 61028197556295) (lf 61028197556295)) (lf 115457138711704186634616894) (lf 900815593925050414)) (node (node (lf 104465417232526) (lf 7305541231908302716936) (lf 104465417232526) (lf 104465417232526)) (node (lf 1761481) (lf 1062958370958917668) (lf 1761481) (lf 1761481)) (lf 3178821) (lf 1144024267454660680)) (node (node (lf 12416639129) (lf 1071931485487693832) (lf 12416639129) (lf 12416639129)) (node (lf 860199) (lf 1062958370958917674) (lf 860199) (lf 860199)) (lf 734173610343907344) (lf 7895981166252251250712)))) (node (node (node (node (lf 40134926016521) (lf 9371900836136794882072) (lf 40134926016521) (lf 40134926016521)) (node (lf 137451705688218) (lf 1062926485121449996) (lf 137451705688218) (lf 137451705688218)) (node (lf 139104396091565) (lf 1098987168514752562) (lf 139104396091565) (lf 139104396091565)) (lf 734172511369134104)) (node (node (lf 98966516727957) (lf 8043600165833586163756) (lf 98966516727957) (lf 98966516727957)) (node (lf 1026932878649893058) (lf 1107966880112738324) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1144050111280234678) (lf 878296496611885096)) (node (node (lf 270353) (lf 74769206878216) (lf 270353) (lf 270353)) (node (lf 5436448841) (lf 84669375070234) (lf 5436448841) (lf 5436448841)) (lf 3375377) (lf 954870335466537012)) (node (node (lf 11879686313) (lf 7305577260705321746440) (lf 11879686313) (lf 11879686313)) (node (lf 104576584825608357357895706) (lf 108856349179942) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3539287) (lf 1080981569252753494))) (node (node (node (lf 112711552868493) (lf 7379454321087469649950) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058221) (lf 8781316789903305113614) (lf 12685058221) (lf 12685058221)) (node (lf 139654084813006) (lf 1071964470836527172) (lf 139654084813006) (lf 139654084813006)) (lf 918823944382414872)) (node (node (lf 1261038684137005076) (lf 9298113870836938735660) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 57729796874249) (lf 1062930883168059412) (lf 57729796874249) (lf 57729796874249)) (lf 140204713140443) (lf 981877088682983464)) (node (node (lf 12349415560) (lf 115454224138273) (lf 12349415560) (lf 12349415560)) (node (lf 64327135043605) (lf 9076870025646728658970) (lf 64327135043605) (lf 64327135043605)) (lf 3408159) (lf 1116992774085738550)) (node (node (lf 64324987297813) (lf 1071931485487136776) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820701) (lf 945866977925742630) (lf 6241820701) (lf 6241820701)) (lf 3457393) (lf 6420151563962208682000))) (node (node (node (lf 95668115996815) (lf 9371756729744811786280) (lf 95668115996815) (lf 95668115996815)) (node (lf 12819325111) (lf 78068681359374) (lf 12819325111) (lf 12819325111)) (node (lf 16577880275) (lf 1108016358136594536) (lf 16577880275) (lf 16577880275)) (lf 810737553593761820)) (node (node (lf 120407194837147) (lf 9371900851529957670964) (lf 120407194837147) (lf 120407194837147)) (node (lf 44535388872717) (lf 9076743921558627172372) (lf 44535388872717) (lf 44535388872717)) (lf 114852675792886373586534460) (lf 954857689941966892)) (node (node (lf 129754989985965) (lf 945863679390810145) (lf 129754989985965) (lf 129754989985965)) (node (lf 1540295949585891398) (lf 107756703334436) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3391797) (lf 1144016570873266234)) (node (node (lf 3825655861) (lf 882780298319118344) (lf 3825655861) (lf 3825655861)) (node (lf 12987084340327048937504) (lf 115454224252970) (lf 12987084340327048937504) (lf 12987084340327048937504)) (lf 3506557) (lf 9371648634557661675544))) (node (node (node (lf 221205) (lf 8043735271623384268840) (lf 221205) (lf 221205)) (node (lf 1564849) (lf 1071934784022577166) (lf 1564849) (lf 1564849)) (lf 9298262528114529304756) (lf 878296495940796446)) (node (node (lf 103914386137229) (lf 9371909859828724056118) (lf 103914386137229) (lf 103914386137229)) (node (lf 100948774286038799349235726) (lf 84665751093274) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140204578824383) (lf 954870335063883822)) (node (node (lf 130854635823246) (lf 9076428662987640897544) (lf 130854635823246) (lf 130854635823246)) (node (lf 2040021) (lf 115455700910116) (lf 2040021) (lf 2040021)) (lf 3457353) (lf 963882481382768716)) (node (node (lf 16711622837) (lf 666609713080860684) (lf 16711622837) (lf 16711622837)) (node (lf 974919) (lf 1126010965704917034) (lf 974919) (lf 974919)) (lf 774708755769425936) (lf 7527082313574408159256)))) (node (node (node (node (lf 110512261177481) (lf 7822194192156302082076) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094124061) (lf 909804095509184524) (lf 4094124061) (lf 4094124061)) (node (lf 1135039063399366828) (lf 1126010965704917042) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 756694357796782104)) (node (node (lf 116560313417877) (lf 7896044227642150830124) (lf 116560313417877) (lf 116560313417877)) (node (lf 47834058006599) (lf 945837291111497748) (lf 47834058006599) (lf 47834058006599)) (lf 13872528070710259417144) (lf 878300894658461736)) (node (node (lf 160532187676709) (lf 1071933684510367756) (lf 160532187676709) (lf 160532187676709)) (node (lf 7583965201) (lf 1125984577425653786) (lf 7583965201) (lf 7583965201)) (lf 3490065) (lf 1116991674574110772)) (node (node (lf 16174686377) (lf 693629111821877256) (lf 16174686377) (lf 16174686377)) (node (lf 138003407790235) (lf 130849266090022) (lf 138003407790235) (lf 138003407790235)) (lf 3318163) (lf 1080983768276009050))) (node (node (node (lf 112161729937549) (lf 6862999530218191224862) (lf 112161729937549) (lf 112161729937549)) (node (lf 16980091053) (lf 7748326143371455447054) (lf 16980091053) (lf 16980091053)) (node (lf 139654017433774) (lf 945864780378947654) (lf 139654017433774) (lf 139654017433774)) (lf 963859940656201752)) (node (node (lf 12416393365) (lf 9371927868729675431980) (lf 12416393365) (lf 12416393365)) (node (lf 13490495625) (lf 7305793440084505690132) (lf 13490495625) (lf 13490495625)) (lf 139105067032763) (lf 1144006675268616232)) (node (node (lf 163831125229611) (lf 134148203511841) (lf 163831125229611) (lf 163831125229611)) (node (lf 14295916741) (lf 107756703236132) (lf 14295916741) (lf 14295916741)) (lf 3522847) (lf 900827140340645946)) (node (node (lf 103366442524820) (lf 882780298319020040) (lf 103366442524820) (lf 103366442524820)) (node (lf 6376087639) (lf 1071972167417741350) (lf 6376087639) (lf 6376087639)) (lf 3252619) (lf 6198817656675055681552))) (node (node (node (lf 82209907356971112272592904) (lf 7379535391378320605224) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12819292319) (lf 891790796242960398) (lf 12819292319) (lf 12819292319)) (lf 68727597867061) (lf 900809546141335580)) (node (node (lf 119857371906203) (lf 7379535399074901999670) (lf 119857371906203) (lf 119857371906203)) (node (lf 112713566560397) (lf 1107966880113295380) (lf 112713566560397) (lf 112713566560397)) (lf 139104664527037) (lf 1080958479508570156)) (node (node (lf 34637770743847) (lf 1098993765584617505) (lf 34637770743847) (lf 34637770743847)) (node (lf 1761491) (lf 6979731492) (lf 1761491) (lf 1761491)) (lf 3506491) (lf 927851485340483656)) (node (node (lf 3825639465) (lf 1098953083654127624) (lf 3825639465) (lf 3825639465)) (node (lf 1990819) (lf 134148203626538) (lf 1990819) (lf 1990819)) (lf 3408255) (lf 6420223625954293252120))) (node (node (node (lf 679963) (lf 9371927866530652176424) (lf 679963) (lf 679963)) (node (lf 104466222612656) (lf 8781343814799604269076) (lf 104466222612656) (lf 104466222612656)) (lf 69827109511223) (lf 837759151492251678)) (node (node (lf 103364630364300) (lf 7896125300132025040954) (lf 103364630364300) (lf 103364630364300)) (node (lf 113813078204559) (lf 1125984577425555482) (lf 113813078204559) (lf 113813078204559)) (lf 140204511707326) (lf 1116988376039227438)) (node (node (lf 3288719377) (lf 639585917232857096) (lf 3288719377) (lf 3288719377)) (node (lf 2039961) (lf 1126015363751493668) (lf 2039961) (lf 2039961)) (lf 3391821) (lf 1135019267223158860)) (node (node (lf 34638576115755) (lf 9002677717688710758412) (lf 34638576115755) (lf 34638576115755)) (node (lf 66528037642281) (lf 1126029657402867754) (lf 66528037642281) (lf 66528037642281)) (lf 837759150552727568) (lf 6863008534118911098904)))) (node (node (node (node (lf 109962438312073) (lf 7822338307344378200092) (lf 109962438312073) (lf 109962438312073)) (node (lf 8389107765) (lf 1098955282677383180) (lf 8389107765) (lf 8389107765)) (node (lf 69826572574799) (lf 134148204068914) (lf 69826572574799) (lf 69826572574799)) (lf 783715955561054232)) (node (node (lf 14429905055) (lf 8043681230626878980140) (lf 14429905055) (lf 14429905055)) (node (lf 117661570228418) (lf 81367216242708) (lf 117661570228418) (lf 117661570228418)) (lf 16712114361) (lf 900812295390167080)) (node (node (lf 57727112241189) (lf 945837291111456788) (lf 57727112241189) (lf 57727112241189)) (node (lf 981902380739748034) (lf 891797395594592282) (lf 981902380739748034) (lf 981902380739748034)) (lf 3473689) (lf 900819991971561526)) (node (node (lf 3959857203) (lf 74769341120520) (lf 3959857203) (lf 3959857203)) (node (lf 137453651968154) (lf 107759119400998) (lf 137453651968154) (lf 137453651968154)) (lf 3473761) (lf 1117024659922944112))) (node (node (node (lf 43432789811215) (lf 7822194198753371848744) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341815) (lf 909805195020763150) (lf 4228341815) (lf 4228341815)) (node (lf 111225898279994892218925104) (lf 1071965570348154950) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 1134996726496591896)) (node (node (lf 101715094446217) (lf 7379535397975390371892) (lf 101715094446217) (lf 101715094446217)) (node (lf 181424653697099) (lf 8781532965983954173972) (lf 181424653697099) (lf 181424653697099)) (lf 1135045111048782010) (lf 819749701120606252)) (node (node (lf 24741897609229) (lf 108856349081633) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704470319253) (lf 135247849373732) (lf 134704470319253) (lf 134704470319253)) (lf 3326245) (lf 927848738104918074)) (node (node (lf 31339772796967) (lf 74773770321928) (lf 31339772796967) (lf 31339772796967)) (node (lf 6376054863) (lf 130849266532390) (lf 6376054863) (lf 6376054863)) (lf 3449251) (lf 6862900443329807499280))) (node (node (node (lf 79724190736521) (lf 8043681228427855724584) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325151) (lf 882783599270068238) (lf 17114325151) (lf 17114325151)) (lf 139104933028069) (lf 954870333855924252)) (node (node (lf 85835946946058649289785356) (lf 8043618185729653817398) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 112713499443340) (lf 9076897043945958047764) (lf 112713499443340) (lf 112713499443340)) (lf 139105000063164) (lf 810743601377476654)) (node (node (lf 61026049777679) (lf 630578717038575624) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134471) (lf 945863679390810148) (lf 14430134471) (lf 14430134471)) (lf 3473729) (lf 981894680869027912)) (node (node (lf 8120639529) (lf 909801898499457032) (lf 8120639529) (lf 8120639529)) (node (lf 15906676933) (lf 945863679390810154) (lf 15906676933) (lf 15906676933)) (lf 3539327) (lf 9371702677753190219800))) (node (node (node (lf 5704458261) (lf 7379508371979579588652) (lf 5704458261) (lf 5704458261)) (node (lf 1728707) (lf 81367216193556) (lf 1728707) (lf 1728707)) (lf 136905775538359) (lf 927831144039825438)) (node (node (lf 10551960982613844549646) (lf 9371909862027747311674) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 113813011087502) (lf 945840589646413850) (lf 113813011087502) (lf 113813011087502)) (lf 1056889) (lf 837768497676632116)) (node (node (lf 7583703085) (lf 9076437670186895654920) (lf 7583703085) (lf 7583703085)) (node (lf 67626206978075) (lf 1099009158747635748) (lf 67626206978075) (lf 67626206978075)) (lf 3391829) (lf 1117005968225271886)) (node (node (lf 67623924883483) (lf 693631311784656908) (lf 67623924883483) (lf 67623924883483)) (node (lf 68727060930637) (lf 909834881834975282) (lf 68727060930637) (lf 68727060930637)) (lf 918823943845543952) (lf 9371765728147973521432))))) (node (node (node (node (node (lf 1122313) (lf 8043681219631762702360) (lf 1122313) (lf 1122313)) (node (lf 104466222637210) (lf 909804095509135372) (lf 104466222637210) (lf 104466222637210)) (node (lf 1639378441399271468) (lf 945864778902454322) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 1080953530431176720)) (node (node (lf 46732801187861) (lf 7379517379178834346028) (lf 46732801187861) (lf 46732801187861)) (node (lf 178126521466949) (lf 1062930883167944724) (lf 178126521466949) (lf 178126521466949)) (lf 1144050661371822262) (lf 1135014319085289502)) (node (node (lf 270367) (lf 9298113888429124780108) (lf 270367) (lf 270367)) (node (lf 5436465225) (lf 891797393312727066) (lf 5436465225) (lf 5436465225)) (lf 3514795) (lf 918841538447507508)) (node (node (lf 11879702697) (lf 666607514460258312) (lf 11879702697) (lf 11879702697)) (node (lf 67626072629275) (lf 115454224187430) (lf 67626072629275) (lf 67626072629275)) (lf 3424599) (lf 1080980469741125716))) (node (node (node (lf 42334217805837) (lf 9371900838335818137628) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685107373) (lf 666610813532012558) (lf 12685107373) (lf 12685107373)) (node (lf 140203907735727) (lf 7748524331441874059332) (lf 140203907735727) (lf 140203907735727)) (lf 878304192119652376)) (node (node (lf 1253401) (lf 9371864818334892130348) (lf 1253401) (lf 1253401)) (node (lf 57729259986953) (lf 891794094777843732) (lf 57729259986953) (lf 57729259986953)) (lf 68727731871803) (lf 954855490918711336)) (node (node (lf 101166882300040) (lf 3355738145) (lf 101166882300040) (lf 101166882300040)) (node (lf 64327135158341) (lf 9224317877447106904090) (lf 64327135158341) (lf 64327135158341)) (lf 3473693) (lf 963870386754863158)) (node (node (lf 29140480991253) (lf 909801896485879816) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869853) (lf 108858631045158) (lf 6241869853) (lf 6241869853)) (lf 3244397) (lf 5756068777307456864272))) (node (node (node (lf 113810124972175) (lf 7527082322370501181480) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228243487) (lf 945833992576614414) (lf 4228243487) (lf 4228243487)) (node (lf 16175169712) (lf 1098993765584797778) (lf 16175169712) (lf 16175169712)) (lf 774708756574732316)) (node (node (lf 50031738740763) (lf 7896125296833490157620) (lf 50031738740763) (lf 50031738740763)) (node (lf 119860593516738) (lf 9076707892761608142868) (lf 119860593516738) (lf 119860593516738)) (lf 114852675792889672658419772) (lf 918828892922937388)) (node (node (lf 130304007577741) (lf 6979665953) (lf 130304007577741) (lf 130304007577741)) (node (lf 65426781003847) (lf 134148203560996) (lf 65426781003847) (lf 65426781003847)) (lf 3309867) (lf 1080966176089964602)) (node (node (lf 16577454263) (lf 882780298319052808) (lf 16577454263) (lf 16577454263)) (node (lf 778333) (lf 1126034055449444390) (lf 778333) (lf 778333)) (lf 3375485) (lf 7379400274593406222360))) (node (node (node (lf 96766755192972) (lf 8043699242826365239336) (lf 96766755192972) (lf 96766755192972)) (node (lf 96718788214909369626001440) (lf 9002956941965119864846) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 9298276040563618513076) (lf 756694358199435294)) (node (node (lf 86322065875085) (lf 9371864823832450269238) (lf 86322065875085) (lf 86322065875085)) (node (lf 43435743043599) (lf 945840589646364698) (lf 43435743043599) (lf 43435743043599)) (lf 115457138711704186097745982) (lf 918829992434565166)) (node (node (lf 130854635831471) (lf 7453115184498247565320) (lf 130854635831471) (lf 130854635831471)) (node (lf 2040023) (lf 1098987168514752548) (lf 2040023) (lf 2040023)) (lf 3227973) (lf 927853684363739212)) (node (node (lf 16711622839) (lf 1098953083654569992) (lf 16711622839) (lf 16711622839)) (node (lf 974959) (lf 1126008766681628714) (lf 974959) (lf 974959)) (lf 878288798419763216) (lf 6715425574329711493144)))) (node (node (node (node (lf 40134926082057) (lf 6715389547731715719196) (lf 40134926082057) (lf 40134926082057)) (node (lf 1548349) (lf 76969169731596) (lf 1548349) (lf 1548349)) (node (lf 132507057627309) (lf 1126008766681628722) (lf 132507057627309) (lf 132507057627309)) (lf 878287699444989976)) (node (node (lf 116558702772373) (lf 9371765739143089799212) (lf 116558702772373) (lf 116558702772373)) (node (lf 1026937276696404162) (lf 81366679339028) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 2039929) (lf 783718705078321192)) (node (node (lf 29140078370853) (lf 1107960283781840904) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436448785) (lf 1062934181702942746) (lf 5436448785) (lf 5436448785)) (lf 3408145) (lf 963869287243235380)) (node (node (lf 11879686289) (lf 666607518621007880) (lf 11879686289) (lf 11879686289)) (node (lf 138003407855819) (lf 111055640870950) (lf 138003407855819) (lf 138003407855819)) (lf 3359067) (lf 1117010366271782998))) (node (node (node (lf 112711552966797) (lf 7600815249972386922526) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058205) (lf 9002677718788222386190) (lf 12685058205) (lf 12685058205)) (node (lf 139654084812974) (lf 9224480030123436720196) (lf 139654084812974) (lf 139654084812974)) (lf 927831143637172248)) (node (node (lf 1261038684137005064) (lf 9371900847131911159852) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12101532530700077023240) (lf 1071938082557018132) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 140204713140411) (lf 1080956280485314600)) (node (node (lf 32438747504683) (lf 6979616801) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544200348022960848916) (lf 9224443978236673507354) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3440927) (lf 1135007172595253302)) (node (node (lf 93089501971846011145191444) (lf 1098953083654012936) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8389369933) (lf 1071967769371164710) (lf 8389369933) (lf 8389369933)) (lf 3482023) (lf 6641512492847125954576))) (node (node (node (lf 113260302041231) (lf 6863008542915004121128) (lf 113260302041231) (lf 113260302041231)) (node (lf 12819325103) (lf 882783596853936142) (lf 12819325103) (lf 12819325103)) (node (lf 16846315731) (lf 1108019656671527016) (lf 16846315731) (lf 16846315731)) (lf 819744752848519196)) (node (node (lf 120409073885339) (lf 8043744285419708792884) (lf 120409073885339) (lf 120409073885339)) (node (lf 59928551661581) (lf 9224317874148572020756) (lf 59928551661581) (lf 59928551661581)) (lf 139105067245805) (lf 954870334929666092)) (node (node (lf 129754184654988) (lf 945863682545041476) (lf 129754184654988) (lf 129754184654988)) (node (lf 1540295950055694406) (lf 108856349179940) (lf 1540295950055694406) (lf 1540295950055694406)) (lf 3359031) (lf 1144021520219095098)) (node (node (lf 3825655849) (lf 891787497708077064) (lf 3825655849) (lf 3825655849)) (node (lf 1990885) (lf 6979731498) (lf 1990885) (lf 1990885)) (lf 3539325) (lf 6346391613663047041048))) (node (node (node (lf 417813) (lf 9371900844932887904296) (lf 417813) (lf 417813)) (node (lf 1548473) (lf 9224443971639603740686) (lf 1548473) (lf 1548473)) (lf 9298276040562678857908) (lf 783715955963707422)) (node (node (lf 846763051944411276) (lf 9371927874227233570870) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 100949364644900102929465358) (lf 909811792090546202) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140204310388927) (lf 963865988708352046)) (node (node (lf 1450033) (lf 639585916293333000) (lf 1450033) (lf 1450033)) (node (lf 1745049) (lf 1071972167417741348) (lf 1745049) (lf 1745049)) (lf 3162443) (lf 981896879892283468)) (node (node (lf 16711622825) (lf 666609714020384780) (lf 16711622825) (lf 16711622825)) (node (lf 974887) (lf 1098993765584617514) (lf 974887) (lf 974887)) (lf 783715955024183312) (lf 7822230218754297856024)))) (node (node (node (node (lf 92369178460297) (lf 7895981168451274506268) (lf 92369178460297) (lf 92369178460297)) (node (lf 8389107771) (lf 1062926485121482764) (lf 8389107771) (lf 8389107771)) (node (lf 1080994217999302828) (lf 1098993765584617522) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 878294296514854936)) (node (node (lf 12282224793) (lf 9371783753541599313964) (lf 12282224793) (lf 12282224793)) (node (lf 963883583378350274) (lf 81370840088596) (lf 963883583378350274) (lf 963883583378350274)) (lf 13872528070710125199416) (lf 819747502097350696)) (node (node (lf 30239724216359) (lf 81366276644884) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 9076680874462378754074) (lf 1728595) (lf 1728595)) (lf 3375385) (lf 1135006073083625524)) (node (node (lf 16174686353) (lf 7305604282303086018568) (lf 16174686353) (lf 16174686353)) (node (lf 137453652033738) (lf 134148203626534) (lf 137453652033738) (lf 137453652033738)) (lf 3375457) (lf 1117012565295038554))) (node (node (node (lf 112161730035853) (lf 7379508364282998194206) (lf 112161730035853) (lf 112161730035853)) (node (lf 16980091037) (lf 8781343811501069385742) (lf 16980091037) (lf 16980091037)) (node (lf 1974385) (lf 9076743949046417866822) (lf 1974385) (lf 1974385)) (lf 981874339165716504)) (node (node (lf 1253525) (lf 6863008549512073887796) (lf 1253525) (lf 1253525)) (node (lf 110514207752328) (lf 7748515297854340235284) (lf 110514207752328) (lf 110514207752328)) (lf 140204578660539) (lf 783720904101576748)) (node (node (lf 1417261) (lf 135247849357345) (lf 1417261) (lf 1417261)) (node (lf 16443416787) (lf 6979633188) (lf 16443416787) (lf 16443416787)) (lf 3178789) (lf 918836589504331834)) (node (node (lf 134153036562613) (lf 891787497707978760) (lf 134153036562613) (lf 134153036562613)) (node (lf 6376087631) (lf 1098993765584617510) (lf 6376087631) (lf 6376087631)) (lf 3375481) (lf 6346391609265000529936))) (node (node (node (lf 82209907429036952849072140) (lf 7600959370658021179432) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 17114325175) (lf 909805195020877838) (lf 17114325175) (lf 17114325175)) (lf 66528305913909) (lf 918823944650850332)) (node (node (lf 119859250954395) (lf 7527109351664846848054) (lf 119859250954395) (lf 119859250954395)) (node (lf 130305886871693) (lf 9003074038853966594068) (lf 130305886871693) (lf 130305886871693)) (lf 139105000128748) (lf 1116987276527599660)) (node (node (lf 25841409253391) (lf 1108019656671526945) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650887) (lf 129749620244516) (lf 16577650887) (lf 16577650887)) (lf 3375425) (lf 954873083104755784)) (node (node (lf 3825639449) (lf 882780300735184904) (lf 3825639449) (lf 3825639449)) (node (lf 1597603) (lf 135247849472042) (lf 1597603) (lf 1597603)) (lf 3441023) (lf 6715371531134182948888))) (node (node (node (lf 679987) (lf 9372062974519473537064) (lf 679987) (lf 679987)) (node (lf 1614019) (lf 9076491719979493965844) (lf 1614019) (lf 1614019)) (lf 66528440148023) (lf 878304192522305566)) (node (node (lf 103364630315148) (lf 9371864826031473524794) (lf 103364630315148) (lf 103364630315148)) (node (lf 131405532717199) (lf 84665751126042) (lf 131405532717199) (lf 131405532717199)) (lf 140204243271870) (lf 1135002774548742190)) (node (node (lf 7583703087) (lf 7305550239107557474312) (lf 7583703087) (lf 7583703087)) (node (lf 1117010369560772760) (lf 130849266532388) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3457357) (lf 954876381639639118)) (node (node (lf 32439015923739) (lf 9076464693983683182604) (lf 32439015923739) (lf 32439015923739)) (node (lf 62129453998121) (lf 1126030756914511914) (lf 62129453998121) (lf 62129453998121)) (lf 878304191582781456) (lf 7822239225953552613400)))) (node (node (node (node (lf 1155085) (lf 8043699236229295472668) (lf 1155085) (lf 1155085)) (node (lf 4094009373) (lf 1125976880844259340) (lf 4094009373) (lf 4094009373)) (node (lf 69826572574767) (lf 1099008059235991602) (lf 69826572574767) (lf 69826572574767)) (lf 878297595049787416)) (node (node (lf 12215107736) (lf 9371846803936382615596) (lf 12215107736) (lf 12215107736)) (node (lf 1646665) (lf 882786895388819476) (lf 1646665) (lf 1646665)) (lf 136905708437688) (lf 900827139132686376)) (node (node (lf 57727112241161) (lf 81370840047636) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089988771796639938) (lf 9076689881661633511450) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 3490073) (lf 918834390481076278)) (node (node (lf 1482805) (lf 74769609555976) (lf 1482805) (lf 1482805)) (node (lf 1126020317460381850) (lf 1071964470836232230) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3490145) (lf 1135039058432458864))) (node (node (node (lf 43433863553039) (lf 7895981175048344272936) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228341807) (lf 78072305188878) (lf 4228341807) (lf 4228341807)) (node (lf 132507192107185) (lf 1098987168515031110) (lf 132507192107185) (lf 132507192107185)) (lf 734173611149213724)) (node (node (lf 1269787) (lf 7896044232040197341236) (lf 1269787) (lf 1269787)) (node (lf 181425459003467) (lf 9002893894868871446548) (lf 181425459003467) (lf 181425459003467)) (lf 1144052310303523002) (lf 837764099630121004)) (node (node (lf 59926403964965) (lf 108860308766758) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443416773) (lf 3355787300) (lf 16443416773) (lf 16443416773)) (lf 3424553) (lf 954865386523361338)) (node (node (lf 34638307680295) (lf 1071931485487153160) (lf 34638307680295) (lf 34638307680295)) (node (lf 8523604055) (lf 134148204068902) (lf 8523604055) (lf 8523604055)) (lf 3473785) (lf 6420223621556246741008))) (node (node (node (lf 97316511015053) (lf 9371846801737359360040) (lf 97316511015053) (lf 97316511015053)) (node (lf 516145) (lf 8781532962685419290638) (lf 516145) (lf 516145)) (lf 139104933028021) (lf 963859940924637212)) (node (node (lf 85837127537679366701088780) (lf 7822320307239519846454) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129756131049612) (lf 9224470996535902896148) (lf 129756131049612) (lf 129756131049612)) (lf 139104597409980) (lf 878300895061114926)) (node (node (lf 91277957943850287122137102) (lf 630578717172793352) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16577650899) (lf 107759119400996) (lf 16577650899) (lf 16577650899)) (lf 3506497) (lf 1080973872671359048)) (node (node (lf 8120639513) (lf 945830695518486536) (lf 8120639513) (lf 8120639513)) (node (lf 909417) (lf 1071964470836232234) (lf 909417) (lf 909417)) (lf 734170311808974864) (lf 6641602569237720039448))) (node (node (node (lf 5704687637) (lf 7527082324569524437036) (lf 5704687637) (lf 5704687637)) (node (lf 1613893) (lf 882786895388770324) (lf 1613893) (lf 1613893)) (lf 140204444672183) (lf 954852741804097566)) (node (node (lf 10671579279) (lf 9371927876426256826426) (lf 10671579279) (lf 10671579279)) (node (lf 130855776895118) (lf 84669375004698) (lf 130855776895118) (lf 130855776895118)) (lf 1056881) (lf 878304193998700596)) (node (node (lf 3288670225) (lf 9224011622776840503304) (lf 3288670225) (lf 3288670225)) (node (lf 67626341195803) (lf 1108016358136594468) (lf 67626341195803) (lf 67626341195803)) (lf 3424597) (lf 1135020366734786638)) (node (node (lf 94905178124558541550665754) (lf 8707556834106585333772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68727060930605) (lf 945863679390810162) (lf 68727060930605) (lf 68727060930605)) (lf 927831143100301328) (lf 7896044216647034552344))))) (node (node (node (node (node (lf 22541666230281) (lf 9371846792941266337816) (lf 22541666230281) (lf 22541666230281)) (node (lf 137451705696443) (lf 1062926485121433612) (lf 137451705696443) (lf 137451705696443)) (node (lf 139104396091621) (lf 108858631045170) (lf 139104396091621) (lf 139104396091621)) (lf 1116982327450206224)) (node (node (lf 99516339658901) (lf 7527091331768779194412) (lf 99516339658901) (lf 99516339658901)) (node (lf 8412670172896167502018) (lf 1071938082556903444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1117028513516011702) (lf 1144003926154002462)) (node (node (lf 270365) (lf 630578723279699976) (lf 270365) (lf 270365)) (node (lf 7583965263) (lf 909811792090644506) (lf 7583965263) (lf 7583965263)) (lf 3547567) (lf 927840490224205876)) (node (node (lf 11879702673) (lf 666607514997129224) (lf 11879702673) (lf 11879702673)) (node (lf 104576584825608357357961290) (lf 6979665958) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3473751) (lf 1117009266760155220))) (node (node (node (lf 95118293082253) (lf 6420223629252828135454) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685107357) (lf 7231790287708884205582) (lf 12685107357) (lf 12685107357)) (node (lf 132507191861423) (lf 9224263857341322543172) (lf 132507191861423) (lf 132507191861423)) (lf 900809545872900120)) (node (node (lf 10330428900450345582600) (lf 7896161321232462676012) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 44535120437257) (lf 945837291111596052) (lf 44535120437257) (lf 44535120437257)) (lf 69827243499579) (lf 954870334661230632)) (node (node (lf 12349472937) (lf 8657453092) (lf 12349472937) (lf 12349472937)) (node (lf 46734814781461) (lf 1125984577426096154) (lf 46734814781461) (lf 46734814781461)) (lf 3490077) (lf 981884785264377910)) (node (node (lf 64324987412517) (lf 945830694041714696) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820749) (lf 1071965570347876390) (lf 6241820749) (lf 6241820749)) (lf 3375473) (lf 5829855753602429288464))) (node (node (node (lf 113811198713999) (lf 7896017203845363302440) (lf 113811198713999) (lf 113811198713999)) (node (lf 8523341871) (lf 78072305205262) (lf 8523341871) (lf 8523341871)) (node (lf 16846332147) (lf 1108000964973756498) (lf 16846332147) (lf 16846332147)) (lf 783715955829489692)) (node (node (lf 6107389979) (lf 9371864822732938641460) (lf 6107389979) (lf 6107389979)) (node (lf 1679437) (lf 8707809040083765051412) (lf 1679437) (lf 1679437)) (lf 114852675792889672658288700) (lf 918841537910636588)) (node (node (lf 130304812884109) (lf 134148203560993) (lf 130304812884109) (lf 130304812884109)) (node (lf 1540282755446358086) (lf 135247849406500) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 3457327) (lf 1116994973108994106)) (node (node (lf 135252682408119) (lf 891787497708011528) (lf 135252682408119) (lf 135252682408119)) (node (lf 761889) (lf 108856349179946) (lf 761889) (lf 761889)) (lf 3391869) (lf 7600761203478323494936))) (node (node (node (lf 96766755192968) (lf 9371864816135868874792) (lf 96766755192968) (lf 96766755192968)) (node (lf 1564861) (lf 9076743918260092289038) (lf 1564861) (lf 1564861)) (lf 9298276040563618382004) (lf 878294296917508126)) (node (node (lf 103914386186389) (lf 9371900852629469298742) (lf 103914386186389) (lf 103914386186389)) (node (lf 61028197556239) (lf 1062934181702828058) (lf 61028197556239) (lf 61028197556239)) (lf 115457138711701987074490430) (lf 927837191689322542)) (node (node (lf 130853696299150) (lf 630578721601978376) (lf 130853696299150) (lf 130853696299150)) (node (lf 1761433) (lf 945866977925742628) (lf 1761433) (lf 1761433)) (lf 3293509) (lf 954875282128011340)) (node (node (lf 12416622761) (lf 1107960283043528712) (lf 12416622761) (lf 12416622761)) (node (lf 909383) (lf 945866977925742634) (lf 909383) (lf 909383)) (lf 756694357259911184) (lf 6862999526919656341528)))) (node (node (node (node (lf 92919001391241) (lf 7379472334386467536924) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094124085) (lf 882782497342308364) (lf 4094124085) (lf 4094124085)) (node (lf 139104127393965) (lf 945866977925742642) (lf 139104127393965) (lf 139104127393965)) (lf 734173610880778264)) (node (node (lf 954862087519273109) (lf 7379535393577343860780) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1026937276964839618) (lf 81367216209940) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 66528440393833) (lf 878297596123529256)) (node (node (lf 160531650773029) (lf 76968230133772) (lf 160531650773029) (lf 160531650773029)) (node (lf 7583965257) (lf 1098962979258777626) (lf 7583965257) (lf 7583965257)) (lf 3440913) (lf 981883685752750132)) (node (node (lf 16174686381) (lf 8707529810309797806088) (lf 16174686381) (lf 16174686381)) (node (lf 120410684874907) (lf 115454224252966) (lf 120410684874907) (lf 120410684874907)) (lf 3391835) (lf 1135024764781297750))) (node (node (node (lf 94568470151309) (lf 7895963155152276619294) (lf 94568470151309) (lf 94568470151309)) (node (lf 16980091061) (lf 693632410759413774) (lf 16980091061) (lf 16980091061)) (node (lf 131957436039342) (lf 7748542346939895201862) (lf 131957436039342) (lf 131957436039342)) (lf 954852741401444376)) (node (node (lf 10330428900450345582600) (lf 8043744281021662281772) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 13490512069) (lf 1098959680723894292) (lf 13490512069) (lf 13490512069)) (lf 139105067229403) (lf 1116985077504344104)) (node (node (lf 163830319906859) (lf 129749620129825) (lf 163830319906859) (lf 163830319906859)) (node (lf 12544308438262509879316) (lf 2818883620) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3473695) (lf 1144014371850010678)) (node (node (lf 93091568025198314593222676) (lf 1107960283042971656) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6241755165) (lf 1126010965704917030) (lf 6241755165) (lf 6241755165)) (lf 3506545) (lf 6862873421732043227152))) (node (node (node (lf 113261375783055) (lf 7379517376979811090472) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819325087) (lf 78072305238030) (lf 12819325087) (lf 12819325087)) (node (lf 2007157) (lf 9224471046013926146158) (lf 2007157) (lf 2007157)) (lf 837759151358033948)) (node (node (lf 120409073901723) (lf 9371909858729212428340) (lf 120409073901723) (lf 120409073901723)) (node (lf 100344827939109294114897932) (lf 1071938082557460500) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139105067245757) (lf 963864889196724268)) (node (node (lf 129754989961356) (lf 1098986069003108385) (lf 129754989961356) (lf 129754989961356)) (node (lf 14430134471) (lf 111055640870948) (lf 14430134471) (lf 14430134471)) (lf 3359035) (lf 918844286085726280)) (node (node (lf 3825655833) (lf 74773770420232) (lf 3825655833) (lf 3825655833)) (node (lf 1876131) (lf 129749620244522) (lf 1876131) (lf 1876131)) (lf 3359103) (lf 6420178589958019465240))) (node (node (node (lf 679957) (lf 8043744278822639026216) (lf 679957) (lf 679957)) (node (lf 1548465) (lf 9076897040647423164430) (lf 1548465) (lf 1548465)) (lf 2023543) (lf 878297595452440606)) (node (node (lf 86321998758028) (lf 7896107285733515526202) (lf 86321998758028) (lf 86321998758028)) (node (lf 100949364644900102929432590) (lf 945840589646381082) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140204511772910) (lf 981880387217866798)) (node (node (lf 3288719405) (lf 639585916427550728) (lf 3288719405) (lf 3288719405)) (node (lf 2040009) (lf 1098993765584617508) (lf 2040009) (lf 2040009)) (lf 3244363) (lf 1080976071694614604)) (node (node (lf 16711622809) (lf 666609717644263436) (lf 16711622809) (lf 16711622809)) (node (lf 581671) (lf 1126015363751493674) (lf 581671) (lf 581671)) (lf 810737552788455440) (lf 7896017195049270280216)))) (node (node (node (node (lf 109961364504713) (lf 9371720694350722990108) (lf 109961364504713) (lf 109961364504713)) (node (lf 4094074925) (lf 1125976880844193804) (lf 4094074925) (lf 4094074925)) (node (lf 1135037413527748780) (lf 1108000964973576242) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 774708756306296856)) (node (node (lf 14429708441) (lf 7822320301741961707564) (lf 14429708441) (lf 14429708441)) (node (lf 113263121064130) (lf 1071938082556919828) (lf 113263121064130) (lf 113263121064130)) (lf 16712130805) (lf 878301994170105896)) (node (node (lf 31338833174565) (lf 81366679298068) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033618231379) (lf 7453376403172240179226) (lf 50033618231379) (lf 50033618231379)) (lf 3408153) (lf 1144013272338382900)) (node (node (lf 8855234388183685070992) (lf 693629116385280008) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 120410617757850) (lf 135247849472038) (lf 120410617757850) (lf 120410617757850)) (lf 3408225) (lf 1135026963804553306))) (node (node (node (lf 1171471) (lf 7600869293167915466782) (lf 1171471) (lf 1171471)) (node (lf 9298010295745849426076) (lf 9224065669270903930894) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 111225898279995991999184944) (lf 9224317901636362715206) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 1080953530968047640)) (node (node (lf 1253513) (lf 7379517383576880857140) (lf 1253513) (lf 1253513)) (node (lf 1663051) (lf 882786897804951572) (lf 1663051) (lf 1663051)) (lf 1144052860663513306) (lf 810742501865848876)) (node (node (lf 26941055131685) (lf 137447141048353) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916693) (lf 130849265991716) (lf 14295916693) (lf 14295916693)) (lf 3227941) (lf 918841538850160698)) (node (node (lf 134152768102548) (lf 909801896485896200) (lf 134152768102548) (lf 134152768102548)) (node (lf 8523604059) (lf 1126015363751493670) (lf 8523604059) (lf 8523604059)) (lf 3408249) (lf 6420178585559972954128))) (node (node (node (lf 82209907429036952849072136) (lf 7822320299542938452008) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819226783) (lf 1071934784022134798) (lf 12819226783) (lf 12819226783)) (lf 68727329169461) (lf 927831143905607708)) (node (node (lf 119859250970779) (lf 7822257256844736544822) (lf 119859250970779) (lf 119859250970779)) (node (lf 130305886822541) (lf 9003083046053221351444) (lf 130305886822541) (lf 130305886822541)) (lf 1139548161054703804) (lf 1135001675037114412)) (node (node (lf 61026049810471) (lf 5239505895649074839560) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761479) (lf 134148203626532) (lf 1761479) (lf 1761479)) (lf 3408193) (lf 954873085252239432)) (node (node (lf 8120639541) (lf 891787499989942280) (lf 8120639541) (lf 8120639541)) (node (lf 133056209371298) (lf 891820483057057834) (lf 133056209371298) (lf 133056209371298)) (lf 3473791) (lf 7600815246673852039192))) (node (node (node (lf 1220629) (lf 7379481350381815316524) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 81366410887188) (lf 1630403) (lf 1630403)) (lf 69826975031351) (lf 900809546275553310)) (node (node (lf 1302559) (lf 9371900854828492554298) (lf 1302559) (lf 1302559)) (node (lf 131405532684431) (lf 891797393312661530) (lf 131405532684431) (lf 131405532684431)) (lf 1056895) (lf 1144009973803499566)) (node (node (lf 3288703017) (lf 639585920856735752) (lf 3288703017) (lf 3288703017)) (node (lf 67626206978131) (lf 134148204068900) (lf 67626206978131) (lf 67626206978131)) (lf 3359055) (lf 981897979403911246)) (node (node (lf 67623924949035) (lf 693631310845132812) (lf 67623924949035) (lf 67623924949035)) (node (lf 66527500509225) (lf 1108019656671526954) (lf 66527500509225) (lf 66527500509225)) (lf 900809545336029200) (lf 7896026202248525037592)))) (node (node (node (node (lf 24740957921293) (lf 9298077833243826683932) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107757) (lf 8707754992490189996044) (lf 8389107757) (lf 8389107757)) (node (lf 62129856700463) (lf 1126029657402867762) (lf 62129856700463) (lf 62129856700463)) (lf 810737553325326360)) (node (node (lf 14362591384) (lf 7822338316140471222316) (lf 14362591384) (lf 14362591384)) (node (lf 44535120453701) (lf 945837291111530516) (lf 44535120453701) (lf 44535120453701)) (lf 2056315) (lf 918826693899681832)) (node (node (lf 57727112224777) (lf 1098959680723755028) (lf 57727112224777) (lf 57727112224777)) (node (lf 1089990970819895490) (lf 9224263834251578359834) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 3522841) (lf 927841589735833654)) (node (node (lf 33538661834789) (lf 74770146426888) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241869909) (lf 1098986069003108390) (lf 6241869909) (lf 6241869909)) (lf 3514795) (lf 1144046257687216240))) (node (node (node (lf 43433863667727) (lf 7379481348182792060968) (lf 43433863667727) (lf 43433863667727)) (node (lf 8523341883) (lf 1107963581577854990) (lf 8523341883) (lf 8523341883)) (node (lf 16175186156) (lf 9076870049835984470086) (lf 16175186156) (lf 16175186156)) (lf 878288799225069596)) (node (node (lf 32437673631771) (lf 9371783757939645825076) (lf 32437673631771) (lf 32437673631771)) (node (lf 120410416455883) (lf 891794097059708948) (lf 120410416455883) (lf 120410416455883)) (lf 2072701) (lf 878304193461829676)) (node (node (lf 59926403964941) (lf 115454224154657) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295802005) (lf 108856349114404) (lf 14295802005) (lf 14295802005)) (lf 3522857) (lf 954870335869190202)) (node (node (lf 65424633258023) (lf 1098953083654029320) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376054815) (lf 135247849914406) (lf 6376054815) (lf 6376054815)) (lf 3506553) (lf 7600815242275805528080))) (node (node (node (lf 97316511015049) (lf 7600977385056530694184) (lf 97316511015049) (lf 97316511015049)) (node (lf 516129) (lf 9076680867865308987406) (lf 516129) (lf 516129)) (lf 136905641074869) (lf 1080953531236483100)) (node (node (lf 85837127663781805736280084) (lf 7896107283534492270646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129756131000460) (lf 84665214205978) (lf 129756131000460) (lf 129756131000460)) (lf 2089087) (lf 819750800632234030)) (node (node (lf 131403519221903) (lf 630578717441228808) (lf 131403519221903) (lf 131403519221903)) (node (lf 16577650887) (lf 1098986069003108388) (lf 16577650887) (lf 16577650887)) (lf 3522881) (lf 1117002669690388552)) (node (node (lf 12416639157) (lf 9002956938666584981512) (lf 12416639157) (lf 12416639157)) (node (lf 974953) (lf 1098986069003108394) (lf 974953) (lf 974953)) (lf 878285499884830736) (lf 6715389545532692463640))) (node (node (node (lf 29139004497941) (lf 7822230229749414133804) (lf 29139004497941) (lf 29139004497941)) (node (lf 46734412161093) (lf 891794094777729044) (lf 46734412161093) (lf 46734412161093)) (lf 136905775308983) (lf 963859941058854942)) (node (node (lf 12819095707) (lf 8855365006862502707272) (lf 12819095707) (lf 12819095707)) (node (lf 130855776862350) (lf 1062934181702877210) (lf 130855776862350) (lf 130855776862350)) (lf 3350935) (lf 900818892459933748)) (node (node (lf 7583703081) (lf 5682263782215928414216) (lf 7583703081) (lf 7583703081)) (node (lf 67626072694859) (lf 3355787302) (lf 67626072694859) (lf 67626072694859)) (lf 3490133) (lf 1144027565989544014)) (node (node (lf 94905178124558541550600218) (lf 9224065668171392303116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 62129722466349) (lf 107759119401010) (lf 62129722466349) (lf 62129722466349)) (lf 954852740864573456) (lf 9371783742546483036184))))) (node (node (node (node (node (lf 40133852274697) (lf 9371864807339775852568) (lf 40133852274697) (lf 40133852274697)) (node (lf 137451571470490) (lf 1098955282677268492) (lf 137451571470490) (lf 137451571470490)) (node (lf 139104396091597) (lf 1071965570347876402) (lf 139104396091597) (lf 139104396091597)) (lf 1134996725959720976)) (node (node (lf 117110136348821) (lf 7822239236948668891180) (lf 117110136348821) (lf 117110136348821)) (node (lf 954875284611965122) (lf 1098959680723779604) (lf 954875284611965122) (lf 954875284611965122)) (lf 1144050661371592886) (lf 774711505823563816)) (node (node (lf 270361) (lf 666607520298729480) (lf 270361) (lf 270361)) (node (lf 5436465169) (lf 945840589646479386) (lf 5436465169) (lf 5436465169)) (lf 3293455) (lf 954862087988478004)) (node (node (lf 16174686383) (lf 7231790284410349322248) (lf 16174686383) (lf 16174686383)) (node (lf 104576584825608357357961242) (lf 134148203560998) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490135) (lf 1135023665269669972))) (node (node (node (lf 112710479126669) (lf 6862945487022662680606) (lf 112710479126669) (lf 112710479126669)) (node (lf 16980091067) (lf 7748299121773691174926) (lf 16980091067) (lf 16980091067)) (node (lf 140203773255855) (lf 9076743947946906239044) (lf 140203773255855) (lf 140203773255855)) (lf 900827138058944536)) (node (node (lf 1261025489527668744) (lf 8043735273822407524396) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 57729259970569) (lf 81370840186900) (lf 57729259970569) (lf 57729259970569)) (lf 140204713140467) (lf 963862690173468712)) (node (node (lf 11812544648) (lf 108856349065249) (lf 11812544648) (lf 11812544648)) (node (lf 64327135158293) (lf 9224434971037418749978) (lf 64327135158293) (lf 64327135158293)) (lf 3359007) (lf 1080963977066709046)) (node (node (lf 64324987412501) (lf 74773770305544) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389369941) (lf 1107994367903711270) (lf 8389369941) (lf 8389369941)) (lf 3441009) (lf 6346364587667236257808))) (node (node (node (lf 113811198828687) (lf 8043591156435308150824) (lf 113811198828687) (lf 113811198828687)) (node (lf 8523341855) (lf 1125977980355788814) (lf 8523341855) (lf 8523341855)) (node (lf 16846348531) (lf 1099009158747635816) (lf 16846348531) (lf 16846348531)) (lf 878297595318222876)) (node (node (lf 102815008792731) (lf 9298113875234985246772) (lf 102815008792731) (lf 102815008792731)) (node (lf 59928551710789) (lf 9002956945263654748180) (lf 59928551710789) (lf 59928551710789)) (lf 114852675792889672121417788) (lf 927836092177694764)) (node (node (lf 103365905588364) (lf 135247849472033) (lf 103365905588364) (lf 103365905588364)) (node (lf 1540295950055694418) (lf 137447141097508) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3522863) (lf 1135009371618508858)) (node (node (lf 1515577) (lf 74773770354696) (lf 1515577) (lf 1515577)) (node (lf 663585) (lf 111055640870954) (lf 663585) (lf 663585)) (lf 3416479) (lf 8855139800492854706200))) (node (node (node (lf 96766755176584) (lf 7896161319033439420456) (lf 96766755176584) (lf 96766755176584)) (node (lf 1564857) (lf 1062927584633618446) (lf 1564857) (lf 1564857)) (lf 9150688575524852891828) (lf 774708756708950046)) (node (node (lf 103914386186381) (lf 8043744286519220420662) (lf 103914386186381) (lf 103914386186381)) (node (lf 61028197523471) (lf 1125984577425539098) (lf 61028197523471) (lf 61028197523471)) (lf 140204578889967) (lf 954858789453594670)) (node (node (lf 1071961176731410574) (lf 8707493781512778776584) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1745097) (lf 1126010965704917028) (lf 1745097) (lf 1745097)) (lf 3342661) (lf 954875284275494988)) (node (node (lf 12416622745) (lf 1125974681821446152) (lf 12416622745) (lf 12416622745)) (node (lf 909351) (lf 1071967769371164714) (lf 909351) (lf 909351)) (lf 878294295977984016) (lf 7379508360984463310872)))) (node (node (node (node (lf 110511187435657) (lf 7527046286976412385308) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094124077) (lf 891789696731267084) (lf 4094124077) (lf 4094124077)) (node (lf 1135039063399366860) (lf 1071967769371164722) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 878288798956634136)) (node (node (lf 116560313385109) (lf 7527109346167288709164) (lf 116560313385109) (lf 116560313385109)) (node (lf 1630279) (lf 882786895388786708) (lf 1630279) (lf 1630279)) (lf 13872528070710259515448) (lf 810740302842593320)) (node (node (lf 160532187643941) (lf 891789696731193356) (lf 160532187643941) (lf 160532187643941)) (node (lf 5436416017) (lf 1107970178647736346) (lf 5436416017) (lf 5436416017)) (lf 3457297) (lf 1080962877555081268)) (node (node (lf 11879653521) (lf 9002677715489687502856) (lf 11879653521) (lf 11879653521)) (node (lf 138003407855771) (lf 6979731494) (lf 138003407855771) (lf 138003407855771)) (lf 3490139) (lf 1144031964036055126))) (node (node (node (lf 112160656195725) (lf 6641611579735509680158) (lf 112160656195725) (lf 112160656195725)) (node (lf 12684992669) (lf 693632411296284686) (lf 12684992669) (lf 12684992669)) (node (lf 1144046262788145326) (lf 9224281872839343685702) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 954870333587488792)) (node (node (lf 10268876937) (lf 9371909854331165917228) (lf 10268876937) (lf 10268876937)) (node (lf 13490512009) (lf 1125981278890770452) (lf 13490512009) (lf 13490512009)) (lf 139105067229371) (lf 1134999476013858856)) (node (node (lf 163831125213227) (lf 130849265975329) (lf 163831125213227) (lf 163831125213227)) (node (lf 12544308438262509764628) (lf 3355754532) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3490079) (lf 900822190994817082)) (node (node (lf 134702591025301) (lf 74770146443272) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389369885) (lf 115455700910118) (lf 8389369885) (lf 8389369885)) (lf 3539313) (lf 7379382255796850196496))) (node (node (node (lf 113261375897743) (lf 7896026211044618059816) (lf 113261375897743) (lf 113261375897743)) (node (lf 12819292335) (lf 1125977980355821582) (lf 12819292335) (lf 12819292335)) (node (lf 68727597867093) (lf 9224480056511715786868) (lf 68727597867093) (lf 68727597867093)) (lf 878304192388087836)) (node (node (lf 102265185861787) (lf 9371927873127721943092) (lf 102265185861787) (lf 102265185861787)) (node (lf 130305886871749) (lf 1098959680724336660) (lf 130305886871749) (lf 130305886871749)) (lf 139105067180221) (lf 981879287706239020)) (node (node (lf 1433647) (lf 1107993268392067105) (lf 1433647) (lf 1433647)) (node (lf 16577650899) (lf 115454224252964) (lf 16577650899) (lf 16577650899)) (lf 3391803) (lf 918844288233209928)) (node (node (lf 8120639543) (lf 1062924286098292744) (lf 8120639543) (lf 8120639543)) (node (lf 1990851) (lf 130849266090026) (lf 1990851) (lf 1990851)) (lf 3383707) (lf 6862900447727854010392))) (node (node (node (lf 417819) (lf 9371909852132142661672) (lf 417819) (lf 417819)) (node (lf 1515697) (lf 693635709831168020) (lf 1515697) (lf 1515697)) (lf 69827109511255) (lf 810737553727979550)) (node (node (lf 103364630364308) (lf 9371846811632964010042) (lf 103364630364308) (lf 103364630364308)) (node (lf 131405532717255) (lf 1071941381091803162) (lf 131405532717255) (lf 131405532717255)) (lf 140204511772862) (lf 1080959579020197934)) (node (node (lf 3288719401) (lf 639585916695986184) (lf 3288719401) (lf 3288719401)) (node (lf 1646745) (lf 1108000964973576228) (lf 1646745) (lf 1646745)) (lf 3293515) (lf 1117004868713644108)) (node (node (lf 9150418326558640242840) (lf 8707529812508821061644) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 66528037642313) (lf 137447141605418) (lf 66528037642313) (lf 66528037642313)) (lf 819744752043212816) (lf 9371756720948718764056)))) (node (node (node (node (lf 109962438246537) (lf 7822320292945868685340) (lf 109962438246537) (lf 109962438246537)) (node (lf 4094074909) (lf 1062926485121548300) (lf 4094074909) (lf 4094074909)) (node (lf 1957999) (lf 1126015363751493682) (lf 1957999) (lf 1957999)) (lf 878296495538143256)) (node (node (lf 14429905049) (lf 7896107278036934131756) (lf 14429905049) (lf 14429905049)) (node (lf 117661167575234) (lf 1098959680723795988) (lf 117661167575234) (lf 117661167575234)) (lf 16712130745) (lf 837761900606865448)) (node (node (lf 22542605918217) (lf 882786895388745748) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410953392339) (lf 7748524308352129875994) (lf 120410953392339) (lf 120410953392339)) (lf 3424537) (lf 837769597188259894)) (node (node (lf 32439284441139) (lf 9002704737087451774984) (lf 32439284441139) (lf 32439284441139)) (node (lf 137453652033690) (lf 945863679390810150) (lf 137453652033690) (lf 137453652033690)) (lf 3440993) (lf 1144034163059310682))) (node (node (node (lf 25840603766799) (lf 7896017198347805163550) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564735) (lf 78067876003854) (lf 1564735) (lf 1564735)) (node (lf 111225898279995991730552880) (lf 1062958370959196230) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 1116982327987077144)) (node (node (lf 1515673) (lf 9371765743541136310324) (lf 1515673) (lf 1515673)) (node (lf 50033081294923) (lf 8707745989688981749780) (lf 50033081294923) (lf 50033081294923)) (lf 1144052860663513274) (lf 878300894926897196)) (node (node (lf 33538124898341) (lf 2818883617) (lf 33538124898341) (lf 33538124898341)) (node (lf 117112149942421) (lf 134148203528228) (lf 117112149942421) (lf 117112149942421)) (lf 3309861) (lf 927843788759089210)) (node (node (lf 134153036538004) (lf 945830694041731080) (lf 134153036538004) (lf 134153036538004)) (node (lf 6376087583) (lf 129749620686886) (lf 6376087583) (lf 6376087583)) (lf 3424633) (lf 6641539514444890226704))) (node (node (node (lf 82209907429036952849055752) (lf 7896107275837910876200) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 17114325167) (lf 1098956382189010958) (lf 17114325167) (lf 17114325167)) (lf 139104933028083) (lf 954852741669879836)) (node (node (lf 15944730714125) (lf 7896044233139708969014) (lf 15944730714125) (lf 15944730714125)) (node (lf 129756131049668) (lf 9076870022348193775636) (lf 129756131049668) (lf 129756131049668)) (lf 139105000128700) (lf 1144008874291871788)) (node (node (lf 61026049810447) (lf 5460866824533992112136) (lf 61026049810447) (lf 61026049810447)) (node (lf 2023639) (lf 137447141163044) (lf 2023639) (lf 2023639)) (lf 3440961) (lf 963880282359513160)) (node (node (lf 3825541145) (lf 8707754990291166740488) (lf 3825541145) (lf 3825541145)) (node (lf 16443613413) (lf 909834881834975274) (lf 16443613413) (lf 16443613413)) (lf 3506559) (lf 7895963151853741735960))) (node (node (node (lf 3556974613) (lf 6862999537914772619308) (lf 3556974613) (lf 3556974613)) (node (lf 1663171) (lf 81366679322644) (lf 1663171) (lf 1663171)) (lf 136905775538391) (lf 918823944785068062)) (node (node (lf 10551960982613844549658) (lf 8043744288718243676218) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 130855776895174) (lf 909811792090578970) (lf 130855776895174) (lf 130855776895174)) (lf 1056893) (lf 819754099167117364)) (node (node (lf 3288702993) (lf 8707502788712033533960) (lf 3288702993) (lf 3288702993)) (node (lf 51133398278171) (lf 1099008059235991588) (lf 51133398278171) (lf 51133398278171)) (lf 3457359) (lf 1080977171206242382)) (node (node (lf 67623924949019) (lf 693631311247785996) (lf 67623924949019) (lf 67623924949019)) (node (lf 1941613) (lf 891820483057057842) (lf 1941613) (lf 1941613)) (lf 900827137522073616) (lf 8043600154838469885976)))) (node (node (node (node (lf 42333143965709) (lf 8043735265026314502172) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107741) (lf 8707773006888699510796) (lf 8389107741) (lf 8389107741)) (node (lf 69826438094895) (lf 1099009158747635762) (lf 69826438094895) (lf 69826438094895)) (lf 819744752580083736)) (node (node (lf 14362787992) (lf 7896125292435443646508) (lf 14362787992) (lf 14362787992)) (node (lf 57729259987013) (lf 1098959680723828756) (lf 57729259987013) (lf 57729259987013)) (lf 69827377979483) (lf 918841537642201128)) (node (node (lf 89464347826477860678582280) (lf 84664811528218) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1089990970954113218) (lf 9224281848650087874586) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3375389) (lf 927848737836482614)) (node (node (lf 33538661834773) (lf 882780298319003656) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241869901) (lf 1107993268392067110) (lf 6241869901) (lf 6241869901)) (lf 3539297) (lf 1135043456478969976))) (node (node (node (lf 1216014783430770703) (lf 7527055300772736909352) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4228309039) (lf 78068681326606) (lf 4228309039) (lf 4228309039)) (node (lf 132507124990128) (lf 9224480031222948347974) (lf 132507124990128) (lf 132507124990128)) (lf 756694358065217564)) (node (node (lf 50031738724379) (lf 7896107282434980642868) (lf 50031738724379) (lf 50031738724379)) (node (lf 113263389532354) (lf 8781541973183208931348) (lf 113263389532354) (lf 113263389532354)) (lf 68727732084845) (lf 900814494413422636)) (node (node (lf 33538124849165) (lf 3355787297) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443416725) (lf 115454224187428) (lf 16443416725) (lf 16443416725)) (lf 3162411) (lf 963872585778118714)) (node (node (lf 11437512784544570728486) (lf 1125974681820905480) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8523604047) (lf 1108016358136594470) (lf 8523604047) (lf 8523604047)) (lf 3539321) (lf 7895963147455695224848))) (node (node (node (lf 97316510998665) (lf 7822338313941447966760) (lf 97316510998665) (lf 97316510998665)) (node (lf 499745) (lf 9076689875064563744782) (lf 499745) (lf 499745)) (lf 139104664330421) (lf 1116982328255512604)) (node (node (lf 85837127663781805736280076) (lf 8043681236124437119030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1695823) (lf 84665751076890) (lf 1695823) (lf 1695823)) (lf 115457138711704186634747966) (lf 837765199141748782)) (node (node (lf 131404458745999) (lf 630578717978099720) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761493) (lf 108858631045156) (lf 1761493) (lf 1761493)) (lf 3547567) (lf 1135017068199903304)) (node (node (lf 12416639145) (lf 1062924286098735112) (lf 12416639145) (lf 12416639145)) (node (lf 860231) (lf 108858631045162) (lf 860231) (lf 860231)) (lf 734172510832263184) (lf 7822194189957278826520))) (node (node (node (lf 46731190542357) (lf 7896017206044386557996) (lf 46731190542357) (lf 46731190542357)) (node (lf 178125984563269) (lf 945837291111481364) (lf 178125984563269) (lf 178125984563269)) (lf 140204310192311) (lf 1116982328389730334)) (node (node (lf 12819095695) (lf 7896161336625625464904) (lf 12819095695) (lf 12819095695)) (node (lf 1071970524325265550) (lf 1071941381091835930) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3449251) (lf 900827139937992756)) (node (node (lf 7583703057) (lf 666607514057605128) (lf 7583703057) (lf 7583703057)) (node (lf 50033349713947) (lf 107756703268902) (lf 50033349713947) (lf 50033349713947)) (lf 3359063) (lf 963886879429279828)) (node (node (lf 138001394393243) (lf 882782497342259212) (lf 138001394393243) (lf 138001394393243)) (node (lf 68726792233005) (lf 1098986069003108402) (lf 68726792233005) (lf 68726792233005)) (lf 954870333050617872) (lf 7822320290746845429784))))))
set_option maxRecDepth 524288 in
private def p21426 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa0c09685430a7e15bc2b682b90576100418183b3073a17242ab412d83a20b1c09d812f025a083411d853302de15ac29d82b905760a941d9839d0ab901ee24e813b058e01ec29b85350aca15bc2a0859704fe0a0c15c82bb025e04b4200830307660e740b984370b4a162c062838680f704ec1638111021a0a6c2a1853f0aca15bc2b6827f05060aec201840100f60e7422a8557065a15f42d6429b827604bc088893d053606645c8429b8276333c14d834d869a0a5a49ec13b025a04bc1638bb1127a14cc667856b193a0ae22e0c3eb0b82323a66bc3610635323e1f483dd174517062e083590b9e0fac1ee8bae8b830ad42e04c7388960c7a2e0c3eb07ba0a6414b8bb917320bd46394561835e119a100c0e318be022c04881ff0402323a283c5070a8514ce11d85330ac215b4088810d04fe100410681d102de0c342e045cf87d6173a66ac18502c52e961f483e31749334e27f85d299a315dc2ca4ccf858e09fc2198562999b0714665c1e10139332664684e293270a9c4c94cc183fe08041384cb786e2023a65ac23301e532ae2da8567098914e60368a848867150429c8597025a0ae4200814f086532a611884da993b0a6c16f829498a7314c0864c8f83ce09c2646c59b0bad31ae1ee8b3298bf038c06945cf80e60f745c745c98ad216522e3c24118d516860be85a0851709cc14545c589ee17122dcc107195516c627b8c8c8b5713e464e431984f20c622d1c3a9195114c608285308b3f13e42e441ad843206b2166c3a50599167627b8cb68b3313e4647455f83ca317a249c4f90925124627c849081bf041406f40dd820a037206cc10501b1036e08280da81c3041407044e189ea1382271c4f509c5137e27a84de80a30424028448f89f2123a261c4f70985015e084805680a70424029443589f610d221cc4fb0871029e08380a68153041c05440a5820e0292262c4f70989131e27b84c68a8f157c2a345878b3a161a297c59d0a5d15de2d585768ae716ac2b945458b5615122c1c5b90b0515ee2dc857a8b1b171c2c645718b8e15c22a7c5c70a9d162e2e7858a8b2f16c42d143c98b3e0f222cac5990791156e2cb83c88ab316541e442638ab6098a1d0c55904c50e1627b83b5093e0e841c240f7820603da02ac10900a903e608180f899670c346604c9b84e632d2264c219099132460848c9a98a30e8c659487389f63242144c27305110afe13b82be850f09cc143428d84e60a3218dc2790635155e27d8c50850b09cc142429784ea0a5a14ac27505290c7613c831c858709dc16142c184ee0b0229dc11f04c6155c2dc853a886710cc16f842c8abb098c1e488730ab9154e2a98262998f098c2af855c82d30bd414c416582ca09a40b4431f84f20c7a2c8c0fb01a9141e2c885068b0b15dc2d58584998b0e34161458f827604ba1c2c38509c2163c2ce85d6998703ec0274cc189f605f41f98438997f062c03140b98172023a65ec19300c932ee11984d8886f13ec21b4cb988be135a65bc21f098d32d61ec8288859b09f418482cc9967041410880bf01b932c6082821b003a0382657c26d004e019a264c4f7074e11542644cad834a06a45514cab83b6143e1e4850f01510a2e143828b07b20b6a090c1d9024114462d6859d0a21326e0bf831100a5146e2de859d0a3602ae08380aa8b93041c0ed80a91936124a298c3af043e132406e85258b92167429245058a0a14c22d0c3f103b2168421c40ad820a02b2654c10503b601fc056c0ad0a4203722e2c21f075e13142e2848e835b11440ea81ac994f0754652c10500fa02a264ac1071929328e13180ab0aae145e2dc85169943155c1314c85990a098a64fc107015a015c2d4c5170b721432281c1070b7a140c2d4457d8a0615f22a5c5cf0a9532760ed848f015a326e2de8c998b3a146a647c451191d325e1e4850f8a2e16e42cb45018a02143a293c5cf0a4d3256056852101c1324e057809e9917021c23045a98a3602a2087cc8b021d148629085c70a2915a628085a888d716ec232c5ab0ad10f2e23583cb08c914f6282853c992305fc1888438991f08642644c8d843e0ebc24984c90b8b16d42b3c5c70b8913f6141856709fa0442645c5370acb16442b2451d8a0a1472644c3590531321e0c48122990b13fc2ab429984ea0a622c9c3c918b2319c2c945cd8b9a173c2e14c83844a3206124827098ff0c641ca4c7d84de099c0b04c7b84e631cc15e8367051931e615e82f88aab1554131431986320c6c225839898ef0af416d4c7584e60a2a634cc6904c531ce15682f898e309d40004c6f88560bf2636c447090121ce282859e8b6f13d427c887289ff13fc2db432b873a0ec419541ab847206aa195c31507920cac2ca85798b8e15e22cdc5030b360f22635c1c908ea098c62c8c698aa6319e2e785cc96e30af41ca4b6796e20dfc5b341ab841a07240cb826318ce06aa2a4c5c70a91319e2a485c70aa931960c48229028d318e22383d498c308a40d94c5f845206241384c5d8492080a272c4f50776139262dc4e7091115362e7854c852709d41494c5989ea139262bc5c70a41170627d84370b43098c2d485ab0ab115fe2e7857e8aeb173c2ba456d8b82168229cc5b10ad913f627e853898ab0444629c53f0a671704299456f8b2215ba2b0c5c10ac115062d8854098a30c340be83f3086d) (ReplayFast.packedGroup 6 0x2e5c5ce8327151d10065c1840115212e0e194832517652e0622885b096fb08340e885528a8f151c2ec4a8b8326018a1acc24f030e09c219bcd9f06b20cdc5be833915150d666d48d9d17062e141ef8359170136d6230822d036136ce1b08c749b631dc468a83fb0ed936be1b184951b5536b665b84669b5712646d0c371013e02745c3c25103892dfe2318461090a08ac0ee808703610d360db8205049a034219bc34d06c22df46d08337036a2cb61e8833506350cde19b8b7f069a2e1c1b38b7d165a06941e8831b0e0e0c8c5c14337866e36a65be83d1063636821a6c34d1709369e37e870505221c2a19bcb7d15160cdc5be434d869a0f7c5c04da5845a06ca6d1c35f18e92a2e0358a8a866f0cdc6d0c07317050d361a68d9f970636760398b7c97b72f6c0ac8b7e9afb1bbc35983fb0de5355e1918d7c979f054c0ac8bce8b8f0eec2e34d2f875234ba1edcd5707b530f61f68c3c886f0c1421b4d9b8446080a177c2ef053136662a681fc9b2f0d7c2424c3d87ce0fac61e4d9586fe2fa2617c381185d364e265840e9b23063c0324d8f83be07126c6c25909e5362e00c80151b13063c0924bf183ee2fc25d6c37f1759361e0c58596990b321424745878b0e0d2a67dccfb0901361662c8d8381f2141628285d89b0307d45784b4783e607dc5a34b63834e2d8a6bfc257084e13c2235c49108d60aaa6bec329153935ee1c88d289af309a40a44d7787220b026bac395097135ce15782969ae307dc5f14cfb890a094c27842f185e233ea2b9c5730b29146e28d8d308af715ec1964d6f89ce12ea60dc1a9183535b603180129ac70c946b14d6b864a0c8c5694d69864a0c8c5674d67831a110a2e5c51d0b9516be0d189f0823f047c29e85ae9acb06940d18a9e9ac70c8c54f4d6187220b0a6afc1dd036135761ef8b8e9ab70d5c6774d59853e269a597cb5102362cba55ec18504e10f6e55e83db157d355e1f283df15993556071808a9aa7077404f4d51831a064c0184d4f80ca00b22cbc229029114d60d9822b0115100e11081b28223044420185970a69043e150810e8b1f07cc2c74d4d819635226a5c2270405298e6758a629a9308940774d4789ce12d26a2c18500c9288e5118a2b0346295a6a1c25709e1050e0a2814304e1288e0d281a9144535061a8831a9a270bbc67d438b8716344a69fc3690635315608c829f021d163e09d8c550b1d298e513832914c534f60c3816099d70c8c1928a2a8b8f13d42e34ca3820e328a0a6c1090299168627c85a087930c0c1e44ce9841a33aa2dcc4f90b7116ae08385aa886f05cc21b4ca583a63292298c21d19d104a627b8530824f04a4137812698b7111c62d4cef888e33ba662c279198916761d7859c9a3f08bc68f4d3b84b213ba140c3d9050134e61f784909a6f06040b044af844e12bc26b4437883a10da69ac1831a67093c0b0454b84de09b40d841bf815606fc2a585129a63076c2484d2f80fe34b6052832f0af21452651c1db194534ae17982c28a4b149406f4d2985a60b020a6c1d7029933661e08cd8995732ac249414d800a05ec0a680a49a4f156c2c18346874314041d04b5d928e2a1c1928b5c928f0c8c1938a7a9267251c0d289329a4b113c2474d23819203c21e4c3b90791348600c80649a3f00ac0794d1d8316019a68dc2cf0581346611481b09a2f111426584b89a2b052c3614d13889631cc688c35f0639343e273842897632ec406e4d0d8152053628b8ca08297052c136814c9a170d8400c4d0982fe0c4421b4d0783b602ac2d480549a0b076c2474cf386ce0d7c14b4cb984a633ca607c22d1971301e17982be94a3294460382e505ce3002603cc0f05c6301a529c2590201294652a8a5105c2294a681c185008a018a2c5c2570b15340612984ee99ff10a42188cfd830e110a67dc29506c20a6267cc44108212ff660282a117f933de2418363091133d61c58c7299e711fc2794cf1884a061c2204cef89ce1202676c22f01dd1126214804508550d6e1ad8449063533ae11c81c90aa933a61d7802307fe037c29284c699cf0754228848e99cb094c23f84ee99c70b3c15f4ce18462103426c4cdf8326019a66ec36106de027a537c52101510a0616a8288841300cc017818b00c9081e0fa81f914dd06de1038265041106d60db826b0369043e087828099b71abc35583fb0d0d336612384e2999f319c2714317862e0e5264ec3d1096a033425b4c8f80b20052291c0df192214042914c6b83b61244634c4370a0f15a42dd413189fe156a01fc1310a0e00fa629c007193d2ec628f8ba58a4e03da551c359063d24f635586b108361a2a49dc6f508321bba097cc53025d24e643985111921173e15e83928b930d7414c45c185a60afa2d2c5770ba9162e21384f28afb03b4078822b011d15be1b5836518fd15b611280f08ad70954080410d889604322b2c24f0ac707840e245578ace15522a1c03b00a9150612682028a7f0e3c639453b8442080a29bc44304da136a299c279000110ce0368aa288030c8c54b4387831a10fa15dc2a113290ae663484e2854b10b40c9804c80f70f8c03d429b896e094c2794283897612d411384da84ff08b426d407b87d601ea096c15312d501ee03d8c6a821b0e3c18e407b8b9e04ec2e082c707d20fac1ee807b174a24ec49c8433199e14d42b18111021a)) (q (ReplayFast.packedGroup 6 0x102c0a549ab8006049a498c931034606a460c493192622b3a4a8c5170155253604080a4929309ac0924941846210240c68148927f2adc6b58ac4926b24d40d18c1a926b2aa40d28ad285d70c0415b82ea92630694553492f8302058a496c3d1079a11a40488a96921b006c486883d027a2b72490cd9517d9247e57b837d15f102fe05f81f703f218cc03f8a98922b08841a649139222286c0f989fc922307e40fa89f8858f244409d8a0d058e2842488c9ff058e280a487ca1703e6284a486c83d15c91e963d28af8907b20f40a0813915f920f64fd813b13ed20de36480230ec920d600e801f0d8520ce1e68833029515ee1d883150af6156a419c40f106306340a3482f800602aa416c04308420bea415c3b305db0c041764829884a058a413c02f1b0e00ca29dc24d0a7520961aa8cf3052e0db4157836f024e1a1c3e88cdd052e0dbc30a836d0da6076c157829919e61b240ee809d04a2071423688250bd200140558c990b7a349468286d5089a3692412c04302020194030826d1aaa06c23e8c1270d0e185436986c907a20f3435a8467011e114c04087b90f9f2a1c08e8ace8f9b26e44f281bd13991f2e0ec83f109211f2605f80ac8f8f05fc02a47c581f602723e0c0d1044a08123ddc23301dd1ee63db899d1356069c4bf47b78f6e27440d489848f6f06940d1898e8f6b278c4d381a513991eb62238d6e8f530e6418f40af80860404133826904a201940578c928f4b2c8c0fa8b06815f019405781251a151d3e3a785c30b3e1d123a7c74f0bc604ac2cf86d28e9f18642cf86f08e3f0d7c16080270115000638e871f00011d363a6874f07a91e8e0148d1c8d0701f43ff4681888e1212339c83d0f76001c3e8466d859e326a087c323021d19a61f8859e8ccf111c6a3466581660cfc045463d86d232da30dc36506d60c6a30bc1f903ea2b7a305c26704ca06c22e6c251013d15b611684d68a9b1214277442f8776128427085cd09890ce619c8b15185e30b219cc339186a0e0c58b433986fe0df458e42ed856e0e7c2ac858d07110aae14882aa81d70a44176400f81d6003c08181050c7618f400040eb812603aa149c105020e1f143e481090f462a2c0318cbf0f8e06143e08419085e244409c892e81d70414083800f0c12182c000400f8c2e003c1288339020e03ac0ee822b04e224fc149818b0cd90a4e30b800f0456041c0848339127e09440ee82710cd2245433240eb8c2e1534007856d01d615b430b810702120894149861b0c2e003c19c81070082183a2b6c61b0c2e0ce4083856d04da0894699860e8adb003c333861b0c2e15341288339020e15b4138866d8b86178c0c286698306004a333c6170a9a003c137826b03be35b4075c0fb15c603aa2b6c0c70ad9183e2e185e38bc6183c00046658f521e9c09587ac8c37185c2a6800f04a208bc48a826f028d185e049800e8a7b14f42df454d801e024c08381090a9a0164149454d801e09442a6805f0c2e09c407381008c2f0ce4007854d00be24fc0128251020e170c30b800102c2178a30bcc7d0c1f185409586188bc7185c095861a8b87188431180008a9b041c08482938bba176c000400f8206041c30780af001d097e1278abc801f178c65a800f0bc6040c079822f0ccd09760c58146801f07844a087b9001e00342f1809703c21e9419c810304be089412e8833106e20c4095882f1a0620d4149866884bf178c079425d82060974340868300010976112810304ba209c085891300d6248a12ec22504ca1ed405d83c504be09740958665098e170c2a681fb0cda042c489892d126a069c49881c507ae1114231847b096d19b60818829104a20b46818293105619a6148890f0272249a332c10303ea248c08586630cca00022f1c7b90f4a07842f1866901ce0ce4081805f190609c412787b70ce604ac33647b782060ce40008671025619aa2f1c109020600942f147b3804a051a3d2c7a50f6601643dc47b38f661eda3dcc1090206178a3dbc103020e183e307860d00011ed609d813d12191ece05780ec8f6308bc0a347a58f4a02bc3d287b10f960ce4076805f0f66078464181030cd204ac338c6710ce60002334c1030ccf199c33480008f671ec407687a500be1ed40f0810304e2093c3d947b58f6203b402f810304ca05843d9c66d0cd600023d8c10902061ec449087b88f631f2c3d28339015e040c08487b302561ed469a87b101de08ac48f87b68f97042408187cd0bc717842f180008f4b041c08481030f4a1f2c3e6c22f004a03c23e5c1090206041c3d283390f9624843e7812b0f9a093c4a2c18502c1247e085891f03e6248a48ec2250405246601380f0922f245c4a489190652254248bc91d122e0c9c4a6491d86460c9448e4941845606c248ac22f04e2062448a493f818e24861128c5c86730ce44a08073127d24560c58012867324fc5c1891516ce24fc057808f067225140d28920922b2d9c49f8279020e01ac48a80af0c3a00025b3c93f16ce2e0e035891496cf09e40838105015e2d9c043860900012d9e05781dd020e040c1ad8533170e18324a1c3e112852d960ee8c8095c703c40444ae196ca2b9c571837d15c12d965b3838307022d92577cbc115de0e0c5d54aeb95d62ed4576838317512bae5c1838106fa2baa5c1cbad15e12a4615e8398870f102c1c344018802) (q (ReplayFast.packedGroup 6 0xc240838be08ab708540ba810b0ab6235c47387f5047a0ed40838da88ab713d4120855b11ee23c43fd83b5073e0c24083855c8ab7065c4918b4f00da06aa15cc4f50572237445f88ff100223b442b8107010205d408581aa857313d41dd855b116a22e442087e70482083c0ba81070571156e2ad8851109a215440788588ab708540ba810b0fb6156c46d87c90ffd1f6e46f88030f93041c2e3455b87760c545b7892908ea234411e8da8811b204c405881b011a20343ed8877020a156c3f0883b115a224400587c88ab713d41dd881106121f742ad87df1072145c00580a49027222c44088b1115e228c449889b1156065c18a827d17f5202e405880d9106225443c8897111a203c44c480b89ea202c3f088a51076227c456887f020e002c1d28309076a325c4a6480b89ea0eec4088309101601d440687dd861213d413e83a50b261f7444481070655164e1dd84f5048211d44a78592901703cc00d880a902322744508885111e21ec407c31508ea065c60a480b877613d4184880b101b221c3ef88a7048211d4083839f0b25202e18489170ae70b341d28572811b202c407880d011a205440d881310220904184891709ea0eec23a85929b9f11645b0826f0935116e0f4845b036537361f6833707a927164e2827b13360cdc4e38127056604646e5c29f0d313726071808899db00bc67680309287152c5b24937928624da687c351016a027a29eccdd052d07566878431030e34ca090c3f503aa14f4090438d871a0c7a609c07313992f961c0838317c92ffe0d18c13064a2ffa674c20d032e33a42a781fa9b8f100408b8abc9b8b05d410a826285170dbc1b5828b05b1059e0c2842704ae059a5b2c22116c9148603e8217194a148406e4dc3895231b26cbc3691b2d1586132826d02c112662228499067e15826a0c3351a8135160228d44963307740e282650365265e1e88d59038212124c9c07300de0f845764535932206944cb42bb8a6a0a7c15d453593262c62165c535011d05061658141022137061f689b8976f0fb45db4dbf84da09bc0d94dbd83ba026a6b9c3551ae527764d281a513b936ee2be808a9b730d94045490187762402507c3bb141d36de0c881df04e1243603f83a9121936d6273842a81d70c0c075450f820e0ea403f850e9b5313d410684a50571047e659800907e6047a2a3cc590a8e056a693c2c105ed037e1d7821f01bd27f603f83a901b527de00381cd0155255e12b84ee922327dc48889fc8b2b0c3c00381d300fa327a288c01f00fa255a286cd090a221f1a130c50d0a02145c2ca8261015533261df83030b3530960c8844097ef08cc48c41d583aa124a5eacbf7184a07d45ea4be1876a33225b0c405088529be2038442921b29bc06e490188de13823edc9010fb601fc43e4901810601f43ef483d907a243240fc17100a9206e480881f10320e7440d481f873e0e9440f490187520eb41d18900943b0c541d88d268797066c245832108a60f2c13e80831575283e23a84e081d70ee407547c786221f1a500ca01143a2f840a08a0e94032d84500813d1679287609d8139143925360e9894c9b3f02046cec30f03a6314a68dc15902aa293a671cce307b2346c63d866c9b2b187431a862507e61ed2540cc2f1502176a6c3c17d02ea1b426b7c6e50eee106c3be4bb5976a187a6b5c20d04321d1a6b1c62b00161d425dccbb9023a2cd249cc727127217ba6acc1ed03c60d8c04f4d578bca351e00386989a7b1a7435585e5079a00c4343841300420ff44b34d258346269a5c7c9ad133232040de8718965f2cbc08b811d171d2a06004862494eb29d408d8a809a070b141e68133021600841ff8031082a281266bc7250e1a065c3a049a38232268a65bc0070bc9326e4e4829f1395324e08c89b1053e26ca641c119130132064d08d59133d31765f6899c986b1a8434c82910d4d30be002800b0be92d465a88bfd17d930b610b80d898370cdc0fa89be98332ff44e489cb053e27325fecbfd05460a9c5fb4b51933a2d2c1518b5097db26bc08c89cc97bb194432d82910ca92ec6040807d0cad02f610880bd17612f660228c7c976b1844089861897671acc0128644975b01cc53c48778422086c10b887690cf219c1d2886096bb077c5ae450581ee14142704bab877a0f043c74ba988a607542474b9d810a06c25cbc0a1013a09242b14b859a7a10a2285c3d10a152e0e1aa829696cf152c305816296bb094c0e2456586fe1d62285c36719ad131e16a828c861702742b280a080a70c2c1d58053098e159c2854b57862a252c1954b53824e1a3a5a3c08301021822591c79f0f0e114c3894b1787a20f340da81e71b6929ee53a8a7b12fe2a04153811b0d312c561598ae7162a267c4d0829f15f12c56573811b16620a9c57cc75d07e21d6a573c6ab0d5a0fbc34c4ae5802a0f441e685970292022413582310246181c3af84630e261abc00487b895bb1de4148875c8b9b17340804ad3844e0812567c749083e1b7a4fac1a716a5243648689f4958b2a0c09e89e88c2f185c55b4abd96ba2d645b6832914fd2ade5ab8b4715cd2aa621084f0950f0e0c5434aa780da304a543c1f90e81286e5e881a91531285e6ab8bd9064e2a6a509c023142528366b18bdc93ff01ac56349f980e62ab22d8c1db089e16c24f1c223028d0036006812293a3) (ReplayFast.packedGroup 6 0xb3c1ec866d06ce0a320f6c1ed034e06944f444ad88f63402243c183049e058a1aec35d0d0213c4243449b89960b6a24bc117023a2a4a225cb6d034e2d3a204c11d12610f3e2bf8512857311d415c4219843222a410a88c68433087410c887c852725342e584c882531154041812884f309e414983a707522072149c27910320ebc4814279874a0eac1d6882084ef001c2884275808215aa139caeb03c70fb419c400983d6116c3eb863d06da0dc41b1827704e602fc4a080190012064c690806700661f143dd400986e20db43eb801908b618f41b4829304ee09cc05f89410062165465a85e30aba00240f1849504ea0fdc29b4009803209e413984af0812002422686910d3e2af40d1844a83c7078c24d844d00121a442f386130c82074c256427586da0da41b8863d006232d42ae85e30b2a00641b1822704f209cc1e78495092e135c48b84ab09120924138800902d61a4434f82750d1112be00486910bce1a543098641039212b60038d2e84eb179c25784ac801309cc13a85af0012324c4e940098012002c2ee45958062005c1398275011e32d42ae85950be616ba2aec08f002e1bfc360869b0bee157400286268be716542f9810b0e1209f438145f38d9609f436245958d4a09f434f440984e609d460c429388120a4c2ca41eb832207aa2cac3631b551026149837106c6126c0f1809e8527116c3eb863d06da0dc41b48363092a125c34185370812101c13c827304ee0a4c26b8393046600cc06987a700321adc66f85e3157a07a409c81351226193c39886230df616542f945e3803219643aa862f0ece1c2435285ff00161442149c27904ee0f3c25d8395017633dc13a84cf06b21f6414987c505f10a4e20480190d6e0fdc13c8273086211040c98d51009a32d414986bd0bc607a432c862f0ece1c241d685208bc7083c2f1812b0d1a191c36d86e903a2243235bc27904e61b2c35b86890e6b371c3dc4293852624da35ec6bd0e621cd43a587390e7a17cc01085728fb3064422082710386316a3ebc7c308b708b422d47c38c7a023205fc40705ad02360468d590f4e25041e680bf0f860d8c1b4837106da187430a8611052e31d431280190fa7042c2d747c386c635646d080a306c61a0e23d809e817f02346ac87a707a20f3434180bf01460d8c1b4836d092a0c6c14b8c7500321f0c3e987b90e0e1bf455e8c9313a635a44ed47d3879a31d40058dc70ea51f0e1e68c7507a20c6c4a086870d1e1a8c34c8abd03d2020409d844b127e101c34e47bf985e156a3d7c07d00fe1c1a3d5c0a3013502fe1b8808d1ab21e9c30e8611017e064c0098daf0f720db454040bf8886101c04689410c2a18746ac87a70c22042c34187af08fa070c3d5809d04e220a40b084cf044e08cc15f80410f8a0da41b685c30c12004c5408c7f13222adc05f862c8f5f0f4467b47ab8886101c34189411ab20f441e6847d038636bc138822706d2183c18d862d051a07a23d3c19102491a0e6ac83631b41171e67f843c8ae70c0c27a83bf0ae516be2c98c81054e0a845af417582ea05bc43a454382de00142a14593933e2d6c08d8b308abb042c4bf855d102e02043e1455d81061a0a2adc98b190625fa2acc5cd013913964ac89650232256a26ac109020e1eac3d387af021624ac48482a3052e249a257c021074a0c246cf82cd0fb215c427a83bb0ab112b641d87d7108a12b43df41eb83d60492256c0211b3d129e08b8119138d11e659b89bd023a2eea23bc459177226ea22cc11702322782223ca5117fa2cbc4294285988e2b341938c4083d3285c5068bea811b02340f4844708ee09b422c828509b511660f4808d08b2318a23bc1e9011a2d8463141e9811a07a423b8479078d115e5528aad06462a82225c27d15422aec55981a5128d101655e8931023210021e3c371013d0f1618a832b94fe2b1c0d28aa48573090427241ed940e16bc50c41e983d207b4142c40507a907b6221826d09a907a622c83d48357284450f813b140502366e7808d0936115c1ea408d9b9e09bc13581c703da07a40f581e3088611041fb84070812105c1ea845706da0d8c1b484d7095e0a1424e84a7089612b404682b9065606ac45e88491182231446788b711922334107823902ea0c241cf827d07620c544a5855c83570f1c0d588e111c623ac47287f9078a23a21e3c86510e221ac42d886f0fb20f16184827d01022d5a0d5c17502160f140d588f511de23ec47c88f3062a09f45ac41ab832e08e44928b4916aa33a40d58329017601d403e87bb10450f1640288070ffa20240cb827d16910cae08387f90fde1f643fe810b032e248a15cc2b90ab60f1419583c708ea24cc4a943c7820e1f4c3f987f702160c54494432b842a0eec27a83c702ea171c2c988d911a623543f8830904fa0204195459389ea08f46678b7c878f13d41e384e30bae1764663816d0b261f263e4839f074a21a23e4c863073a217a2c9c4f50b363324184885d19e220fa1e3c23d0482212a1e2c3bb09ea1f6c27185d7078a1f244238843073e0c242cd43c5820e0f141e387e30fd21fac13e85928f9305d41dd87db09c6176427a8cc7041e1f9400587c88fb708f412088b28f930eec27189510ba5156e27a87c902ea156c46588c30fda22ec1da839f0612041c11e820f0ab91f2627a884f10c2219c3eb886d0482)))) (q (q (ReplayFast.packedGroup 6 0x26a422c89ba8d2b002c34a46cd87e231aa33bc6310c4a19dc30a46cb8ef218ac3bb86a103b20fc41ec467b8bca1a7433d86a88d8b049c001800f0d7a18ac319882b0c511af62d587790d7a1dba360c74f126e1b043b7859f0c511b06360862b105618ca360c59f0ef21af641587928d6f12a425580d28bbf001468341ab824e0f34209802307f21a9424b81ab07fb190c35a807d0c2906ae15f883d0bbe06ac1fe82b70eed1a9635583fd0d0d0fe64fd8523121e1a5a029c2bf079a104c1fc83ff0046014c29185e4804714c401186428c070afc1fc80530c051a6e2f286990d1e184400387b88bbf1dac3a0879107fa243a298c5df003a14c22efc5df0042194a33fcac5027204ec4f7467b821220aa32ac2a1022e2e8a303c3d1019219fa2fccc370542277a298c0230bf10ffe1ff867a8a472824502811712cd008e41a80230bd10eb60a5869b0ef5014e1e6840f0296014c321865514020ffc01083ac80a70f34207814b106a014c36a877b14020ffc1d64053879a103c0a58053006a059452980bb0a621b1c01d86b287f30f34207802f029617e43b687630ee2194c68a83fb106a28041d6c1ab05c22882029c14b106a0eb410f80530da21aec29183f9121d014e0bb83ff00a5180e0a586030bd6181c2f885df0bd204ac1fc8a128a471b4432188350a451a7e2f480070c2900360c7800c8d371e3436a86770ebd1a561fa85af0d23277c09d89c68d1b1a9c34386a10cee1a620c3c18702c502c6058809f03ba023a342c6a101d61a6233fc0c7097119f600a81268cf71b441fc86d48c0318042f485fb0bea19de1488a008cdf31a4249450787e2124c2838d088cd703ec0b043a1847233a21cfc1bb07410bae175839f19a1178607d80bc807300e4335803b0bc100e601e80390bd5196e3d586108c9f0a4401d89728abb157431f40bd817a028231dc2a10d3117462278caa830b058c0b28185009502f666580bd04a60f441e681c5013a11ec059836f0c360dac05a8297054f2c5c63a812708ce129c356868f0d461a643dc8abd08a624c45ff82a71575129e1e683d108ce31d42538abd0b5e1d4a253c497079a0f442338c75094e1bf420487b8894f0f341e8846716a217fc0d187070e220ca419283f518850d161e68c7503d21d4c38386a30b5e35945a8423d866e049c3538199894e266c08d8b4081ef03dc08d811d146d03de51d81171489038607b819901c228fa0ccc15302ae2e4207bc337179e2922070c15514a903061e883cd045606c464581b2817b02f407083450f1e091c11e8bab0c9e0f4424e830b0142027437581e10bba12dc39f81f3025603dc366852f1282175c3c4841b09c502f607083450f1e091c060823d1756193c1e88337037a1c8c04e81e10bba12dc39f80bd03321c2a05ec1e1038a09942ee873f16322e740d8845f0cb601d43bf83a901790d0e59e8343167d166e37a846f0de1160e3a4846f0e89137e6cc8552868b03041a283eb066d0d16060864f07a20c2c050809d03c217740e284b704ca09a426f84cb02920dc41a2852908de1d2409586f48a531d1409586f089bf193c050809d03c2071413482370bba0c2c11e80c101c22eac0818371163210cc26f81230b0613d423787450de21ab40f985288b07040c3a486f50f421ac40f984f90a5305bc5d28b7c8a0b14140d181a5158114165b18a7c89bf02d404e44b18656112c0d1832a88671c542378710847b03041f4823c868b1b5c23786d2865f11bc239872c85931e8423a8728847b08f406080e11756193c18580a1013a07840e28237065e0b2437a846f06e21bc2164cb89178a054c07c852b0b0602cc2198344847b0f441e6809d0166186c1b5836f016a0dc458b877f18ea049c38584670e6a1a9a060c0a10c9e08f45e98b9501c21274185809d03c217740e282370962030416444b1813a07840e28265046e17745d58b0f0a0a03dc06787490a522e742a78715041a07ea11ec64f172e0f4411e831b01c2193c24e806b00de01cc5648b210a0a033c3a4809d0332021438a432f86de0a5a164c7490dbe05540a984de81c3038433d823d86d60272108c9410855038632783d1042203845cb84ba8423193c1e88b97096d038633e868509ea0eec24e84b10ce208f4222867f08de24042e885d30bae315c2bc84ff175219bc04e822d06422c5c0f38075010a06cc31d844d0996041410883a90b360384197801b059209ec16e86768d130ea41d286528d0300246da4659881a00ac0a5464f888a31b2323c0cb123914165d582470a090ffe1fe83ff0f35191649a8a8313ea2dda313c6270dc51906355875b0da21f4c387462f9ade24ec20f841d0f39189e34586d90d6617ac68186f28c470afc1ca43ad87560eb4330461389f613e43cc45ff8b5e17fc08e8117173117fe2f389d28bef10c4220457390a61ef400387d487ab0f540a3869d0d421a8c34c86b1003615ca2f9c257049612da2f3cc931901178e1878311060e23f221cc24d019a04020bec17d0871177612481c48b97002c1f985959826276a2b5c259009d035e4b280d71329156e4b68975023225aa24bc55b092e29d22aec65d17ba19443228655083a0fcc61c4537806e29a2288c18d0881137e1e08d8309bd11161b8809c87af0f5c26584451b5e1182264c00b095f164c4e9811913610f662818d30859f) (ReplayFast.packedGroup 6 0x1943368003080e19a410c87870252195c1d780ac8ea301ec3b68507017a3564263872506ce023c29f80bb04d609bc07985a30f3a0e8c16c80fb00c6008c0f6c1ed13d50e8e29f83670f3a0cac05d839107461a9c35183150d510e8e1b384050c5a195c3c083a30a41168e04787110c3a1a3c35a87070c92371c10d85a28e4b0d9c0478d5904d609bc1e6828d05621f4416a806701e6166430e87238d1e19243d784968b331e7424b86ad0d46179431f8453003a27c2263c50706ce01ec135826f079a051c26385988dd32b5460f81a316f11b1e0f48401080a1844356868b0102114c0aa8ad48d4b0d9c34786d90e0e2af40f484010232055414245998a0e02f46ac876d06ce023c29f826f04ce03ec0b085990cda1c44347870f0db21c1c1f881e908021a360a98a6314b119b633486a30f0a1b9c3c183f112622ccc5a08153147519a655e81e9080224c451181190c9f054c3454599817a03ec135826f028e006c2838367017601ec1fb89410816181c13c820900061664094c61d0c5a182409486388b3335640e380ab0a2a159c62b85990c9227f438345998a42197c2cc86608ba3184434785210c7d141e29f807b1ab209ac137809f03ba0dcc1558507028e372414083408a0f356403d809f03ba0aac05e826f0eda03ec690826702c2265c00c82970a0e11042e8843109aa184435386990d421a2c2f280070c9d135615580bb017a1354540865d0cd2181c04487b90e220fd437e4669852e0f441e6849d080e12a414485e70eae1d743a687590ea20bb61dc84f905d9197614b89d50f6a369a2e8c0bd05f210846bb84070ecd141e1378d2104ce05846ac801907ee071c2328a811b0e365405585190ad2141c20b842d05f219b432081ab0869141e17e84f30c5e1162232c0190c221a3c34c8ae70bca001c3da42ab87a20f34265846282f31ca4392871b09f220ac38e407b84de110c03d412189f220aa03dc07b04d609bc0a48d5904ce02f41e8812109b61d9c303854101de03c4080809f097201d4596801b132e02c46798367067a2d740ee839509e6301c013843f0bca1844343868f0d3205dc6ce41218eda354c6ac844d04d609bc0a483d1079a119c2838367003205e41f98d871ab2071c29c812109261e243ad87770c6a16ec005830308ca0aaa29cc2990f161d7431b8add00162752090c5390ea21c143638d630216048229cc1c7092616ec2b4846504de099c18284370cde105c0b186e10dd6186400582aa82f335640e386a10d0e1ab43558ae7060a05e4337826f04ce105c20e81630d15141e1e683d11ab2119c03d826b04de052405e833b093233cc1b380f300320b6c00d8641087e1844343868f15ce1a642f28179000e367464081a3139910fe00c8a8103560fe66e089d483572c546498af880f709ac13781491ab202f41e883cd0eda027c0ee81ab00f61d9c26d846706760d9c00c82db088600b43748a8105ba008c4ad83e112c901ee0d5809f03ba1db413780bd093a01ec1fc8421087d0fe61fc836704d6136c044826f029235640e385070d6a1c44324868f0e261c1c387821b07e21742283cd5904d6136c1378149038e191466d879d092e000c009804300c6294c00d80bb07f6029428a8c57185a197c32e866108a219a21fdc6350c2a0fec31c43f984d6136c044826f02920064221829b05b61e4454087b885b7010c690429b9ab2071c356868f0c7e1abc5738cdb170101ee05e81ab013e07743b6826b04de05246ac826707a20f3423184670d6e12ac1b381010032265c021844309e600b417982db00460fe403d8a810d4a1a7203dc95d12c601ec4b441ab813e0774044876d04d609bc0a48d59038e099c05e83d1079a0a6429c854105361134231846702020cec1b389970032110c3208723095213cc1618417085a0b5c02080310356180434685070edd1c8e1378d5908860a641338cff02c618bc3818722853702f413585390a82027c0ee876d04de05241e884db0ece294c4cb829b08861e822e8c3a90ba11eae6ac81c70cae1e1c3c283af08a232aa3d0c089085a010400987910c8a1ee466d8a81092e0d9c3cecb47176218b23c8c02d0d6a1924347870f0e2617b400e83fb0a4514e604f81c10a711e3e38286d90d1e1c3c20e84768a7302f4137826701f6058429c84f30ee3110c2164539817a356404f853f03ba02243b6826b04de0f441e687670862136c21f84670c5e0d9c29c801908ee1c8a39ec73d18911db60ef809e85b7356413383d1079a31dc16e82db1a5613cc141833b08cd1dae54084e48ecf09ac13383d1096e12d406682028eab0f4425b824d0ea919de33b862a8a7314e45b5476388ee116459a811b16e51d561e884b7096a033421c8541009a09b40b146c387a2103425b84b5049a03346cd453184ca35e2011c53100461b0a3a7c3cd1b251d2e1e880c9018e12ea39ec3e717791ce602381648ac71d843ad841b0dc10cbe128856285930cbc164878a8e6b068c6d347318f161de43888add0a0a2942391c3d109021ac435686a715ce11bc624470984aa3352381c477162a2dca197c32f0f1e11c439146ff84a2363a1f9c6fb0f320fcc3ae46fb87e20fd43ad46e987a2120435886ad0bca1a9c3088ae70d3211bc00389e487b3076c1ec46db9502116436b82e11366275408c89a08daf27644d189b488b3)) (q (ReplayFast.packedGroup 6 0x5946b08299079a12740078dbf0366100c0da8c61045608b4165833d08220d9c16b88270c06014e6c58066801f02f4046809f00f609640e2847b0c26037c273816508da358414c80bb07a20f3424e844d00a60dcc1eb84610d6e370c2558233036201d462f849b02960a3436286c10566000c00786bd0c6e18441f8863480a709640e2847b06ce117c19d833f0182152c4a18d191b1604940328d4f05b2014a06fc08d00f602f412c809f038a139c0b2847b1ac20a6429f83d1079a037c226846705560cec19f8463099a0d9c16b86b7196a09c46a88d8b024e075417082e703461e3a173c12714a2111c5f686a085c3049c58a806d16d1075609384970c221ab4573859e81bf023403d80bd04b2027c0e284e702ca11ec2368d61053214fc05d80df06ce023c0ea84d505c21dcc373878314a2107437481a5034e2a12170c16505c21de431586e508a602043748a9f02ae28aa170ca510962141417086e9064e069454242e185ce0b845118a3889ab184c38587110c3a1c1c382870f03b6041c1dc83050a1e1924064870d086f0e7450e43c986ce059433686a483ab30940ea801305ab064c22041d586ce32f4612808f079a0acc220843d051a09b40c683f705aa101c07987d10252166439140df817a023404f807b04b2071423d84e708da358414c80bb093a0dcc06f80751b92022419e82d90192181c072827109b6075454589411b6e004c26a86ad0d4213e433d41d5879a104c6c5818b0312119436d86ca81bf02f4046809f00f609640e2847b09ce358414c873103aa362c09380df08ca2a0437d865c81bf02f4046809f00f609640e2847b079a07546c581270a7e0dcc1a0828905323584273873102ca11b405d8d2100c2062c013801b05aa1adc2ae82c903b21bec248865d0b6a16ec6b18c570ad2037c3cd84370de50b263478cdb0c89075603d87a7079a14fc05e808d013e01ec12c81c508f60dcc1a0828909ce0e1c00c843d197a135434d408d853214fc03d80bd07a60f443a582c9091231b424a81d506e20db41b48d8b0116049c0da83450792023465e87548793049c0458165053218bc2ae82ed092e2a543278a2885db1e743d7861c859302f43a5853f00f62e1c10a428185120d0210ac29907a20f3404f8cdd06e20dac05a80b318ea049c58b8467094e1a9c34786990d4218fc35182910106141422b40c588da0dc419782c880f702dc6ac826b04de02f403d82ed0a82027c0ee81df0556085400c8373018a0a0419e806706ef042c180ca810bca351c30840c59ab20bb405e826b0a82027c0ef821500320a5c03d81dd0556031459680ef02160aec17586110d1e1a6431f850500fa0a8c4988a7a85d7125c0d586250dfa01f432841ab801616bc204861c82171ee4388868f0dfa1be462e83f5138e07cc4ca40c59ab202f413582ed0a8208541b98267013e077c00c829700f607741558997020200d41e8834100ea022457181ab072a12ec25c84f3018a042c15d87b518ba326c34c42bb97fa2cbc34c410b882e071c13782bb1326042c30886a70d3202a400385130bca15d416d86848217356400c829704de2a0416d802517ee358c29c84f905d6002c2d7810b0c290bae1e883cd0eae18943a687590772041c18082ea8577356400c8297038e1ed429a89dd0576184435686a70d322b9c3548107015213e421083770a3a0f2435042bb8dae179c2b240c580320a5c34786fd0df21c342ff80c5057506ae17680bd04ce09ac04f81dd1ab201ec155821506e60d0457181df00320a5c080826f0b820b6c179844108ca2a040d5850798ba0d0e03989da842b356403d82ed017a099c1358541013e077415581df020209bc1e8850b06ce023c07782150ece12ec283839506862dc4203842902c61a94317879d155601bc538434386ce023c15f8c070086011c00986a50d8e1ddc3dc421585da09ac05e82670a82027c0ee8367011e03bc2858d5900f60aac4cb81df0202071c13784f302d20d0c2548d2b0a0e0acc10a80030026010402c814705b2206c2638abd03d224c437c86b502561b62283c367079a0a342068724842b023c0e3826b04de0acc0018013008201640a382d9075e206c2638abd03d20464307868f0d0e18fc040821502723252263c7070c5a195c3ce8217106e32521a1c0bd04ce0bb41358541020205a403d809f03be35640ee8367011e03bc28582ab132e0fdc13783d1093a12e41ca8c07059e0b4c15981470006004c02083af0a0e0d0c26345078c221a3c35182930d5d0ebe19b84010e761b2409586e686870ebc08c8abd0efe1cec36486e702560d0a263c367011e35642638d6b080a1eaa263c7110c3a1c4c38385b10c910ebe1d78ad100da31121d7c11916de01b454442ed80f6141c176836707ad0bb66a985070eda14fc05d807b1ab209bc13380bd06ce023c263872505da1ad438385a303d2031c37c812b0cd61b62176c07b0ea235ec3b68507017a3564263872506ce023c29f80bb079a12741d7874b01921e440188413105a0bb431687850eca1dcc3c0810702410bb648b84050d5a1a9c354869d05da1a823c8c367011e009c00987b90eee2af4200878987c224c22bdc39d062215ea3bbc62d0d4600142fe43af8ea201ec3b68507017a131c392853f017600b401980fb06ce1e7404783f71ab2071c137826702c2) (q (ReplayFast.packedGroup 6 0x24c23683cd0c620b441b382cb0c5a113423084a90c660ec418a839d065b0d1c19685790b010b4612c809306e60cf419f82810c4a18dc00c861107ea2d442ff85af05a218740d98403010e31846df820b045a058c220838885a31ed40d282a11875069e05e82a5001e0f4424e807b03f60c94242809314a611b4168807d0c6e046c1b986251b16049c308849707ea0e1c59781a3034e16bc19d8b74870f349462e411b8c6e066c01a83d1079a0d9c31684671752114c2dd86e90a02046c2438c250c3218d420e862b0086176c3e38c910006006c643857d03f9046e31b83670c5a114c0cd83cd07a2119c308840505621ee423c840902362dd203ec19b017a003c1e8849d00f607ec19284850126294c01a846d079a074c03e837308ce0e1c1d180030562004c055805d0e12326422086c70b7a1e0c3c287cb0d450e8e03d800f093a02f40fd846d14a600d419283d1090a024c03e8373070e066c1e684670f720e8c3ce808101de03b43dd82250eee009c25c80430c450e8e0e980a9193216f41d18ba9092e1a8a1d1c4970d590e1e612812703a6000c00880ab024a145428c8c9904da062462b85010b7a03bc3ce838717521e0c3e385fc870f1e1432f86050da60ea4658407d87a207ec19284850126294c1b3807d0503362c093407d88da0f441e6801907461d7434c8387092e2a0403e865101de1eec6578b7f05010e8e0cd83d1079a0e8c00584970f720e1c03e84630f76197a1d1c6ad0d4e0e1c00385e500861a8414883b9069616242bf851d0b663294673863f0f761aba1c3c1d30f7202ac2268c990b7a3412168c0bd054a0f4424e807b03f60c94242809308da0b441c3836707461c4430e86fd03b60f140558c990b7a12441fa8d8b16a50f16001800b000e1a3c2f6818f02450e8e1b380bd07a2127403d81fb064a1214049846d1a3206c44a181b50a962d9c105822b045a1134092801905ce184c1c483a30eba1ab42e587988747041c68281db0b6a16f42df8567193202ac1d18cdb1afa002c0ba872f0476331a1d1c4c30ebe1e6c2e586ae871318dc30c86250c12184431a862107f60414186823b0b410e1e11e870685a302f4152800f07a2127403d81fb064a121404983cd064208f4233837305a2121c36c8125024e09b40c482b10a821ad40f4812b0df10b4603d80bd093a07ec1528325047a0f4424280930c3a0dcc1e684670d1e0b4415880130e121a92168c00f07a20f341598497051a1ebc32480ef01da1eec11282d11ae90c961b88682854b127405e807b03f60f441e6848918da024c1b68369092a31d4141c2cb1b1606d409381ab0dfa1c1c347861d08022af424b84c902320c941948c428357049c0da83cd18ea1ee415d850505061d4c0d586a285072af46e3893105461a620fdc3d1170e363404f8cdd0a7a0dc430d836b016a02cc58b80c5024e129c35186ad0d261a9c34786b1175209046698a0e81071c7436e841f0e59003e05e80fb017a07ec30380830cb235dc3a58259001e01ec17c82fb0a7a07fe27381c483f701ec05e81fb03fe0db4141828f99de0a92141c5e103fe0d9c1e683d106da01ec04181fb01163464233800f0a7e0bf417d82ad055e35dc0938387079107fe0fd829703fe0da4007807b017a03f407d809f05fa33bc0e241ff852e07ec041800f00f602f41e8837301fa03ec04f8d3705fa0be40e28d770722139c24a8db508160a0a0fdc08300f607ec0598d1883f70dbc14b836b010614fc05e809106d60f341e8837108ce0dbc63a80fd01f602d469b8127094e1a8c334868e8107003c29f80bd07a20f340fd80fb051e0be41c881ff06e20dbc1b580b50166049c58b8467094e1a8c353863f0d1e1aa404183c483ff07ec05e80fb001e0a3c17c839101a607fc17e80fd017601ec1e983cd013e07142368cef0cce1a041b68369092a116c3e18d3504be005463a8641093613ec1c4870b0dfa1c1c38685ed061e10da1c4c08b0f3a1ee424b87770c7e0ea42e8428f817a03ec07e81fb001e14fc05d807b07a20f3414b8cf30a7a0ab4157836f06da022c09381c5047a33bc23385a307460bea11ec3d1079a06d40d884cd08c107f63048615003a176a0fdc00f00f602f41e883cd0c0e037c0fd837106de0dac5ce829708ce136c07d80b305f235ec07941fb817a1d2c12c807b01be09c40b580c70192003c29f80bb093a12c41b683670bc2111c04f828f055e0ab441281c5024e11b4273873905f60ad426a84df0712083c095823b03f607f411e87930aa20ec42c343898e7e1cec1c4874083f7083c11d81fa89bf1bac37686e707130ec41ce834b071216342c041fb83b613e4083816b04c615546638c990a9e16fc05481fb091e01d422681a70a961a9226ac6370c321884308860f09f208ec10781d9126e137a24dc109093512c605e80c70192003c14b80fb088d126e08385da888f01ec05e82fd0f5a0a965c3809e801f02f407d800e81bf08cc303408d82ba0a92007c2990a7e02ec03d80bd07a20f3424e808d04b2003c1b8836f06d602d4059809318ea049c58b821508ce031c30384a704661a4c356868f0d461a5c13884f9122e05ac1d0400f817a023412c807b013e071427380df001e0754173c441087a0b862a5833f07ad07566df844082b305640ab8336801f037c046807b017a096404f81c509ce) (ReplayFast.packedGroup 6 0x3c052801d050602f4044801506c61efc00a8127011200542cc868e822b0d8c00a80d7824e125c23240a58506005400780d70296029408a8089031206345c1835f06c60d441eb84a708c9035e00e80210506005403d800f0d721afc2f486430d3e047c0a6812703961a1c0cd86bf036a06ec03f86c908ba1b4c1fa80d6837725f44c2897f1306163c4c6414d8c8602241fe86b5130226144bf8983120e085c0dd8197029a04ba08fc015023e049c343411f8392003c08f821b836a072e1af8dba8393003c1af83d6823f005404483fd092d045600e802105060054007814b014a051c4f1808904d6048c08a836302162a046ab4115801e0d8c155401d8506005424d807b093a187c31285db0c12007430a814b07ee029430e81c9042e04540a389e304d6133c31081230c7208e430884f70b3a05ec2ab411582d606240c0818d0c222ed408f8634814b052c114814705c236fa00ec6250bb60c3c30480150936007409386111502072c052402180420d8c00740a5920a086a010c0bb0506005403d849d004202940938114855b27ac53c813915310a960de83d8851f0cdc4cc813912b5087e0de851a822b005424d86ad0d261a6430885e50c7e13e40ed8007061e086c34381150295086e10d8177003a015c4ad839f12bd04561fb894108161abc34e83ab043e167400f8524814b0084141801507a20f3454084e5014a04541fa86510bea007c00e874d13a21afa08ac6050cbe007c00e876f13a21b4a052c283002a2a04272802100f6271c4d38139014a17bc32586b9003e274438d40a585060054540807b07a21f3424184e704b211641ae83e513a90086141801500f6008409e83f703fa2a041f98c5d09ca26e44e389a7022a04e4152828f196602942d386370c3e13fc0de8d38851f26e403d87190d7e1f3408986c309ce0a3c37042a5937201ec39386d10f9a044c36184e70dde0a3e12c892e814b32cc2d68c9900d602920fec015024e1a4c34c86110bca2b9c35588730b5a32644fb413d802a049c0a5813d0d32184434385e515ce18fc003801d12c904f60a580151502361c62e84e503fa0fcc4dc89c713be04f436986bf0da21ae418681bd07ce31aa010c015079a049c6bb82890516052c01080230ed61a6465b8d3c851700541e68127001e103c3a78413099e051c6df808908ca125c1af80bc85070d8400742218afa023c06f80f2834f117c04540218296185430886290042176a05ec79d05da1922010c021058e148a03ec67b0d4101ee04c800e8057129c0d5868e801f0f3405e807b034e003c1b8836d06d2027c14b8c7504a2071424a8282801f01f403d80bd19de2e1c00780b3013d003e05e807b00fa33bc5c3802b19ba003a015c0bd00f601f46778b8707a20f3401584cd036207ec233402b87a20f340fd8460801f02f403d807d19de2e1c0d3800f0442085407787bb044a08840da8297017a01ec03e8cef170e069c00783d1096e12e45298395013e02d410a808d180e0dac09380ed00560b4c2538443059108860d3807d001e02f41e88221051612dc25c8a5305e60e52145c221036a0a5c05e807b00fa33bc5c381a7001e0f4c1e883cd049a35246cd8101013e02d4179804306d6049c2b7802d096a0a2c2538421082a0b22110c00f017a08841268d4a844306d414b80bd00f601f46778b87034e003c1e681fb06e631d405a81270216129c15d86930d2e065c34741fb86d6027a0d3c07d00f602f41e8831b0c360da4147407d80f602f41e8849d03f611b403e831319ea31cc18d861b0a160ccc596833106d233cc0da84811b860bdc259811b034e1e2c3888add03ab14140ea8c08834f06d40d3878d0e161cfc673821308a216d42b384c3098a0fdc1d582d70ed1069e0ed81b5034e088437e83c51b4e02ac1e78348844311443af877b052214140eaccad1695069e68285b30b6a15fc2b38349068e369c1e183b91ad613143bd411b836a18c431b861d0c4a18e4315845105221414604407d893a02f403d81fb001e0f440d38297053233cc1b7836d0b9a12041788043072a126c0ea84f900fa01d4165808f0712113417386310c5a176c319857b0c6901f61e8849d017a01ec0fd81a7052e0db4240800f06de1734157812705321ce429e82ad19e611b41e6823d08ce1a9403e811a83ab0f4424e80bd00f607ec0d3829706da12041b78cf30c6e0e2411e807d0e21069e24e80bd00f607ec236800f07a20a9412c8a53064a121404981a700ea0b441c48367067e0754254822107461d72110c3d91b16049c11086fb15cd08860c3843d0882064c2038d270099075600780bd054a09641e8849d00f607ec19284850126069c10182d107120cfc1b3807514a611b425c8395056a08840ed83d9015232646c581270b7a0ba43af869919ce1bec0ea86fc85d30fbc1fa86ab0d5e11046738dbf0d1d088603a80350f161d7411080a90a2614642ba850105d21ce402186f10c0a0c3c003881e85d31d743bc8add06060ee4174422183a6075c38886ad1b7e0492101c203044a088404443a38746369404443a380ea08cc043827101e21c440b5805b00363674302438980ea02f41e8849d00f607ec1928485012611b41e682cb089a11842548387065b1e4c3c2839d0f160ec418a832c870f076c2818d0485a301d405e83d1093a01ec0fd8325090a))))) (q (q (q (ReplayFast.packedGroup 6 0x12ea016c01d001e0f34021804106c2368c02c808709520b0c01680bf00b710b40a6404d8eca1dcc3c081210f0900b600e804300b2021c25482c30956003c1b2836100ba323c1e68da306c60d7c24e8127005a1ab434c86a10c221a8c34b869d0d5213e4083827d056e20ac5fc81f317ad00b6007836506c20174647807b003a010c020805900b6021c25584a9005a0d4414a836306be129c0da822d1a2e209c07d80ee805b006c12c836106ca0d8c1af80750116023c0748027004a09c409381c7035e0d5c13f83f701e20134054810f0a2a1d743c2802d0edd01365da804c821f13e408380a90a2a32642b8811500160fd408787cd0e35045638c872f0d7e05d411c820f04c5043e166800b07ea1f3439040f18d5a1a6435086110d3a1aa43e48309076616e2043c05d001e0d441b2835f003a010c1e880870116181c08a80270c4612e2043c00f06be0f441b183cd08c20d941b0805d191e0d4400e8043052a06d4093802a80bb003c1b2801d00ba347412e818b1292342a02ec00f06be0f441b183cd00ba118402c835106c2368c1b2801d008603c413582cb036a088405e8235010e05e425982c305b2105433f8d150d7e1b24369864307961ad2078c00f06be0f441b183cd00ba11841a883611b460d9403d849d01e2022c0108087021e185435c86d50d921b4c32186b5039a114420081bd0b89043e007835f06c20f346d1805906a20f441b1805d08c20d94078808b0042021c05e8179003a0104021867f082210540c98cdf05b2000c1618cf90966139c087417994ee07a46b28706821f008405e808b07a20f34230860f014e14542a48529021e27b44f8848d13e5043e08781390e0e06b43c340df81be1ad2078c60701e1021e1e883cd08c2022c01080bd010d02e6118825c80fb187c083817880bb017400e804300b2003c12c836106ca01041ab84f3085a362c66f405d803a003c1b083cd1b46010c02c84a905860b64255835106ca0d8c1af804100f60f44137826b038e019c12e80031a160794047846704420ebc05e86b71036021c2638cd706ae07a430780a70a2a315c02e81bd14e62b0c1bf8ac880bb192c628871680b30074021800f06c20a541b2835f008210c403e8d0b00b201743178d8b04d6079405c80f3017a044654a83ed157d017600e807d00ba010c02085f6821f2af409c81e881bf185436a82930d91021e15684570d9101f600e8043008210c40078361079a368c1b1807b05aa01461e8848308620a5431781270e061ac434986ad15ce11c439e404d8c1e0cda01dc3f30bf217fa018c2711982037c069401d801e025400e402d8ae20b3200ec00f003a00b401d8363006100ee115808701de06d422f860680630a0c00a802d024e0c0400e822b033601ec1e883cd18ea00c4133826904b206cc0d880c109060f5c25e844300761a4c57387cc807731741f9814080630f341418c75002a00b40938301003a08ac0cd807b001e0f4401d874b090614ec07880ef020212dc25d801b00ea00d425e835100a2317402681951282171c5b8803080a30c0430886990bca029c18785a900a1013600a8127060205241f983f7028100ee0078351079a0a0c63a8015005a049c180819b07a200ec0268461097a12a403e89cf139231744e0899d02761a6435180a584fa044203ec04d003a00b4115819b0506005424d807b093a049c05281b104e20504087843d09ce108414a808d05862e3c08082d7017605e403e83df1365043e1f9810e8283271c4d389d313be05042c7896501c62652087c1270c221a4c3568ae703b6043a052c015024e0f3413781c70932110c05286110d261ab4573810f843e26e2052c49707e601b44ed404d803a00b4115828300f6003c6df81b504fe06cc2cb860703ca03c422180a506aa10fc66d403b879a0a0c63a801d005a08ac0cd801500f6003c1fb83d71b7e06d40d981e5014a03c469180bb0c0e00ec0fe8a8107e6141a01dc01509361274203844109ce1084211829502f2013408781a703762a043398573007617920ddc295002a2e3c3e6807d00e626da03ec1bd0232242c03e41a78576272c1f689ae821f005408781a7057625c20d3c1bd00e6290a087c01514da25e45328a5d14be28f4540810e814b006c071810106ae00d42798149084202920cac941080e00c20a4c01503fa2a041f987cd127100b600e8283002a01ec00783d1079a00b411981490e96096408f808f044204341b1846709b60fdc0a684e7024e07bc1388143087606540fe858b052a129a0a6c3571b19052600e802d001e1eec1af808e827b18441c386ac805b0074141800f0c0e0d7c0164115849a080c6a4402d802a003c1e883cd011e11a40778d4904da09ac091836306ed0076141800f07a20f3400e802f005a04f40a4811f08d204540c6840b0885045605e80890229052609e801d005a00bc00d828300f6003c4a08231081a05240b5818906be022400a80bd092e184434986ab0d3217940e6830d18a504f600e802d005e0a0c09e84bd08b610345728ca9034e152a010c3d1079a008209ec00f07a20f341af83630043022c23081b4803b003c010801d04360074141807b0392053422d845f027a022c2a58442829b003c1e883cd06c60d7c230411f86be003a00ec00f06be0072052c4230099007600783d1079a00741b18466803b) (ReplayFast.packedGroup 6 0x3644a08443028635641af83650116008405e849681b3016c01680250052003c1af83650116125c05e81b50e9e209a05cc0d902c901e6016818b00f2019201ec1590ec61a8401e866280f3016c016802500520074007804f06be0d8c1b2808b00f2049c05c8497017a00840da882712821d3a05cc08b079a0a2431f86a30c221a6434e807f04fa2ad44c380b905460bd455840b9951e2ae40aa8a9a80f300940458029079a0a240998bb30dc61b8437386f10c3209f403f8a8f130e2a84005868b07c2321c15281df0db900e60aa8a4a805b0074007836306ca0d8400a803900f200b2043c1df013500b60a78049024e144401680df02b2021a03cc01d0072053c024800f06c20d9400a8363024e0c0405c80db01be01e4218803709ce0f744bc40db938e054c4ba40b9801e0d941b08015024e0c041b1801d0072053c02489b912da00dc06f8079801e0f341b1836506be016c1e88941031a110c2108461081612d425b802f0c8e353413382ca8073003c1b08365002a0d8c00e807901b6049c01c8301017226e206dc0150cfa0c0407489b880f3003c1b08365002a0d8c1af805b0036036c09383d100f206044978165088214c41278257006a0fdc241814881d3035c0c0844101bf0fcc57340db801e0d841b2801506c60074093803901b602e605c80d707e6109402580d881b7003c1b28361002a049c180836306be016c00d801d00f2036c02582f507da275206dc181001e0d9400e8d33013501e618085eb0dc21b9c37886190d1605ec18781d900f2327a01cc00f06c20d8c1b28015024e007416f804b01b21a2c01c80d7006103661e88d370be613a44a0842881af1b8437883f50d1502e6350868b084a2b9a043ca4514d20554526405d87a212d432384b680b7017402d814b081a0a0c205800f06be0d8c1b283d700be00846df87b080bf003c1b2801506c60d7c047805e80bb062c12e87b10452017202cc02d002e012402c80870d161aac20e86a0815f368c16c408787e600c202fc2ab024e1194180849700d6317202ec14b00b6102c007835f06c60d941b083d7012202f402e8d1d01ad01766c5801504d6097202dc14b003a003c1e8805b1282063441989e30f6209941358229096e017c02e8a8b009e0d942108cb90135017e211892e80bb0f4425b84b9003a003c024805d057e108417e835309e5017600e8049019e003c18b83d701220d8c092836506c235b41bb4037807219e42fd80370dc9016e0a583cd081e08c40a3826f01721d3c007835f06c60d941b0828b059603ca02cc03902b21b92018c0f712e900b600b802d07e611dc5b9402d8092198c2f2868b15ce14da00ec00f003a00b4026801b00b200c4016801d001e0d7c1b28361052a017c05d80c9011603f41ab894500b600cc104818b0006342c2af80bd00ba1adc279842d00fa0fdc221407d84f202f409480a70a2a315c2b880db0ca2194c166865680bb0074016894500b2327421889410c5e044202dc01b003a00a4018805f0192003c1b2835f01160f341b08c7500b2358416b83d7036a02f41fb838f01760d8c016801d093a017465e80bf000604a405385150ace315c02d405d803a00b402f80fd128a003c1ab83cd06c20d7c63a80591ac200c4064829506ca10b46c6805c80bf003c1b08365005a0074080826704d2362c0324059805a00c421c801d001e0f44026805904ea040452980af06a20d5413284b701de2dc417e821100650166007802d00620e4403d4031805a007400783d1079a016405d83611b460d7c1b18365063a0134018808b00be0d5403282090f46063c2a584670356168a018c00f003a00b4018804d004e0b0403dc35505f1017e007801d005a00c4026805f00f60d94685836306be01641e883cd01a60d541138cc105f20794694846709b501ee007801d005a00c4026835f00b208041e8831d06ca0d8c1b083cd1b46127464e84b90c0e118412c8167198200841ab8355017a13cc17c8421058234a4014807b03d2100449f8d7d02a6289c6758a2480f71d4c3c182190e0e1e141f787aa809b0d940744031803a00b402c8031193a09644a2800f0c0e02541e884b901760f3424e835f06c60d841ab835118ea008427980bd085a32f454581930006006c66081c708860fdc0948107015614542b38c570ae2016c0148279009a036c32882cd0ca5016e0108129017a0f441e684610116037c02d821901b2195a02dcabd03d227f409b86490cc2197c22984c280630b0c02c801d001e0f3404386b70062009c1af8db305b100c60168087003a09644a2800f012a12ac02c80bb00f60f441e6849d00b632f4545819312820d7c0018d0b0022343c143801b18be00c41b1835703ca071c03e844308ce0fdc1d780f10c3218dc31086150c3a18b40b684f9122e0e82078c3cd07a2119c08380ab0a2a15c4078804d157a043c0d286fd059a1c02087c457064e0ca45fd40f181e206f45538aac81e30f84625405b810e00b400e8259128a016c0074087803a00b41e884bb049a25140078095010e03a60318061031e342a043c0590e9600b400783d10976093404a835f01160d841e68da306aa0d5c1b182c3017601ec24e843100ba0824019807d1a1625042af862f017a2aac56b81bd15290176218800f06be022c16b83d7036a02f41ed4059805a0f440808a53049a)) (q (ReplayFast.packedGroup 6 0x112a08bc1170b25052e4e0897102a626ba0a4c071161d051600c806682830fbc337413793f22b1a099c1db015504a60c18124824334ac1798cc3072d047e0c78014805300a465f4115822a305c1c18c0c822b0dfc1c08c108073045401c8a40822b2f6c0a981571735042e4898911141607dc50a4105848a151a07bc10704c102e60e681be814b084c2174065867e36b202dc2ff00b5017e0e88dc480bb0c840324031860e150a016c247020900460088d90803b0954127809a801f0f341e8800f00ba0d7c1b1836506c2119c018801d005a2d9c2a5860b047a10940b081e517b2037c17a8d0b06020fe2016c01d006201741e8800f06c60f341af8461097a119c0e483611b460d9424c810d1b16351409383010336049c67e80df0282273200ec03100ba0f440078363079a0d7c23084cd08ce00b40e483611b460d9400e86b30de2186437081db014a1b8c16b82dd057a006c02f81b100ea1c7c2f5830f02ee314a02fc6e10c320794685868b01ae002c02f40a5801e0d8400e86e106ca18641af86e706c60f341e8805d08ce368c13e80a5047a079468584c90d150296007835f003a1b9c1d283610dc209f41b2861906c61bc40ed805d089a01d469680030016049c345401d80ba0f440078363079a0d7c1b2846706c200740f28280810f07340ed8728803b003c1aa801c80bf1a444d3403b81be1a6435686ab03b60c34337401d801e01740e48365003a00ec02f8443013609bc134800f06c6356c0e2405f801e0d8c1e683d100ba0d7c2338365003a10ac6da84e9013607740e2403b801e0d8c1e68361003a0d9402f805d07a20d7c230802d0392113421e861301be00ec33186870d321ab430886ab048605b40ed8493061a16fc3378cc7127a083c043403b80620bdc1c5800f06c60d841e6805d005a072421e80df06ca342c6d1870300761afc05c8614807705bc007836306c2037c1b28d0b079a01740e48da3014a00ec2ff85af007a04ec4e240a5801e0d8c309801d06ca017c02e83d1079a0d7c2308361089a19d43ad875d0c4a090c20d81db09261d842df84ab198e083c397403d8bfe19542d7403180ba0f440078363079a0d7c23084cd097a119c01681c906c2368c1b2801d052a03dc0188035014a042c6858cbd022a10b401e41158d661bc430c86e10d2a1a2a085c00f003a00b402e81c906c60f341e8835f08ce118425e84cd01ee07946c440a5801e0074016805d03920d8c1e683d106be119c23084bd099a03dc018803518fa097c03c4031801e0074016805d03920d8c1e683d106be119c23084bd099a03dc1b0836503360f346d180311a1607946c54031852a049c018804f19fa037c0528bb7186d0296093829502161a1c35f86c90bfe02942d7410b852a042c09d833707da2f7a018c127197a00c406f8a4d14ce04ec51d40f786c20a541e68da306ca012c00a8127060203dc01b803112ee25bc09d896a81ef0d841b1812703360f346d18cfd18fa037c0d889cd02820432018c6870d7e00c407b85e6822327144e140f184ce049206cc6b50c2a0204364405f8206041c306405d801e0d841b280d900ba017c09380f10852362c00a8bd9085503c602e800f06ca00740c880f080cb0194591844f0e2104361af8db881e3026c0ef812481b3007402e805f001e13a42738d8f00f1017600e800f00ba036403c40ef89ee13e43cf408789561a5a02ec00f06c20172032c45516450176043805f082e0074007849d06c60d5402e826504ce13a4078835f012e019400c80ef021a00aa02ec00f00ba025c08f808e82172d7c1f68b3280bb003c1af800f012e006402f835506c6017434786ad0c221a8c0408453152e02461f68ac080bb003c04b8355092e129c05e810d0f7603bc02e826b03fd01961e68c75003202f424b8a7b0d1e1a6433186b10b6e1a8c31f87b712620aa408183c119b20ea4646405f805a003c04380d919720244133826f03be078402f805d1a1602241af8361017a125c220829a80bf02441378267010e07840ef826b005a0f3426d805f00ca042a087c705083e1b62032c163003a003c087804f1a160192087c3610032019c1698b8305ed017e048826b09b6021c00780d9021e101c1b0805e821f0244137802d021d024600780871972024413480e88123003c04880f186be0d94165409181e20f440438271049212dc26d84bb049e03640078363005a00741e6809101de03cc1c8810b06c2101c0138049024a0bec02c4091812e0d8c1e6835f017a043c1b0840718ea04946c58090821f0f34085c441082504161e080f881e3021c007826501d30d5c0e240d9801e0f446df81dd16322d940d9847f045a12da05cc00b0b29024624b8a7b01be24c434740398072296a043c01d001e01e61b2809a805b003c1b0801d00f200b400c80871b1501e61b2800e80b7294407086e4805b049c02d802d00f2351414a8029079a0a24012818b003a003c1e983d101721104497826504ce14c412582570be60fdc26580cf06c631841af80df0122042c1b280bd05d6246c1ea40b980b600b403c8029079a0a24012800f017218fc34c869d01b20d7c1b1836501161a8c06f861100fe09f455a40d980b600b40128079017218fc0828d450052062c00783d307a20f34221842307ee05141af83d4817300b46a280b902be016c012818b001e) (q (ReplayFast.packedGroup 6 0x2e41328b8306a200b417b83970a560b0428b891900d202a205cc36306be0d941b0800f036e2e0c1ab8351038a363c0ee8d0b0d2e023c253407b801e06dc03d83650c4101ee00781b70e2e08fc00080a3013603fc27887490053007c00781b706aa0d5c1a8835f06c60d841cb81ad0e8a1cbc3a08471005202e403d8b1318560e0461340b9963630fc1c08c3280f70734150829f043d00a605c8b9f05422e9a00ec30d07de31aa000c0c30ab20d5403d8001018600a404d810104d2099c1b0801d0392003c1e68da305b60bf40bc835f06c610ac1cb80c480f7030c014809b020209a4078402980020d8400e80c30392003c0db83d1079a05e41aa835706be0d8c17e842b005209bc0ee81df011e119c690801306ed00a603d800f072e0b041b1835f079a0d846d181b707a207141328269018a00a448c810d0362119c0c783ed075d031603d82c1018600540918301088634a4203857d1b76008405e807e803b030c63e801d02020274074809a80f7030c000807b0ab1030e0618a5307a202540498489032a007c0f78181018a01cc59040c3832a0454061833706ca0dbc14b83ed15e90456000800f07a235fc1b2837102ed030e0ca83d10276045430d80c2822b003c0db86df02a607bc0c0874115da0d941b581148277065400f800f036e28d40fa81ef03021d041b2836b1462045639f83150e75042e00f800f1b020cda038c56118fa06c2000c01f00de0004007807103a2007c085813b03ea28d408a8b1e827701c40e8800f145a2bdc08ac2e31912055a085c1d10187007c007810a8003003c038839903a21dd4000811502bd000600780710732030c3ba81d1003e0f4418e831f00022adc5808a3515e2054c372816518fa04ec21487a7164a0464350413b801e01c41cc83d102760c7a000c00f094a128c3be877b19ca303c00081970e09030e3ba807103a205d400f81f30186057c0e5867883a301c40e841ef801e0f4430d839683a3003c1cc817506ca05d400781b70e6e1cfc1e8831f0e820a6419c829106de1cba0e5c3d1012a0c7a0bac00f036e01c40e481bb086205d439b86df159e06fc3a08aef03962fcc5f3838315fd072e00781b702a628cc5308a8714d506ee0b2801d170905d60e48071037610c40ba41c9801e294c04e8ce5013506ee00f800f03920cdc0e581f717d2293c68d81ba83972bdc51681590375072600f800f03e607d458f8af1146a05540ddc2e50dc905d600f800f02ea07cc0fa8b2a835305942b08c7d06b210a20cac06f003d05d600f800f15fe07dc5f9415f801e057c48f8b0082bf2f940078920822b007c00781f3021701cc3d240ed801e0e6c00f81b715d60cdc3a081f31b0101c60078071058501fe24b898b1312372c4c3406980fe193200fc01f00d2003c038c179072d007e034800f07a20e5c30d817500d2003c1cb8071165a0f4418d8333036a0d9c54881b7022a057c0218ced01da007c399872f0b8617c437c82770c99007e0ba8069001e0e5c0388b2d152233b407683d106360ccc0da819502161c04324801f0bd904560ba809c80e305d41e88069001e0e5c18d811505e206dc15f807106ce1cbc39b873f05222cb4199818e81b303640a7812b0c1e069e39d80810df1063600a812701be0c044e6417789020c2a0bac069001e0d441cb413b869e255a038c00f00d20e5c1e8831b022a0af41b3800f07a20c6c6798157165a0ccc0da81951b4d01a608a8177001e06dc1e983d1079a01a403881a702ea1d0409d81f91b9904ee00781b702ea1d040d4811505820b0c0bb8af315d204ec3678ce10f2a12843cb8d7f03761bb41798153145d05d600781b702ee04540348071034e06040c6838107da2e3209dc00f027204ec0858d2902e906ee034800f07a213b42788cfb04a6052612c8371013501c600783d105e20bbc14b80e102ca0db437686df19f6129427686f480d304540bb800f036e01a40d382f11a260d4c0a4406986ca0d8c1b083cd1b4606040bb800f036e0634034874103f201c2034c38106f20dec5fd8bc903f21cbc3a285c3053a01a42dc41a7830205dc00781b71606055c60183810e8106061e88d11063d045600783d1037e04543d483d11a21052627680e102ca1bd437684a50dbd04560bb8115034e06fc0c081c9001e06dc3a0815703de0d4c1f58149182906060e4800f036e06fc3a08157022a07bc0c0829703760abc08c81270d5104560e4800f022a0e640e84115801e0e6c0db8b05039604543a041ef82ee003c0db8ae9150e0cda0e8c3d1154630020e4c1bf07a207240e583d3079a37340bb800f036e2a1c0c641cb82ee2c140fc8bc6839306fc00781b70e820fb40bb8b8b07062ba20dfc00f073106ee0bb8bcb03f22c220d6c3cd1b6506560d48177143607e40ca82068353003c30b8b3a80e301c45e441a786fa0e0c583419583522c320c7c1b5001e06dc0ab81d50df106361f68ae8830305dc00781b715be2cec5438b4c80b710c402d417987a2186c1a8855882ef003c58883d100e201a460b8d41155d05d60ba817717e22bf20bbc1f503e62c9a0bacbcd183a07e45854167936e276c08c89a482c70d8c1b4831882af055c5e28d7115e9055e0b1815703f2302a0b1cb0303ea2c720afc0430029055e0fb81f317c504766728d3b0135045e2578593022e04745cc414d8352) (ReplayFast.packedGroup 6 0x41b087c5079a31ec158828d01a6125c0278d1f0059015634b86a30d561844345868f02e6041c0e9823b041a0204686404f83320cda024c001001e034c1a6800504da0492023c3d11a7d01061e6841307fe36c2016c0d90c1e1b9c04086d88053183c2d5801f8a521b4a00ec42109d90016007826704d60812000c00107c20012000c001003e003c00e81f303ea2c92010c35709010076000801f001e2bec0fb8bee801b08b41158020800f043c38a40058002007c19b81f30215000600783d1000e0014000800d09d60d5c192854c801b00041e88cf700090006002846d000e105c0008035001e06dc006825b00521d1400e8ce501321d2433883c11b0900760068005000e003c0db83d10916120400e8d7f08421b7c0b98742803b003c0db8737000a001c1e8848b09021cfc006846d082e000401a81c1008e1cbc016801d06de0272016c16b0dbe05bc0928696803b001c000800f036e108c020874302fe17c2006c00508da001c20b800f036e00b43a48ce508f61cfc3a2800d0126170c0e0801d084e108c39b8743060a31ac1f881290d2d00760ed810709f2001400384eb08da105c0008035001e06dc36f801d0e6e02341dc82710416011c397850b06ce0e5c090873b0e8203b418a815f068e05446638588808f0ee414880eb0b0a0d2a00ec10709f200142368007082e000400781b705e6108402181bf0e8617c43a08311003a10dc39783670e75003600781b7000a00b43a4847b0e8a3394000800702d20f44023809d009e0124006861b06d60dbc05a80b30186129c34b404f800a11b400384170002003c0db842708461cdc0258743001a0c1434b87cb07e231a2023c00f036e19c4002802d0e9211ec3a284f919ca1cfc2368007082e000401a801f038e07840ee81df0b861be434b804704861b7c21384230e6e1d0c18286cc808f0ef408180f90a56149c28b8553033e02a2016c00508da001c20b8001006a003c0db83d109ba00a424080990ce20f040164029800a11f4014402d848e3612014c3d11a7e00040038169001e06dc1cb87411a5609ca002c0070002007c00781b707a2001469d874900521b7c218824505e6010c0df85f10e8204240b8802d0e2e02645c3873f0f52071c6ac81dd15c21d142c180a30df100b600781b7000a34ec3a48007005210c400082f3037e1d041da86df008617c40b88109048a10ac27a8417003e00b40de81b90226316434b85d30bb207ac0c884ff198e1d1424781a1024a079437c402d801e06dc0028d3b0e92001c014843100020bcc0df8741076a1b7c02185f102e2105c01a810501da11c40b187448053003c0db80050002011c39b80410be20c1c01a8029065e2e1c37f85c31ab21a5c3a2817b0bbd00a600781b7000a000402387371a761d240038417006a1c5c66e872f00521cfc15c85a501d500a600781b7000a34ec3a48241012a00a42e14005801e06dc002874912ae003c0db80050e9219c400380010dbe013c02482f3084206fc68084ef0e861d04133826902e60edc00781b70e2e1b7c1218007082e000401a801f01f214ac29685170a8a056c0dc81130d2e0034091882f0b85001600781b70ce2001c20b8001006a13741e0824700aa00b4296852f0a8a175c27180050dbe013c21582f3037e1d0424f874712821aec0b6815b00be1cfc04e83710b05017e0038001001e06dc17981bf0e820bd41a881e2800b003c0db8671000200d402a80690e2e00b429585170a5e091c27a8103000e093c185815d038a363c04b826b1ab2077434b85c30e8a1be4099805f194e001435d864d0f6617c2034c00f036e11d4238873f06c61d1202ac00f036e19c412383c1000e105c00080351b09001e0008069000e015403d80a080ab003c0db805509da1d24034873f00de160c23a8d59170e1c5a037c055001e13b400381b70e6e000400f80ff017201bc59440b98e922b3c20c81870e850156236800f036e001c39b8069000200d41e880550e921224240807b04a2024c2e180b904ea121c0c385f10d2e004c3a18005083226ec4d481190a1902e600781b70002001c02a874900d21cfc39b83b9006a1b7c567824518b217542bb80eb06da1cba02ac00f09e2350c2b5400780d2003c1e8800700aa33ec244814909e1015600781b7000e1c5c05c805500d20f1a05cc00f046e0904278874880ab003c0db80070e8a015431080690e7e1c5c23981cf0002007c050804700861b7c2f88109017205c405186f901870dac0598b1681732ce45bd81551689028e27c81a5033a321202ac0690146027a003c00f036e01a439f8001003e02e4023804304a21b7c2f884f1012605c43a485c309ea091400381c51b1e35640ee869700261d142c186f9000a328c0ce89ac800f003c0db80690e7e02e404985c30002011c36f825109e21d2412283bb008617c40b8803507a211b467d836d0e5e0c3c00380550a1203dc633857f09c20d1c1898375072e1d0205cc00f00d20f4405c8ccd088a33ea05cc00f036e01a400083d104ce093c024809d03de003418f869706d60dbc1b880b501660a5c58b84a680f7013c127818480d3003c0db80690dbe350c3a483650b8601ec38b8241005101ee00781b700d21b7c12780b880d3000401a800f036e053c03d8ce501321d2402780490ce20d841b2835f06c6170c39d874503b6)))) (q (q (ReplayFast.packedGroup 6 0x196a012c26704d2005409180030136093c218844100b1008600b800104ca099c00483cd001e135c1e884670362355400d82690006014c025401d86c2027200dc0fd0001005e007826509ae00241e883cd00230dac061846680170f340138025082500266d7845b1ab2000c000800f07a20f3426b84d304da08cc11380d306da0d8c1b883690c7a0c6c63a80bd0726170400182951b16049c03380208007000400780031ab2005c008800b06c6006c14b87c5013a027c26b82fd0ac22e1c23d80090855006e6d780028017006c00b80110006356400083cd001600741b18369052e1f1404e8c75011603f468c8143017a32fc6c5812700430c0403f401d802e00440018d59000214c41b182970f8a027404f82fd1a6e2e1c23d8d670855002e00d80170022000c6ac800101760d8c1b48297013a027c023808b170e12546c58127035606d437e861d0d6a1c4c32487070d1e02f40eb800b043a0e9c056401b80360d8c001401b802e00440018d590002003c1e883cd052e027404f80c701922e1c23d831f08da006c15a8369092a31d400e8d8b059606ac0d984d7024e1c2c37e86f90e261c34383868f0e2a0d145a881f1062a0e1200ec017079a000c0008011013a03241b48c751ab2027c5c3849507a20c7c06387c5052e09b407380e5045e08ac2b08063002a06ac01f401b802e004400087c5052e0be200bc36d000500461b880038022000c1b282970041000e00b801d0326004400080bb001e0f441e6803d000600646b9804904d6077c0f2809b013e110c07d835f009a0fdc17c846700360b4c69484d7019201f2024c03d0022006400b801d03260492022c05d00f61c1a021c3d10132120437f403d803a005c0088001197a337c0218b830f8a026c1af83511aaa049c015800d1abd0076008803d06ca0054093801c807f1c1c37c86d90d6a04ac0f4401d807a0d5c0078351002e00740088365002a0d541af83cd1b460c04678802b001a00fc0b3807318b900fe18080150d321ab430885e50d161ac42db8c8102660c3c0b882450a32328c2808057003604fc418868680570f341e88467011e00aa01ec017002200041e88297004200543e2809d013e0be417e80fd00d2108424086ff170e0c04137800503ba110c671838d0067165406b814b006625ac4cc8153133500ce14b800f0066179c08c8c1b0e5d00ce35386ad0c221a3c358806b034a11bc1c3402180220f441e680b50c360dac05982a6802f00441e883cd0092037c010801700660a5c01e861b06d602cc0618c7508ce129c351868f12622af201ec0330042004416f80010f8a027407a803e806700440248021002e037c1b28351031a0c041a14021801e0084019836506ae0472019c021001e00cc6808d3b014100ce0088297001e00846bf804900020f442428cfb038600f417c80450032348404e806104da062c102803318f2009c069403380020b040648032808b0f341e880b50c360dac05980c318ea119c253866d0d1d00f6000800f07a2010c3e282f30c360e4c3e080d480430f4401080110092037c1e68001012a11240228b83012e00643e28da3014624f42b1803d07c62792051c76313c230a431d8c38812f037c1e683d1016a186c1b580b30186129c23386a3127a0a1204ac011012a0d9405a82971a8a31ba04ac0110092013c6c58d211a8a09a421581c505fa0d5404f404f84de02dc6904049802200040078127016a35cc00a8d8b17b2077c04d809f01f60d5c17e8d3b085500fe0078015031a049c06f83011372279c4e3897501b607d401f402f84d209b4102401186c2000405d800f07a20dbc1b3850b19ba1f1404e80fd00d2013c0ef8d8f002211b4240849b1552020402486370f0a02542e780cd019200bc34480a30cbe31942908710809300041b0836f0f8a013c04b82f906ce027466e81df002203f46c7846d001e0f442408aa9010201a428583cd014a01242e780cd005e04940c4854b0146008c2338707017a07b2052c61306ce0dbc00080c701920b0468f80a30f061cec373862d0d9205cc11d820f1356328a051c50b06ce0dbc00783d1079a049c00182b1024a09b42a5846709ae07a402e802d0051025e6b981268103184c24d800100ea022c16580c9089a02541c386310c6a18cc31680810bb50256309878b0f0a1e643c9860501030c4421b404f80020d841b7809d01fa33741b3800f07a20f3402781dd038a11b42408cfb1552105c0068271036206cc0b58075011611345bf80c9027a32ec1fb832d03b2123c1c385bb0c6a15a41f88434809f0d8466e800106de1f1404e80fd00d2142c1b380bb001e0f441e6808f08ce013c00280c7040a177405e8223044e120455484110592125c158866d0b4501a600783d11afe31f424081c4809f0f341b383d108ce00041b0836f013a03f466e87c5001e013c5548481170e09ac26b805580aa01a403dc05d164611443c2406987a212041e68467011e01bc03d805f00d2166c375407b87a212041e68467011e1cfc2c18621034e2b62037ca9f17a2068c5a1406980d22e4c0a98a5680d3003c0fa806b15b5017e0078c21189e07d45fa40558e161be438386d908661c54389805d04760e9c052404f879a0d9c1e8846706de023c00083610f8a142c3098055009e19b436c8707157a10040f481190d19013e1b3836f011e) (ReplayFast.packedGroup 6 0x2b1a010c021036a06f40fa806f0ded008619b81f51725007e0d38620802706d400182990d1e30d40ea4011801200041e883cd0022004c064801f08c2023c6de82ca803f000400880130192008200dc00f12de25544b8896b12f625b44ba8139023207d40974013803e000400880e50012003c1e883cd01aa006c69d825906ae2dfc4cb827105960d9c009811f024d004e0018001003e0354007801b1a76008c2e4835707a2002400883cd16fe265c165836701c60394161833d05b220cc20a83ad0cee030423680750032018430083010222029c28c8569004a33f431380290026009c25f897b02a626fa013c3df13ad00960018d3d01be190402085e302f9008e007801b0002007c06a825909e234ec00182c30022038c072800907a20f340468271028e008c2428d9706c2023c05781e5082a342c0a283010886037c02089de8047000400880e301ca000c007801b003e035412c84f1011a051c1388035082e0b0c00483cd19ca077c0ee8299011e0cf41b382d90032051418084150886180406f850d0c81006e000801f01aa006c00880e300060f442c881bb1a82008c0248043013209bc05881dd1ada018c19e83670065008e00181bb0862000400880e300120f441e6809f19ba0d7c0268da308c2023c00a8dbf0882014200fc0010022039400780c7002f0814124809a8023022c04480750006043419f8335067a004458c8214802336fc1b38cf30642066c00480ef0006000400783d10902365c1298b6503ba13c406780d3036631841c980fb0416158421680110885004e30783d9003d004600182bf058a10b42e08d8b024a2a2c24d83010016035c0888011025a2662008c00b01ae183c053851700220a3c294813502a2076c65040118d7e13f42648686801725944d389c713a604e427e40098002003c0048017004e00dc277800b019e00440098089181e022a009c017006e00941b38cf306be003c2778c0f0012009c000800b019e0044069801304f613c4001899701f6008c01c8393057e00ec26c85c1080e362c03081270602063406f807f13aa1cd44d3403b801e000c00b8037004e0004005800909de13c400980cf00220094679836706be265c07d802304da1584268877080470c8413d80030002003c26b834104da08c42b08cc5085a362c09280bf197a353c011830112b625644b287b918aa2582012c009002e00dc00784ef004e000400580cf0022034c278800307a20f341ad8357132e03ec1c982bf001a119c26b84d30ac2101c216400d801a06c2008c3d106ca024c242400b8012003c1e883cd0466135c0088009002e00dc00784ef0466135c01c8cbb002609ec278802506be33cc1b3833f196a265c1388d8b0876049c00580df0602276c036807e804b002400b8037001e13bc11984d7197613c41e883cd08ce0d5c236800300020f4424281dd036209c43e2809d0876011c2164013801e00dc00b84ef08da13c4013800900060004009803b01a608cc65d84d7089a0094607803d173a06c4138808d087610b41ab8047928a020201ec00f09de11b400183d1038e07940f381dd0a9a06b41b08d0b022e1a8435686110d461a64354830309f2123c083839d076604c2012c00f002e009c000803b01a608cc26b8cbb001200dc27784f10026000c1e883cd08ce01941b3833b196a00941af8cf306d6323c0938117186a2f5434b402580060f441ab8485132e024c138843b085a002c69a8024807700f4007803b072500f60048017006e003c27784f1002600041e8850b069e186c596803906e6135c2b6833104da09ac0928d8b01f6348408b869a8077002400b8037001e13bc2788013000203ec01d826d001e000c15f8017006e13c40b08a6f085900ee0078017006e13c400182bf00020024277801301920f441e684d909ae0b3c203842d007605844a28c7d06ae19942a58183090a119c0498367004b362c012403b801e005c01b84f1001213bc00980fb0001009618080df13a5004e01380030002003c1e883cd004a033c1198cbb09ae00e41c985c1002603cc0468065035e09c201cc3d10a160d3c30d833306e5004e007823309ae113465d841700060f441e682bf0b82344c671840701e610b40328161128a02140b5818300260acc08b803b0c2100de00b80270012000c00083d1006e011c241804b009e06b41b08365052a03ec0dd8431007230f45d383e5177d00e60018431001e0074070803900a600f40de833703ea2f040ac8a4680a7000c007871d0c3e1ca439687210e32020c181808709f20efc287827d0c961c6c1198cbb081a101c26b86b90e4e11340b68140809f012c1e8831b008e0024001800f079a027c061821508ce08cc26b404b808e0d7c0fd4047806e005c013800900060004007804904d6077c0f081dd008e135c1af80fb03760cec1b383330032013c019c301006501261e881c501321202023c00f07a20f3413581dd08ce135a01bc017004e0024000800f07a20f34067823309ae00dc1af8467008e0774074404780f200da01ec74508e21d2201bc3d1090233340504027801e2b4a012c001001e034406a82330409007637a86f108e21b7200bc01b002e0074010c35f0139007600d8017001e099426b826904ce0024001800107a20f3423381b11aaa00741b9802100c600540918301004a095c67280370ab6)) (q (ReplayFast.packedGroup 5 0x14ca001cc710003000405a800106d600041b7800707a20c6c0018299000200241e68371018602cc09384610009001e1b28000800b129c0094001800200146ac8007024a003c0174001800e002c0028009001a0d8c1b4809d0032000400780c7019a245400a400d86da0012003c007000a35641b68d8a800f049c006800507a20d8c18f800306da0a541b4800101aa35640078591013e12b45c381a9092a10c416581b5002606ac0038762801b002c0028d590012000c0008363001a03241b683690022022c10a8b87092a06d46c58127002b022c1e883cd08d202f400a87cf0025005604583d1079a11a405e898e801b00141b1809c801700141b4800d089a00146ac8009000202ec00782cb002206d400a87130c3a1c1c1d3801b15962a7455284c103ea1be400b864901ba147c2bf801d00160734486401d80061c146ac83630bba1c2c23683b9068d005e000800f018e005a00dc44d036a1c1c1e6832300e62a841b68c74802b00140088d59089a0b2c006844d06562eb40d2878915190036226800500ea06d41b4800d0c5a01dc383400d800a113403a8369002206d41948327029a0014006801187a20d8c18d400d800a000c1e6836d06c60a5463a8da71845002e37b872b08aa1c82002c01d0046004400483d1079a026400281c10016118418d800d008a04dc553807313fd002e0078023003a094400083d10132001424084f10382000c14c80fb002200241908367002a06d42a58b6500e2030468c833b066610b40698393057e0b146c58b650336003c0938cbd1a9e0c0400d800b0222035c0a58153051e306c35d4015803a00140e0846d0002008c0018099053203ec128801100120f441e68463023600842b0894506b234d400a830101be1ee400f40218006007401180990532004400483cd07a2118c08d800f04a20004002848109e203ec21680210032004c65e81d7150202ac3dc85190e0a1b642f685010061008600e800503821e9a00fc0031b4e1c1438886fd03b60c0c23540058002008c00e809901f600440048003001e0f441e68d3b0dfe2e1c0dd826f000a0774218846300aa0d9c00c8013088218bc3b1401d8046004400480030002003c1e883cd01f6027c1af835706aa118469d81b50376011421880250192031c161805b004e007c02f801d00422f0c68d8c4c804f2b041f48ad8804b0f341e88461036a011405e80911259008e000800f0046034406a8017844a005a011c0110012000c000800f07a20f3404e835f1b660d842308295036a011404d8023017a032c1ab835107260afc68f8025049e363c00c802a804b06d401f802d00dd008e556807306a2) (q (ReplayFast.packedGroup 1 0xf841f68c0500e600041f083ed000900060008073000d00060008008800f35740038b8880132e841ef8bae800f000c1f083ed1809001661880018002) (ReplayFast.packedGroup 0 0x30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21426 : (runProg 6 (evenMask 217) (s21426,get4 s21426 0) p21426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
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
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h67 h69 h75 h82 h83 h85 h89 h108 h110 h111 h116 h117
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u44 := (R u108 Z2242 108)
  have u48 := Z2454
  have u112 := Z2455
  have u104 := (R u112 (R u108 Z2481 108) 112)
  have u128 := (R u112 (R u108 Z2482 108) 112)
  have u80 := (R u112 (R u108 Z2483 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s21426 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z5015,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨Z1508,(R Z6950 u82 82),Z1508,Z1508⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7697 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4026⟩,⟨⟨Z475,Z5442,Z475,Z475⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7209 u82 82) u116 116),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R Z3046 u115 115),Z4246⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5797,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u48 Z2032 48),(R Z7433 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3335,Z4434⟩,⟨⟨(R u96 Z1229 96),(R Z6751 u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2314,(R (R Z7569 u83 83) u85 85),Z2314,Z2314⟩,Z3718,Z4654⟩⟩,⟨⟨⟨Z263,Z5176,Z263,Z263⟩,⟨(R u96 Z1546 96),Z7027,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2821,(R Z7730 u89 89),Z2821,Z2821⟩,Z4078⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5476,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1822,(R Z7238 u89 89),Z1822,Z1822⟩,Z3109,Z4282⟩,⟨⟨Z1015,(R (R Z6353 u82 82) u85 85),Z1015,Z1015⟩,⟨Z2136,Z7472,Z2136,Z2136⟩,Z3452,Z4486⟩,⟨⟨Z1314,(R Z6797 u82 82),Z1314,Z1314⟩,⟨(R u48 Z2351 48),(R Z7598 u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3810,Z4726⟩⟩,⟨⟨⟨Z334,Z5342,Z334,Z334⟩,⟨(R u32 Z1579 32),(R Z7097 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R (R Z2891 u104 104) u116 116) u128 128),(R Z7819 u116 116),(R (R (R Z2891 u104 104) u116 116) u128 128),(R (R (R Z2891 u104 104) u116 116) u128 128)⟩,Z4128⟩,⟨⟨(R u9 Z630 9),Z5616,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R Z1922 u69 69) u117 117),Z7262,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3165,Z4332⟩,⟨⟨Z1114,(R Z6465 u85 85),Z1114,Z1114⟩,⟨(R Z2187 u110 110),(R (R (R Z7506 u82 82) u85 85) u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3521,Z4534⟩,⟨⟨(R u75 Z1396 75),(R (R Z6818 u85 85) u89 89),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2411 48),(R Z7629 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3866,Z4906⟩⟩,⟨⟨⟨(R (R Z401 u80 80) u104 104),Z5384,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1638 32),Z7148,(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2993,Z4182⟩,⟨⟨Z697,Z5671,Z697,Z697⟩,⟨Z1989,(R Z7403 u82 82),Z1989,Z1989⟩,Z3234,Z4382⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6722,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z7534 u82 82),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,Z3632,Z4586⟩,⟨⟨(R u96 Z1445 96),(R Z6870 u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z7655 u85 85),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3982,Z4960⟩⟩⟩,⟨⟨⟨⟨Z160,Z5041,Z160,Z160⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6966 u83 83),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2775,(R Z7702 u89 89),Z2775,Z2775⟩,Z4050⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5449,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R Z1761 u66 66),(R Z7213 u82 82),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R Z3051 u115 115),Z4256⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5973 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2041 48),(R (R Z7438 u89 89) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3392,Z4444⟩,⟨⟨(R u96 Z1238 96),Z6755,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2319,(R (R Z7579 u83 83) u89 89),Z2319,Z2319⟩,Z3724,Z4678⟩⟩,⟨⟨⟨Z289,Z5198,Z289,Z289⟩,⟨(R u96 Z1556 96),Z7049,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7755 u116 116),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z4086⟩,⟨⟨(R (R Z588 u11 11) u44 44),Z5492,(R (R Z588 u11 11) u44 44),(R (R Z588 u11 11) u44 44)⟩,⟨Z1837,(R Z7243 u89 89),Z1837,Z1837⟩,Z3134,Z4294⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R Z6373 u82 82),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨Z2156,Z7484,Z2156,Z2156⟩,Z3462,Z4502⟩,⟨⟨Z1327,(R Z6802 u82 82),Z1327,Z1327⟩,⟨(R u48 Z2361 48),(R Z7605 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3829,Z4737⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5351,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1599 96),(R (R Z7107 u85 85) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2933 113),(R Z7838 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4138⟩,⟨⟨Z648,Z5637,Z648,Z648⟩,⟨Z1937,Z7276,Z1937,Z1937⟩,Z3184,Z4342⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z6541,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R Z2213 u11 11) u44 44),(R (R Z7512 u82 82) u89 89),(R (R Z2213 u11 11) u44 44),(R (R Z2213 u11 11) u44 44)⟩,Z3564,Z4550⟩,⟨⟨(R u32 Z1414 32),(R Z6829 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 (R Z2471 u44 44) 48),(R (R Z7636 u85 85) u89 89),(R u48 (R Z2471 u44 44) 48),(R u48 (R Z2471 u44 44) 48)⟩,Z3878,Z4920⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),Z5398,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1645 96),(R Z7159 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2997,Z4196⟩,⟨⟨Z714,Z5697,Z714,Z714⟩,⟨Z1999,(R (R Z7412 u83 83) u89 89),Z1999,Z1999⟩,Z3252,Z4396⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z6729,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R (R Z7546 u82 82) u116 116),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,Z3656,Z4598⟩,⟨⟨(R u96 Z1452 96),(R Z6903 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7666 u85 85),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3990,Z4982⟩⟩⟩,⟨⟨⟨⟨Z186,Z5095,Z186,Z186⟩,⟨(R u32 Z1522 32),(R Z6974 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2782 u117 117),(R Z7711 u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z4058⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5458,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1770,(R Z7220 u83 83),Z1770,Z1770⟩,(R Z3077 u44 44),Z4264⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6085,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2050 48),(R Z7443 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3397,Z4458⟩,⟨⟨(R u96 Z1245 96),(R Z6779 u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2341,(R (R Z7584 u83 83) u89 89),Z2341,Z2341⟩,Z3756,Z4694⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5236,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1560 96),Z7075,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7776 u116 116),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z4098⟩,⟨⟨(R u75 Z594 75),Z5502,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u108 Z1859 108),Z7248,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3141,Z4310⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6389 u82 82),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u108 Z2164 108),(R (R Z7491 u82 82) u83 83),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3467,Z4516⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R Z6808 u83 83),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2402 48),(R Z7614 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3854,Z4768⟩⟩,⟨⟨⟨Z375,Z5363,Z375,Z375⟩,⟨(R u96 Z1604 96),(R Z7119 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2959,Z4150⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5653,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1957,(R Z7281 u116 116),Z1957,Z1957⟩,Z3202,Z4354⟩,⟨⟨Z1159,Z6641,Z1159,Z1159⟩,⟨(R u108 (R u75 Z2219 75) 108),(R (R (R Z7516 u82 82) u89 89) u116 116),(R u108 (R u75 Z2219 75) 108),(R u108 (R u75 Z2219 75) 108)⟩,Z3595,Z4558⟩,⟨⟨(R u32 Z1424 32),(R Z6836 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u113 Z2519 113),(R (R Z7640 u85 85) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3882,Z4938⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z5411,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7198,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3006,Z4210⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5719,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z2016,(R Z7422 u83 83),Z2016,Z2016⟩,(R (R Z3261 u111 111) u128 128),Z4410⟩,⟨⟨(R u32 Z1209 32),(R Z6737 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z7551 u82 82),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,Z3672,Z4614⟩,⟨⟨Z1477,Z6914,Z1477,Z1477⟩,⟨Z2646,(R Z7681 u85 85),Z2646,Z2646⟩,Z4006,Z4991⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5158,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1532 32),(R Z6989 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2795,(R (R Z7720 u89 89) u116 116),Z2795,Z2795⟩,Z4066⟩,⟨⟨(R u75 Z557 75),Z5468,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7227 u85 85) u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u108 Z3094 108),Z4274⟩,⟨⟨Z993,Z6205,Z993,Z993⟩,⟨(R Z2131 u73 73),(R Z7455 u116 116),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3436,Z4474⟩,⟨⟨(R u9 Z1260 9),(R (R Z6793 u82 82) u83 83),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z7591 u83 83) u116 116),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3761,Z4710⟩⟩,⟨⟨⟨Z309,Z5320,Z309,Z309⟩,⟨(R u32 Z1573 32),(R Z7087 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2866,(R Z7783 u116 116),Z2866,Z2866⟩,Z4114⟩,⟨⟨Z605,Z5598,Z605,Z605⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7253,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z3156 u117 117),Z4322⟩,⟨⟨Z1101,(R Z6413 u83 83),Z1101,Z1101⟩,⟨Z2172,(R (R Z7499 u82 82) u83 83),Z2172,Z2172⟩,Z3496,Z4524⟩,⟨⟨Z1362,(R (R Z6812 u83 83) u116 116),Z1362,Z1362⟩,⟨(R u48 Z2406 48),(R (R Z7619 u83 83) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3861,Z4773⟩⟩,⟨⟨⟨Z380,Z5377,Z380,Z380⟩,⟨(R u96 Z1608 96),(R Z7131 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2983,Z4164⟩,⟨⟨Z692,Z5658,Z692,Z692⟩,⟨(R (R Z1972 u104 104) u110 110),Z7290,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R (R Z3208 u110 110) u128 128),Z4370⟩,⟨⟨Z1167,(R Z6717 u82 82),Z1167,Z1167⟩,⟨(R u75 Z2230 75),(R Z7524 u82 82),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3617,Z4570⟩,⟨⟨(R u32 Z1431 32),(R Z6857 u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u113 Z2554 113),(R Z7645 u85 85),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3886,Z4951⟩⟩,⟨⟨⟨(R u9 Z463 9),Z5433,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7204 u82 82) u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3029,Z4222⟩,⟨⟨(R Z749 u11 11),Z5742,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7427 u85 85),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u48 (R u32 Z3283 32) 48),Z4426⟩,⟨⟨(R u32 Z1216 32),Z6746,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2305,(R Z7561 u82 82),Z2305,Z2305⟩,Z3708,Z4638⟩,⟨⟨Z1486,(R Z6935 u89 89),Z1486,Z1486⟩,⟨Z2748,(R Z7689 u89 89),Z2748,Z2748⟩,Z4014,Z5001⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z5016,Z141,Z141⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6951 u82 82),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7698 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4034⟩,⟨⟨Z478,Z5444,Z478,Z478⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7210 u82 82),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R Z3047 u115 115),Z4248⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5800,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2035 48),(R Z7435 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3337,Z4436⟩,⟨⟨(R u96 Z1232 96),(R Z6752 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2315,(R (R Z7571 u83 83) u85 85),Z2315,Z2315⟩,Z3719,Z4658⟩⟩,⟨⟨⟨Z267,Z5177,Z267,Z267⟩,⟨(R u96 Z1547 96),(R Z7042 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2822,Z7734,Z2822,Z2822⟩,Z4080⟩,⟨⟨Z565,Z5480,Z565,Z565⟩,⟨Z1828,(R Z7239 u89 89),Z1828,Z1828⟩,Z3115,Z4286⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (R Z6357 u82 82) u89 89),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z2144,Z7473,Z2144,Z2144⟩,Z3455,Z4490⟩,⟨⟨Z1315,(R Z6798 u82 82),Z1315,Z1315⟩,⟨(R u48 Z2352 48),(R (R Z7599 u83 83) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3813,Z4733⟩⟩,⟨⟨⟨Z335,Z5343,Z335,Z335⟩,⟨(R u32 Z1580 32),(R Z7100 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R (R Z2892 u104 104) u116 116) u128 128),(R Z7820 u116 116),(R (R (R Z2892 u104 104) u116 116) u128 128),(R (R (R Z2892 u104 104) u116 116) u128 128)⟩,Z4130⟩,⟨⟨Z634,Z5619,Z634,Z634⟩,⟨(R (R Z1923 u69 69) u117 117),Z7270,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z3180,Z4334⟩,⟨⟨Z1137,(R (R Z6469 u85 85) u116 116),Z1137,Z1137⟩,⟨Z2203,(R (R Z7509 u82 82) u85 85),Z2203,Z2203⟩,Z3524,Z4538⟩,⟨⟨(R u75 Z1405 75),(R Z6819 u85 85),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2456 48),(R Z7631 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3873,Z4911⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),Z5385,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1642 32),Z7155,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2994,Z4190⟩,⟨⟨Z702,Z5679,Z702,Z702⟩,⟨Z1990,(R Z7404 u82 82),Z1990,Z1990⟩,Z3235,Z4386⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z6723,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z7536 u82 82),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3635,Z4590⟩,⟨⟨(R u96 Z1446 96),(R Z6871 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7659 u85 85),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3984,Z4979⟩⟩⟩,⟨⟨⟨⟨Z161,Z5090,Z161,Z161⟩,⟨Z1519,(R (R Z6971 u85 85) u89 89),Z1519,Z1519⟩,⟨Z2776,(R Z7704 u89 89),Z2776,Z2776⟩,Z4052⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5453,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1762 u66 66),(R (R Z7215 u83 83) u85 85),(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z3052,Z4258⟩,⟨⟨Z894,Z6023,Z894,Z894⟩,⟨(R u48 Z2045 48),(R Z7439 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3393,Z4446⟩,⟨⟨(R u96 Z1241 96),(R Z6758 u116 116),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2338,(R (R Z7580 u83 83) u89 89),Z2338,Z2338⟩,Z3733,Z4682⟩⟩,⟨⟨⟨Z293,Z5200,Z293,Z293⟩,⟨(R u96 Z1557 96),Z7050,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2835 u115 115) u117 117),Z7768,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z4090⟩,⟨⟨(R (R Z590 u11 11) u44 44),Z5493,(R (R Z590 u11 11) u44 44),(R (R Z590 u11 11) u44 44)⟩,⟨(R Z1843 u44 44),(R Z7244 u89 89),(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z3135,Z4298⟩,⟨⟨Z1044,(R (R Z6377 u82 82) u116 116),Z1044,Z1044⟩,⟨(R Z2158 u44 44),Z7485,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3463,Z4506⟩,⟨⟨Z1328,(R Z6803 u82 82),Z1328,Z1328⟩,⟨(R u48 Z2362 48),(R Z7608 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3830,Z4738⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5352,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1600 96),(R Z7108 u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2936 113),(R Z7840 u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4142⟩,⟨⟨Z654,Z5638,Z654,Z654⟩,⟨Z1943,Z7277,Z1943,Z1943⟩,Z3189,Z4344⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z6543,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R Z2214 u11 11) u44 44),(R (R Z7513 u82 82) u89 89),(R (R Z2214 u11 11) u44 44),(R (R Z2214 u11 11) u44 44)⟩,Z3572,Z4552⟩,⟨⟨(R u32 Z1418 32),(R Z6830 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u113 Z2508 113),(R (R (R Z7637 u85 85) u89 89) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3879,Z4922⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),Z5402,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1648 96),Z7169,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2998,Z4198⟩,⟨⟨(R Z718 u80 80),Z5701,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z2001,(R Z7415 u83 83),Z2001,Z2001⟩,Z3255,Z4398⟩,⟨⟨Z1201,(R Z6734 u82 82),Z1201,Z1201⟩,⟨(R u112 (R u108 Z2281 108) 112),(R Z7548 u82 82),(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,Z3661,Z4602⟩,⟨⟨(R u96 Z1457 96),(R Z6906 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7670 u85 85),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3994,Z4984⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5096,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1523 32),(R Z6977 u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2783 u117 117),(R Z7715 u89 89),(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z4060⟩,⟨⟨(R u75 Z544 75),Z5463,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R Z1812 u115 115),(R (R Z7221 u83 83) u116 116),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R Z3078 u44 44),Z4266⟩,⟨⟨Z941,(R Z6177 u82 82),Z941,Z941⟩,⟨Z2083,Z7451,Z2083,Z2083⟩,Z3432,Z4462⟩,⟨⟨(R u96 Z1247 96),Z6784,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7585 u83 83) u89 89),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3758,Z4698⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5237,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1561 96),Z7078,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2840,Z7780,Z2840,Z2840⟩,Z4102⟩,⟨⟨(R u108 (R u75 Z595 75) 108),Z5587,(R u108 (R u75 Z595 75) 108),(R u108 (R u75 Z595 75) 108)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7250,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z3147,Z4314⟩,⟨⟨Z1095,(R Z6393 u82 82),Z1095,Z1095⟩,⟨(R u108 Z2165 108),(R (R (R Z7495 u82 82) u83 83) u116 116),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3488,Z4518⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z6809 u83 83),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2403 48),(R Z7615 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3858,Z4769⟩⟩,⟨⟨⟨Z377,Z5374,Z377,Z377⟩,⟨(R u96 Z1605 96),(R Z7120 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2962,Z4154⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5654,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1960,Z7284,Z1960,Z1960⟩,(R (R Z3205 u110 110) u128 128),Z4358⟩,⟨⟨Z1160,Z6701,Z1160,Z1160⟩,⟨(R u108 Z2223 108),(R (R Z7517 u82 82) u89 89),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3614,Z4562⟩,⟨⟨(R u32 Z1425 32),(R Z6842 u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u113 Z2520 113),(R (R Z7641 u85 85) u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3883,Z4940⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z5416,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7200,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3009,Z4212⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z5724,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z2019,(R (R Z7423 u85 85) u89 89),Z2019,Z2019⟩,(R (R Z3262 u111 111) u128 128),Z4414⟩,⟨⟨(R u32 Z1210 32),Z6739,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u108 Z2292 108),(R (R Z7553 u82 82) u116 116),(R u108 Z2292 108),(R u108 Z2292 108)⟩,Z3675,Z4622⟩,⟨⟨Z1483,Z6915,Z1483,Z1483⟩,⟨Z2647,(R Z7684 u85 85),Z2647,Z2647⟩,Z4008,Z4995⟩⟩⟩,⟨⟨⟨⟨Z247,Z5160,Z247,Z247⟩,⟨(R u32 Z1533 32),(R Z6991 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2796,(R Z7724 u89 89),Z2796,Z2796⟩,Z4068⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5472,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1818,(R Z7228 u85 85),Z1818,Z1818⟩,(R (R Z3100 u116 116) u128 128),Z4276⟩,⟨⟨Z999,(R Z6209 u116 116),Z999,Z999⟩,⟨(R Z2133 u73 73),Z7459,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3437,Z4478⟩,⟨⟨Z1307,(R (R Z6794 u82 82) u85 85),Z1307,Z1307⟩,⟨(R Z2346 u110 110),(R Z7593 u83 83),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3762,Z4714⟩⟩,⟨⟨⟨Z310,Z5321,Z310,Z310⟩,⟨(R u32 Z1574 32),(R (R Z7089 u82 82) u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2870,(R Z7784 u116 116),Z2870,Z2870⟩,Z4122⟩,⟨⟨Z618,Z5602,Z618,Z618⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7254,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R Z3157 u117 117),Z4326⟩,⟨⟨Z1102,(R Z6415 u83 83),Z1102,Z1102⟩,⟨(R u108 Z2176 108),(R (R (R Z7501 u82 82) u85 85) u89 89),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3510,Z4526⟩,⟨⟨Z1371,(R Z6814 u83 83),Z1371,Z1371⟩,⟨(R u48 Z2407 48),(R (R Z7620 u83 83) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3862,Z4785⟩⟩,⟨⟨⟨Z382,Z5381,Z382,Z382⟩,⟨(R u32 Z1629 32),Z7133,(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2985,Z4166⟩,⟨⟨Z693,Z5665,Z693,Z693⟩,⟨(R (R Z1974 u104 104) u110 110),Z7291,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R (R Z3210 u110 110) u128 128),Z4372⟩,⟨⟨Z1173,(R Z6718 u83 83),Z1173,Z1173⟩,⟨(R u75 Z2231 75),(R (R Z7525 u82 82) u116 116),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3618,Z4574⟩,⟨⟨(R u32 Z1432 32),(R Z6863 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u51 (R u49 Z2576 49) 51),(R Z7648 u85 85),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,Z3974,Z4953⟩⟩,⟨⟨⟨(R u9 Z469 9),Z5434,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1712,(R Z7205 u82 82),Z1712,Z1712⟩,Z3032,Z4226⟩,⟨⟨(R u75 Z761 75),Z5746,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z7428 u85 85) u116 116),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u48 (R u32 Z3284 32) 48),Z4428⟩,⟨⟨(R u32 Z1218 32),Z6747,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2311,(R Z7562 u82 82),Z2311,Z2311⟩,Z3710,Z4642⟩,⟨⟨Z1489,Z6941,Z1489,Z1489⟩,⟨Z2749,(R Z7690 u89 89),Z2749,Z2749⟩,Z4018,Z5006⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5020,Z158,Z158⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6954 u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2771,(R (R Z7699 u89 89) u116 116),Z2771,Z2771⟩,Z4038⟩,⟨⟨Z497,Z5445,Z497,Z497⟩,⟨Z1759,(R Z7211 u82 82),Z1759,Z1759⟩,(R Z3049 u115 115),Z4250⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5955,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2038 48),(R Z7436 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3339,Z4438⟩,⟨⟨(R u96 Z1235 96),(R Z6753 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2316,(R (R (R Z7572 u83 83) u85 85) u116 116),Z2316,Z2316⟩,Z3721,Z4662⟩⟩,⟨⟨⟨Z287,Z5194,Z287,Z287⟩,⟨(R u96 Z1548 96),Z7043,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2823,Z7740,Z2823,Z2823⟩,Z4082⟩,⟨⟨(R Z586 u11 11),Z5488,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨Z1831,(R Z7241 u89 89),Z1831,Z1831⟩,Z3121,Z4288⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R Z6359 u82 82) u89 89),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z2145,(R Z7478 u116 116),Z2145,Z2145⟩,Z3456,Z4494⟩,⟨⟨Z1316,(R Z6799 u82 82),Z1316,Z1316⟩,⟨(R u48 Z2359 48),(R Z7601 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3826,Z4734⟩⟩,⟨⟨⟨Z336,Z5346,Z336,Z336⟩,⟨(R u32 Z1581 32),(R (R Z7101 u83 83) u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2924 113),(R Z7821 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4134⟩,⟨⟨(R u9 Z637 9),Z5624,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1924,Z7273,Z1924,Z1924⟩,Z3181,Z4336⟩,⟨⟨Z1141,(R Z6481 u85 85),Z1141,Z1141⟩,⟨(R (R Z2211 u11 11) u44 44),(R (R Z7510 u82 82) u85 85),(R (R Z2211 u11 11) u44 44),(R (R Z2211 u11 11) u44 44)⟩,Z3540,Z4542⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z6820 u85 85),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2464 48),(R (R Z7634 u85 85) u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3874,Z4913⟩⟩,⟨⟨⟨(R (R Z404 u80 80) u104 104),Z5389,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1643 96),Z7156,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2995,Z4192⟩,⟨⟨Z703,Z5692,Z703,Z703⟩,⟨Z1993,(R Z7406 u82 82),Z1993,Z1993⟩,Z3236,Z4390⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z6725 u116 116),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 (R u108 Z2275 108) 112),(R Z7539 u82 82),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,Z3639,Z4594⟩,⟨⟨(R u96 Z1450 96),(R Z6872 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7660 u85 85),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3986,Z4980⟩⟩⟩,⟨⟨⟨⟨Z184,Z5092,Z184,Z184⟩,⟨(R u32 Z1520 32),(R Z6972 u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2780,(R Z7705 u89 89),Z2780,Z2780⟩,Z4054⟩,⟨⟨(R Z508 u73 73),Z5454,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R Z1763 u66 66),(R (R Z7216 u83 83) u89 89),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z3054,Z4260⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6045 u82 82),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2047 48),(R Z7441 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3394,Z4450⟩,⟨⟨(R u96 Z1242 96),Z6759,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2339,(R (R Z7581 u83 83) u89 89),Z2339,Z2339⟩,Z3735,Z4686⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5202,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1558 96),(R Z7070 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2836 u115 115) u117 117),Z7769,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z4094⟩,⟨⟨(R Z591 u44 44),Z5494,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u108 Z1846 108),(R Z7245 u89 89),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3137,Z4302⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6381 u82 82),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z2159 u44 44),(R (R (R Z7489 u82 82) u83 83) u85 85),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3464,Z4510⟩,⟨⟨Z1333,(R Z6804 u82 82),Z1333,Z1333⟩,⟨(R u48 Z2363 48),(R Z7611 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3831,Z4740⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5353,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1601 96),(R (R Z7112 u85 85) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2946,Z7850,Z2946,Z2946⟩,Z4146⟩,⟨⟨Z660,Z5642,Z660,Z660⟩,⟨Z1950,(R Z7279 u116 116),Z1950,Z1950⟩,Z3191,Z4346⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z6557,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u108 Z2217 108),(R (R Z7514 u82 82) u89 89),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3589,Z4554⟩,⟨⟨(R u32 Z1419 32),(R (R Z6833 u89 89) u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u113 Z2510 113),(R (R Z7638 u85 85) u89 89),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3880,Z4923⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),Z5403,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1649 96),Z7170,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2999,Z4200⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z5711,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z2002,(R Z7416 u83 83),Z2002,Z2002⟩,(R (R Z3258 u111 111) u128 128),Z4402⟩,⟨⟨(R u32 Z1203 32),(R Z6735 u83 83),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 (R u108 Z2285 108) 112),(R Z7549 u82 82),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,Z3665,Z4606⟩,⟨⟨(R u96 Z1458 96),(R Z6911 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7672 u85 85),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3998,Z4985⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5101,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1530 32),(R Z6981 u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2785 u117 117),(R Z7716 u89 89),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z4062⟩,⟨⟨(R u75 Z545 75),Z5466,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7223 u83 83),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u108 Z3081 108),Z4268⟩,⟨⟨Z991,(R Z6185 u85 85),Z991,Z991⟩,⟨Z2084,Z7453,Z2084,Z2084⟩,Z3433,Z4466⟩,⟨⟨Z1250,(R Z6787 u116 116),Z1250,Z1250⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z7586 u83 83) u89 89),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3759,Z4702⟩⟩,⟨⟨⟨Z300,Z5239,Z300,Z300⟩,⟨Z1570,Z7081,Z1570,Z1570⟩,⟨Z2862,Z7781,Z2862,Z2862⟩,Z4106⟩,⟨⟨(R u108 (R u75 Z600 75) 108),Z5588,(R u108 (R u75 Z600 75) 108),(R u108 (R u75 Z600 75) 108)⟩,⟨Z1871,(R Z7251 u116 116),Z1871,Z1871⟩,(R Z3152 u117 117),Z4318⟩,⟨⟨Z1096,(R Z6397 u82 82),Z1096,Z1096⟩,⟨(R u108 Z2166 108),(R (R Z7497 u82 82) u83 83),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3491,Z4520⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R Z6810 u83 83),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u48 Z2404 48),(R Z7617 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3859,Z4770⟩⟩,⟨⟨⟨Z378,Z5375,Z378,Z378⟩,⟨(R u96 Z1606 96),(R Z7124 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2965,Z4158⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5656,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1969,Z7287,Z1969,Z1969⟩,(R Z3206 u128 128),Z4362⟩,⟨⟨Z1161,Z6713,Z1161,Z1161⟩,⟨(R u108 (R u75 Z2224 75) 108),(R (R Z7519 u82 82) u89 89),(R u108 (R u75 Z2224 75) 108),(R u108 (R u75 Z2224 75) 108)⟩,Z3615,Z4564⟩,⟨⟨(R u32 Z1426 32),(R Z6850 u116 116),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R Z7643 u85 85),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,Z3884,Z4944⟩⟩,⟨⟨⟨Z459,Z5421,Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7202 u82 82) u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3018,Z4214⟩,⟨⟨Z724,Z5737,Z724,Z724⟩,⟨Z2022,(R Z7425 u85 85),Z2022,Z2022⟩,(R u48 (R u32 Z3274 32) 48),Z4418⟩,⟨⟨(R u32 Z1212 32),(R Z6742 u116 116),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2301,(R (R Z7554 u82 82) u116 116),Z2301,Z2301⟩,Z3680,Z4630⟩,⟨⟨Z1484,(R Z6932 u82 82),Z1484,Z1484⟩,⟨Z2648,(R Z7685 u85 85),Z2648,Z2648⟩,Z4010,Z4996⟩⟩⟩,⟨⟨⟨⟨Z261,Z5163,Z261,Z261⟩,⟨(R u32 Z1534 32),Z7004,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2797,(R Z7726 u89 89),Z2797,Z2797⟩,Z4070⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5474,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1819,(R Z7231 u85 85),Z1819,Z1819⟩,Z3105,Z4278⟩,⟨⟨Z1005,Z6221,Z1005,Z1005⟩,⟨(R Z2134 u73 73),Z7460,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3439,Z4482⟩,⟨⟨Z1312,(R (R Z6795 u82 82) u89 89),Z1312,Z1312⟩,⟨(R u48 Z2349 48),(R Z7594 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3763,Z4718⟩⟩,⟨⟨⟨Z320,Z5330,Z320,Z320⟩,⟨(R u32 Z1576 32),(R Z7093 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R (R Z2887 u104 104) u116 116) u128 128),Z7792,(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128)⟩,Z4124⟩,⟨⟨Z621,Z5607,Z621,Z621⟩,⟨Z1899,(R Z7259 u116 116),Z1899,Z1899⟩,Z3158,Z4328⟩,⟨⟨Z1105,(R Z6421 u83 83),Z1105,Z1105⟩,⟨(R u108 Z2177 108),(R (R Z7503 u82 82) u85 85),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3515,Z4528⟩,⟨⟨Z1375,(R Z6815 u83 83),Z1375,Z1375⟩,⟨(R u48 Z2408 48),(R (R Z7621 u83 83) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3863,Z4791⟩⟩,⟨⟨⟨Z385,Z5382,Z385,Z385⟩,⟨(R u32 Z1630 32),Z7135,(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z2988,Z4174⟩,⟨⟨Z694,Z5666,Z694,Z694⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z7399 u82 82) u85 85),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3211,Z4374⟩,⟨⟨Z1184,(R Z6719 u85 85),Z1184,Z1184⟩,⟨(R u75 Z2235 75),(R Z7528 u82 82),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3619,Z4578⟩,⟨⟨(R u96 Z1440 96),Z6866,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7649 u85 85),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3976,Z4954⟩⟩,⟨⟨⟨Z471,Z5436,Z471,Z471⟩,⟨Z1723,(R Z7206 u82 82),Z1723,Z1723⟩,Z3035,Z4230⟩,⟨⟨(R u75 Z762 75),Z5764,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7429 u85 85),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3328,Z4430⟩,⟨⟨(R u32 Z1219 32),Z6749,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2312,(R (R (R Z7567 u83 83) u85 85) u89 89),Z2312,Z2312⟩,Z3713,Z4646⟩,⟨⟨Z1490,Z6945,Z1490,Z1490⟩,⟨Z2750,(R (R Z7691 u89 89) u116 116),Z2750,Z2750⟩,Z4022,Z5011⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5028,Z159,Z159⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6956 u82 82),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2774,(R Z7701 u89 89),Z2774,Z2774⟩,Z4042⟩,⟨⟨Z504,Z5447,Z504,Z504⟩,⟨(R Z1760 u66 66),(R Z7212 u82 82),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R Z3050 u115 115),Z4254⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5963,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2039 48),(R Z7437 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3388,Z4442⟩,⟨⟨(R u96 Z1236 96),Z6754,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2318,(R (R Z7575 u83 83) u85 85),Z2318,Z2318⟩,Z3722,Z4666⟩⟩,⟨⟨⟨Z288,Z5197,Z288,Z288⟩,⟨(R u96 Z1549 96),Z7046,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2833,Z7752,Z2833,Z2833⟩,Z4084⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z5489,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,⟨Z1834,(R (R Z7242 u89 89) u116 116),Z1834,Z1834⟩,Z3132,Z4290⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R Z6365 u82 82),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z2146,Z7482,Z2146,Z2146⟩,Z3460,Z4498⟩,⟨⟨Z1317,(R (R Z6800 u82 82) u116 116),Z1317,Z1317⟩,⟨(R u48 Z2360 48),(R Z7603 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3828,Z4736⟩⟩,⟨⟨⟨Z346,Z5347,Z346,Z346⟩,⟨(R u32 Z1582 32),(R Z7106 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2930 113),(R Z7837 u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4136⟩,⟨⟨Z647,Z5636,Z647,Z647⟩,⟨Z1930,Z7275,Z1930,Z1930⟩,Z3182,Z4338⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6525 u89 89),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z2212 u11 11) u44 44),(R (R Z7511 u82 82) u85 85),(R (R Z2212 u11 11) u44 44),(R (R Z2212 u11 11) u44 44)⟩,Z3543,Z4546⟩,⟨⟨Z1413,(R (R Z6823 u85 85) u116 116),Z1413,Z1413⟩,⟨(R u48 Z2469 48),(R (R Z7635 u85 85) u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3875,Z4917⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u104 104),Z5397,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1644 96),(R Z7158 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2996,Z4194⟩,⟨⟨Z705,Z5693,Z705,Z705⟩,⟨Z1996,(R Z7410 u82 82),Z1996,Z1996⟩,Z3248,Z4394⟩,⟨⟨(R Z1198 u85 85),Z6726,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 (R u108 Z2279 108) 112),(R Z7545 u82 82),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,Z3641,Z4596⟩,⟨⟨(R u96 Z1451 96),(R Z6873 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7663 u85 85),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3988,Z4981⟩⟩⟩,⟨⟨⟨⟨Z185,Z5093,Z185,Z185⟩,⟨(R u32 Z1521 32),(R Z6973 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2781 u117 117),(R Z7708 u89 89),(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z4056⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5455,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1765,(R Z7217 u83 83),Z1765,Z1765⟩,(R Z3075 u44 44),Z4262⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6065,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2048 48),(R Z7442 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3395,Z4454⟩,⟨⟨(R u96 Z1244 96),Z6761,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2340,(R (R (R Z7582 u83 83) u89 89) u116 116),Z2340,Z2340⟩,Z3739,Z4690⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5222,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1559 96),(R Z7071 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2838 u115 115),Z7775,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z4096⟩,⟨⟨(R u75 Z593 75),Z5498,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u108 Z1853 108),(R Z7247 u89 89),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3138,Z4306⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6385 u82 82),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z2162 u44 44),(R (R (R Z7490 u82 82) u83 83) u89 89),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3465,Z4514⟩,⟨⟨Z1349,(R (R Z6807 u83 83) u89 89),Z1349,Z1349⟩,⟨(R u48 Z2364 48),(R (R Z7612 u83 83) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3832,Z4741⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5357,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1603 96),(R Z7117 u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2958,Z7852,Z2958,Z2958⟩,Z4148⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5646,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1956,(R Z7280 u116 116),Z1956,Z1956⟩,Z3193,Z4350⟩,⟨⟨Z1148,Z6561,Z1148,Z1148⟩,⟨(R u108 Z2218 108),(R (R Z7515 u82 82) u89 89),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3591,Z4556⟩,⟨⟨(R u32 Z1420 32),(R Z6834 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u113 Z2518 113),(R (R Z7639 u85 85) u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3881,Z4926⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z5407,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1652 96),(R Z7191 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3005,Z4202⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z5716,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z2015,(R Z7419 u83 83),Z2015,Z2015⟩,(R (R Z3260 u111 111) u128 128),Z4406⟩,⟨⟨(R u32 Z1206 32),(R Z6736 u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 (R u108 Z2286 108) 112),(R Z7550 u82 82),(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,Z3668,Z4610⟩,⟨⟨Z1463,Z6912,Z1463,Z1463⟩,⟨Z2645,(R (R Z7677 u85 85) u116 116),Z2645,Z2645⟩,Z4002,Z4990⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5150,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1531 32),(R Z6987 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2787,(R Z7717 u89 89),Z2787,Z2787⟩,Z4064⟩,⟨⟨(R u75 Z548 75),Z5467,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7224 u83 83),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u108 Z3088 108),Z4270⟩,⟨⟨Z992,Z6193,Z992,Z992⟩,⟨Z2110,Z7454,Z2110,Z2110⟩,Z3434,Z4470⟩,⟨⟨Z1255,Z6790,Z1255,Z1255⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7590 u83 83),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3760,Z4706⟩⟩,⟨⟨⟨Z308,Z5241,Z308,Z308⟩,⟨Z1572,(R (R Z7082 u82 82) u83 83),Z1572,Z1572⟩,⟨Z2865,(R Z7782 u116 116),Z2865,Z2865⟩,Z4110⟩,⟨⟨(R u108 (R u75 Z601 75) 108),Z5597,(R u108 (R u75 Z601 75) 108),(R u108 (R u75 Z601 75) 108)⟩,⟨Z1873,Z7252,Z1873,Z1873⟩,(R Z3153 u117 117),Z4320⟩,⟨⟨Z1100,(R (R Z6401 u83 83) u85 85),Z1100,Z1100⟩,⟨Z2171,(R (R Z7498 u82 82) u83 83),Z2171,Z2171⟩,Z3495,Z4522⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R Z6811 u83 83),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u48 Z2405 48),(R (R Z7618 u83 83) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3860,Z4771⟩⟩,⟨⟨⟨Z379,Z5376,Z379,Z379⟩,⟨(R u96 Z1607 96),(R Z7125 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2973,Z4162⟩,⟨⟨Z676,Z5657,Z676,Z676⟩,⟨(R (R Z1971 u104 104) u110 110),Z7288,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R (R Z3207 u110 110) u128 128),Z4366⟩,⟨⟨Z1164,Z6714,Z1164,Z1164⟩,⟨(R u108 (R u75 Z2225 75) 108),(R (R Z7521 u82 82) u89 89),(R u108 (R u75 Z2225 75) 108),(R u108 (R u75 Z2225 75) 108)⟩,Z3616,Z4566⟩,⟨⟨(R u32 Z1430 32),Z6851,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u113 Z2553 113),(R Z7644 u85 85),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3885,Z4946⟩⟩,⟨⟨⟨(R u9 Z462 9),Z5432,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7203 u82 82) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3028,Z4218⟩,⟨⟨(R Z747 u11 11),Z5738,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z7426 u85 85),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u48 (R u32 Z3280 32) 48),Z4422⟩,⟨⟨(R u32 Z1215 32),Z6743,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2302,(R Z7558 u82 82),Z2302,Z2302⟩,Z3684,Z4634⟩,⟨⟨Z1485,(R Z6934 u85 85),Z1485,Z1485⟩,⟨Z2734,(R Z7688 u89 89),Z2734,Z2734⟩,Z4012,Z4997⟩⟩⟩,⟨⟨⟨⟨Z262,Z5173,Z262,Z262⟩,⟨(R u32 Z1535 32),Z7011,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2807,(R Z7727 u89 89),Z2807,Z2807⟩,Z4074⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5475,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1821,(R Z7235 u85 85),Z1821,Z1821⟩,Z3108,Z4280⟩,⟨⟨Z1014,(R Z6293 u82 82),Z1014,Z1014⟩,⟨(R Z2135 u73 73),Z7467,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3451,Z4484⟩,⟨⟨Z1313,(R Z6796 u82 82),Z1313,Z1313⟩,⟨(R u48 Z2350 48),(R Z7595 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3764,Z4722⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5331,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1577 32),(R (R Z7096 u83 83) u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2890 u104 104) u128 128),Z7796,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩,Z4126⟩,⟨⟨Z628,Z5611,Z628,Z628⟩,⟨(R (R Z1920 u69 69) u117 117),Z7261,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z3163,Z4330⟩,⟨⟨Z1112,(R (R Z6449 u85 85) u89 89),Z1112,Z1112⟩,⟨(R u108 Z2178 108),(R (R Z7505 u82 82) u85 85),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3517,Z4530⟩,⟨⟨(R Z1385 u11 11),(R Z6817 u83 83),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2409 48),(R Z7628 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3864,Z4793⟩⟩,⟨⟨⟨Z391,Z5383,Z391,Z391⟩,⟨(R u32 Z1634 32),Z7143,(R u32 Z1634 32),(R u32 Z1634 32)⟩,Z2991,Z4178⟩,⟨⟨Z695,Z5667,Z695,Z695⟩,⟨Z1977,(R (R Z7400 u82 82) u89 89),Z1977,Z1977⟩,Z3233,Z4378⟩,⟨⟨Z1194,(R Z6720 u89 89),Z1194,Z1194⟩,⟨(R u112 (R u108 Z2269 108) 112),(R (R Z7533 u82 82) u116 116),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3620,Z4582⟩,⟨⟨(R u96 Z1444 96),(R Z6869 u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R (R Z7654 u85 85) u116 116),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3978,Z4959⟩⟩,⟨⟨⟨Z472,Z5437,Z472,Z472⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7208 u82 82),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z3044,Z4242⟩,⟨⟨(R u75 Z767 75),Z5768,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R Z2029 u111 111),(R Z7430 u85 85),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3333,Z4432⟩,⟨⟨(R u32 Z1221 32),(R Z6750 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2313,(R (R Z7568 u83 83) u85 85),Z2313,Z2313⟩,Z3716,Z4650⟩,⟨⟨Z1502,(R Z6949 u82 82),Z1502,Z1502⟩,⟨Z2754,(R Z7694 u89 89),Z2754,Z2754⟩,Z4024,Z5014⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21426 ok21426)
