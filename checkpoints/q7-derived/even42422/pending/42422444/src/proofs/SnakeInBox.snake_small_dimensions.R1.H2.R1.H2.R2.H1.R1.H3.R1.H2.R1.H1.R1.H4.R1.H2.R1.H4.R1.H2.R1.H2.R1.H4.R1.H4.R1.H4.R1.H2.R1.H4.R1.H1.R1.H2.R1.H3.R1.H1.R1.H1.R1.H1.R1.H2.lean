import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s19544 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 76970780344332) (lf 1204357) (lf 1204357)) (node (lf 135252279746710) (lf 9002956954059747770404) (lf 135252279746710) (lf 135252279746710)) (lf 1957999) (lf 900827138327379996)) (node (node (lf 1187857) (lf 1098960780235292692) (lf 1187857) (lf 1187857)) (node (lf 17114325179) (lf 1099009158747635754) (lf 17114325179) (lf 17114325179)) (lf 1144052860663447738) (lf 900827140340645946)) (node (node (lf 981886983952621714) (lf 9076491721079005593622) (lf 981886983952621714) (lf 981886983952621714)) (lf 43435743043599) (lf 3408159) (lf 7600878297068635340824)) (node (node (lf 11611185293) (lf 1125984577425588250) (lf 11611185293) (lf 11611185293)) (lf 52232909840411) (lf 3285391) (lf 738665110645800968))) (node (node (node (lf 40134926016521) (lf 891789696999931916) (lf 40134926016521) (lf 40134926016521)) (node (lf 16711622837) (lf 4966465574) (lf 16711622837) (lf 16711622837)) (lf 1974449) (lf 981874339568369694)) (node (node (lf 46731190542357) (lf 945846087204503572) (lf 46731190542357) (lf 46731190542357)) (node (lf 1614019) (lf 135247849668658) (lf 1614019) (lf 1614019)) (lf 69827243729007) (lf 954873083104755784)) (node (node (lf 87421577519247) (lf 882787994900447254) (lf 87421577519247) (lf 87421577519247)) (lf 5436416017) (lf 3522863) (lf 90168610816020)) (node (node (lf 130853696299150) (lf 1071941381092098074) (lf 130853696299150) (lf 130853696299150)) (lf 2072789) (lf 3375485) (lf 8781532959386884407304))) (node (node (node (lf 221199) (lf 738668407033200654) (lf 221199) (lf 221199)) (node (lf 137451571470490) (lf 137447141359654) (lf 137451571470490) (lf 137451571470490)) (lf 69826975031351) (lf 981879287706239020)) (node (node (lf 100615985504407) (lf 134148203560980) (lf 100615985504407) (lf 100615985504407)) (node (lf 179226167279687) (lf 9076743947946906239044) (lf 179226167279687) (lf 179226167279687)) (lf 3482023) (lf 981901280086278228)) (node (node (lf 1315079681447624741) (lf 891795194558070806) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 64327135043605) (lf 3293509) (lf 945863679390810145)) (node (node (lf 32439284441139) (lf 1125990074983694372) (lf 32439284441139) (lf 32439284441139)) (lf 12987084340326780502048) (lf 878301992559493136) (lf 738667307118788620))) (node (node (node (lf 918820095555379332) (lf 7748515294555805351950) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16980091061) (lf 1098986069003108394) (lf 16980091061) (lf 16980091061)) (lf 136905775554745) (lf 918833290969448500)) (node (node (lf 12349284488) (lf 115454224449556) (lf 12349284488) (lf 12349284488)) (node (lf 5302231115) (lf 1126035154961088586) (lf 5302231115) (lf 5302231115)) (lf 3211543) (lf 1144052854756982908)) (node (node (lf 11879653541) (lf 84665751093274) (lf 11879653541) (lf 11879653541)) (lf 135804116066455) (lf 3195219) (lf 74771756908552)) (node (node (lf 134153036562613) (lf 1125990074983792676) (lf 134153036562613) (lf 134153036562613)) (lf 2056427) (lf 900827138058944536) (lf 9002704739286475030540)))) (node (node (node (node (lf 1597587) (lf 1107962482066276364) (lf 1597587) (lf 1597587)) (node (lf 3825655833) (lf 9224471005331995918372) (lf 3825655833) (lf 3825655833)) (lf 140203907735727) (lf 954870333855924252)) (node (node (lf 82209907429036952849072136) (lf 84665750994964) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819226783) (lf 945863679390810162) (lf 12819226783) (lf 12819226783)) (lf 1711438235534573684) (lf 927848738104918074)) (node (node (lf 10478020867438799962132) (lf 7305649325995941199894) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 100949364644900102929465358) (lf 3178789) (lf 6715326497336932417564)) (node (node (lf 26941189349415) (lf 945840589646479386) (lf 26941189349415) (lf 26941189349415)) (lf 67626072629275) (lf 3211639) (lf 1125974681820905480))) (node (node (node (lf 1188989886728896521) (lf 1098955282677579788) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1531963) (lf 945863679390810150) (lf 1531963) (lf 1531963)) (lf 66528305913909) (lf 810740302842593320)) (node (node (lf 1243039680132481045) (lf 1125990074983677972) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 46734412161093) (lf 1099009158747635762) (lf 46734412161093) (lf 46734412161093)) (lf 140204310388927) (lf 1135017068199903304)) (node (node (lf 87421510402190) (lf 1071939182068580374) (lf 87421510402190) (lf 87421510402190)) (lf 185823237144659) (lf 3277107) (lf 134149076582420)) (node (node (lf 3288670225) (lf 9002956948562189631514) (lf 3288670225) (lf 3288670225)) (lf 2072733) (lf 3473789) (lf 9224263824355973709832))) (node (node (node (lf 614427) (lf 78070291939342) (lf 614427) (lf 614427)) (node (lf 8389107771) (lf 107756703334442) (lf 8389107771) (lf 8389107771)) (lf 1684415537855774774) (lf 837765199141748782)) (node (node (lf 963857191877664914) (lf 108856349179924) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 117661570228418) (lf 1071965570347909190) (lf 117661570228418) (lf 117661570228418)) (lf 3211529) (lf 1135023667417153620)) (node (node (lf 810742502000967812) (lf 1107967979624677398) (lf 810742502000967812) (lf 810742502000967812)) (lf 134704470319301) (lf 3260743) (lf 5682227753418909384712)) (node (node (lf 1482805) (lf 90164919877668) (lf 1482805) (lf 1482805)) (lf 958533) (lf 954870333050617872) (lf 882782497342128140))) (node (node (node (lf 25840603766799) (lf 9224254820455253835790) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228341815) (lf 945864778902454314) (lf 4228341815) (lf 4228341815)) (lf 2056315) (lf 981883685752750132)) (node (node (lf 50029859676187) (lf 137447141359636) (lf 50029859676187) (lf 50029859676187)) (lf 42336231399437) (lf 3375385) (lf 7600743184681767469072)) (node (node (lf 3154485291) (lf 945840589646381082) (lf 3154485291) (lf 3154485291)) (lf 1108003719927611542) (lf 3342675) (lf 675614713715015688)) (node (node (lf 34638307680295) (lf 891802891139465252) (lf 34638307680295) (lf 34638307680295)) (lf 16175161517) (lf 981891931351760920) (lf 738667308058443788)))) (node (node (node (node (lf 13221568645) (lf 1098955282677383180) (lf 13221568645) (lf 13221568645)) (node (lf 3825541145) (lf 4966400038) (lf 3825541145) (lf 3825541145)) (lf 1144046262788374702) (lf 1116982328255512604)) (node (node (lf 96766755192972) (lf 945840589646282772) (lf 96766755192972) (lf 96766755192972)) (node (lf 96718788214909369626001440) (lf 1126007667169984562) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16980599029) (lf 981886984287633466)) (node (node (lf 10537361549) (lf 82466190966806) (lf 10537361549) (lf 10537361549)) (lf 15973605518) (lf 3260711) (lf 7600878300367170224158)) (node (node (lf 61026049810471) (lf 1125984577425653786) (lf 61026049810471) (lf 61026049810471)) (lf 16846119067) (lf 3408249) (lf 74771757088776))) (node (node (node (lf 756688309946753156) (lf 9224479999337111142412) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 32439015923739) (lf 945864778902454310) (lf 32439015923739) (lf 32439015923739)) (lf 139104933028021) (lf 954855490918711336)) (node (node (lf 47830836387863) (lf 115454224154644) (lf 47830836387863) (lf 47830836387863)) (node (lf 1459212463857270853) (lf 7748524331441874059332) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 140204243271870) (lf 981896879892283468)) (node (node (lf 270367) (lf 882787994900512790) (lf 270367) (lf 270367)) (lf 8043744303020015894674) (lf 3359031) (lf 90162772344865)) (node (node (lf 11879702673) (lf 9224480007033692536858) (lf 11879702673) (lf 11879702673)) (lf 6376087583) (lf 3383707) (lf 1107960283043282952))) (node (node (node (lf 1946296333) (lf 78070291972110) (lf 1946296333) (lf 1946296333)) (node (lf 8389107757) (lf 130849266090026) (lf 8389107757) (lf 8389107757)) (lf 139654621749430) (lf 963877534318641198)) (node (node (lf 13745439023113) (lf 134148203626516) (lf 13745439023113) (lf 13745439023113)) (node (lf 48933166964745) (lf 9224480031222948347974) (lf 48933166964745) (lf 48933166964745)) (lf 3375377) (lf 1135024764781297750)) (node (node (lf 161631833538599) (lf 738675004639838234) (lf 161631833538599) (lf 161631833538599)) (lf 65426781003847) (lf 3457353) (lf 9224002615577585745928)) (node (node (lf 64324987412517) (lf 1107975676205809700) (lf 64324987412517) (lf 64324987412517)) (lf 16712081577) (lf 1134996725959720976) (lf 675616912738271244))) (node (node (node (lf 5301854223) (lf 1098956382189207566) (lf 5301854223) (lf 5301854223)) (node (lf 4228309023) (lf 115454224449578) (lf 4228309023) (lf 4228309023)) (lf 69827243499579) (lf 837769597188259894)) (node (node (lf 6107160603) (lf 1099009158747635732) (lf 6107160603) (lf 6107160603)) (lf 13758931085) (lf 3490073) (lf 7379409281792660979736)) (node (node (lf 1417261) (lf 84665751126042) (lf 1417261) (lf 1417261)) (lf 5973385289) (lf 3391835) (lf 693629112224530440)) (node (node (lf 34638307581975) (lf 9076689887159191650340) (lf 34638307581975) (lf 34638307581975)) (lf 16980517069) (lf 756694358065217564) (lf 76968632827916)))) (node (node (node (node (lf 882795696314450053) (lf 7748515293456293724172) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12416639129) (lf 135247849406502) (lf 12416639129) (lf 12416639129)) (lf 13577380161132323012656) (lf 878300893987373086)) (node (node (lf 14161207443) (lf 90162772344852) (lf 14161207443) (lf 14161207443)) (node (lf 1548473) (lf 1126008766681628722) (lf 1548473) (lf 1548473)) (lf 16980549821) (lf 1135009371618508858)) (node (node (lf 17044242358287) (lf 945838390623125526) (lf 17044242358287) (lf 17044242358287)) (lf 5436465169) (lf 3457321) (lf 8043618184630142189620)) (node (node (lf 131403519221903) (lf 9224254827052323602458) (lf 131403519221903) (lf 131403519221903)) (lf 1794253) (lf 3187075) (lf 1125974681820938248))) (node (node (node (lf 122893) (lf 1098956382188765198) (lf 122893) (lf 122893)) (node (lf 138001394393243) (lf 115454224449574) (lf 138001394393243) (lf 138001394393243)) (lf 136355885252788) (lf 1135014319756378152)) (node (node (lf 1252047977422454807) (lf 108856349114388) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 954873085387358340) (lf 1071964470836281412) (lf 954873085387358340) (lf 954873085387358340)) (lf 1056881) (lf 963883583041880142)) (node (node (lf 1351843) (lf 882787995303313430) (lf 1351843) (lf 1351843)) (lf 1744981) (lf 3506497) (lf 130849266090017)) (node (node (lf 16174686381) (lf 945846087204519972) (lf 16174686381) (lf 16174686381)) (lf 6375989279) (lf 878288798419763216) (lf 9224479997138087886856))) (node (node (node (lf 86321394720901) (lf 882783596854001678) (lf 86321394720901) (lf 86321394720901)) (node (lf 12685107357) (lf 891820483057057834) (lf 12685107357) (lf 12685107357)) (lf 13872528070710259515448) (lf 1135002774548742190)) (node (node (lf 84628054252200188107194376) (lf 1126007667169984532) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 13490512009) (lf 1126015363751493706) (lf 13490512009) (lf 13490512009)) (lf 3522833) (lf 1117012567442522202)) (node (node (lf 22542605918217) (lf 9002749782979330211866) (lf 22542605918217) (lf 22542605918217)) (lf 103367511432038939215151126) (lf 3457357) (lf 7231763262812585050120)) (node (node (lf 93091568025198314593222676) (lf 90164919943204) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 16644964520) (lf 878300893584719896) (lf 693631311247785996))) (node (node (node (lf 95668115996815) (lf 82466727706644) (lf 95668115996815) (lf 95668115996815)) (node (lf 8523341855) (lf 137447141359658) (lf 8523341855) (lf 8523341855)) (lf 1702429936633724986) (lf 981884785264377910)) (node (node (lf 837756402579759250) (lf 693636808537489430) (lf 837756402579759250) (lf 837756402579759250)) (lf 44535523139655) (lf 3440925) (lf 7822194189957278826520)) (node (node (lf 11879686309) (lf 945840589646413850) (lf 11879686309) (lf 11879686309)) (lf 5973286937) (lf 3490145) (lf 7748326140072920563720)) (node (node (lf 135802102669463) (lf 1098968476817113124) (lf 135802102669463) (lf 135802102669463)) (lf 138554573144236) (lf 810737553593761820) (lf 1125976880844161036))))) (node (node (node (node (node (lf 1335429) (lf 945832893065019404) (lf 1335429) (lf 1335429)) (node (lf 135252682399894) (lf 9076743930354720194596) (lf 135252682399894) (lf 135252682399894)) (lf 1648386740299874350) (lf 918823944650850332)) (node (node (lf 82208726765350394861289480) (lf 738675003700232212) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12819292335) (lf 1108019656671526954) (lf 12819292335) (lf 12819292335)) (lf 1135045110511911098) (lf 918836589504331834)) (node (node (lf 1286173) (lf 738672805079711766) (lf 1286173) (lf 1286173)) (lf 61028197556239) (lf 3473695) (lf 9297978751853001097240)) (node (node (lf 12684992653) (lf 882790193923768346) (lf 12684992653) (lf 12684992653)) (lf 67626072694859) (lf 3457393) (lf 9224110701968642834440))) (node (node (node (lf 40134926082057) (lf 9224263826554996965388) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416524441) (lf 115454224252966) (lf 12416524441) (lf 12416524441)) (lf 2007157) (lf 1134996726899245086)) (node (node (lf 46732801155093) (lf 1071946878649925652) (lf 46732801155093) (lf 46732801155093)) (node (lf 1630403) (lf 137447141359666) (lf 1630403) (lf 1630403)) (lf 115457138711701987074490430) (lf 954873085252239432)) (node (node (lf 105014032031895) (lf 891795194289405974) (lf 105014032031895) (lf 105014032031895)) (lf 7583965201) (lf 3162419) (lf 107756703195156)) (node (node (lf 130854635823246) (lf 1098962979258974234) (lf 130854635823246) (lf 130854635823246)) (lf 1745053) (lf 3391869) (lf 9076680864566774104072))) (node (node (node (lf 352271) (lf 738668409180684302) (lf 352271) (lf 352271)) (node (lf 137451705688218) (lf 1098993765584617510) (lf 137451705688218) (lf 137451705688218)) (lf 1684415537923154006) (lf 1116987276527599660)) (node (node (lf 118208171548823) (lf 135247849406484) (lf 118208171548823) (lf 118208171548823)) (node (lf 179226167328839) (lf 9224317900536851087428) (lf 179226167328839) (lf 179226167328839)) (lf 3514795) (lf 1080980469741125716)) (node (node (lf 810742502202319010) (lf 945838390623420438) (lf 810742502202319010) (lf 810742502202319010)) (lf 12544308436063486509076) (lf 3162439) (lf 1098986069003108385)) (node (node (lf 168228903354419) (lf 90163309264932) (lf 168228903354419) (lf 168228903354419)) (lf 1925315) (lf 900809545336029200) (lf 76968364245004))) (node (node (node (lf 918828891648401540) (lf 8781532962685419290638) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12684992669) (lf 1107993268392067114) (lf 12684992669) (lf 12684992669)) (lf 16712130745) (lf 954862087988478004)) (node (node (lf 1269787) (lf 130849266286612) (lf 1269787) (lf 1269787)) (lf 6107537483) (lf 3277079) (lf 1144052856904466556)) (node (node (lf 12416524453) (lf 882790193923670042) (lf 12416524453) (lf 12416524453)) (lf 135254360342726) (lf 3227987) (lf 1098953083653881864)) (node (node (lf 134152768102564) (lf 882795691884707876) (lf 134152768102564) (lf 134152768102564)) (lf 16846282987) (lf 954870333587488792) (lf 9224065668171392303116)))) (node (node (node (node (lf 106663500726404) (lf 1125976880844193804) (lf 106663500726404) (lf 106663500726404)) (node (lf 3825639465) (lf 3355787302) (lf 3825639465) (lf 3825639465)) (lf 132507191861423) (lf 963877533110681628)) (node (node (lf 82209907429036952849055752) (lf 882790193923571732) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 17114325167) (lf 1071964470836232242) (lf 17114325167) (lf 17114325167)) (lf 14020102025499227619388) (lf 954865386523361338)) (node (node (lf 10478020867438799962124) (lf 738672807227195414) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 131405532684431) (lf 3162407) (lf 8043618171436002656284)) (node (node (lf 61026184060967) (lf 1071941381091901466) (lf 61026184060967) (lf 61026184060967)) (lf 12765696389844702937114) (lf 3252619) (lf 74770146476040))) (node (node (node (lf 1188989886728962057) (lf 1107962482066538508) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 34638576115755) (lf 1071964470836232230) (lf 34638576115755) (lf 34638576115755)) (lf 8389566517) (lf 837761900606865448)) (node (node (lf 1243039680132513813) (lf 2818883604) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 5167980613) (lf 1108019656671526962) (lf 5167980613) (lf 5167980613)) (lf 140204511772910) (lf 1135017070347386952)) (node (node (lf 104464276209814) (lf 1098960780235456534) (lf 104464276209814) (lf 104464276209814)) (lf 185823505580115) (lf 3309875) (lf 84671052791834)) (node (node (lf 7583703057) (lf 9224317877447106904090) (lf 7583703057) (lf 7583703057)) (lf 1135026967093543068) (lf 3506557) (lf 945830694042025992))) (node (node (node (lf 614443) (lf 78068681359374) (lf 614443) (lf 614443)) (node (lf 4094074909) (lf 108856349179946) (lf 4094074909) (lf 4094074909)) (lf 140204444672215) (lf 927848737299611694)) (node (node (lf 963870386017198226) (lf 4966465556) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1646665) (lf 1098987168514785350) (lf 1646665) (lf 1646665)) (lf 3293449) (lf 1144030866671910996)) (node (node (lf 30239724216359) (lf 1125982378402594838) (lf 30239724216359) (lf 30239724216359)) (lf 16443416773) (lf 3293511) (lf 630578717441228808)) (node (node (lf 33538661834789) (lf 945846087204552740) (lf 33538661834789) (lf 33538661834789)) (lf 958501) (lf 963877532305375248) (lf 76970780164108))) (node (node (node (lf 43432789811215) (lf 9224263827654508593166) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341807) (lf 1098987168514752554) (lf 4228341807) (lf 4228341807)) (lf 69827377979483) (lf 1080962877555081268)) (node (node (lf 6107144219) (lf 1071972167417741332) (lf 6107144219) (lf 6107144219)) (lf 1495239061920104460) (lf 3408153) (lf 5829873772398985314328)) (node (node (lf 3959791659) (lf 1098962979258679322) (lf 3959791659) (lf 3959791659)) (lf 5973401685) (lf 3391829) (lf 7231799291609604079624)) (node (node (lf 30239992635415) (lf 7748524313849688014884) (lf 30239992635415) (lf 30239992635415)) (lf 16980467917) (lf 1116982327987077144) (lf 7231862344203410636812)))) (node (node (node (node (lf 11074117765) (lf 1125976880844259340) (lf 11074117765) (lf 11074117765)) (node (lf 8120639513) (lf 115454224187430) (lf 8120639513) (lf 8120639513)) (lf 1080995317913600174) (lf 1134996726765027356)) (node (node (lf 96766755192968) (lf 1098962979258581012) (lf 96766755192968) (lf 96766755192968)) (node (lf 1564861) (lf 108856617779250) (lf 1564861) (lf 1564861)) (lf 16980599029) (lf 981891933633462330)) (node (node (lf 12684861581) (lf 882787994900414486) (lf 12684861581) (lf 12684861581)) (lf 130855776862350) (lf 3309863) (lf 9297978755151535980574)) (node (node (lf 61026049810447) (lf 882790194326568986) (lf 61026049810447) (lf 61026049810447)) (lf 138003407855771) (lf 3424633) (lf 945830694041763848))) (node (node (node (lf 900803498022609028) (lf 78068144308238) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 67623924949035) (lf 1098987168514752550) (lf 67623924949035) (lf 67623924949035)) (lf 136905641074869) (lf 954870334661230632)) (node (node (lf 47832447000599) (lf 134148203528212) (lf 47832447000599) (lf 47832447000599)) (node (lf 117111747289221) (lf 8781541999571487998020) (lf 117111747289221) (lf 117111747289221)) (lf 1056895) (lf 1117004868713644108)) (node (node (lf 270365) (lf 82468338548758) (lf 270365) (lf 270365)) (lf 963886882651390098) (lf 3350935) (lf 90168610865188)) (node (node (lf 16174686383) (lf 90162772361252) (lf 16174686383) (lf 16174686383)) (lf 6376054863) (lf 3539327) (lf 1125974681821200392))) (node (node (node (lf 24740957921293) (lf 945833992576647182) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107741) (lf 134148203626538) (lf 8389107741) (lf 8389107741)) (lf 136356019486902) (lf 981880387217866798)) (node (node (lf 31337759301653) (lf 137447141163028) (lf 31337759301653) (lf 31337759301653)) (node (lf 12101460473106039078920) (lf 1071972167417741386) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 3408145) (lf 1135024766928781398)) (node (node (lf 1384489) (lf 7231862351899992031258) (lf 1384489) (lf 1384489)) (lf 47834326425623) (lf 3195211) (lf 6051171642093026263048)) (node (node (lf 64324987412501) (lf 1125990074983727140) (lf 64324987412501) (lf 64324987412501)) (lf 16174882985) (lf 1135014318145765392) (lf 7231799293808627335180))) (node (node (node (lf 5301985295) (lf 1107963581578166286) (lf 5301985295) (lf 5301985295)) (node (lf 8523341879) (lf 130849266286634) (lf 8523341879) (lf 8523341879)) (lf 1702429936701104186) (lf 900827140072210486)) (node (node (lf 6107389979) (lf 1126030756914511892) (lf 6107389979) (lf 6107389979)) (lf 13758931085) (lf 3522841) (lf 7600770210677578252312)) (node (node (lf 26941055131685) (lf 882790193923702810) (lf 26941055131685) (lf 26941055131685)) (lf 8120901717) (lf 3318163) (lf 693629112761401352)) (node (node (lf 65424633159703) (lf 9224263839749136498724) (lf 65424633159703) (lf 65424633159703)) (lf 16980517037) (lf 774708756574732316) (lf 76969169698828)))) (node (node (node (node (lf 1122313) (lf 9002893890470824935436) (lf 1122313) (lf 1122313)) (node (lf 16711622839) (lf 137447141097510) (lf 16711622839) (lf 16711622839)) (lf 1657395039200477232) (lf 837759151492251678)) (node (node (lf 14161240211) (lf 882795691481792532) (lf 14161240211) (lf 14161240211)) (node (lf 1548465) (lf 115454224449586) (lf 1548465) (lf 1548465)) (lf 16980549821) (lf 1135014320964337722)) (node (node (lf 86441664369572614550798358) (lf 1098960780235423766) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 5436448841) (lf 3195179) (lf 9371783759039157452854)) (node (node (lf 131404458745999) (lf 891797393581326362) (lf 131404458745999) (lf 131404458745999)) (lf 2072795) (lf 3219847) (lf 74771757154312))) (node (node (node (lf 221197) (lf 675618012249899022) (lf 221197) (lf 221197)) (node (lf 138001528610971) (lf 130849266286630) (lf 138001528610971) (lf 138001528610971)) (lf 138554908508340) (lf 810742501865848876)) (node (node (lf 1252047979033067543) (lf 4966400020) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 954875284410613892) (lf 1098986069003157572) (lf 954875284410613892) (lf 954875284410613892)) (lf 3219847) (lf 1135020366734786638)) (node (node (lf 1351717) (lf 7748515298953851863062) (lf 1351717) (lf 1351717)) (lf 64327135158341) (lf 3522881) (lf 130850541649970)) (node (node (lf 11879653521) (lf 1071946878649942052) (lf 11879653521) (lf 11879653521)) (lf 8523603999) (lf 878294295977984016) (lf 639588115719241740))) (node (node (node (lf 95118293082253) (lf 78070292037646) (lf 95118293082253) (lf 95118293082253)) (node (lf 16980091067) (lf 107757106135082) (lf 16980091067) (lf 16980091067)) (lf 113643749955258445950812216) (lf 1135014320159031342)) (node (node (lf 101715094462601) (lf 108856617779220) (lf 101715094462601) (lf 101715094462601)) (node (lf 13490495625) (lf 1099009158747635786) (lf 13490495625) (lf 13490495625)) (lf 3178773) (lf 1135026963804553306)) (node (node (lf 26940786663433) (lf 9076536759274302636058) (lf 26940786663433) (lf 26940786663433)) (lf 135804116164807) (lf 3359055) (lf 693629111150739464)) (node (node (lf 134702591025317) (lf 945846087204618276) (lf 134702591025317) (lf 134702591025317)) (lf 16107765928) (lf 837759151089598488) (lf 693631311784656908))) (node (node (node (lf 113260302041231) (lf 882787994900283412) (lf 113260302041231) (lf 113260302041231)) (node (lf 12819325111) (lf 1098993765584617514) (lf 12819325111) (lf 12819325111)) (lf 140204713140459) (lf 981891933365026870)) (node (node (lf 981871590655615122) (lf 693636808805924886) (lf 981871590655615122) (lf 981871590655615122)) (lf 61028331806791) (lf 3473693) (lf 7600842268271616311320)) (node (node (lf 11879686285) (lf 1071941381091835930) (lf 11879686285) (lf 11879686285)) (lf 8120901657) (lf 3514795) (lf 9002704737087451774984)) (node (node (lf 135802505322647) (lf 1107975676206071844) (lf 135802505322647) (lf 135802505322647)) (lf 131957100478636) (lf 837759151358033948) (lf 76969169731596))))) (node (node (node (node (node (lf 1597573) (lf 1071933684510441484) (lf 1597573) (lf 1597573)) (node (lf 1515577) (lf 9224317882944665042980) (lf 1515577) (lf 1515577)) (lf 140203907735787) (lf 927831143905607708)) (node (node (lf 82209907356971112272592904) (lf 84664945688596) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12819292319) (lf 1126034055449444394) (lf 12819292319) (lf 12819292319)) (lf 1144052309766652090) (lf 918841538850160698)) (node (node (lf 15944730714125) (lf 738672805616582678) (lf 15944730714125) (lf 15944730714125)) (lf 61029271330887) (lf 3490079) (lf 9371765728147973521432)) (node (node (lf 846773498580074636) (lf 891797393312727066) (lf 846773498580074636) (lf 846773498580074636)) (lf 50033349713947) (lf 3482023) (lf 74769609572360))) (node (node (node (lf 1188972293469110281) (lf 945832893065281548) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16711622825) (lf 134148203626534) (lf 16711622825) (lf 16711622825)) (lf 68727597867093) (lf 774711505823563816)) (node (node (lf 46732801187861) (lf 1098968476816801812) (lf 46732801187861) (lf 46732801187861)) (node (lf 1728707) (lf 1098993765584617522) (lf 1728707) (lf 1728707)) (lf 140204578889967) (lf 963880284506996808)) (node (node (lf 105014032031887) (lf 82468338483222) (lf 105014032031887) (lf 105014032031887)) (lf 1728595) (lf 3195187) (lf 115454224113684)) (node (node (lf 3288719401) (lf 1107970178647932954) (lf 3288719401) (lf 3288719401)) (lf 2072781) (lf 3416479) (lf 9224254817156718952456))) (node (node (node (lf 614415) (lf 78068144455694) (lf 614415) (lf 614415)) (node (lf 4094124085) (lf 1108000964973576230) (lf 4094124085) (lf 4094124085)) (lf 1684415537923153974) (lf 1135001675037114412)) (node (node (lf 118209782210711) (lf 137447141097492) (lf 118209782210711) (lf 118209782210711)) (node (lf 113263121064130) (lf 9003083072441500418116) (lf 113263121064130) (lf 113263121064130)) (lf 3547567) (lf 1117009266760155220)) (node (node (lf 774711505958748292) (lf 1071939182068842518) (lf 774711505958748292) (lf 774711505958748292)) (lf 14295916741) (lf 3211591) (lf 1098993765584617505)) (node (node (lf 168229171789875) (lf 882795691481841700) (lf 168229171789875) (lf 168229171789875)) (lf 1925283) (lf 900827137522073616) (lf 76968632680460))) (node (node (node (lf 918828892453707908) (lf 9002893891570336563214) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16980091053) (lf 1126007667169984554) (lf 16980091053) (lf 16980091053)) (lf 16712114361) (lf 954870335466537012)) (node (node (lf 2080612379) (lf 134148203823124) (lf 2080612379) (lf 2080612379)) (lf 1486237360290627659) (lf 3293463) (lf 5829855753602429288464)) (node (node (lf 11342749833) (lf 891797393312628762) (lf 11342749833) (lf 11342749833)) (lf 118211594469526) (lf 3277139) (lf 1125974681820758024)) (node (node (lf 134153036538020) (lf 7748515306650433257508) (lf 134153036538020) (lf 134153036538020)) (lf 16980517099) (lf 963877532842246168) (lf 738667307253137420)))) (node (node (node (node (lf 9463472261) (lf 882782497342373900) (lf 9463472261) (lf 9463472261)) (node (lf 3825639449) (lf 107756703268902) (lf 3825639449) (lf 3825639449)) (lf 140203773485263) (lf 981874339434151964)) (node (node (lf 79724190736521) (lf 891797393312530452) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325151) (lf 1098986069003108402) (lf 17114325151) (lf 17114325151)) (lf 1711438235534573628) (lf 963872585778118714)) (node (node (lf 10478020867438799912972) (lf 7748371183765775745046) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 15973605574) (lf 3211559) (lf 6863008537417445982238)) (node (node (lf 34637770743847) (lf 1098962979258777626) (lf 34637770743847) (lf 34637770743847)) (lf 16846119123) (lf 3277175) (lf 882780298319052808))) (node (node (node (lf 92919001391241) (lf 1125976880844455948) (lf 92919001391241) (lf 92919001391241)) (node (lf 34638576050203) (lf 1098986069003108390) (lf 34638576050203) (lf 34638576050203)) (lf 68727329169461) (lf 900827139132686376)) (node (node (lf 1237015) (lf 107756703236116) (lf 1237015) (lf 1237015)) (node (lf 5704851525) (lf 1126034055449444402) (lf 5704851525) (lf 5704851525)) (lf 140204511772862) (lf 954875282128011340)) (node (node (lf 104464276209806) (lf 1107967979624415254) (lf 104464276209806) (lf 104464276209806)) (lf 185823505596499) (lf 3326259) (lf 1125984577425514522)) (node (node (lf 11879702701) (lf 9076870025646728658970) (lf 11879702701) (lf 11879702701)) (lf 6376087639) (lf 3539325) (lf 1071931485487448072))) (node (node (node (lf 9814001136677396004876) (lf 882783596853936142) (lf 9814001136677396004876) (lf 9814001136677396004876)) (node (lf 8389107765) (lf 4966465578) (lf 8389107765) (lf 8389107765)) (lf 140204444672183) (lf 954858789453594670)) (node (node (lf 963870386419851410) (lf 115454224252948) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 40136939708425) (lf 1107994367903744070) (lf 40136939708425) (lf 40136939708425)) (lf 3326217) (lf 981902377450422358)) (node (node (lf 161631296618535) (lf 9002956946363166375958) (lf 161631296618535) (lf 161631296618535)) (lf 134154714497220) (lf 3342663) (lf 630578719588712456)) (node (node (lf 33538661834773) (lf 1071946878649974820) (lf 33538661834773) (lf 33538661834773)) (lf 565285) (lf 981874338628845584) (lf 945832893064839180))) (node (node (node (lf 43433863553039) (lf 945833992576909326) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228341791) (lf 1107994367903711274) (lf 4228341791) (lf 4228341791)) (lf 69827377979451) (lf 1116991674574110772)) (node (node (lf 50031738724379) (lf 1098993765584617492) (lf 50031738724379) (lf 50031738724379)) (lf 1495239061920055308) (lf 3424537) (lf 6715317487938654404632)) (node (node (lf 3959808043) (lf 1107970178647638042) (lf 3959808043) (lf 3959808043)) (lf 5973401673) (lf 3359063) (lf 675614715862499336)) (node (node (lf 65424633258023) (lf 8781541981979301953572) (lf 65424633258023) (lf 65424633258023)) (lf 16980467885) (lf 1134996726496591896) (lf 738667309669056524)))) (node (node (node (node (lf 13221601413) (lf 7305793435686459179020) (lf 13221601413) (lf 13221601413)) (node (lf 12416639157) (lf 130849266024486) (lf 12416639157) (lf 12416639157)) (lf 1144045712696787118) (lf 1135014318951071772)) (node (node (lf 96766755176584) (lf 1125984577425457172) (lf 96766755176584) (lf 96766755176584)) (node (lf 1564857) (lf 1098987168514752562) (lf 1564857) (lf 1564857)) (lf 2072827) (lf 1080966176089964602)) (node (node (lf 103364630364300) (lf 891795194289373206) (lf 103364630364300) (lf 103364630364300)) (lf 5436465229) (lf 3326247) (lf 6862999535715749363752)) (node (node (lf 61026049777679) (lf 7748515301152875118618) (lf 61026049777679) (lf 61026049777679)) (lf 137453652033690) (lf 3449251) (lf 1098953083654062088))) (node (node (node (lf 900812294115631236) (lf 78068681179150) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 67623924949019) (lf 1107994367903711270) (lf 67623924949019) (lf 67623924949019)) (lf 138555110105300) (lf 981877088682983464)) (node (node (lf 47832447049751) (lf 3355787284) (lf 47832447049751) (lf 47832447049751)) (node (lf 954875284611965122) (lf 9076689904751377694788) (lf 954875284611965122) (lf 954875284611965122)) (lf 1056893) (lf 1135019267223158860)) (node (node (lf 270361) (lf 1098960780235522070) (lf 270361) (lf 270361)) (lf 981901281160872082) (lf 3408193) (lf 3355754529)) (node (node (lf 11879686313) (lf 90163309232164) (lf 11879686313) (lf 11879686313)) (lf 6376054815) (lf 878285499884830736) (lf 8781596009781667708936))) (node (node (node (lf 42333143965709) (lf 1098956382188945422) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685107381) (lf 135247849472042) (lf 12685107381) (lf 12685107381)) (lf 139654554370230) (lf 981891932828155950)) (node (node (lf 84628054252200188107210772) (lf 107757106135060) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 13490512069) (lf 1098993765584617546) (lf 13490512069) (lf 13490512069)) (lf 3457297) (lf 1144031966183538774)) (node (node (lf 26940786663461) (lf 738675006250450970) (lf 26940786663461) (lf 26940786663461)) (lf 65426781003799) (lf 3244363) (lf 639585916695986184)) (node (node (lf 31339638464533) (lf 882795691481907236) (lf 31339638464533) (lf 31339638464533)) (lf 16711753897) (lf 734172511369134104) (lf 675616914885754892))) (node (node (node (lf 43433863667727) (lf 1125977980356083726) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228243487) (lf 134148203823146) (lf 4228243487) (lf 4228243487)) (lf 13946306041455445753914) (lf 954870335600754742)) (node (node (lf 102815008792731) (lf 1126034055449444372) (lf 102815008792731) (lf 102815008792731)) (lf 1679501) (lf 3375389) (lf 9297870665461944008728)) (node (node (lf 24741897609229) (lf 891797393312661530) (lf 24741897609229) (lf 24741897609229)) (lf 5973385241) (lf 3408225) (lf 7305604282303086018568)) (node (node (lf 93694038668630720082395158) (lf 945846087204814884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16174915757) (lf 783715955829489692) (lf 76970780311564)))) (node (node (node (node (lf 22541666230281) (lf 9076680866765797359628) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416622761) (lf 107756703334438) (lf 12416622761) (lf 12416622761)) (lf 1974511) (lf 927848736225869854)) (node (node (lf 115459056910483) (lf 891802890870751252) (lf 115459056910483) (lf 115459056910483)) (node (lf 1515697) (lf 130849266286642) (lf 1515697) (lf 1515697)) (lf 2072765) (lf 1144016570873266234)) (node (node (lf 86441664369572614550798350) (lf 1107967979624382486) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 7583965261) (lf 3244331) (lf 8043735281518988918842)) (node (node (lf 104465417232526) (lf 9224263834251578359834) (lf 104465417232526) (lf 104465417232526)) (lf 1794205) (lf 3244411) (lf 1098953083654127624))) (node (node (node (lf 352269) (lf 675618014397382670) (lf 352269) (lf 352269)) (node (lf 104466222637210) (lf 134148203823142) (lf 104466222637210) (lf 104466222637210)) (lf 2023543) (lf 837764099630121004)) (node (node (lf 1252047979033116695) (lf 115454224187412) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1630279) (lf 1107993268392116292) (lf 1630279) (lf 1630279)) (lf 3350935) (lf 963886881576763476)) (node (node (lf 29140078370853) (lf 9002893895968383074326) (lf 29140078370853) (lf 29140078370853)) (lf 46734814781461) (lf 3547567) (lf 134148203626529)) (node (node (lf 16174686377) (lf 1098968476816818212) (lf 16174686377) (lf 16174686377)) (lf 729169) (lf 878297594512916496) (lf 639588117866725388))) (node (node (node (lf 112711552868493) (lf 1098956382189010958) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058221) (lf 945863679390810154) (lf 12685058221) (lf 12685058221)) (lf 13872528070710125068344) (lf 837768497676632116)) (node (node (lf 10268885128) (lf 1098987168514752532) (lf 10268885128) (lf 10268885128)) (node (lf 110514207752328) (lf 1126030756914511946) (lf 110514207752328) (lf 110514207752328)) (lf 3293461) (lf 1144034163059310682)) (node (node (lf 31338833174537) (lf 9224110711864247484442) (lf 31338833174537) (lf 31338833174537)) (lf 118211661586583) (lf 3539279) (lf 74769609424904)) (node (node (lf 134702859460773) (lf 1098968476816916516) (lf 134702859460773) (lf 134702859460773)) (lf 16644636840) (lf 878304192119652376) (lf 693631313395269644))) (node (node (node (lf 113261375783055) (lf 82468338319380) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819325103) (lf 1108000964973576234) (lf 12819325103) (lf 12819325103)) (lf 140204713140411) (lf 1135007172595253302)) (node (node (lf 981886983952629915) (lf 693636809342795798) (lf 981886983952629915) (lf 981886983952629915)) (lf 52232104534087) (lf 3490077) (lf 7822230218754297856024)) (node (node (lf 103915460010125) (lf 1098962979258712090) (lf 103915460010125) (lf 103915460010125)) (lf 1794139) (lf 3539297) (lf 9224065665972369047560)) (node (node (lf 104465954168982) (lf 1125990074983989284) (lf 104465954168982) (lf 104465954168982)) (lf 138554170245292) (lf 878304192388087836) (lf 882782497342308364))))) (node (node (node (node (node (lf 1335443) (lf 1098955282677317644) (lf 1335443) (lf 1335443)) (node (lf 3825655849) (lf 9224443983734231646244) (lf 3825655849) (lf 3825655849)) (lf 140203907735759) (lf 954852741669879836)) (node (node (lf 82209907429036952849072140) (lf 84665214124052) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 17114325175) (lf 107757106135090) (lf 17114325175) (lf 17114325175)) (lf 2072701) (lf 927843788759089210)) (node (node (lf 85835946946058649289785356) (lf 7231862349700968775702) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 61028197523471) (lf 3522847) (lf 7822257240352062128152)) (node (node (lf 1433647) (lf 84667361804314) (lf 1433647) (lf 1433647)) (lf 67626072694811) (lf 3506545) (lf 74771757056008))) (node (node (node (lf 1188989885655154697) (lf 1071933684510703628) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 16711622809) (lf 107757106135078) (lf 16711622809) (lf 16711622809)) (lf 68727597867061) (lf 878297596123529256)) (node (node (lf 1243039678521868309) (lf 1107975676205760532) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1613893) (lf 1126015363751493682) (lf 1613893) (lf 1613893)) (lf 140204578889919) (lf 1117002669690388552)) (node (node (lf 105014031999119) (lf 945838390623158294) (lf 105014031999119) (lf 105014031999119)) (lf 50033618231379) (lf 3227955) (lf 134148203487252)) (node (node (lf 3288719377) (lf 1125984577425850394) (lf 3288719377) (lf 3288719377)) (lf 1679517) (lf 3441021) (lf 891787497976676360))) (node (node (node (lf 352283) (lf 882783596853903374) (lf 352283) (lf 352283)) (node (lf 4094124061) (lf 1126015363751493670) (lf 4094124061) (lf 4094124061)) (lf 1684412239320891446) (lf 810743601377476654)) (node (node (lf 819742003801809042) (lf 107756703334420) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 117661167575234) (lf 945864778902487110) (lf 117661167575234) (lf 117661167575234)) (lf 3178761) (lf 1135023665269669972)) (node (node (lf 810740302977712260) (lf 1098960780235718678) (lf 810740302977712260) (lf 810740302977712260)) (lf 16443416787) (lf 3227975) (lf 5239505895649074839560)) (node (node (lf 168229171806259) (lf 891802890870800420) (lf 168229171806259) (lf 168229171806259)) (lf 15705063586) (lf 954852740864573456) (lf 76969169551372))) (node (node (node (lf 1171471) (lf 9076680867865308987406) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 108856617779242) (lf 1564735) (lf 1564735)) (lf 136905708437688) (lf 963877534721294388)) (node (node (lf 32437673631771) (lf 135247849668628) (lf 32437673631771) (lf 32437673631771)) (lf 1679437) (lf 3326231) (lf 6420151563962208682000)) (node (node (lf 828759099802157192) (lf 84667361706010) (lf 828759099802157192) (lf 828759099802157192)) (lf 135254360342678) (lf 3293523) (lf 5682272789415183171592)) (node (node (lf 1499191) (lf 9002893903664964468772) (lf 1499191) (lf 1499191)) (lf 16175161549) (lf 981874339165716504) (lf 738667307521572876)))) (node (node (node (node (lf 11074084997) (lf 76970780409868) (lf 11074084997) (lf 11074084997)) (node (lf 8120639541) (lf 108856349114406) (lf 8120639541) (lf 8120639541)) (lf 1144046262788374734) (lf 1080953531236483100)) (node (node (lf 97316510998665) (lf 84667361607700) (lf 97316510998665) (lf 97316510998665)) (node (lf 1056817) (lf 1107993268392067122) (lf 1056817) (lf 1056817)) (lf 1711438235534524476) (lf 963877535123947578)) (node (node (lf 103914386186381) (lf 9076536757075279380502) (lf 103914386186381) (lf 103914386186381)) (lf 13893157006) (lf 3227943) (lf 7379517371482252951582)) (node (node (lf 25841409253391) (lf 1107970178647736346) (lf 25841409253391) (lf 25841409253391)) (lf 14698569883) (lf 3309943) (lf 891787497708011528))) (node (node (node (lf 110512261243017) (lf 9224470992137856385036) (lf 110512261243017) (lf 110512261243017)) (node (lf 67624193450027) (lf 108856617779238) (lf 67624193450027) (lf 67624193450027)) (lf 7852433461) (lf 918826693899681832)) (node (node (lf 30238650343447) (lf 4966367252) (lf 30238650343447) (lf 30238650343447)) (node (lf 5704884293) (lf 891820483325509700) (lf 5704884293) (lf 5704884293)) (lf 140204511707326) (lf 963882483530252364)) (node (node (lf 104464276177038) (lf 1125982378402332694) (lf 104464276177038) (lf 104464276177038)) (lf 981902380739748034) (lf 3391797) (lf 1125984577896005658)) (node (node (lf 11879702697) (lf 9224470999834437779482) (lf 11879702697) (lf 11879702697)) (lf 6376087631) (lf 3359103) (lf 1098953083654324232))) (node (node (node (lf 1155085) (lf 891790796242894862) (lf 1155085) (lf 1155085)) (node (lf 4094009373) (lf 115454224252970) (lf 4094009373) (lf 4094009373)) (lf 139654621749462) (lf 954870335063883822)) (node (node (lf 1253401) (lf 130849266090004) (lf 1253401) (lf 1253401)) (node (lf 44535120453641) (lf 1126008766681661510) (lf 44535120453641) (lf 44535120453641)) (lf 3391755) (lf 1080981571400237142)) (node (node (lf 161631833489447) (lf 738675004102967322) (lf 161631833489447) (lf 161631833489447)) (lf 1761367) (lf 3375433) (lf 8781280757807751200776)) (node (node (lf 29140480991253) (lf 1098968476816850980) (lf 29140480991253) (lf 29140480991253)) (lf 16712081609) (lf 1116982327450206224) (lf 1125976880844013580))) (node (node (node (lf 3154370575) (lf 1071934784022331406) (lf 3154370575) (lf 3154370575)) (node (lf 4228309039) (lf 1126008766681628714) (lf 4228309039) (lf 4228309039)) (lf 68727731871803) (lf 1135006073083625524)) (node (node (lf 3959676955) (lf 1126015363751493652) (lf 3959676955) (lf 3959676955)) (lf 1679557) (lf 3473689) (lf 6420178589958019465240)) (node (node (lf 1342104577880981547) (lf 1125984577425555482) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 5973401625) (lf 3359067) (lf 693629111956094984)) (node (node (lf 65424633258007) (lf 9002902910864219226148) (lf 65424633258007) (lf 65424633258007)) (lf 15772262573) (lf 1135014318682636312) (lf 9002749775282748817420)))) (node (node (node (node (lf 13221798021) (lf 882782497745174540) (lf 13221798021) (lf 13221798021)) (node (lf 12416639145) (lf 134148203560998) (lf 12416639145) (lf 12416639145)) (lf 1657395039200722992) (lf 878294296917508126)) (node (node (lf 10403111059) (lf 90162503909396) (lf 10403111059) (lf 10403111059)) (node (lf 1564849) (lf 1107994367903711282) (lf 1564849) (lf 1564849)) (lf 2072821) (lf 1116994973108994106)) (node (node (lf 1302559) (lf 82468338450454) (lf 1302559) (lf 1302559)) (lf 5436465225) (lf 3375401) (lf 7822257252446690033710)) (node (node (lf 91277957943850287122137102) (lf 9002893898167406329882) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1794261) (lf 3506553) (lf 1107960283043020808))) (node (node (node (lf 900812294652502148) (lf 78070291791886) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 67623924883483) (lf 1126008766681628710) (lf 67623924883483) (lf 67623924883483)) (lf 138555110105268) (lf 1134999476013858856)) (node (node (lf 1252030385236410391) (lf 107756703268884) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 918844288368394372) (lf 945863679390859332) (lf 918844288368394372) (lf 918844288368394372)) (lf 1056889) (lf 1135019269370642508)) (node (node (lf 270353) (lf 7305793441184017317910) (lf 270353) (lf 270353)) (lf 981902380672499858) (lf 3473729) (lf 8657453094)) (node (node (lf 11879686289) (lf 90164919844900) (lf 11879686289) (lf 11879686289)) (lf 8523604047) (lf 878287698908119056) (lf 9076897037348888281096))) (node (node (node (lf 42334217805837) (lf 1125977980355821582) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685107373) (lf 137447141163050) (lf 12685107373) (lf 12685107373)) (lf 2039929) (lf 1080971124630487086)) (node (node (lf 84628054252200188107210760) (lf 1098986069003108372) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 110514274869385) (lf 1108000964973576266) (lf 110514274869385) (lf 110514274869385)) (lf 3490065) (lf 1117012565295038554)) (node (node (lf 31338833174565) (lf 7748371185964799000602) (lf 31338833174565) (lf 31338833174565)) (lf 65426780905495) (lf 3391821) (lf 639585917232857096)) (node (node (lf 64324987297813) (lf 891802890870865956) (lf 64324987297813) (lf 64324987297813)) (lf 16644964552) (lf 810737553325326360) (lf 9076473701182937939980))) (node (node (node (lf 113810124972175) (lf 82466190835732) (lf 113810124972175) (lf 113810124972175)) (node (lf 8523341871) (lf 135247849668650) (lf 8523341871) (lf 8523341871)) (lf 1702428837122097210) (lf 963877534855512118)) (node (node (lf 120409073901723) (lf 6051225692985136201750) (lf 120409073901723) (lf 120409073901723)) (lf 1695823) (lf 3391773) (lf 9371657641756916432920)) (node (node (lf 97318390243469) (lf 84667361738778) (lf 97318390243469) (lf 97318390243469)) (lf 8120901705) (lf 3473761) (lf 693629114372014088)) (node (node (lf 93696104730989123407757334) (lf 1071946878650236964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 138554573144268) (lf 878297595318222876) (lf 1098955282677284876)))) (node (node (node (node (lf 40133852274697) (lf 9224254819355742208012) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416622745) (lf 108856349179942) (lf 12416622745) (lf 12416622745)) (lf 16175194289) (lf 963877533244899358)) (node (node (lf 29139004497941) (lf 90164919828500) (lf 29139004497941) (lf 29139004497941)) (node (lf 104466222612656) (lf 134148203823154) (lf 104466222612656) (lf 104466222612656)) (lf 2089087) (lf 918844286085726280)) (node (node (lf 86441664369572614550765582) (lf 82466727870486) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 5436448785) (lf 3359023) (lf 74771757015048)) (node (node (lf 130854635831471) (lf 945840589646675994) (lf 130854635831471) (lf 130854635831471)) (lf 1745101) (lf 3342715) (lf 882780298721918984))) (node (node (node (lf 614413) (lf 693632412906897422) (lf 614413) (lf 614413)) (node (lf 137451705696443) (lf 135247849668646) (lf 137451705696443) (lf 137451705696443)) (lf 69827109511223) (lf 954857689941966892)) (node (node (lf 118207768879251) (lf 130849266024468) (lf 118207768879251) (lf 118207768879251)) (node (lf 179225630408775) (lf 1126007667170033732) (lf 179225630408775) (lf 179225630408775)) (lf 3449251) (lf 981901277938794580)) (node (node (lf 3557105701) (lf 9076680872263355498518) (lf 3557105701) (lf 3557105701)) (lf 64327135158293) (lf 3178821) (lf 137447141163041)) (node (node (lf 16174686353) (lf 1107975676205776932) (lf 16174686353) (lf 16174686353)) (lf 1056857) (lf 810737552788455440) (lf 9076437672385918910476))) (node (node (node (lf 774704907479523460) (lf 882783597256802318) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12685058205) (lf 1071964470836232234) (lf 12685058205) (lf 12685058205)) (lf 16712130805) (lf 900818892459933748)) (node (node (lf 12349284502) (lf 1126008766681628692) (lf 12349284502) (lf 12349284502)) (node (lf 50033081294923) (lf 1126034055449444426) (lf 50033081294923) (lf 50033081294923)) (lf 3326229) (lf 1135043456478969976)) (node (node (lf 10920724719606218129416) (lf 84665214222362) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 135804116164759) (lf 3162451) (lf 74770146295816)) (node (node (lf 103366442524836) (lf 1107975676205875236) (lf 103366442524836) (lf 103366442524836)) (lf 1958123) (lf 900809545872900120) (lf 8781343810401557757964))) (node (node (node (lf 113261375897743) (lf 945838390622994452) (lf 113261375897743) (lf 113261375897743)) (node (lf 12819325087) (lf 1126015363751493674) (lf 12819325087) (lf 12819325087)) (lf 1144052860663447770) (lf 1135014320695902262)) (node (node (lf 981886983818403986) (lf 693636810953408534) (lf 981886983818403986) (lf 981886983818403986)) (lf 61028197556295) (lf 3359007) (lf 7379517368183718068248)) (node (node (lf 12684992677) (lf 1107970178647670810) (lf 12684992677) (lf 12684992677)) (lf 67626341195859) (lf 3244399) (lf 738665108498317320)) (node (node (lf 135252682408119) (lf 8781596025174830497828) (lf 135252682408119) (lf 135252682408119)) (lf 138554572898476) (lf 900809546141335580) (lf 891789696731267084))))))
set_option maxRecDepth 524288 in
private def p19544 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7c1e34bd985ce0ad25ebc5990a6d016607c805900f11336266854c8afb0f842be4bd5802e0ada5e9c02f044603825e8c39301360cd25e7c1b101292f3622b8446979703840634bc98b3214d25e3c33906650f8e1f183c6978b0a942be4bc38726026c19b4bc183de071a5b2c17116c92efe12a823c96730a9459c4bbd84ba06b414f4bbb83da070a5dcc33b11652ede0e481468a231604288475790b20b343ab4bb5897e11725d9c35503e602f25d8c35105812ebe009816505b22df25d6c16303b6051a5d5c16505b20f6a5d4c34f058d2e9e1a48b94974b00340054b8785b62e1a5d1c481050e12c25d0c335065e00041a7820396ee2cda100c203052a08025cfc23116092e7616a82b697370d245994551813e036229cc2d30aa214e23a7c01500221d3a5cacb9506692e6600a82b6972f0d241998b9580022cca5c9cae915c92e4624f8448971f0f8c5924b8d822203ea5c5c1b1033d2e2616a82c4970f004459b4b8583e605425c1ca0501791416282829097030b541634b7f86722cda5bec08d00692d960a9814496c70adc59982cb06722d461608b218a8a0ca237dc339065116c60908078847708e411d40a38386028c194423b84760a7a178c2f11665169617b82c88b47124c241459b802e2cca2bdc2a3027215ea2c2c017029115f609c83c689c3070c27080ba8af7004c2ca4443893e110a083c133020d15de09985a28aeb04cc5a8406b80d61bea2b9c133164114f61ba8b648a6712d45b144d5896e135222ec4b708b9116625b8458821704cc085410982660422086c1330219020e09b8082810b04dc042445b896e116a045c1370115021e09b8086882f12e420b441b8972106a06cc13501b1035609a80d481af04d406b448b896a122a247c4b5091d122625a8488891b12d424645218a7a1482282c57b0a0914b6299852c89cf14cc27344df8a66137a266c533099913962b984e489bb15cc26e44cb8ae6132a2acc5850ab101362d2804c8ae316942b845578b4a155a2b7c5b10add13262cd84c8878315f41e045398aee0f0229bc57507810a4629c8290899f14dc148404d899e0132579c2a115e5046e098811a823b04c408e4089826e022208fc131023d0ae600b82b896af09345ab4b55826e2d5215dc2a105750ade15082b686670a941994331854a0cc2197c2a5065d0ad615082b4858f0a8c16342c585460b1219ac2a506690cde1528336828b04e40a241438272050a0a4c13902912cf61508b3c8a770a4429e853a96f7048403d4b7986160b220d1c08d00c506860d082970345147e2d8851e96ef0b2c1604b75830e2da25b9c38706552dc60f3834f162916361ab82c28b0316042c6458b963205422bfc58b0afd2dbe23c8b1d06592db604b812101992dae04b81210201100e250840296d3048403f4b15962a05425b3c34f05852d9609980a10422036228dc51b02dd106625c841896c7094c2464b61851a2cb42574b3d80222cf25afc3cf07a200d25aec2a906360bb25adc133048e03b40844b59826e015408640538266093c029810c96af12d4216848e919307440eb88c88b0f14540a744d78b0e15ec26b4b5583560c8c04345a38b462d3c2474b538546004416b82b696a3094c2478109169f16ac27ec57b09f9141e15183c6898b13142834b4d841e04cc1bd809f01a913be27785198b0a14622cac097001513b62ca84ec96970f7c20745318b6214c22bcc57902152d262cb84f18af613c22d1c2530219135621385a28983130426a44ff8b6213fa5a3c5250b13166c2c44b4583922d0e1948b4195ee070a59fc5110a52070a0a3c139028d2cf616d82b689b3131426c44f789ee169427545838982160a2a8c5850aa12c4e009800a8b47093424745998b4a168a2a0c5730a8113ce26284f2805300a428584c78b32131a28ac51516260b0259dc35d05912ce604d800a8ddf0e0c19542c985460b22036c2a506c901ae036806b0ddd0aee1cb839905751bee37980690df514d629a8290966f0a8415c4b358272059a599c2a105752bd6151800a8b2708cc0e344e195ea138225fc4bf0b2515e61e084f70b4a15d2083cb2b020d15ae2d2856a8987130c2bc83c08b5f16c42d74a058b361382297ca05070a27f20ecc1d9052214bc2d28534966308d45244b2f87c20ff2596c3e1078d2cae27e8291098614e2594c27b04792c9e1968b07960e1382592c2a1078d1436583850c96130d4c58482c09643094c59044a389660edc2514b238966128a590c4b50522043429a8b1f8b4a13da58ec5630b3b162c2ce456d8b6215b22adc5b10ab52c6e28884e38b02138a58ccb0f057d152e2b9854a962f142428544bd897a145258ac51505862c4e25e854c897712ec0a84b1186ba0332577c1ed15de2c12587c54b0ae6144a586c54505852c2e1618b09865a15162a28b078b3615822aac58b0aa92c160f681c6960714fc2af44db8b32136a580c1ed06a22be257fc1c515ee0caa2b3c5730acd15962c0856495fb0b541eb4afb82a6053a57cc32d038e2bde2b385730a552bd62cd852495e700540054af1829e12ee28684bb0a4a071a577c15115db2b9c2924aeb8386149425d850d029d14262cc85088a531604294407d811a01f22a9cae90aa514fe2cc853e95d3166c2a2451d8b16147228dc51b15cf166c2864ae585fe0b0a571c19102a1) (ReplayFast.packedGroup 6 0x3f60048007078e03f404b836119ee0f8468083df181a117c02483c915a934066458cfb809625e267bc009000e0f1c07e83e106c2025c153839519ee0f7c0f28c0d19f60cf40248cff046a0e1c38e845f069933fe0238a7899f7012422f83c911c933de1ef8c0d19ee117c1e4897c99ef012c5b78ce78792268a5b7c45f18192d864d3804b13011c5e025888681fb03f44a1804b124d03f66758ce519ce33dc67d80fd192a012c48140fd813a0cf4004800717b633fc4a28cd3032208cc25d83c903ce251c22f845308a20d3c24f8b61095e2dbc145828106fa1c5c1d180fc99ff0cf40008383185e157c26d804b007e1f440c08c1d039202ac08182f500c933f61e4892a99f7321c67cc04b192533de4a5804b125d339e6728cef19ea339c0248a3899cf0d846738009000e2f6c22f8453089e07ec2574cf599de025c679c96719e3012c4af4cef99da245a48dc3c9123533b6025891099d7038c04e4ce9870a2902673cce7067a01245208a3d03a63162673c049115d3396004800716591436286814e99c714b45dd496d83de25b2670c1eb03de291266fc45f198e33761d0843699b7012c64b4cd9917a026c4434cd791c60c2c41b4bb78ac215a4573852d029e2edc5dd495b92b6025c4874cd58b0230fa669c925012e25da668c945012e2682667c1c918b133361aa885d1781211602580451089332e4a78097120533264bd80971251331e22f8438998b053c5db81c29987117c2274cc182ca0b6465e8c6c98c707b461f4baf94e20f8c021803d15b221b4412823316f22ebc0e3834f0f5614940688c62997f0b6401a4cbd989e0f7265dc147180e078265cc23312dd32de0f9814e996b11fc659c281096132c64bc8097124d214e025804510a525b648081eb12d932be118823513a527be0e989ee995b0d0445e4cab8092011c5264ca98092011c53a4ca785ea01823eec03d0fb9329601e880e994702340304ca18ace163a64fc23514dd32760c884ba993707bc61f4c999266025c4c34c97923e025c4b84b7d8002203c3cd8b7d10b523de64b809b013223da64bc957012e2432483c907012e254a64ac90b012e2552649c877012e221a648cad301362682647cb83038d32364fa809b12a9147e28f81969917322c04d809911fd322e4cf809712853226470809b111d321e447809710f92d9e17b8b668adf15bc2464c8598e615146074c8389b6148a63fc33d18fd32060e881cf118115be2d0856f071531fe19d88c098fb08540ef4c7b94ca26641188a9097072e0c2924c79811a017a63bc0cf0151313616682be95f3158457c8a0501de02f22cfc52d0b3d00d6046800117ce313401a40df81be00c263ac35305852c361a98b0d181d31ce1a982c098e3017c1d3806298df0d741634c6d80020b6401b4c6b8536097c12e80938126017a42ecaf7065120e613d829e906b0b3416046fd81ba1bf20c1c8351072073c42e417b830605ec14f4c69893e114241ac1d103ae20d2633c4a508a130362278c0d08a5319616c82c698c7281405d42e385c60caa630c361058d317e2a282be98bb08d41c38af898b7074462cc235070e2bfa622c13718890dbe103836e8aef094c2bb4c17842e305a62bc00d0b292fe61068bf897ef09445fb4be7801a2f9a2bac4b50ae90ede1d983b682ff0dec0bf4c5587be2d925f5c3df17d5031614280c498a70a342564c51851a04ba627c22701bd313611180de989710741ec4c4980022cda2b5c357058113ae0d6819c89d3004c0c0814489b30a0c0ce436f84ee0dbc0598441029607de06b81f70a6213a21a1c0d9068615ac275401f803e0c8426c83c085db0f341764c4797b612ba622c1a9003a0844621c4cf0a32057a620c3df083a104261fc4a1089130f60b281449877117c1eb4bdd88be0f62590cb21058513ce1a88bdc89b313cc26c80d9020a022a61cc3990b45229661c88a5067a279a61cc33b067e226a61bc4ad07c612c2062c0c5025530d60db8094986709740ef4c3187c2168a178c01505e130be19e832a85730a8415c4b1d86562c7423b4c2d85aa0f6a615c34f161530a61aa8af8984f0b2c0a983dc984b073c0e24c2388be10da13cc3bb04f20472245c2530915308622f83dc983f0bdc03d4c1d802606040a44be3859a2f8a60dc12116d6025c60cc39d01f1305e10a8146982b06bc0d983d8883306ac191841898270a8c203830c876f0ee41db861f051a1b52608c2a505460d8a08fc06904ea047a109c2a3061d05fe109845a82fb05fc0bc829e82ef05dc0be829e981f0d4c1944c0d850e12ba0a1c21f0285302e0d983f89813052410e8144980f051412e8146980b0e0c1964c0384b2017a015c0d10055300614280c5025d137e26f856897ff0d4c5854bfd817a0b0c273c4e70a992fee04c835f06652fe604f836f01a92fde02b8bf582162d3c2464bf3844e03825f8c1bf01292fbe1b082c897db13dc06a4b9985e62e625f5c41d16ca0a2c2074b65883a104a1fdc399073e0cd2121c3df05ea10741fd4241846608dc44441e584820a4c12141e383ca0a640f1416f96ca05ba384c309023a13142ae46ed8e1202c43764be981360e4c07d4be7811a00ca5aac10b16aa130427d4be5802e05125f1c35703e6161a0d1c00d03452f8608b818700fd2f7e129857980aa15e25eec1ed16292ede0a98bb697b7)) (q (ReplayFast.packedGroup 6 0x2bec6498c5b07be22fc45d8bff87060bfc5ff4c8b83d6331262dc009000e0f1a5cfc54b0ace31cc1568c0e963b2c7405f804b11b52c7605f88b895f7011c57d804914f12bee6558047079a2bec455833d18b2072401d87f1183a26ca580c599091d2bee02383cd15f60e1c11a8b01173e316c19e8c59163a0724243803b1846274460e880898b7012445d4b9f808e2e7c1e489cf11820cf462c803b1a292e7e67b8c5b11812bee05f8b9f15f531b622f8434985307bc6144b9f817e00ec19e83cd008e292c4e38ccf0ffd2bee02388b8914f059427448a380922b3205fc325017d16961aa88a28a170f8455140bf81fa229c52688a71a26169407e83cd11960cf401e8a9d13b2203c51080bf09d230740c8879b02a60724068850b0299229e07e804b0b4a002445a833d079a270c05f857d0f16295c0688383185e157c26d80a9007e072460e87fa914707cc41f486d870630ba2d2c0fd0b4a293402380fd1932169607e804919b511e62cf847884f3169420140fd84f221b468888a301fa09e443688a719c214144bfc80312b700fc538486d90da228c13c88a7015a0274071804b1922342c6728ad890db229c056827901fa012c021886d06ce2de2453c279114e344445180fd04f2229c53e81ed1962339453f8235160a1494573803b029e343440148a7808e09e40258c8a914709e438eca13009628e2282cc1d09d2137e0e4815315d509e6451833d0e3a137c07e88a7015a027407181cd079a256a0e6c1eb06aa0ca42b08569140a2b9c2c4852d176602ec5c2814f08922eec5e0813104da034c03781a5096609e40e6850492b731b44e848a7879a256c4bf8049114e14ac5cf8b05046a2bea453c33d0ace2dcc453495b93a2011c4ad4ca186aa3282258c28d096132862728567176603c41964afb8012001c59689d2937f07bc1aa8c5c8e3b137c07e8afb114630dc19e83cd137e0d54194856919ca14b438e89c0992b210402289c8991b012c4fc4c6d809627ea61bc3cd1365229e67289fc91472bec26f80fd079a229c44c81ef06aa344c4518ce5115208cc61f8b4717812bee26f8afa97d7012c64a4afb95f60f345dbc047175f01244e44afb879a25fe64a804b199524b623f8483050208f2473c491196a30c2461c4910875138657d814689bf137c07e800109c207ac461833d11ce24b405f87b114ee034401e897f105524b600084df09c2230c19e88e703d603f4025892d01a200fc404897f99d63072473c35512fe0ca2461c4df09c203f446188e7001222ec2be88e90466342c0218aef11c6335c569c18718a9230e27084df01fa002400088c306aa25fc196804b070615f4462497f83d62eda461c04b118520fe1c18c3f19420cb2270c4df01fa00242708a3f06aa2844457833d065215a42be852d14821c761198bc08e17034405d44e19a0a0cf407e84df09c207bc1aa83290ad214b40e181c9183a1be6025803f0fe113860258a1889bf1be4270833d01fa002438584df008e29dc2be8a79046a2dcc57b8b0489bf0024669871d012e26940f6857d134e010c64e883f09be268238ec009129207b42be894b008608cc64e883d15de25140c3830b18a91c2e19e813b0012245c508850d012e08c42be8a41072a079468783870e3a04141d1870a8df3012437c492d817e1e5a3d6c3d307fd1be627080fd00121be43d6892d012e012c2be8981007e0e0c3ec8c2f183a15a40e48ce2925b07b4004804b0afa24bc1c1803f185e1f442b084e915ce2bea3d6c6fd012e1c1e025897e8dfb012c49646f999da025c678450d92ce025c48b44e189c2321c02388ba89c3012467c44df8012001c1ef841d09bd02fe6608c6502ca02fc63644df86162fac61b840e81fb03f4056809d01c6137c270850d079a3232286c4e109be012c68844e189be03f466c8009000e13846728ad914e228e40f58d0b175e2b4a270c4df19ca012c5098d131a0603f40f58cd9015a330422f8cdf0f263034068834f0392138226fc0fd19ca143426f83cd13fa26dc68989f71a16272226fc3cd01fa02b4672850d1a26012c022803f09be21043f38cbf0efd137e66c833d01fa0a9c06884df069a078c37c81d3139d1be6056801b01a21bf2286cce501fa02b466c86f90a1a344c66087870f661eb468587908a1b02b4025803f19821e140f587990e960e0c28684e88df3339466c833d01fa02b4153801b01a2345c68984df01ba0d3468d8001007a34740c08c1d18121be40f0816b04aa1c1a68ec8270fea342c4164d1b879229d268cc03d0f79090e0c082429a2f03f466c80d1009600fc68984df067a345405484dd0a56070c1e481eb142d34560e481d3183a201a26fccd9067a117c66f8c0d03920d3c05484df0651344e004800717b533ae0e48cea8a1702a426d850a8a1b30bc0a9850c99d7070c64180a899b303f40568ceb19b134461e689ca9a070f2453d4cd99a063364681804b1911343e4db8a410fea333e6678c1c9a07001c00483c7079a340a685c1eb19391bee1a786fa9a07340c685889f00962262685c46901fa0f7c68381eb1a1632741e488bb070607ac460845f181a0d3c1968561007e2b9c3e2814f1a1b054c2744d0b91c6342602588be9a0f22bc682c04b115532761198c9c9a070f84680c8e90096231207ec3cd01f9316e19d8c5a99ef073c56ac33d18b1) (ReplayFast.packedGroup 6 0x1b5c0bf843d087e12b436e452f827214bc4ccc3cd1331176e00380030bce17b4129848f0b5613f408580e301da08f42ed4cbd8272078a1c5c38b0d7632d603b840706210e2e1d78315071532c6234846f047e17ea656c40b033d32860038139173e078a64cc1390696078a64bc3c50742324e1cf83fc83570f344ca408983560222647c29b053a07825ffc0c917fe0332643c1210191096607d8259047d31f61ae83329637012c01e87f48f3b054458d80bc814714942b080a28ebf31f43ce81d70ebd31f60e881cf0ec50cce1998397066d31a624b843a98bb0d245934c5b854a2cb262cc3c914b530d64e589ab879a2972277c9ab046626220afc2cd1909007610380b3003a0354277815e80bb017461a4c3d802e05145ea83f507b51eb61d087ac985304845b680c917ff086407042d785ae31ba159c00105652fae0078c3c803f0de400f4bb985960ae228ac51502a10ace1598334976b0d3c5bb4bb382b20532202c2d518c10f5e228840507ad139e16d8b988377139c1604095837602523a2c237046625423a1c29303bd15c614280cb02510e2e16f85370ae20e2a2edc5db0bba002a3a0c26303091c965da85a68e471c8c3a0872506821d12391cbb30e460cfc3a14bb386760cf43934bab84be077a5bfcb7f181d2e7e1a3833484eb09d408e4839842a20e2561c1910299291e1cb8c3094870a8c09c8b9f078d26564ca899993320e141c38abe93332b0c1c48ab6932b26644ca83831325255e297895d12ae0e0c4aa452f8a5e0e241c389f49453005c0a349699452291c4b48389147128a651483870706259a514cce912dd16ce2d98a29145a0cfc45645b38b662ee445845b386820cf45214521825601e20dfc5210b6502460df80908ad7070c2928ae90ad52e7e0078bab02ca0fa40a24b9181a202a25bec10301f12dce20e83a107ed2d8612a8c7c8437085410d8436968f079411f827f01f52cbe12a81de964f2ccc1cc8334963b08d450d4a5f80060bbc5994a37966e0e7c15b419594be065450649bf867632b202cc00100b115de1cc859a83b312d42bb401f826e007a0aec1bd043a059a0adc15d02b60762451c3cd138d137e0a484df0289217612b823c8b3f124423f40f382722c4a077c0ef01e6142e0248477808e28420c4c475100103be1e681890a160a8c2cf885d01de11dc1188c29199a0e1419e88ae8b3f0f34024859f0272228c51f89bf1481228e1e680bf01de2cba2cfc9fb01de26da285c1890a0a0f24451835503de03bc62e8a3709222c7428541898a0a0f342cf82a3031201242be8047139106260c4804919fd167e024859e8a0b0f24654447583d614120c4c38708e903ce1a981eb031203cc0788c8e81df0d54650852b178203bc0798b26965f0a8c01d804910562c4c4fd4b1d8672034a42ec04710b903be0778bb288ef15f44d9447588ea0ce411a847695f7059400781468b3f011c533447588be08d41c38b7318b2158c2b481c90b3a14b461181c7090e079c634847488ef331c63681c9090e07142cf847695f312445974a33883a0f5a4f6c04914992706024890a917f0f2c529485d809229da3c4c04914cd1d4e1568bb08a8b15242a6852909c312f45dd84e1160914762a282c08a37012c45a45198096292a285ca3514660d540f78ccd07c2124419482290ac212042c48b90817f339405f418986a62be419640d3887610d40e4845703862d1c22340bf95f6034c05f8189012e2d820c4c92f00960622155c3510a360ca42b0856915ce14b42708bba8313252c04b89a6817f034c05f81891532234c19e8c5b161a142c02582ff0a3106261558753067a321416682cb031202b40698001079a14723a9c0d31a0114764e0878902ca32f401b42ab81a602fc1e689f314de28dc0f58505007a208a069cafb01a60aac64b804b19310aae0698afb0002316c1558233079a2fac02583df19a214340b7c19102dd0aae28e8c5b01a622fc57d8cd3070630bc2b0856315d215543a982ff05551d4e1ef8cc885570afc15582e489c307240e084e08a3b034c57d80bf0a2f1d4c28b451b86a22174582416f8a3607240e285250a4e2b9c28e816f0299146e0a3814902a605c428d814c8ea7012c4a080971335145e4ba80971245034e45f833d01a6145c3a98043007a012c64282cb059a0f344ec8b7d119f05943cd4753917e0cf428b8c0f0ac22ba41a980d30ea62b94526475381a6316c28cc3df14a1145e06980bf149602fc0e6c04b1525034e62d88bf067a034c60785690a5a06241e681cd046600f402581c5039226dc60e87f4839b0cf4607856115d20d4c5088ae507be28520c4c33d181e15a4296856115ce28145748353000207ac1608151029e02ec0e180bd161a0b2c166818700e6054c06781c9039e045c17b8037028e01fc3a940d381a6062405f804b145d062605f8a0e81a70f3445f833d15f602fc0048007000207340f588cf0466342c0e384bb0a4a14ac2938189031a281457384dd0ace167405b814f185e32440a9837f13da051c0e480a90156034c068815f0a2e14642d784cf1646094c23949ed97b627b2467c1eb017e271c282813594ce00fc3ff40b7826204d405b48bf95f622fc467804b190d233e58e8009000e2e7c5ed88cf17fe232a5cfcb1d173e14ac45f8233038e07ac6834c91896612d423948bf963a))) (q (q (ReplayFast.packedGroup 6 0x7a433786130d321b6c12580ed020e1cbc119872a83d3001c07f80e9096a15cc2fc85fb0c1a0934237848d0b5a14ec39f82310e5905ee1e5810501d205ec0f486290be2029431841e981d205540ab81e9049e19bc05286c6849f04cc07484b504a6123c2d485ad0b0614ec133818d05220f14127819f04a2302a148c647014a1932128c1ad033d093e200841d082e19ac05286c283d305640ab815501d2001c21d83c50bf2184c303813d049a073c3af84b516ae17cc39e85ad170e14ec5468267031a0cf42fa8aa5035a067c1fd841d07ed05ee07480030876041409c872711a21ca4075815502ae05643b1817b0bf2184c303813d03962d5c2f985ad0a76099c0c6822b0bea17ec27581ad04ae061417a8ca282f703a421d815902ae055439488d10e4e04e4127866f0d8e04f40e5864504a2042427c84fd09da0a4429e826703d2063411585ed0cfa196434c8219035a095c0bd818484a3038c118869904ae08f4594827d0cfa052c32c424f808e15d211cc2d918c103ae09c86370be203ac0ec80e30462013c0ba862b0c4a095c11e82970309041607481050c5218dc2f882390c620294216824e847303a408286290c6e09342f8839f072e18bc31a83cb091e16ac27e8239039e2894510834b068e287451182e9070a042a11cc1050796011c07541d584ae03fa082c3cb020905fe07486610cde094c234823917ee14cc31d85ab040a13f4027810a820b05fc08281d5073e0e5c12881cf144a0d2c134c3cd143909460748007078a19bc2fc866904a6123c2d584fd0216013c0ba863b040a095c241865d01fe11bc4b741d581d2001c21d896b144a073c33181d507f60bbc2d941d581d210ec0018b3307560e3c2d9410582fe03a407181d5039e08c42fc865d020a0794128843b0cc61fdc17a82f107560e342d9425183ca0f141cf839708fe0a0411e81f584ae0ff20eac0e900060f1439b8a250e6a10ec21b8347073e0e5c5118a2107fa0fdc1c281b90c1a1b6c334824b020a075404f848f0fe6179c2d085ad00c2313c5f982270a6202b4046817b04ce14ec0fa81a50cf21364329424f887622ca0bfc3cb01d222cc21d834b079a22b208dc257040903a61e2813902fe10fc65e84350442325c59780e881d718dc2ba85f081d3325c1cc85db01d203ac08d824f08de18341288235046e041445a4251992e0e640bf80eb0236093c23786bf0bb618340748007194203fc31e83fb197a108c09c84ef05de15d419e897302ea254a127c11b0bb6325c1cc863d194203a400380ff07f61a442fd824f0272255c0ba848a849f1a441c48387020a238208dc5db192e0e6431e8ca101d2001c07f83fb0272046c128863d000e176c64b8399194203fc074811b0272093c4e982ef079a2992128c6910bf60414462817512ad093e09c81750462278208dc139023503ae07480070bb6325c1cc8ca101fe18f421f81390c261a6436d80ed01d61b84238811b930205d44ae40eb887e05fc3638c9707321b6c00385db194203fc1fd86990c2603b427783270da232f421a82210272112c3a184ac81d3001c2ed8c970732328407f863d07f610fc0bf8cbd086a03a430986c70d321b6c12780ed021613bc07584f506fe0c9c23884ff0da21b842258367095a314c05682670236188a074c5db192e0e64650817f04a203a434586bf01da11bc0754251800e176c64b8399194203fc2fd860d08de0bd440940eb800e176c64b8399194203fc17a87e281d318f41288c97073210fc0bf8cbd086a088409c80eb04d2077c14980e908de11b431086dd04da039c256810b0896113427a86cd0cf213fc1da80b5023503a609c843f02fe32f421a822101d609a40ef82930c7a09442ed8c9707323284348861b08d60ec4074869d021612b427a843d089611342b6868d0ce20c9c05a836b06b1122e4bb838312f109a60758c97073210fc0bf8cbd091611bc23682690db9122e2ed8c970732328421f817f197a1a44235869d04d331b462940eb8c7a094400385db192e0e6465080ff087e05fc65e84350442108c1348139091616ac27e810b021a02840ef829301d61a442f380e701c2188409686411027204c4054641800631e231ecc970732176c65e8423087e09a432285f30c82094c6588c99194218f4076846f02162d3c2454ca1800e3282658c43f192e05fc65e843504420f1409c8b2f965e30e264cc007193218f4650c255168d326632085f3000e08a4076846f01fe00f44c04c97887e09a45d5c3c507f9204e5d5881304621f8a5d5c23704661f6a2edc43f02fe32f421a822102722eaa2eac0ed0a5e0cec277c4ef12f114be07689af12fa08cc4c644b7934626a41c189ae887f04e424b81e2805f00bc59a438b8c7e015c3564269997a125c12e817f027210d411081de840b0f1409c820482ff0f1409c839f074205fc0278c9704ba08161fb81b9030905fe1cb8ca119320e8c1d0839f078a000c09c8cbd07fa0fdc2118433186609740dc8295040a087410f8215030a01840bf860d0c2617543088cb106f61c94244417f8846001c1e281330bb605fc35a86db0dbe12dc1bd8269047a08fc07180fb08d20e2c23f42698cfa18dc36d8133000e0f1409c85a301fe1a64297895712d2091c134810b02aa2caa0bfc423078a094c24785a70b5612fc27e810b01c608f42d1852f0cf2) (ReplayFast.packedGroup 6 0x23b2017c385005d029644981cf1319014e47281cf153d00be36d86b10b9a0934247831f0b52156402582ea805b00bc09e810501d603a41e2802d073e0e5c1fb83fd012a014c1e88436812b0f1412b811b08fe0a040bf405381d200bc09e8105078a00b41cb8669000e197424180ff079614ba016c13d020a03a4017866f01d60f1409c843b14be198c01681b5012a0614052829300a60fdc33083d107a61074336865f033e10941548647145a0644562405381d2001c1fd839900a5025607486630cde0f1402782f507ee02541e880d8805b03a40178663027a041433780eb078a0fe431d802d07a205d406cc5d70cda028421281d8814b04e40da80a4805b03a401780eb17a6197c11180e1005a16fc190801b0cc604f4082866f04a60f141fc863b07a205d40b9866d0116109458084d2814b095c0c240538cd2001c1e2865d090603fc2ea8994805f04f408280eb01d2001c1e28139005e0fdc1fc839f07320bd40da81850876095c029848301fe041a04ac2230006019403081b5005a2cd2029c007078a04e41fb83f9073e0fec1cc82f5036a061412b848301fe05ec12081570d321a2c348842d096d00be09e810501d603a400181bd012a0364111802f166a1aa401683d10ba21b7c21b837700a6073c0eb80a50d8e0e7c35a806100aa2042029c20f0ba2092c086845d0b222c7c5ac80530d6a0fd4322410d8ba2000c0e884290d8e0e7c35a806100aa1f1a06cc13d020a025407581bd0bda083404f810d166a006c1e886df06f60364278859707961172086c13d012a04142f6809f041a03a40758217044a19f436f843706f60f2c46888b303d607b45a68b4908b5025625a80eb037a04f4125810501d20f441e98437031a1a9c0d581b70b4e16a42d584ed0ab213f404a86b3073e1b141fa80a50c8605d4086409589fa092c099831b09860254175810b16ba0e0436283970dad025602780550b9e025400d802d0bd608342a841b7878a2d5c29986c508d20e7c1cb86d708de072c34b41ab827a041407583bd06e20de436285eb072e0e7c11186d70d662cd401685cf035614cc234846f0d2e2eac12b811a835701542d4855905d90636125800309aa109c0d585ab06ee0dec1b984fd0bbe1a84111839f166a1a7c01680610b8601545ac81cf102104f607580e90bf2063409e861307a20f4c30885ff06ee06ae10784d5084e1c920c6c0e90bf203ac00383c5027204f430983f707f20e7c1fd839905ea06d421d86070c1a06142168257090603fc2fd84b708de08c4556413d892a000c1d083a51666001c1cd860d066a127408d80ff035503ae0748007000603ac1cd83a1074a0cd459981050bf2181c2f886030c1a125409e820b0be6099408d80ff0bf625a41228155031a0fcc30784b9036e160c26784970e4506de18e841a831b08ac1164105820a0e6c24a818d04b6046a0c6c007092a0e6c07f800307420e94599839b000e0cd424b810702f609040ab868b0d2212dc445833b112105ee46981d111e9055e120869107120e1c4704107839e075c0528a9f155a26341c486be820b000c1d083a5166603a4003839b066a198c334810501fe197424a8995092e1752082c39b04b6125408d40eb81d20f14082817b073e0e5c07581070cde17e43148253026605540ab81b7031a072e0fa811a831b03a433784b5078a11a423f848d050216a42d685830a760634323819f0802102420b866a836f03a42fc82970536046c0bfc23d01c605fa083c0eb02f60e5c1cf83c5020a041c0aa815707fa001c00183c504ae081408d804f00c211a423f81b705020a7c11e83f701c603ec0f481cf03a2072c127810b03b213d427c86b50db6156c25f822f096210f423184590dbd08be2008409080e196411786ba849f0f141fb8613091a169c25f824e845f063c117424f883a12c421e846308b218420f4c3c507ee07a430984b5049a12342cc841d033e17d40c8818d0e7214d20f4c3c507ee04cc125810b09fa2c7c2d58533083a067c32c8191031a1cec29a4107878a18dc2f8824d020e2eac12b811b08d211fc24682810b5608f427e80e30215046e0038b46820f013c0ba811b0c4903ae0bd8397020a03a400383c5090603fc08386290c6e17c4315863501da11bc4c881cf03a203aa083c3c5073e0ff40ab8155072e03a4083813f0cde17e432e8253049e08ac00380ff078a120c11681e9096a093c306846f091a1cfc5e4424f896a04cc29a8599163e14cc11b810883d3184c36d813301da2d6c3958b2a820f0e7c1cb815502ae041c00380ff078a120c07481e90cde184c34c86db039e075c0768987132214bc1c18347131107a60ab8155000e0e5c07f839f01d212d40f4813304a6093c32e866901da11bc29989910b5a08ac29d424f896a055c0aa81cf03ae123c2d085a90b5a156c2c1853b031a08b434886830c92094427581ad0802019c20b8695195a1a1c117c3af062a0b7c184422d845a08bc4c841e9800e0e5c07f80e90bf217ec30681cf03ae11bc5518991155a0e141a38aa6820f0f1424180e904ce0a4c102804f020e07a425a824f0bf217ec306824d039e075c237873f1792123a127c4b501d204cc12985350b322c7c24785330216075c11b865c83d3001c07f80e90cde184c34c86db0496073c09980ed0e562cac0854107800e03fc1e2848301d2)) (q (ReplayFast.packedGroup 6 0x167a148c349066909ee2288265850212ba131c3750685096e1a58b3684a30d9c163424f86920ad41598b36849b0054593424198e60b2c5bf422f82b20152116c351065108ae5698150841f1334626420b8e661cc41e0420584f60a1407c41f582422f2a0f4cb6916ce2db20ecc1610289075e15283e28397012c02387dc837f00041ad833281ab082405980d4836f095441c41b5863e15e2084c4b5062a2f7a04fc09f04962fe427b810883572e1c1cf8b52834b0b541ad82c68347070c6418b90832f0a4c14d819c831b005c2c281450392054c5c8802b02ff0ce45dc410d81f6043407f417b8b1a0d5c2a48581193505d6146812a82e721dc43c823101422fb40844171964606fc0cb4157851612b20aac345172904f60ac813983da0152099cafd185a089423340898832135c044412f8502311a08dc13317ae14ca086c27f025d041e00681a304c60182044c3230111041612a827d053d03b620e8b4a81d307cc1ab80ba81b305544ee408b8242031a02dc915123a0d4448c4057805a243a02ac1cf15d5014e1e58a82805b0f3449f40078ae204b2001c3c500aa0e7c1d0800700060ff2003c05507420e5c01683c50272120c02b805b00a6001c06c8389138632bc3484007800e01541cb8b9f02e5014e0038055072e015c5cf83c50742120c029802d0272278445481d31411016e0038055072e015c5cf83a301fe014c016813912a225640e9888280070f1402a83a307420e7c1cb8053000e000c12b811b07ee0814234847f009e0184140823d01c603ec02d8cb501161814309860305be0ebc126856e8117016c02a83a1073e014c125810b09f613f42ac85ab0a661ad435d82df062a0baa02dc05507460e841cb80530db618341268bf480af0f1402a83a307420e5c0168007027203fc24181070d2204f408289c3046a253a02ac02d000e000c09c8055074a0e6c1d48b33066a016c08686bf00ae18fc1328495000e04e4076405780aa0e9409c802d00062ccc00383a907360cd402d810d0d5a181c0b8805700ca05fa02ac02d01d210ec02a8139191a022a0aac3c913a901560298139005a0554074843b00aa0bc4086817482ab022c029802d000e0cd41c7838d03ca04f434c842d0d1504f609c813c80ab03a4001815502f610ec029802d078a04e40ab83990576043436386070d5a0e2c25a824d084e04cc02a820507ee1b142e3829304ae0f445f8868b0c62006c20e820b04a2193413581a51885055e07481550876014c1d5815702eb10ac3634157805a04e40ab415581d210ec029802d000604e41d38b3302aa27544f381d311350556003839d066a000c1d38b3301d210ec016813902ea043435686bf05d205540bfc17b0fdd05561e2839d005a04e4089811102a905ee029802d02721f040e987e882eb03a421d817380a600b409c89d913f2074c44f408b81d210ec029802d0272270c4e781d31131014e0b9808b00a505ce01680e9000e000c09c83a507360e841d48b330cd20cd4331810d0926126c076c957023603fa045c02d01d2001c0018139011610ec33180ed074e0e74599833502190556496895681db03a40458663087600b4001813901da05540b982bb071a04320b9c08b01d2001c331843b005a04e40b9415581d2001c331843b005a04e40f2815502e70cd41d5815785de04320aac02d000604e415d838f021903b607480030116198c21d802d0272197407682bb021a0e341c7813d8e8a0412086c8a513ca28041a088a0820b04e44f08caf12b903b6074865d0bf219bc0168007078a04e433480ff090603b4237895c811700b40748007078a04e41cb83a30116197408280ff090608c4119895c811703a41d185f9073e0e5c1e2808a820f001c1e2813901fe120c4ab41058cba17e43378007078a19a407f848301da11bc4c840d9871208dc348402d81b20e5c1d183a1073e0f14016805301d2001c1fb83fd037204140e781d1190222ec21b8347117a041c102804f021a0e141c18887118a03fc232823a821b18340ec86da820f001c12b80ff0092221a082c0d9005a014c45a81d714a60d2c075c3cd14910366016805300b6320452981d71169016e0748c6880a703a402d80d918d2014a06cc0e900b6198c003800301b20cd4593838d071e079432e80eb0682221c4628235116903ae5248a65046a25ca06cc0e900b6198c52f8095937e297419f88b680b703a41e2839f07420e8c1cb85f900b6022e04a83fc80b719a42fc866f000e0f1432e848301fe03b4237898080a7001c0298a7b07f6022c19a83a300b5022e52980e9071a0e3c0f28a8512fa08d432e405b81d217e400383c507420e5c1fe8669012a197424180ff0a5d014e07483c500a60e7c1d083a3072e29d41fe85f90cd20e0c04a84831509014e074866314be00be63f8a60805b03a40038003078a04e401683a3074e0e741d4843b16660cd41fb83fd03721d04027805b022200bc331866900a6022c06c833d11ca0e1444940d995760e144cb408b808e26a2029c02d074e03a41d1839d075210ec1e283fd02720fdc0dc8741009e016c088802f0cc216fc18f80031666001c19a86630b6619bc212866d07a218a40aa81590116134c2ab8b5d079e197a017c007066a000c599802f03ae074446688c7119622241c2833b0d7d00be003833500a602940178aa5039e) (q (ReplayFast.packedGroup 6 0x1bc2a68071058501be25e806f02a1099e629824b81f20e74080424986a22d420cac4e50147028c05d419391da026c449418f8a4a070a0c2c18f030a211a0c7c195031e064c515424780060a8c1f1423b8316058c0b0829e836306b40d88c708413117c16e83dc82e309dc0b84207948e00720fbc20903ed02d610380b48423025c614420b87be2dca103c0ad12d9080e04c8c7c83e3025c64341a986160b120adc15902b5063622f843504c2331a0c5c1dd0932308a08ec2f303022f9400b8b330f5a2f52014c0290299042e000831c81730f2c654405d86ca1152011c56106a628140118117017a02e4068805d021600f445a81eb1155042e3e181eb0f8d017605f856106a628140118117017a02e408580d100ba22b2085c35315d20b04028c2cb1731009605f88b700962352011c3530ac22ba45bb80250ac22ba41a98ae7003602fc05382c100a207ac161802305ee1d5c03f807b030e05340a9815907b627542748bf081cb011c52d40a7817e029c513404d809a258a053c0bf010f012c506405d83d6231a026c047141900962b08ae918ea0d4c2b08a050992009401f804b0092011417c82fd009a22ac06880bb017209c408e85010a062c7c260805d059600ac01381a9010d0176068855f09b6000459b8339014e2e44125810a809b1584574800105820b2c0288b3703d607c419c88b50abe136c2b08a0501a2029c5c880b90496082a012c02506a6157c26d8561140a2ba4000804d05820b2c1678b37067201440f8802300ba034405380b907720394384402395ce281403880730172008c0a6405d8ac20d4c57482c100a207ac465405195ce281405d8023029d01361a988af0ac2281426480d1017602e41dc8071009a0c241678319004d0136138855f09b6158457480010aba131408e80e5014e0ce4101402585ee158457483530abe136c0008ae5060e0c1417d8c7305962cdc19c805d004a22bc5c881cf144100962b08ae702b22b0c0a68187031601fc419855f09b6158450284c901a2029c05c802501ca0144043804d09a50176000856115d231cc1658b3706720d4c572855f09b6281402e818d040e03440538b91017602e412581f101ca082e08e8501163e042a103c89f040e232a0c6c0010ac22ba463982cb166e0ce41688353007a00ec0c68899116a081e2b4852d0ac22b9c0008c8a831b00f42b0855f09b6281426480d1014e2e4405d80b900a207240f88025023a054c2628a29041501764248001056e157c26d85610992006c03d805d115e06344db41b583be10e20c2c863032221320b9c3cb147904de4f481318096271a08fc9f700962732059c0b3152a23244eb411b93be0f345474115867a057a084c9eb079a2ac2073c15300a9035e536804b159903560358a0280b7016c06a8a3506a6291206ac35506ae28c205ac8f903da2402059c0b3039e074446e40b393de2272057c04711f9028649883cd120902460258a3e80eb1bf44a4406b879a2b02034c28b04fa120200ec491086a0074461807504ba088419f402184fa2ef200fc04b0f7500764618075092210d41108c33118601d412e8491086a08840c281b9053e099c1e783d1083a0fd4636823b054a002415183e1084611a409d84e9022a00842408ba318260dcc1b184b100fe03340488c4f00d202cc00e85dd0d361a2434085fd0d0a0de425a83150235007600e85d30b9217042da85b90b7617142db824906e2081c05a80a102e5007600f84b5051e0efc36486390cfe18542f780a10039007e09b806b0b321224355865b0c7219fc30a86b70bde0db40d38207048e007c0da406b815e01ac12486aa81670edc1da861c815f01ac3168c450bc101ae09b836d05bd01a630f86af0da61af435c85cb0d4a1a3c30581310772039c1b88108804301d40c284910476230c12e843507a213a408a822103720a7c1e7841d18da108c234828104fe06dc13e82a500120a8c110830d06c604140668091189e008424485a10b4e13fc27680690c3e194433b85cb0daa17941dd80af023d01a603486a30c0219cc2f0836b01a901a61b680b3068601ac03480230422035a010c6ab0dc6196c31c867f0da617bc010836e830b12444618435044201d41f083f7030a05f41cc8c3905020a6a0c2c23b00ea230c24883e107ee0bd424883e107ee09740c2829710ba30e211dc8c300ea124421a822107c208ec1fb835906ce30ca1b9c28b17790d9e004817d074e0a0414680f886b30e6414d423b87c212440dc823b0722120a082c07f00f606c4082407595f20f8424883f918da10741cc88e680d701ac37486e500ea1b9a1a1c83d009620ea1a0c3cd126d0bae48683cd127502ce17580b501661bcc37886eb06821bd2175c6ed06860ed405882eb0dfe1c0438184b3062e046a1a1c7110e1e1c4c1a0c3b3062e12d408d433f8afa077a19dc47917810cd623d8b24864f246c4894323811a1482190c16505b630f218fc1ed029d0c7616a8a3686370f343f442ed854a2f6a175c705016a1bda174c2e9110224f419e894c85d30ba443f834112750ba619f833b10f50b7e19085368577264c025897280ef0a8c03b830e8043008401185b480d3185c2dd80690c4d02564e589cf06762712017c095005e29ea06ac0a101a90ace45088ed03a22332154c3a518d906f622f8c3b07ba06f40b3429b87c2) (ReplayFast.packedGroup 6 0xd3c22981e7077e063a1f7c04b12e90eee14b81cb01a60eec67d40e983560b5407443bb85de0eec1f5c3d9069231b41f5839b17290fb61e5897c877f2ba457383bf057d0fa622f83e907722fbc1b0840d19850fa61b08c0c86b3073c0e1400380060d62176c00305d90f9e0018b8e87cb000c5d243e380062f6a1eec00318ad0f6e0018b3887b3000c59243c5800616521dbc00315e909360018af28017000c00541cb99e6072c38380d283970edc14b82ef049a034c1ec81cb07ba000c0a983e3027e0f1416d8b3d07b60f9c59243c58ee60f1457b8bba87c705641eec3dd06a209741f18c0487bb261409c888c839726444ce81ed06a20f743be8b870672072c44a43d983560b541ec83e50ee61d6c0e78bbb0a56159c5d48c0487cb0e0c16a815917322e041a7832d07c7158401f8ae7063e1f6a1ecc3dd0ef90f163ba835118090eee06983cb009625f2126c2ef052e0f6412680d307c60f2c3bd84e7078909360698cfb0542034c1a48b87049e0b2c1dd87730eea1d6c0f681cf0ad61d9c01f8099049a1d221ddc15900062f6c1dd81ed00aa1c5a1ddc98b130a25c417f8b191585093e1a483bb049d0f760ac8991027222521ecc1ab07ba0f641f1c3cb02b2224c09c898c87bb06ac1de89890ef204f444843d987961dea1ebc3cb135d0f1e00182a117b50f1601f87e0876f0aec14b43358b120cd215dc2a107550a5e14b82ba862b128418a433f830e054c6208c4b093e115c222429781a60f3414b4335979a0f62177c0d3052f012c4a7429386a6097600a82f316c5096e66a8548837b0cfc61f41b985de0ad2069c1b901a604741db416786a607ac2c3412f86a607ac5a140d392aa0f1406981b905b6004412d40e980060a8422f83c7037a0f7414a8217043a11441eb8c23066a12ba069c955078a000c4aa8987111e259c3bb81590372034c02a81e7039e0a8422f845117b60eac09784af134e25dc1498295052e08cc0ef81670e29034e06980e9064206e2069c9a512ce261c0f680d312aa03a40dc8b8703560ce44cd8351111e072e0e78b4281d3034c4d28967037203a44c3817f0396266a0bfc0170a8a05fa0e5c3c1037105fe00b82ab02fe2ec2074c9670eee269407489548373264c0e583e507c6223c6738a431336034c19e800f01a62fac57d816508be2eb412e8bdd07ba06e4165829f190a2d4447f834f03f6114a1f2c9a501a6259c4c981cb07c60f944cd800f130e0fa415543e580060a8c00780d3017e002a0e5c99319ce0f8c4c381cb13261ddc4b380d308be0fb41f2899b059a057c5a888ff069e0a1e6618453050e07e40c5c18b04760a7c2108bdc87cb117c1f281e703d6114c1b088fe87db0fa406943e387c6264a0e5c993134a1ddc1f6899b079a255406980bf12ee0a8c0018b1303950fb60698351059a2d441f4c33d111d0f9600182a317b615f44d089a7193a25da1dcc0030a0d034e06983b907c90cce00183c681a7267c04c80d306650f964aa899f01a60f8c4c983c506cf0d9c1cc8b96831b06340ef8cc687c70f344aa40d392ce0f944c989870006034c4d183e30796255400b8b2509be0fbc2cd8345133d0f8e4cf83e3130d0f964b380d319cd0f8e0f681eb134a0d7c47f43d995d22b9c16083bf984e053a074c3e3111d034e4cf83f312aa034c4d280e913260d24154859a81d3267c1a3800301a626941f98955077e0d3c4cf898706be23fc0f580e917d60a941e383ed18d903a6153899b0eee082416681530b0d034e00183f312aa267c1a783bf13360a9406989930692005c5c385770016223c3bb8ba10132152447f84e301a203a2069c003130e267c15283c7077e266c06983e50eee2bec5f5816508660fa41ec43e583da0efc4cd82cd106a14542a48529038e05b44bb40d383da0f943bb8beb07da034a1f2c2cd106a161c2a481530b02111c22b83d907ca10d21f9c99f07e626941af88ff130e07ac1e6899306922e1c447822f0eed0fce4cf83cd13260d245c3888f0eee0f8e0ac8139130d0be617c8512877f0efc4c343c58796268a1e0c01706390efe4cf83bf12aa0c1c5e283df134e26844bb820311fe342c4b343bf933e0f2c1e689a313260ef6085834905220b541ddc39905690ee64c388ff12ce11d41dbc1cb12ed0ed61a78b6e876728cc076845708850eae0018b2c874f08cc57843a598020e36628844e87170f345464389807e22ea1c2c04b10ed0e061e48aaa86ff012c524425984b204021bcc297047d0dde1e682dc86eb08c465c40c987962632003c00701910dce5b48b8b16f50dbe07080dd04320264588436d960a2bb418f41d78006075a198c09b06610dae04c8bfe86630e641cf833086b3004459c4237846e292c64f8974846f0dac1ac823715310dae4c2823313390d9e1a4832e834707ac0d14359846a08c4537410d874e04321a1c34505e10cfe2c7832b89ca1c2a18ac19105a10c2654884a115150c1e0018c5a860b0d2400e42fd98a2017217dc32b16060ac217cc4cb00550b7e1968b070e150b7663d82dd046e08cc4c142dd966225ca168c1f3170a144422441d983b20a7a167c1dd053d0b1616a81a8820f023408342b7879a235a147c0c100f109de0a882f716e909c61a78b6c8257033c06340c386a602f2039c00307c501c6061812a80db0a8c036406f80de1e740398bfc80df))))) (q (q (q (ReplayFast.packedGroup 6 0xe020800314aa06e45478047131e0e3c1c040418006010448f81b912620f2449a838f015d0106003830700820244001830703720344076815707922a7c1c7842282af012c06840ed86122a445458191170a0b44287834f0afe09e2068c1b900062934655803f12e21fec1c784c301b101061858040812306e40018a1d1416011c4b0838f098101d61e689b48007001c001830b060e010662a815701d9000e02080750082000c048830701a20e3c0dc81bc81a3110c02389ac812329dc0dc8a63007e0f34404847513a10106020809101a20e3c0dc804b083224e2068c43f0123010400181ed040224a418384ab125e1284048838f03721082048c92f099223ea020c00303da0244068838f037201040dec04b01ba0f2456f8d0b15b5037655f8d0b1571034621f8091800607b41008091037201042558041071e074c0de83c915022a143ca88c101ba12840688704837b0e3c0de41d3871e29841e589c509860552048c1ed060e12ac0f2809114e629e406984a1098906f652180f0812301241dd84750149000e00180911431000e00181bd071e06e419341bd922e012447c4003800606f41c781b9096e012c1fa41d183a2073c0e941bd80060c1c25581ef04020dd40f2871b009628ec2508a4080832f0c5e88393069e0e8c1148be91782045c5c1400383de080450a8307143612840208a170956132c25c800317021e14455834f0379132e50d895f09930794262c2350e35010650a830714360e3c4af81e500810e4e04d839317a20e8c07f44b98792283225bc04b144d110e0238d0b136110fe0258423808e034a210ccfd12410ef60258ca48677012c54343118972292216bc82f007e2b7a164c04b157d055652d8133807e1ff2096c04b007a20aa086c0eb138503c61e483cd139d010611a846909420104078833a808307bc250870d18a61c6a003c2d7021a001c0aa8872800f043416b885b087a04b4003883d03de043416b8041002e0ef4424813309bd04b608682d7025a080c41e412d821a0b5c42d81ef10a20b2443a85930a4a2b9c2c4831110de04b44244311821a0b5c68588488593075c16b810d10a2217c21e80470792034c4388189872610fa0aac04106b606fc0aa82c90622113c0a3c147180e118c0f0410d85ae0434021818888330f244a3418984062492086c2d700820434021818887170f2454f4189949a00e40c4410d85ae1082020c04107160b5c42183bd083101061c582d518de04340204421808628421fac3c91479010602080a487170e2c1fa82d710850fd61c582d708450e2e1c582d706650e2e16b804308410dbe0e788ae86bb217c0218a5a867f210c199c0431391074e0e989bc83a3225c0e888b282672e741fa813285af012c16b80451076109425b433183da137a188c35b05920b1c1ea844e85af21140228331088611d400f415586b60b2466140d987160362096c1f3170a0cfc65b400781320d7416b8155000e0dbc09680e085930d6c151833306220b2200fc03f008a007a206c04500962132188c40d0621130e00983da89830f2451243f987f223da1ddc049077512fe1528332844704ec111433180960cc21a2c26913690cc619881b985aa0d140dc44b98792294a198c33107df01144204331808a0fba0aac35d0662055225bc31116750e3e04d838f173d05561c78154821b026c16a8345056a0e3c08640a38a922ba427180a2896b0ce463b412b83ce04aa259c7fd07ca1e32258c03f100512be1a48b86893b012c527449b813611e224cc04b14b1088e6728222892b053458b8140892700f440b448f879624aa245c1eb00a911ee01e882884470aec111445b80962a6a226c03f0ff5088e23d845b089a0f34111848b09120564246805503ce07ac0f6804b1242298c09080c701c20f2c10f8cdf14c1123602588b6891711ec1e6837f04451226025878c8447116c226879f11aa0564543841700aa079c0f581ed12722af409080c70796038455d82230411120e1b08b6c890304fc0a7447b8902113422d803f079a012c23d87fc847320543e982391039120622d8421089a00f41e6881708f700340468111194d10ce2198c4a88f301240524471808e29c2237c03d104911b602480e488ab011c22a446b869e20d2215c2ff08562b0a22ec049156d116e052804908b60294023803b049a200222dc0a50092116a1f6c3cd07d9116e05280470841116600a831c88ab00ec400444d8576113422a804b084511561f7844d80860f34225c04514b511261e688b6888b0f84248829b07320fda1c5c3cb0715110e025884a87670a841d9443f986232cc14d443388660072216c3cb079a2aea215cb0f189910a622f8cc316e21142213c3cd156d109615183e288470f3442f4421879a296a20dc3cd155d10661e58870882f0a8c1d54407879a29621ffc34f03e10fe605f890687e707ac1a98b14812b0ce400e8094825b0a5409643ef879a21321f6c3cb14c10f5e1e683cb10c90f3e1e68ab4877f026412643bb807e012c3ec43b38022002a177c3cf18660ffa14bcae91899072e17b82cb0765029606980a519e1063e1ad8b6e8193308c2538bbe814b0bbc1dd80d303960a5c15d818f01a60fb40f28325072a0f5c1c181e3019208cc1e580a50e31063e15d80e905420f8c1f7804b08be26044b8897b110e0e0c17f81cf1616) (ReplayFast.packedGroup 6 0x11ba1b0c04b084d0d6e046800d01bd0d1e046800d00610cfe025803d0fa90cbe025880e862b012c01e882c85bf0d4c16f41bb83761c2a01ac401006908e60258238861302641974035806a105c138c019026d051e0a389f4806b00d45db80a4806b00641388309006a04c2184c271068e0c241388315067e051c1ad8383009622643bf89b3138a30bc2b08a050b1203c41b089030b4a07ac4e883b50e150d861f4821113a20d3c631435b8096274a1a3c04b07dd0cfe02589c2862b0c241388315007e11643f34315809609c2184c271003204c2138c33f003227a44e489d913fa26dc06e82330322342c48584bb042207b41b089fa837b06f45b4425d86ae326a12dc2a50132002a128c09b054a0f941af812106d505ee12d8ae4823f0b8c229411786720b2c62f86ee8033006408b809b004e2ebc4a74027808e026c0524019823e045c183811704ba006401389d31386240c15289b313920bfc0bd89d104a227140f582bd0efe31342a680f1097a053c104c1530411009e00c8c95003209744e28117004e0d7c5b780f0804f272415289d10092029412883c51386274c4e280270efd09461f280ae804f0bfc1668c4d007e150c2a385490fce131c2bf85290806061c01340198096045c00c890b060e27644fe8d0b136d006600c8117054a094200cc309022e09744db89d90322011c0528121003209c44fe811117d109c602380a5046612ec57781e713f606361af8b6c80330a940238019014904ae0c88aee822f045c4e6804b13ee045e18d818d04ba045c4818353062a272208bc18d0256012c4ec8043007a242c1a989b710861fb40c881eb0f3a02341f98117183d063618d827104ba0d1c0c68049129d0c564e282ff07922c8458589cf06720e0c00e89d2831b271417f8899067a0c5459089d1069e03c422f804508a621040fc818d19be0e5c5b08b6a862b0d4418a4347809609c218ac32917261582138c9c904e210fa171c34f16a109c6138812b13b20b8c4fd8043007a210c3f68121011a01ec03c82f7030e26dc003845f08523054145819e85c7010c01e88430fda0484046807b00f20bdc0c384f3136d09c612e89e2825704ac4e6804b13ee04ae12e812b138a1dfc4e58271059a0bfc62685430a7e0f244e785490aca151c2aa831513a6007419c82e305610c561c186ef055e0b92138c9c90257012c21f825d13c627d43c08043108609c4485812b02bd09c612e89e30f020b344fa83150f020b341384315869e0d445b689fb136e079c0fd81910b160bdc1b94271858215242b2832902570cf444f405983ce09c2013c12100f201640408229004e04ac0e3425d823e097418a89c2866f012c4ec432f86be0cda18ac04b13b2097618a89c904ba126c18a89c9007e09343f343158096097418a83db087d097612e831b8636272a12ec25d139226cc1a3832f12050d1e17f835303d631d40518898865f2724024894f05420f144e48015015d0c6e02589f484bb012c12e82a1062a0f142114315802a08e2184c04310850976485835304ba08e2162c1eb18e60d4c051427986ae0c520decbcf16f501060208279021609340de4041861207b41118279028e01040ac831f00aa144c01f856702162e04126834f180a1f3a020c147061201140f682790446010401f810b17020c74126834f0ea21d1c41f82c50e9d0c2613c831d002a2e045c482f7069e0b5420b814706120e0c60283cb0ac600fc2aa87f705ca0d2c5ec4309863a0b6600a803f0ff10b1e01f804b0f8909e61e6827905b207b4163815900aa123216cc3cd010d0b462b48c04858f010424441a5807e012c3a5401980320f120a3c003034a012c0a3420387c623aa0a3c003028e11642584147800626aa06eca4301ba00d44ec803501ba0f340d58a86806b06ac52180dd040602941638097028e02fc16c803f008a203401a8858828f03740a342c781ba00fc15183e5063620320a3c003028e2a2206eca430356010400182a3058e03744f180fd04a30f9411cc03d0fd903761e682390446010416382a304a22af421683e301ba0fa449c42c7808227241e6804114b5094602088d5039e08e41118abf03da2eec2928c6505b216241a78c3f088e2ae422b8a32847301040488a26808306ac0258a4300820a8c00180fd07ca0f34057c03f0fcd0106521841705a20c2405782c704a210f415e8041007e207c3e4823918ca0e0c0e781eb069e2d0419642c785460f941ee82d9006a1032128c0030546319416c8361008a00fc43082c7103102be05782a305a20f7400182d904a10c9e0e78bba8613000c04380fd05460f94005800f007e0f343f242d18406290c05242c7806a0f92101c1ab058e011c0248202858f0f342364203948627220dfc399073a328a0d2c04b1395063e29684e0828f0f344ed40e587162a1a003c3c9079a27e2001c203000e000c1ad81bf16f20b1c20b8c0d01ca063c0a340e5800e000c1ad8b79082e303416381bf07b60b440d2830901a61414072414787aa051a184c00700060d6c1638b79037e0c1c606818f08c60f5465d8003037e0f6c23c42d188c20d1c24b832f08760e6417742798096298a0e9c12d14ee06f6025803f101106e601f880682af0eec22a80d282671be4076c7f5007a2842068c0af102e00f452d40af809604ca048c3cd136d01063f5803f13c5)) (q (ReplayFast.packedGroup 6 0x3074274821d03c2095412f80e508ea05ec02380d3084e10620bdc939084e108a0bcc09901e5055608e814a81fb03f41db414b8296003c529801f06420f24524414b8096003c00f8a9f06420f24543414587c22f12082c013028900be01e881880430e1c069400f803e290c0ab801f0642007c007822102f6007c01787fd1002200c1e480bf100e008402287ba805f12e40bd801f001e0414017834d02ca2fac57d821b180e05e40f08295043e305c0cf80370596052c1e2800b02aa296445b8a5d058a24820aac3c9017e29ea0a5c6330cea052c32741058042055405f895a8043003c5f58afb175a05f4092824b00420a040828c41061905ee0bd8321003d05ee00f8a4302f6124a103c2e316d905ee01e811502f6007c007820704422bec0e4800f0096209c1b5837302ae12e40b7833d045204bc60d87d4840f007c57d81650866086a0bdc03d02f6007c0078207008e0f6c3f1422187b6055a103c01f001e08cc0b7804705da0f6c3ef417b892600f40bd804b105a007c57d81c90096003c119816f038a1494574836b044220ac103882684431d4c1554207840e086e007816515f6301c0f082211895081e0b28496803f007c10d801f06f9076e44083c5112503265f98a3317a6312a00fc01f0192076c1e0815483b70f0424941b983d60b7a0dbc1eb06a6028c25084aa819303240db832f0ff506de064803d036d032600f80c907c20f6406840c9803e03240dc87ff0ffa0a8400b8157078a1f44255854b0ace09041ed88028373124c00b804b105a08cc0b7804b078e209a0c6c01718b9032600f803d007e03241528a5b002e002c04d81568193296c150801714e2055c53388bb078a24940f58353065612aa00fc01f04360df400fc18d003e032420b8134831b007c20b80c9022b00f40bd401f8192007c08a832f02f610941ea82330086012c3de8827008e064468580d309762bbc3ea81e7090620aa0bdc04b1041045601e801e80730d7c5b7401f819200e43ff880b0ff61f1400180fd10060cf440080490dde0f243ec85610ad206e4573852d003e045440481ed160a0544114818704ce310460d88050b4a1f4208ac7c507d2337c3e881c9034500e60db80c90072000c01f8a668073032401c410394d222e4537886d14cd00e601f803902ae29c45338a7911760cf40818a77022a0d3c1aa8211124904560f683290ac22b9c2c4831f187e111c0a9845514e5040e53888bb067a0a8c1e481b907c60fa45b78925069e337c0f58b448193040c18380c88207040c08a803d0559040e064810302f6055c19782a5009612e4416823307c6209c0c88d0b09762bbc3ea81e7031a20aa0bdc103059a0324152880110161fec3e283c9008a201c3dd83e3100a0bfc62683bb0a9216040bd87d103d606ec12e834f16de20220bdc09b02422ffc1a7835f101207b40bd4103807a040c06441b7807e2932081c157079200fc1c78a748193032408180bf06d5040e06480bf12fd0326081837d019104560d2874c820703241b580c9059a04540db833d02be040a08ac2cd06e60cf4162810396a20d3c01e804b087e12e461487d4819325fc08181db116a0cf43c582cd16a20d3c1248a5502be1fec1e48a53022a330c24880c9040d076e0ed821b855a1d2a0edc2cd03b61f1419e83c904922d444038809069e117c6618453094e124410d818a83b70b341c482c502ae0456166833d0229040e081836b03b5040e0ab81db02060a1c1bec03d00961d32143c2cd06e60cf41e48b51007a0924021804b050e337c4144287869e0ed410887be83b7076c4bf427795d22b9c13b8c4c83b7055c163833d050e1d2c166815f07922d4412487d1100e0d3c0ed8808850f0b1c19e8287055b00fc3c84287859a057c08acb51069e04520edc45f050d045601c803f18522492081c157022a0dac08a83bd06e60cf401e84b90096040c119882c836f00f43e341038392071457f852b06fa1374055810301fe03ec12a8125047d04560ab84b90392132c0ee81db036e04544bf82ad038607ac1bc42ad8a4a2ba41bc812f055a31ca1bcc7d1007e24920dbcc1b06f206da08ac8b5149e1e2c08a891e836f0a7c091824b036e2f2a265c3c9037109e649a82791555124e025849288f7012c23d430386020c0c55944c983d62bc2262cabd159a130e05f83b6898315ec024897287fb0bd41fe414582ee051225cc461007112de4ba83c5124505fe538817f14ed07660be81d885cb10fc5d742bf85fe0afc2a982e4896325045498acf1a162b2201cc01f00722142255c5130a56322a213c097084d051e001814688c3010c2304041827601020dfc00d037d03f600180fc8943159c120449b854a0f8c00c43938726278a24bc45f1895082e00a82f304162cca0e5c5890395111620e844489130f2c438804b10a906e60dc8a7488df0f2c0248a9e88db012447244438f660b3455f43338666110c4204333808a0cca230c04b1a3100e601c880088af005462e445588ae312a221c04b108510a604d843e815f012c0574427824203e2210c01913d1101e01a89cc880700d44fb42c7858e22ea1fac04b08990fce025840687df00d44ff43e5806a281a1eec46d01490f56025882c876b0d441a987d6873b00644f54393809627121c5c3cd00310e061cc806086eb00fc4054373809600f43e5436b8096) (q (ReplayFast.packedGroup 6 0x240c08f834f17a607c208fc51d18090256007801907be12fc4e581ed00e6003c4e9838306a20cb419a856080e7003c111811f003205141f3800f0446006403989d1139602540914073894a01cc15089c5088a03c20a2c223001e126c08fc469023e088c0078247080d048e00780fd003103a616a8123001e051407481ab02922e640aa804101160dd20aac7b302972b8409e808b14f10526007814501d20b540918149008223a20a4c08b1189051616a8b9905ae0b541e58123801e040c0d48332823f003c4e3822314dd041614e81af06b5022e04583cd0676020422c83bc8207003c1f2408181020f3404540fd86a208b41248b2103961582040c33b039a011c04080fd001e029404b81028103020422d40fd81fa0cea081c04b077a0a4c49940fd849a0ef206cc00f014900861c1802081570f1c13840818852020419d82910692003c12783fb01270e6c21a843b08ca0bba040c00f01b202040458223077a0efc1e5820b155a2aa413c8a948117003c19b408186760fac1768343001e09c4031c3cb08f501665fd8397061100a63d2876b0f42342c3c6401f85360a04618400f803e0164465800f02aa004c08e80fd11a9003e00f80591196236c45d800f0026047460e84e90302302446a81c902a605943b082cd0052238405f8aeb02ce010c02381e710fa20dc0fa80d28053007c02c88db1196003c08e88d509d205943b082cd02a6060400988bb064a0a941f188e303222b0c02380290a263224040854b0a82018c41a82e7069e2f1c158405982c6022c00f80590026047407e848c8117024c0b18181011600741cf8af8811702ac00f816303022fac2748153023a090c045848d1a12039402588bd0eba0e0c0c782cd055e0afa055c01f00b2058c23a80aa81cb012c45c40ab82f20e12045c8df11b22314479842b0ec9016628d801f80b2022c00f8013023a02ac072801f0302004c19840e581ca007c02c808b023a004c00182a3057a024c1d5847502060fa42628ad6820703f449c40e5803e0164045811d002602ae00180e5076d022e00f811d00260164045847501fa012c26089208117007c08e801300b2022c261837e8117000c24e401f80b2037400f4059812605540098059023a307427481810392022c5498a67155e01fc0b287a706622b3422f80ab158e02fc19e804701a6068c4a081fb0246041422884a704ca092a055c09305da051401c84b0811705542748181023a016400980ab0662040c0b2811f0292022c55e8ad70f62010c02384df067a0b3443980d303ce081a0a4c11f02aa047402c809300fe040c0558c1d0392060422f81fb020a11442538265051a0524069804714b629e456a8a708293025c125411f82aa004c0c080ab0662016408f84751291047e0aa84e902ca024c08180ab0302047402c801308be11d426f894312721db40f3833d059a047a082c3df0952114421883fc82070554009818101560cc402c8093054a0f8c0828a77087e05e40c48102820b0a9404983e3028a00e4081c0ab02aa016408184751249040e15283e302aa13a40b280ab02a6047402c8013020608cc23a816f1289040e22187b315ba252c17c8ac281570554274811d00b22a1c055810315360d4419e8b51059a233a081c11d150e13a40a981650f362f8c0bc89328157055408e8059150e13a40498aa101562a6c19e807f08be05943cd82cd02be24cc0fd811e8157024c02c8aa102aa04745438a4d09d2054c1768a9d1586144c2a58165028a1e6c2358b6e811701640aa801314e229dc0bf82ab067a296a02cc155012601641f08491003a0604649407f80262eb40bb810502920584167405980b201fc0258045109d016603f808b02aa004c0498bad00b201fc0bd814b183a07740ec81c9009629a452c8383067a02fc0818aff0abe08a411b84db024a2df4055414b82f2012c23a89228117012c537407f82aa229c02c815502fa022c03f804b023a052c02288568297214c022884d067a063a03fc15500b205f404580130096052c166807f067a0b145a8834f031e24bc0c084df03ce01245b68980831f0b341c186ef05f61584170829680ff004c0498bad08ea30740c0892703ba0cc426f81d914fa079c093845f08a212a4145830d00fd052e0be815500b2012c009818f14fe29940a58049054224bc1e28980831f05f40aa80590116012c0098093175a05ec52e8383009225cc0dc8921012e063c53184e9047607ec0fa418f86a2063c168408b836e004c049804b0f321e4c1c1811d0f1a012419e80bf185e1dc4155855f0f2e11d460e84e90476136c3b481c903f602a4067808a82fb01640be8154836f012c022875482fb024c0bc804b009211d41c788fa80b314640aa88a702fa06dc0258a570f16293c024833d008a057c4b886ef1096247c2b08ae904ee016441a41b782fa055402581b702f2247a0dbc78b059a0a9427483e302a6294401582ff041d05f61bf817b823a0556007815502c7003c1fa4155877a29320a5c017036d050e0b181428127024c0a58a7502aa31620bcc2a502f1052e0a580130126055460e84e902f611d410e81e104be09540be816518d505f60be83c912560124213897c82fb2484024842712e505ee0aa80930621039654380bf1535024e0a580130096055460e84e90302323c10e81e104be03940b2809281cb) (ReplayFast.packedGroup 6 0xa841e1800d16f6027c06d829f020e015c2078b5f07e2019403685b3037e1b0423f896880af00cc084802d00fa066c0cc809f01b60a7c083808d00f62dec01083c3001a314c03b8467022630e442e8c78806700b408483c3001a00cc20f81b1082500ce02b802d02120f0c019841305160672019c41d021100c601983d30061015e010802d02120f0c20a840f032e06cc26c819d04fa0a54152817d06660a8c0ef805706d2016c35c86770d1e199c0e081050602287a02bc289019500b6109806100ae01c4016810d00420f0c006808d00f2049c0df805f095a01dc23385a310ba300c11e4077854a0a8403280b10b66078c059405f80c2015c038805f021206fc15182a506c604340468079024e06a4033802d0802008415083c3001a10445af8065016216cc066864f0d7a17243658675075a069c220817080e3018402b810d021200841e18213011a01e40938075082201dc03880c5068e0f442284075814a0a9415084a5072a07944b4869305ba050c03a4077811a0f0c006841116be113a030c057021a01840dc821280c3015c052810d0212100401082a50546013c00d83690402016c328807700ce0234030407785460a9402d836919de05f408c81290c3d00b602b810d052a00b41918212805b0a5402b8299047a04340848021054a006c05680db00be10f40fc8463005a0e544b486d90caa1a4c33d85e906f609ac0fb405f813e084a02bc2a3021e017c08681090802008415282a3009e006c109806700f216c4092805703fa018402e84a501f5018615282a306d2016c2e58677034e020c137851f09a1015e0c78057014201dc66e80f880bf002402f806101fd01de0c78057014203ba030c1bf0425017e010805f011a051202fc10d001a042408880e305460f0c027807704fe03dc07a85bd00be01842fb8257047e0c3c033811b0822195c23e8b5504a6196a08dc3c318260fc423f4111854601e4187410d85460434087c08d061d0436084840b0786003417a806107520fda084c2a3061a00840b78109001a023403e807b051206c40cf4109879a0684151831302fa0a8451381850606192a082c36f144103e615282a10546058a077c2a505420a8c21c8160819b0a9415085b3069a1b02059c1650cc900b60fc846318cd0086010808b05420432010c0cd016600b400481bf024202940f280ef009205dc349802119fd03be01680b30012048405280ef079a0a94150845c81df002401680b302420a9406ac47913e9033606a80cc81af012c03940d5816600b40048120819b029411182e481970a9400482a306c6033204fc08d00120d1c60880cb013e06240ff40b386660a841e6835d06660f34150840c816301b40da4065854a0a841a683a3073e0e840328c33086d027e00480db042e032a036c43904c210d2016c0d7052a0a6401680a102f6118c05880d5042a08641d2806d01660a941508395072e038c0888cdf05d2182433286bd013e178a059c17b0666002412c823f020a0292058c0d7005a118c15282a300d60a94151836501ae086401680a108c60e9410a81e7016602c419982a519be060c0378353056601140e78a9a8167035c0168463014201b41c680d504320854151806d19be02cc058c6670c3202c42ec40d588c60a94151806a81430a941518057032201ae1b2845280af08941138346805b0a941518369040200b4035802d054a080415082eb054a0a8c1b482a1014100b61508057054a0804151836901aa043c54b89f103d600b433b40d5854a0a8406a40d7854a0a8415180ef06d2080407c810901aa0a8c06b810f85420d4c33b81eb02350426150805681f30a94077820105460da4150806b01f2028605083411211028615083510cee07b405040f9854a0a84175406b854a0a8415181f30cee0d5c1aa8108805b0a94150802d00d60a841518353079d00b6150802c81df0a9415180ef035e03e4199808d00fa01e409281fd00ba03ec252830c81f70234004800d01f503e60d780ef0012003411180f9011a01e409280fb81f606dc006808d01f6002411f80ff822203fa07cc1af001203e40fe8111040903e611181af054a0024151800d05fa072c07c829f011e096407dc111070103e6004810f01f203ec12b839900c9072e15282a305fa06bc004824b050201720d7c0ef03720ccc0bd81ae83730a94151808d064601e40c4817500b906be1528395014a0794082c105035e1a4a082c2a106ed037e15180df011a04120d7c2a505422662077c0ef01bf068400681b9033a023c0d780de83730a94151828309520172077c2a3011a03bc082c1b9020a0494186807a820b04140cf41b9801200340cc819b037e0a7c0dbc10f03aa31e2077c43f014a0a94150804901dd06ae4518a588353023414783228323086410b8346831f087c10e834683130a0c142807882ff0d5c0f781ba82fb2114424417b801e088c1994177846208d453c40ef924a293452d80ef14e1050e1188b1c81c328e4007822313e9031e063814301c105be01a89ba82cb07441a24163869a05861b485b300b61af20aac4a50889048609081bf1719052600781eb066612040e14145908a2844021884881e3026c22b4095801e006404a82ed13950256007809513a201cc4e980f10247003c1e3801881e30e0c00c8333138a03c4024841d014a30ec5ee82cb1612)))) (q (q (ReplayFast.packedGroup 6 0x4fc12282630e42056a028c001063a039446d4027859600ec6248339009a000418e801f03d6003c01388db13d20d640e7852b034613743d380e7006d009e6248339009a000418e802701c9013600f803b03d600241a98c0f161a15842b482f7140a2b9c29680bd02a22f840a440278096312419c8001063a00ec0078009003e009c026812f039e02ba026c0730002312419c831d001e271c00f803b03d600241ac852b0ace00fc3778822804f01cc19c800f004e271c00f803b03d600241ac81cf0a5601140d184dd0ace02a437780cf0f522f9c43540278672002400f803b025e073c048401f801200ec000801f00da003c04589c304460c7452b8a4b06a6019c0348051023d007e00480bf064a2924045805680130134013808b0012000c03d801f1169009e03f8027009a003c0048003138e02544e4407f80fe00241e683cb0102025c030846c812f0f34040807f0092235203fc00901360f2c1e6808100fd009e0268009001e009a049c7b700c21e8a047c79500c21e3203fc19300c2222a03cc06111810136004850b013633ca00fc3cd00fd002603c8093007602b404e801f009a23bc00488eb1a1622f2004c04d00121004101404d809a002404783e307dd024e04788b1137201361e6804c811f003c38e408d801e00b2040c04d0102026c09d80a500c202e2040c09b02760f7203fc04d00fe000c50e8081149101fe04d813b00c211bc052404d809a01e6511808b149d013638e804d156e012c52e404d807607ac02a815902a6073c0e1852b009a1374004803707c61ed2026c03b03d601540ac8153039e070c59f852b15c613743c9803780020b6c5c384b5006d00ee01d8079012e0264026807f001e0352026c079012e04ec0528049007601e404b8099027611c4052403b800200ec18e80bf00f2025c026800f07b9013603c80bf012e013201dc03b00ff024c010403b811e02344f6808d00fe0244111808f017e024c52d88bb14f205dc0e7838700762bfc400833905e1024e024808e8123003c4e480951385023e03c809701b233d2046c079012e10fa03fc07f008e145a03fc7890a2d01e603c808d001e244c046800f017e01fc046800f00920032046c079011a24e40258920811b0f3403c89c107f1020e19f837880f301e4041807902160216025892280f301e46898019010a249401e83cb0faa251c044c34b05e1021603c8d1300320aec0258929125e0bfc1e5892b00c2249c1bc82f1022e2e62041c001063a250203fc8f90136246203ec06100b501b60368020803f007c00ec01d00fa075c06b80e080fb003c111801d028e0c1c1ce407b801e01ea00ec01d0576003c11180d713c50076007822301ae0f841dc89e90842001c00e8155067203f44fd4057944602fc50e401f804204cc03e80570722007c025807f186d01f601082bb010d0196032802080f702044e14079801e01d608e813280cb012c507406180c20194007800d00db012c505406580c2019465580a480cb0184078806880c30d245c3806d06ce0d3c1a4800300c2003c0c682b90132026c165800d05520124032896480c30d0c030807502660b1c1bc81eb00ee2724117879080ef07ac057822f034901d603a806c80c301b4030807581320fea030c061046601c401e813300961f543a68159099101c600180aa80db0d2415a8ba70b36024a034c133077a1134033c08b14990186030802100c20c1416c8061060a317404d804912dd01964b088f9016a22140dd876e80c3000c00780610446075c13840618006018454c8003001e01844f988df06922e1c3d483eb027a2b42030c34900c20194030800f06922e1c024803f014a03c43a84065970e1eca030c065001e0fac030801507b60294024814b11d101861a480610a9a019c5cb8bb50569019e1a480610a9a0e645d04065878e040a030c00f0a5a12bc1f5806100ca019c11c89d280cf12f40ac831f106200fc5704065801e1d943dc83270f050186045805f901600fc53c405d941e28343c2891102be284a02dc3cb0061015e1e480318042012c50b402d8096008600689b702e60084513802d14210086048800d81da047451383c9147a008451c80bf002604ec00683b7145d00860768031144e000c0108a2e8067013c099402d96360934085802c80630d24178402d945e00545cc82f305e20b2c5cd83391472321423b850c80430f34006c9b7079228f45088145026610fc009800d07b628e2006c07f024a288408e8a27017e00340058786801b22bc19e80bf0036057c48b8c1d0302072406381e703f62d0c1a88a3e8017003400588a707860084084802d006600c40338057082a103c0cb81b3033a0a54144827d03be016c242839b00d1016e152800900b630641ca405b854a0024080896919be033202bc109078600b45b28109006612a40188067001a06740d6808f18e100c6019802d021200840be808d00ae2dec03a8057021200b4046807b07860034207805b018200c202dc3c3021200b4207808d006600345af845080af0424016807d0336023403d8033054a0a8c05081fd00ba037c0ba4033805a04242008021054a0a84151804f003600cc033808d00fa015c67783690402016c35c86770b960c6404284d10b5e017c36a840901121b3a02fc273094607bc1a24057821200b4019807d033606640468021054a) (ReplayFast.packedGroup 6 0x1e0028007084a00440008781059a022c19980c9113e0cf41628b5107fe242a003c0d9008e0002002c04b0003000400788ab00060034000801f0026004400d800f0f0a001c1668005054e0cf4124805d14322eb422f818b03f611442298021094e0d3c08f8008803f001c1e48001001e00c2000c0011366004c04880108037001c000801f1366002c00d89c8803f003c00581328027007c002c0050002004c01a83e31399004e009800f00661fc2006c0030002272c0078a12800f00040038a0d001e2712003c001000e003403a89b2801b00440008090800f0004011800f001a001a011c001078226ca006c0010069001e00689cc8003001c1e6800101a1001e01b80010052088c02f800100d200a4012815700720a84003879102b204f424581d301060f8c202830d0045001e09d800100d200a401281570072001c01f838300ee00ac3e884050046084400882f7185500e600084b8800f000c4bf8001879a009c00080070022296c0208a488003009c003801105460fb41e680290446013c1f48921116e00040ac848b1491001e01383cd000e112c4264007827600a4013800707da0f34005878d02b200e453188b70272292201cc13b00521e340ac822314ca117c52d8039067210e40e4803b0596047c1a7845303ce2bac524403b9842057461d4039800604ec0148159057a012437780a50ac22ba45738bb3029e061c0f381e900d500a601683cd141a009c0994023806e009c0de40118052008c032803905420054008803b1172012401b84b70f1e05642458a4a8023008c00881308073004401c89c70077012c011403987e6008e00889e9004e106a00dc00f079a02ba00cc3510a96159c5d882c3045a0cb41b88317075e14e2006c33306162e244e24007986a000e0068003000e0046007808d141d001e0068007000606ac00d800d801a0044001807b005a0044001807b141500460038011001a022c075400d85da0032008c00704d20f3415283e30021001e01b80610046001c00c805a800f008c1538007004e016401d803903a6012c01e8025027a1d3201dc07d004500a608a81348047000c0118065001e01c2011c12300ea015c0104019811622fa006c011010a00441c5800d000e05e437c401180220064011802d00d9008e00b80110032008c0148039800e016401c83cb011d00e60308053027a0f2c03c402b8f8a1d2c09e88088047004400c802300c2009c03140238022006411182c90022001c01180170032088c02383cb007a00ac01c899704a2206a015c233079600ac3d0812b012500ae119815900960db455e4023802200640038023044600ac021803b030a21a41198aef07ae00e44334043909a00ee03080728057004400c80170046010c01483cb00c2010c0228a748053088c003878d116e0f2c09e8a610072298a011c0110032008403e8086802f002c01b80d08023003c0468a0d002e096c003c007005a0042003c011000e003c00dc04b007500460038003141e000c00789c7079601fc535400780360044011800700161e12011c1330023001c00d801100c202441e6878d00160342008c09107961e541f6801109ce088200dc007005a006c007849b079600f4025804d0f5d006e00782ed0032018401483cd0096008a003c029000e019c176804b00c2006c0f5809502b20154224401b80c2006c0018a0d142a0b3417f8c4d0a8622ac263817f0056082450c4067800e00a4033800f006202041e4807514190206025800680cf019c01883cb00af012c02b406780ce012c048406783d605641e58055009601e41f640078052003401081eb00ce001c0ac83cb00aa2392003c007000610844f18091041608e2033c02900c20bb400c83cd0047296c0338023157100a6014800d12160f2c1e68081128d0216007838a8103018449c402981020a9401480828103012c02b808112420184247408181020f3424d40818006021203fc3cd00c22962039c489066501be1e583e311e101b61e6807d1419019e4f18223157d015e00189b30122271a028c00b103d013600588288077000c4f483cb079a2b2c0308aae80030004259403780020eca014c00101e5002e000800a804f0004126402586e60b1a011cd0b01150036007800c80130024010401f876e000667280008013012c50d4001803e009450d803b001200041a98025004e007c0108c0500461be4273878480030004013831d003e0192013c009003e029a012c02d003f009c00f80250011007e00f803b03d600240148353006e144c5738194806f003c0148037003200ec004801f03d60d4c05182c305ee08aa01bc01f001200ec16281eb06a6028c1618317064a02b404e804d06e201bc07180bf06b20144292852b05a6281457385670a9e030c0a8832d09fe0ec413a4029804e007c01d81eb001e002405f80ad006e088c1ac852b00a2019c06e8057080200a2033c009004e02fc5578009017e126202bc567001202fc06e87a50f3e1e846028045069e2de43ac4051803e00ec0f5822e806f002405f8392804f007c0048027007601441628001063a07ac02b8359039e0154295815302b2137401b87a700961e3a02bc00f00020c7400f8009004e00ec02882c5026d014601380090076007c0f5800f017e01441a9804d02ce0b042a484e30a5202dc06180bb0386071c136820d085e)) (q (ReplayFast.packedGroup 4 0xf401b8816802700240068001000a004c00a81eb007a007e007800700121d3441681590045005600480070002003c0238015079600f4069874d08c21f5423d815908be0f34011849303ce0f1c13d8c1a802b00040078314802700340008009000e00141e680130042056400a81cf00aa079c01281c502da05ac24a4015801e009c46c4013801a00040038009000a004c0088233005207ac264859302b21494295801f15d2159c00a82408053000400680070012001401081590046079c11983cb008e009461280290542005404481da805300040068007046607140e48c2500560004006823308be308c0148451090e158c24f859d08e500ae00383cb056d00960048001000e001401081590a4a14ac2918ae70ace14245d98ac302d205040e48025085a00a622f8cc70df6114a012c089001a001c15081cf00dd008e0068001074e0022010c027003f001c1e6879e8027007c00383cd0025007e003800d079a007c0e78007079a116446a401f801a0024003800104660714292852315ce142400d814d003b05a40a0401b88b2001c00481590f3d004e0078abf001203a4007c01d00110036004808b00010026014800780020234003802704720002003c007011a0002003c001005a001c001831a800f00144f1800508060004003800b0471) (q (ReplayFast.packedGroup 3 0x2c1198005160a149c2ce8c910a5607b40118159001e005c02587ab0e3e006c00c8010800b0004002800f0096009c55e400f8002001400b812d001a0004004803d009607b400f400b8002003c005804b11d1002e0038001001e001402583cd0026002c57040138002003c01e803700a1002e000800d000e0024007813d00961eca002c0010006003c002804b15b20004001803d0026001400580270f99002e0068009000e0004119800b02b2073c61285250a462b9c284801d1765004e0038003000200141b0400b8002000c005800500961eaa005c037000e0004001800b079a00bc002c0050026002c00383cd0002) (ReplayFast.packedGroup 0 0x383cd000e000400680030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19544 : (runProg 6 (evenMask 217) (s19544,get4 s19544 0) p19544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h83 h85 h89 h101 h110 h111 h115 h116 h118 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s19544 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6974 u85 85) u101 101),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1410 u83 83) u89 89),Z7549,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,Z2787,Z4152⟩,⟨⟨Z353,(R Z7185 u74 74),Z353,Z353⟩,⟨(R u96 Z1602 96),(R Z7682 u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z3153 u121 121),Z4516⟩,⟨⟨(R Z670 u69 69),Z7305,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1990,Z3462,Z4994⟩,⟨⟨(R u118 Z1140 118),(R Z7433 u85 85),(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2310,Z3823,(R Z6798 u101 101)⟩⟩,⟨⟨⟨Z160,(R Z7001 u101 101),Z160,Z160⟩,⟨(R u96 Z1452 96),(R (R (R Z7580 u83 83) u89 89) u101 101),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u118 (R u116 Z2879 116) 118),Z4234⟩,⟨⟨Z472,(R Z7208 u74 74),Z472,Z472⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7710 u89 89) u101 101),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3222,Z4562⟩,⟨⟨Z761,(R Z7333 u85 85),Z761,Z761⟩,(R u48 Z2048 48),Z3543,(R Z6179 u74 74)⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z7464 u101 101),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,(R u112 (R u110 Z2386 110) 112),Z3873,Z6844⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),(R Z7083 u85 85),(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7611 u83 83) u101 101),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z3018,Z4350⟩,⟨⟨Z544,(R (R Z7235 u74 74) u85 85),Z544,Z544⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7752,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3335,Z4656⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z7362 u101 101),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,Z2156,Z3639,Z6541⟩,⟨⟨Z1255,(R Z7500 u83 83),Z1255,Z1255⟩,(R u48 (R Z2471 u46 46) 48),Z4004,(R Z6903 u74 74)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7130,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1558 96),(R Z7649 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z3082,Z4434⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z7265 u74 74) u101 101),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u5 Z1875 5),(R Z7817 u101 101),(R u5 Z1875 5),(R u5 Z1875 5)⟩,Z3424,Z4730⟩,⟨⟨(R u116 Z1028 116),(R (R Z7412 u83 83) u89 89),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2235,Z3699,(R (R Z6756 u74 74) u101 101)⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z7521 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u118 (R u113 Z2712 113) 118),Z4084,Z6943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6980 u85 85),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1419 32),Z7565,(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2822,Z4164⟩,⟨⟨Z378,(R (R Z7191 u74 74) u89 89),Z378,Z378⟩,⟨(R u96 Z1606 96),(R Z7690 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z3179 u46 46) u54 54),Z4524⟩,⟨⟨(R Z694 u46 46),Z7311,(R Z694 u46 46),(R Z694 u46 46)⟩,Z2001,Z3488,Z5061⟩,⟨⟨Z1149,(R Z7437 u89 89),Z1149,Z1149⟩,Z2315,Z3852,(R Z6817 u83 83)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z7013 u101 101),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1466,(R Z7590 u83 83),Z1466,Z1466⟩,Z2962,Z4262⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z7214 u74 74),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1723,(R Z7727 u89 89),Z1723,Z1723⟩,Z3255,Z4582⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z7339 u85 85),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3559,(R Z6223 u74 74)⟩,⟨⟨(R u32 Z1218 32),Z7471,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 (R u110 Z2390 110) 112),Z3877,Z6855⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),(R (R Z7099 u83 83) u101 101),(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u32 Z1523 32),(R (R Z7633 u85 85) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z3025 u51 51) u57 57),Z4378⟩,⟨⟨(R Z560 u67 67),(R (R Z7239 u74 74) u89 89),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7772 u101 101),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3352,Z4668⟩,⟨⟨(R Z934 u114 114),(R Z7375 u101 101),(R Z934 u114 114),(R Z934 u114 114)⟩,Z2170,Z3647,Z6716⟩,⟨⟨Z1307,(R (R Z7504 u85 85) u101 101),Z1307,Z1307⟩,(R u50 (R u49 Z2530 49) 50),Z4024,(R Z6907 u74 74)⟩⟩,⟨⟨⟨Z308,Z7136,Z308,Z308⟩,⟨(R u32 Z1573 32),(R Z7653 u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z3105,Z4450⟩,⟨⟨Z622,(R (R Z7271 u74 74) u101 101),Z622,Z622⟩,Z1931,Z3432,Z4743⟩,⟨⟨(R u5 Z1045 5),(R Z7416 u83 83),(R u5 Z1045 5),(R u5 Z1045 5)⟩,(R Z2241 u111 111),Z3706,(R Z6767 u85 85)⟩,⟨⟨Z1371,(R Z7531 u101 101),Z1371,Z1371⟩,(R u118 Z2764 118),Z4104,(R Z6948 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6989 u89 89),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1430 32),(R (R (R Z7570 u83 83) u85 85) u101 101),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R Z2835 u115 115),Z4178⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z7195 u74 74),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1642 32),(R Z7696 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u118 Z3189 118),Z4534⟩,⟨⟨(R u110 Z706 110),(R (R Z7320 u83 83) u85 85),(R u110 Z706 110),(R u110 Z706 110)⟩,(R (R (R Z2027 u101 101) u104 104) u111 111),Z3503,Z5250⟩,⟨⟨Z1161,(R Z7443 u89 89),Z1161,Z1161⟩,(R u110 Z2331 110),Z3859,(R (R Z6821 u85 85) u101 101)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z7036,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1483,(R Z7598 u83 83),Z1483,Z1483⟩,Z2985,Z4286⟩,⟨⟨Z519,(R (R Z7220 u74 74) u83 83),Z519,Z519⟩,⟨(R (R Z1734 u2 2) u33 33),Z7734,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R (R Z3262 u111 111) u128 128),Z4602⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7343 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2131,Z3572,(R Z6353 u85 85)⟩,⟨⟨(R u96 Z1235 96),Z7488,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2405 48),Z3881,(R Z6861 u101 101)⟩⟩,⟨⟨⟨(R u5 Z249 5),(R (R Z7110 u85 85) u101 101),(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u32 Z1534 32),(R (R Z7639 u85 85) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z3047 u115 115) u121 121),Z4400⟩,⟨⟨Z567,(R (R Z7245 u74 74) u89 89),Z567,Z567⟩,⟨Z1827,Z7796,Z1827,Z1827⟩,Z3392,Z4686⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7400 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2203,Z3656,Z6730⟩,⟨⟨Z1316,(R Z7510 u85 85),Z1316,Z1316⟩,(R u116 Z2672 116),Z4042,(R Z6920 u85 85)⟩⟩,⟨⟨⟨(R u5 Z315 5),(R Z7149 u101 101),(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u32 Z1578 32),(R (R Z7660 u85 85) u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z3121,Z4470⟩,⟨⟨(R u5 Z633 5),(R Z7287 u74 74),(R u5 Z633 5),(R u5 Z633 5)⟩,(R u110 Z1968 110),Z3437,Z4927⟩,⟨⟨Z1095,(R (R Z7423 u85 85) u89 89),Z1095,Z1095⟩,(R u48 Z2253 48),Z3735,(R Z6781 u85 85)⟩,⟨⟨Z1377,Z7537,Z1377,Z1377⟩,(R u118 Z2774 118),Z4126,(R (R Z6959 u83 83) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z6994,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u96 Z1445 96),(R (R Z7576 u83 83) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R Z2865 u52 52),Z4204⟩,⟨⟨(R u65 Z447 65),(R (R Z7203 u74 74) u85 85),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1648 96),(R Z7704 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u118 Z3202 118),Z4546⟩,⟨⟨Z735,(R Z7325 u83 83),Z735,Z735⟩,(R u48 Z2039 48),Z3512,Z5603⟩,⟨⟨Z1184,Z7452,Z1184,Z1184⟩,(R u112 (R u110 Z2376 110) 112),Z3866,(R Z6828 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),(R Z7050 u74 74),(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1502,(R (R Z7605 u83 83) u101 101),Z1502,Z1502⟩,(R (R Z2996 u114 114) u121 121),Z4308⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z7229 u74 74) u85 85),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1762 u114 114),(R Z7744 u101 101),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u48 (R u32 Z3284 32) 48),Z4628⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7354 u101 101),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2136,Z3618,(R Z6517 u89 89)⟩,⟨⟨(R u96 Z1242 96),(R Z7494 u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2410 48),Z3984,Z6883⟩⟩,⟨⟨⟨Z284,(R Z7118 u89 89),Z284,Z284⟩,⟨(R u96 Z1548 96),(R Z7643 u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z3074 u52 52),Z4414⟩,⟨⟨Z591,(R Z7256 u74 74),Z591,Z591⟩,⟨(R u116 Z1854 116),(R Z7802 u101 101),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3399,Z4700⟩,⟨⟨Z992,Z7408,Z992,Z992⟩,Z2212,Z3675,Z6738⟩,⟨⟨Z1333,(R (R Z7514 u89 89) u101 101),Z1333,Z1333⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4072,(R Z6934 u85 85)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z7177 u74 74) u89 89),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1582 32),(R (R Z7666 u85 85) u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z3131 u53 53) u57 57),Z4494⟩,⟨⟨(R Z665 u69 69),(R Z7294 u83 83),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1978,Z3454,Z4959⟩,⟨⟨(R u118 Z1134 118),(R Z7427 u85 85),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u48 Z2260 48),Z3762,Z6786⟩,⟨⟨Z1396,(R Z7543 u101 101),Z1396,Z1396⟩,(R u118 (R Z2782 u114 114) 118),Z4138,(R Z6970 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z6975 u85 85),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1412 u83 83) u89 89),Z7550,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R (R Z2813 u51 51) u53 53),Z4154⟩,⟨⟨Z374,(R Z7188 u74 74),Z374,Z374⟩,⟨(R u96 Z1603 96),(R Z7685 u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z3156 u121 121),Z4518⟩,⟨⟨Z671,(R Z7308 u85 85),Z671,Z671⟩,Z1993,Z3464,Z5000⟩,⟨⟨(R u118 Z1141 118),(R Z7434 u89 89),(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2312,Z3829,Z6805⟩⟩,⟨⟨⟨Z161,Z7008,Z161,Z161⟩,⟨(R u96 Z1456 96),(R (R Z7581 u83 83) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2946,Z4246⟩,⟨⟨Z475,(R Z7211 u74 74),Z475,Z475⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7711 u89 89) u101 101),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3236,Z4564⟩,⟨⟨Z762,(R Z7334 u85 85),Z762,Z762⟩,(R u48 Z2050 48),Z3553,(R Z6193 u74 74)⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z7465 u101 101),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R u112 (R u110 Z2387 110) 112),Z3874,Z6846⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),(R Z7087 u101 101),(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7615 u83 83),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R (R Z3020 u51 51) u57 57),Z4358⟩,⟨⟨Z545,(R (R Z7236 u74 74) u85 85),Z545,Z545⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7753,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3337,Z4658⟩,⟨⟨(R Z931 u114 114),(R Z7370 u101 101),(R Z931 u114 114),(R Z931 u114 114)⟩,(R Z2162 u46 46),Z3642,Z6557⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7501 u85 85) u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u113 Z2516 113),Z4010,(R (R Z6904 u74 74) u83 83)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z7133,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1559 96),(R Z7650 u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u116 Z3087 116),Z4442⟩,⟨⟨Z618,(R (R Z7268 u74 74) u101 101),Z618,Z618⟩,(R u5 Z1880 5),Z3427,Z4732⟩,⟨⟨(R u116 Z1030 116),(R Z7413 u83 83),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R (R Z2236 u108 108) u111 111),Z3701,(R Z6761 u74 74)⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R Z7523 u101 101),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u113 Z2718 113),Z4096,Z6945⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6981 u85 85),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u32 Z1424 32),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2823,Z4168⟩,⟨⟨Z379,(R Z7192 u74 74),Z379,Z379⟩,⟨(R u96 Z1607 96),(R Z7693 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z3181 u46 46),Z4526⟩,⟨⟨(R Z695 u46 46),(R Z7312 u101 101),(R Z695 u46 46),(R Z695 u46 46)⟩,Z2022,Z3498,Z5143⟩,⟨⟨Z1155,(R Z7440 u89 89),Z1155,Z1155⟩,(R Z2319 u46 46),Z3854,(R (R Z6818 u85 85) u89 89)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7014 u101 101),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1477,(R Z7593 u83 83),Z1477,Z1477⟩,(R u50 Z2964 50),Z4270⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R (R Z7215 u74 74) u83 83) u85 85),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u50 Z1724 50),(R Z7730 u89 89),(R u50 Z1724 50),(R u50 Z1724 50)⟩,(R (R Z3258 u111 111) u128 128),Z4584⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z7340 u85 85),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3560,(R Z6307 u89 89)⟩,⟨⟨(R u32 Z1221 32),Z7473,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u110 Z2399 110),Z3878,(R Z6856 u101 101)⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),(R (R Z7107 u85 85) u89 89),(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u32 Z1531 32),(R (R Z7634 u85 85) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z3031,Z4392⟩,⟨⟨(R Z562 u67 67),(R (R (R Z7240 u74 74) u89 89) u101 101),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1818,(R Z7773 u101 101),Z1818,Z1818⟩,Z3357,Z4672⟩,⟨⟨Z941,(R Z7376 u101 101),Z941,Z941⟩,(R u110 Z2179 110),Z3649,(R Z6719 u85 85)⟩,⟨⟨Z1312,(R Z7505 u85 85),Z1312,Z1312⟩,(R u50 (R u49 Z2531 49) 50),Z4028,(R (R Z6909 u74 74) u101 101)⟩⟩,⟨⟨⟨Z309,Z7144,Z309,Z309⟩,⟨(R u32 Z1574 32),(R Z7657 u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z3108,Z4454⟩,⟨⟨(R u5 Z627 5),(R Z7274 u74 74),(R u5 Z627 5),(R u5 Z627 5)⟩,(R (R Z1948 u46 46) u54 54),Z3433,Z4904⟩,⟨⟨(R u5 Z1050 5),(R Z7420 u83 83),(R u5 Z1050 5),(R u5 Z1050 5)⟩,(R u48 Z2243 48),Z3708,Z6769⟩,⟨⟨Z1374,Z7532,Z1374,Z1374⟩,(R u118 Z2768 118),Z4110,Z6949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6991 u89 89),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1432 32),(R (R Z7571 u83 83) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R Z2836 u115 115),Z4182⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z7199 u74 74),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1643 96),(R (R Z7697 u89 89) u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u110 Z3190 110),Z4536⟩,⟨⟨(R u110 Z717 110),(R Z7322 u83 83),(R u110 Z717 110),(R u110 Z717 110)⟩,(R (R Z2029 u101 101) u111 111),Z3505,Z5256⟩,⟨⟨Z1164,(R Z7445 u101 101),Z1164,Z1164⟩,Z2340,Z3860,(R Z6822 u85 85)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z7041 u74 74) u85 85),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1484,(R Z7602 u83 83),Z1484,Z1484⟩,Z2988,Z4288⟩,⟨⟨Z522,(R (R Z7224 u74 74) u83 83),Z522,Z522⟩,⟨Z1756,Z7737,Z1756,Z1756⟩,(R u48 (R u32 Z3274 32) 48),Z4610⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7345 u89 89) u101 101),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R Z2133 u121 121),Z3613,(R Z6355 u85 85)⟩,⟨⟨(R u96 Z1236 96),(R (R Z7489 u83 83) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2406 48),Z3886,(R Z6862 u101 101)⟩⟩,⟨⟨⟨Z261,(R Z7111 u85 85),Z261,Z261⟩,⟨(R u32 Z1535 32),(R (R Z7640 u85 85) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z3049 u115 115) u121 121),Z4402⟩,⟨⟨Z568,(R (R Z7247 u74 74) u89 89),Z568,Z568⟩,⟨(R Z1844 u52 52),(R Z7799 u101 101),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3393,Z4688⟩,⟨⟨Z989,Z7401,Z989,Z989⟩,Z2204,Z3663,Z6734⟩,⟨⟨Z1317,(R Z7511 u85 85),Z1317,Z1317⟩,(R u116 Z2673 116),Z4044,Z6922⟩⟩,⟨⟨⟨(R u5 Z316 5),(R Z7150 u101 101),(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u32 Z1579 32),(R (R Z7663 u85 85) u101 101),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z3127 u53 53) u57 57),Z4476⟩,⟨⟨(R u5 Z638 5),(R Z7289 u74 74),(R u5 Z638 5),(R u5 Z638 5)⟩,(R u118 Z1969 118),Z3439,Z4929⟩,⟨⟨Z1096,(R Z7424 u85 85),Z1096,Z1096⟩,(R u48 Z2254 48),Z3756,(R Z6782 u89 89)⟩,⟨⟨Z1380,Z7538,Z1380,Z1380⟩,(R u118 Z2775 118),Z4130,(R (R Z6960 u83 83) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6998,Z141,Z141⟩,⟨(R u96 Z1446 96),(R (R Z7577 u83 83) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2866 u52 52) u54 54),Z4210⟩,⟨⟨(R u65 Z450 65),(R Z7205 u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1649 96),(R (R Z7705 u89 89) u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u110 Z3203 110),Z4548⟩,⟨⟨Z747,(R Z7329 u83 83),Z747,Z747⟩,(R u48 Z2041 48),Z3519,Z5662⟩,⟨⟨Z1194,(R Z7453 u101 101),Z1194,Z1194⟩,(R u112 (R u110 Z2377 110) 112),Z3868,(R (R Z6831 u89 89) u101 101)⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),(R Z7056 u85 85),(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1508,(R (R Z7608 u83 83) u101 101),Z1508,Z1508⟩,(R (R Z2997 u114 114) u121 121),Z4318⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R (R Z7230 u74 74) u85 85) u101 101),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1763 u114 114),(R Z7745 u101 101),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z3320,Z4642⟩,⟨⟨Z883,Z7355,Z883,Z883⟩,Z2144,Z3619,(R Z6519 u89 89)⟩,⟨⟨(R u96 Z1244 96),(R Z7497 u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2411 48),Z3988,(R Z6889 u85 85)⟩⟩,⟨⟨⟨Z287,(R (R Z7120 u89 89) u101 101),Z287,Z287⟩,⟨(R u96 Z1549 96),(R (R Z7644 u85 85) u101 101),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z3075,Z4416⟩,⟨⟨Z599,(R (R Z7257 u74 74) u101 101),Z599,Z599⟩,⟨(R u116 Z1860 116),(R Z7812 u101 101),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3412,Z4702⟩,⟨⟨Z995,Z7409,Z995,Z995⟩,Z2229,Z3680,(R Z6749 u74 74)⟩,⟨⟨Z1348,(R Z7515 u89 89),Z1348,Z1348⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4078,(R Z6935 u89 89)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z7178 u74 74),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1599 96),(R Z7670 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z3133,Z4496⟩,⟨⟨(R Z666 u69 69),(R Z7295 u85 85),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1983,Z3455,Z4971⟩,⟨⟨(R u118 Z1137 118),(R Z7430 u85 85),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u48 Z2261 48),Z3763,Z6790⟩,⟨⟨Z1405,(R Z7544 u101 101),Z1405,Z1405⟩,(R u118 (R Z2783 u114 114) 118),Z4146,(R (R Z6971 u85 85) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z6978 u85 85),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1413,Z7551,Z1413,Z1413⟩,Z2815,Z4158⟩,⟨⟨Z375,(R (R Z7189 u74 74) u83 83),Z375,Z375⟩,⟨(R u96 Z1604 96),(R Z7686 u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z3157 u121 121),Z4520⟩,⟨⟨Z676,(R Z7309 u89 89),Z676,Z676⟩,Z1994,Z3465,Z5001⟩,⟨⟨(R Z1142 u85 85),(R Z7435 u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2313,Z3830,(R (R Z6806 u83 83) u85 85)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z7009 u101 101),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1457 96),(R (R Z7585 u83 83) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2958,Z4254⟩,⟨⟨Z478,(R Z7212 u74 74),Z478,Z478⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7715 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3248,Z4568⟩,⟨⟨Z764,(R (R Z7335 u85 85) u101 101),Z764,Z764⟩,Z2083,Z3555,(R Z6205 u74 74)⟩,⟨⟨(R u32 Z1206 32),(R Z7466 u101 101),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 (R u110 Z2388 110) 112),Z3875,Z6847⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),(R (R Z7095 u83 83) u85 85),(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1520 32),(R Z7616 u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R Z3021 u51 51) u57 57),Z4362⟩,⟨⟨Z557,(R (R Z7237 u74 74) u85 85),Z557,Z557⟩,⟨(R (R Z1814 u67 67) u115 115),Z7763,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3339,Z4662⟩,⟨⟨(R Z932 u114 114),(R Z7373 u101 101),(R Z932 u114 114),(R Z932 u114 114)⟩,(R u110 Z2167 110),Z3644,Z6641⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7502 u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u113 Z2517 113),Z4012,(R (R Z6905 u74 74) u85 85)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z7134,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1560 96),(R Z7651 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u116 Z3093 116),Z4444⟩,⟨⟨(R u5 Z620 5),(R (R Z7269 u74 74) u101 101),(R u5 Z620 5),(R u5 Z620 5)⟩,(R (R Z1892 u33 33) u53 53),Z3428,Z4734⟩,⟨⟨(R u116 Z1031 116),(R Z7414 u83 83),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R (R Z2237 u108 108) u111 111),Z3703,(R Z6763 u74 74)⟩,⟨⟨(R (R Z1358 u74 74) u89 89),Z7524,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u118 Z2762 118),Z4100,(R Z6946 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6982 u89 89),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1425 32),(R (R Z7568 u83 83) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2827,Z4170⟩,⟨⟨Z380,(R Z7193 u74 74),Z380,Z380⟩,⟨(R u96 Z1608 96),(R Z7694 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z3182 u46 46) u54 54),Z4530⟩,⟨⟨(R Z697 u46 46),Z7313,(R Z697 u46 46),(R Z697 u46 46)⟩,(R (R (R Z2024 u101 101) u104 104) u111 111),Z3500,Z5247⟩,⟨⟨Z1159,(R Z7441 u89 89),Z1159,Z1159⟩,(R u110 Z2327 110),Z3855,(R Z6819 u85 85)⟩⟩,⟨⟨⟨Z184,(R Z7015 u101 101),Z184,Z184⟩,⟨Z1480,(R Z7594 u83 83),Z1480,Z1480⟩,Z2965,Z4276⟩,⟨⟨Z512,(R (R Z7217 u74 74) u83 83),Z512,Z512⟩,⟨(R u50 Z1726 50),(R Z7731 u89 89),(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R (R Z3260 u111 111) u128 128),Z4594⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7341 u85 85),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3561,Z6345⟩,⟨⟨(R u96 Z1229 96),Z7484,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2402 48),Z3879,(R Z6859 u101 101)⟩⟩,⟨⟨⟨(R u5 Z218 5),(R Z7108 u85 85),(R u5 Z218 5),(R u5 Z218 5)⟩,⟨(R u32 Z1532 32),(R (R (R Z7635 u85 85) u89 89) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z3032,Z4394⟩,⟨⟨(R Z564 u67 67),(R (R Z7241 u74 74) u89 89),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1822,(R Z7774 u101 101),Z1822,Z1822⟩,Z3359,Z4674⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7380,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R (R Z2186 u74 74) u108 108),Z3651,(R Z6723 u101 101)⟩,⟨⟨Z1313,(R Z7508 u85 85),Z1313,Z1313⟩,(R u50 (R u49 Z2532 49) 50),Z4030,(R Z6910 u74 74)⟩⟩,⟨⟨⟨Z310,(R Z7145 u101 101),Z310,Z310⟩,⟨(R u32 Z1575 32),(R Z7658 u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z3109,Z4458⟩,⟨⟨Z628,(R Z7275 u74 74),Z628,Z628⟩,(R (R Z1950 u46 46) u54 54),Z3434,Z4909⟩,⟨⟨(R u5 Z1056 5),(R Z7421 u83 83),(R u5 Z1056 5),(R u5 Z1056 5)⟩,(R u48 Z2247 48),Z3716,(R Z6771 u101 101)⟩,⟨⟨Z1375,Z7535,Z1375,Z1375⟩,(R u118 Z2769 118),Z4114,(R Z6951 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6992,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1440 96),(R (R Z7574 u83 83) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R Z2839 u115 115),Z4184⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z7201 u74 74),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1644 96),(R Z7702 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u118 (R u110 Z3192 110) 118),Z4538⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z7323 u83 83),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,(R u48 Z2032 48),Z3506,Z5341⟩,⟨⟨Z1167,Z7446,Z1167,Z1167⟩,(R (R Z2347 u101 101) u111 111),Z3861,(R Z6826 u85 85)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z7042 u74 74) u89 89),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1485,(R Z7603 u83 83),Z1485,Z1485⟩,(R (R Z2993 u114 114) u121 121),Z4294⟩,⟨⟨Z531,(R (R (R Z7227 u74 74) u85 85) u89 89),Z531,Z531⟩,⟨(R Z1759 u114 114),Z7739,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u48 (R u32 Z3280 32) 48),Z4614⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7350 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R Z2134 u121 121),Z3615,(R (R Z6405 u83 83) u89 89)⟩,⟨⟨(R u96 Z1238 96),(R (R Z7490 u83 83) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2408 48),Z3976,Z6865⟩⟩,⟨⟨⟨Z262,(R Z7115 u85 85),Z262,Z262⟩,⟨(R u96 Z1546 96),(R (R Z7641 u85 85) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z3051 u115 115) u121 121),Z4404⟩,⟨⟨Z588,(R (R Z7249 u74 74) u101 101),Z588,Z588⟩,⟨(R u116 Z1847 116),(R Z7800 u101 101),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3395,Z4692⟩,⟨⟨Z990,(R Z7403 u101 101),Z990,Z990⟩,Z2205,Z3665,(R Z6736 u85 85)⟩,⟨⟨Z1321,(R Z7512 u89 89),Z1321,Z1321⟩,(R u116 Z2674 116),Z4050,(R Z6924 u101 101)⟩⟩,⟨⟨⟨Z320,(R Z7151 u101 101),Z320,Z320⟩,⟨(R u32 Z1580 32),(R (R Z7664 u85 85) u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z3128 u57 57),Z4488⟩,⟨⟨Z647,(R Z7291 u74 74),Z647,Z647⟩,(R u118 (R u110 Z1970 110) 118),Z3451,Z4935⟩,⟨⟨Z1101,(R Z7425 u85 85),Z1101,Z1101⟩,(R u48 Z2255 48),Z3759,Z6784⟩,⟨⟨Z1381,(R Z7539 u101 101),Z1381,Z1381⟩,(R u118 Z2776 118),Z4134,(R (R Z6963 u83 83) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z158,Z6999,Z158,Z158⟩,⟨(R u96 Z1450 96),(R (R Z7578 u83 83) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u118 (R u116 Z2867 116) 118),Z4224⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z7206 u74 74),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1652 96),(R (R Z7708 u89 89) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u118 (R u110 Z3204 110) 118),Z4550⟩,⟨⟨Z748,(R Z7330 u83 83),Z748,Z748⟩,(R u48 Z2044 48),Z3521,Z5733⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z7460,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u112 (R u110 Z2378 110) 112),Z3869,(R Z6836 u89 89)⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),(R Z7060 u101 101),(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7609 u83 83) u101 101),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2999,Z4326⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7231 u74 74) u85 85),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1765,(R Z7746 u101 101),Z1765,Z1765⟩,Z3328,Z4652⟩,⟨⟨Z894,Z7359,Z894,Z894⟩,Z2145,Z3620,(R Z6521 u89 89)⟩,⟨⟨(R u96 Z1245 96),(R Z7498 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2465 48),Z3996,(R Z6893 u101 101)⟩⟩,⟨⟨⟨Z289,(R Z7125 u89 89),Z289,Z289⟩,⟨(R u96 Z1556 96),(R Z7645 u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z3078 u52 52),Z4426⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z7262 u74 74),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7814 u101 101),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3418,Z4706⟩,⟨⟨Z997,Z7410,Z997,Z997⟩,Z2230,Z3688,(R (R Z6752 u74 74) u85 85)⟩,⟨⟨Z1351,(R Z7519 u89 89),Z1351,Z1351⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4080,(R Z6938 u101 101)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7180 u74 74) u101 101),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1600 96),(R Z7671 u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z3135,Z4506⟩,⟨⟨(R Z668 u69 69),(R Z7296 u89 89),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1988,Z3456,Z4984⟩,⟨⟨Z1138,(R Z7431 u85 85),Z1138,Z1138⟩,Z2295,Z3764,Z6792⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R Z7545 u101 101),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u118 (R Z2785 u114 114) 118),Z4148,(R Z6972 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z6979 u85 85),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1418 32),Z7563,(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2821,Z4162⟩,⟨⟨Z377,(R (R Z7190 u74 74) u85 85),Z377,Z377⟩,⟨(R u96 Z1605 96),(R (R Z7689 u89 89) u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z3158,Z4522⟩,⟨⟨Z692,Z7310,Z692,Z692⟩,Z1996,Z3467,Z5005⟩,⟨⟨Z1148,(R (R Z7436 u89 89) u101 101),Z1148,Z1148⟩,Z2314,Z3831,(R (R Z6810 u83 83) u101 101)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z7012 u101 101),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1458 96),(R (R Z7589 u83 83) u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2959,Z4260⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z7213 u74 74),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1712,(R Z7717 u89 89),Z1712,Z1712⟩,Z3250,Z4578⟩,⟨⟨Z767,(R Z7336 u85 85),Z767,Z767⟩,Z2084,Z3557,(R Z6221 u74 74)⟩,⟨⟨(R u32 Z1209 32),(R Z7467 u101 101),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 (R u110 Z2389 110) 112),Z3876,(R Z6848 u101 101)⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),(R Z7097 u83 83),(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u32 Z1522 32),(R Z7617 u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R Z3023 u51 51) u57 57),Z4370⟩,⟨⟨(R Z559 u67 67),(R (R Z7238 u74 74) u89 89),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7769 u101 101),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3351,Z4666⟩,⟨⟨(R Z933 u114 114),(R Z7374 u101 101),(R Z933 u114 114),(R Z933 u114 114)⟩,(R u110 Z2168 110),Z3645,Z6713⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7503 u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z4022,(R (R Z6906 u74 74) u89 89)⟩⟩,⟨⟨⟨Z300,Z7135,Z300,Z300⟩,⟨Z1572,(R (R Z7652 u85 85) u101 101),Z1572,Z1572⟩,(R (R Z3101 u108 108) u128 128),Z4448⟩,⟨⟨Z621,(R (R Z7270 u74 74) u101 101),Z621,Z621⟩,Z1924,Z3430,Z4737⟩,⟨⟨(R Z1036 u83 83),(R (R Z7415 u83 83) u101 101),(R Z1036 u83 83),(R Z1036 u83 83)⟩,(R (R Z2238 u108 108) u111 111),Z3704,Z6764⟩,⟨⟨Z1360,Z7528,Z1360,Z1360⟩,(R u118 Z2763 118),Z4102,(R Z6947 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z6984 u89 89) u101 101),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1426 32),(R (R Z7569 u83 83) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R Z2834 u115 115),Z4174⟩,⟨⟨Z391,(R (R Z7194 u74 74) u101 101),Z391,Z391⟩,⟨(R u32 Z1640 32),(R Z7695 u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R (R Z3184 u46 46) u54 54),Z4532⟩,⟨⟨Z705,Z7318,Z705,Z705⟩,(R (R (R Z2025 u101 101) u104 104) u111 111),Z3501,Z5248⟩,⟨⟨Z1160,(R Z7442 u89 89),Z1160,Z1160⟩,(R u110 Z2328 110),Z3856,(R Z6820 u85 85)⟩⟩,⟨⟨⟨Z187,Z7035,Z187,Z187⟩,⟨Z1481,(R (R Z7597 u83 83) u101 101),Z1481,Z1481⟩,(R u50 Z2966 50),Z4278⟩,⟨⟨Z518,(R (R (R Z7219 u74 74) u83 83) u101 101),Z518,Z518⟩,⟨(R u50 Z1729 50),(R Z7733 u101 101),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R (R Z3261 u111 111) u128 128),Z4600⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z7342 u85 85),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R Z2130 u121 121),Z3564,Z6347⟩,⟨⟨(R u96 Z1232 96),Z7487,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2403 48),Z3880,(R Z6860 u101 101)⟩⟩,⟨⟨⟨Z247,(R Z7109 u85 85),Z247,Z247⟩,⟨(R u32 Z1533 32),(R (R Z7636 u85 85) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z3046 u115 115) u121 121),Z4396⟩,⟨⟨Z565,(R (R Z7244 u74 74) u89 89),Z565,Z565⟩,⟨Z1825,(R Z7775 u101 101),Z1825,Z1825⟩,Z3363,Z4680⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7399 u85 85),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2189,Z3652,Z6727⟩,⟨⟨Z1315,(R Z7509 u85 85),Z1315,Z1315⟩,(R u116 Z2671 116),Z4038,(R Z6916 u74 74)⟩⟩,⟨⟨⟨(R u5 Z314 5),(R Z7148 u101 101),(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u32 Z1577 32),(R Z7659 u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z3115,Z4462⟩,⟨⟨(R u5 Z632 5),(R Z7277 u74 74),(R u5 Z632 5),(R u5 Z632 5)⟩,(R u118 (R u110 Z1967 110) 118),Z3436,Z4923⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z7422 u83 83),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,(R u48 Z2249 48),Z3733,(R Z6780 u83 83)⟩,⟨⟨Z1376,Z7536,Z1376,Z1376⟩,(R u118 Z2770 118),Z4116,Z6956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z6993 u101 101),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1444 96),(R (R Z7575 u83 83) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R Z2862 u52 52) u54 54),Z4192⟩,⟨⟨(R u65 Z443 65),(R (R Z7202 u74 74) u83 83),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1645 96),(R Z7703 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u118 (R u110 Z3201 110) 118),Z4542⟩,⟨⟨Z724,(R (R Z7324 u83 83) u101 101),Z724,Z724⟩,(R u48 Z2035 48),Z3508,Z5535⟩,⟨⟨Z1173,Z7450,Z1173,Z1173⟩,(R u112 (R u110 Z2375 110) 112),Z3863,(R Z6827 u85 85)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z7045 u74 74) u101 101),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1486,(R Z7604 u83 83),Z1486,Z1486⟩,(R (R Z2994 u114 114) u121 121),Z4306⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z7228 u74 74) u85 85),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1761 u114 114),(R Z7741 u101 101),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u48 (R u32 Z3283 32) 48),Z4616⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7353,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R Z2135 u121 121),Z3617,(R (R Z6407 u83 83) u89 89)⟩,⟨⟨(R u96 Z1241 96),(R (R Z7493 u83 83) u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2409 48),Z3980,Z6881⟩⟩,⟨⟨⟨Z267,(R Z7117 u85 85),Z267,Z267⟩,⟨(R u96 Z1547 96),(R (R Z7642 u85 85) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z3052,Z4408⟩,⟨⟨Z590,(R Z7254 u74 74),Z590,Z590⟩,⟨Z1848,(R Z7801 u101 101),Z1848,Z1848⟩,Z3397,Z4698⟩,⟨⟨Z991,Z7404,Z991,Z991⟩,Z2209,Z3672,(R Z6737 u89 89)⟩,⟨⟨Z1327,(R Z7513 u89 89),Z1327,Z1327⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4070,Z6930⟩⟩,⟨⟨⟨Z335,(R (R Z7176 u74 74) u85 85),Z335,Z335⟩,⟨(R u32 Z1581 32),(R (R Z7665 u85 85) u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z3130 u53 53) u57 57),Z4492⟩,⟨⟨Z660,Z7293,Z660,Z660⟩,Z1977,Z3452,Z4936⟩,⟨⟨Z1133,(R (R Z7426 u85 85) u101 101),Z1133,Z1133⟩,(R u48 Z2259 48),Z3761,(R Z6785 u101 101)⟩,⟨⟨Z1385,(R Z7542 u101 101),Z1385,Z1385⟩,(R u118 (R Z2781 u114 114) 118),Z4136,(R Z6968 u83 83)⟩⟩⟩,⟨⟨⟨⟨Z159,Z7000,Z159,Z159⟩,⟨(R u96 Z1451 96),(R (R Z7579 u83 83) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u116 Z2873 116),Z4232⟩,⟨⟨Z471,(R (R Z7207 u74 74) u101 101),Z471,Z471⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7709 u89 89) u101 101),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3211,Z4554⟩,⟨⟨Z749,(R (R Z7332 u85 85) u89 89),Z749,Z749⟩,(R u48 Z2045 48),Z3536,(R Z5997 u101 101)⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7461 u101 101),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R u112 (R u110 Z2385 110) 112),Z3872,(R Z6840 u101 101)⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),(R Z7074 u101 101),(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7610 u83 83) u101 101),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z3006,Z4342⟩,⟨⟨Z542,(R (R Z7234 u74 74) u85 85),Z542,Z542⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7747 u101 101),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3333,Z4654⟩,⟨⟨(R u50 Z898 50),Z7360,(R u50 Z898 50),(R u50 Z898 50)⟩,Z2146,Z3632,(R Z6529 u89 89)⟩,⟨⟨(R u96 Z1247 96),(R Z7499 u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2466 48),Z3998,Z6899⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7129 u101 101),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1557 96),(R Z7648 u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u116 Z3080 116),Z4430⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z7264 u74 74),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1873,(R Z7816 u101 101),Z1873,Z1873⟩,Z3420,Z4722⟩,⟨⟨(R Z1015 u52 52),(R (R Z7411 u83 83) u85 85),(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z2231,Z3697,(R (R Z6753 u74 74) u89 89)⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R Z7520 u89 89),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u118 (R u113 Z2708 113) 118),Z4082,Z6942⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7181 u74 74),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1601 96),(R Z7672 u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z3152 u121 121),Z4508⟩,⟨⟨(R Z669 u69 69),(R Z7299 u101 101),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1989,Z3460,Z4992⟩,⟨⟨(R u118 Z1139 118),(R Z7432 u85 85),(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2307,Z3821,(R Z6794 u85 85)⟩,⟨⟨(R (R Z1408 u83 83) u89 89),Z7548,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u118 (R Z2786 u114 114) 118),Z4150,(R Z6973 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19544 ok19544)
