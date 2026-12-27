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
private def s28863 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 927841589735833654) (lf 1204357) (lf 1204357)) (node (lf 3288719401) (lf 74771757154312) (lf 3288719401) (lf 3288719401)) (node (lf 14430134423) (lf 8781541974282720559126) (lf 14430134423) (lf 14430134423)) (lf 3424553)) (node (node (lf 25840603766799) (lf 1144052854756982908) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639541) (lf 9224470992137856385036) (lf 8120639541) (lf 8120639541)) (node (lf 958501) (lf 9224443978236673507354) (lf 958501) (lf 958501)) (lf 3514795)) (node (node (lf 84628054252200188107210760) (lf 7895963155152276619294) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325179) (lf 1071934784022331406) (lf 17114325179) (lf 17114325179)) (node (lf 138555110105268) (lf 135247849472038) (lf 138555110105268) (lf 138555110105268)) (lf 756694357796782104)) (node (node (lf 3557105701) (lf 108856617779233) (lf 3557105701) (lf 3557105701)) (node (lf 12249052440094493409292) (lf 1098987168514752532) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 140204578889967) (lf 1107994367903711282) (lf 140204578889967) (lf 140204578889967)) (lf 878297596123529256))) (node (node (node (lf 40134926082057) (lf 954865386523361338) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653521) (lf 639588115719241740) (lf 11879653521) (lf 11879653521)) (node (lf 5973286937) (lf 738675004102967322) (lf 5973286937) (lf 5973286937)) (lf 3391803)) (node (node (lf 82209907356971112272592904) (lf 6715326490739862650896) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 34638576115755) (lf 693632410759413774) (lf 34638576115755) (lf 34638576115755)) (node (lf 16980467917) (lf 1098968476816850980) (lf 16980467917) (lf 16980467917)) (lf 3424633)) (node (node (lf 6107389979) (lf 9372062974519473537064) (lf 6107389979) (lf 6107389979)) (node (lf 1548473) (lf 1071939182068416532) (lf 1548473) (lf 1548473)) (node (lf 139654621749462) (lf 1098993765584617510) (lf 139654621749462) (lf 139654621749462)) (lf 981874339165716504)) (node (node (lf 31338833174565) (lf 9224011622776840503304) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532684431) (lf 693636809342795798) (lf 131405532684431) (lf 131405532684431)) (node (lf 3350935) (lf 7748524331441874059332) (lf 3350935) (lf 3350935)) (lf 819749701120606252))) (node (node (node (lf 900803498022609028) (lf 1144024267454660680) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64324987297813) (lf 693631313395269644) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855771) (lf 84665751126042) (lf 138003407855771) (lf 138003407855771)) (lf 3260743)) (node (node (lf 46732801187861) (lf 8855139800492854706200) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124061) (lf 78068681326606) (lf 4094124061) (lf 4094124061)) (node (lf 69826438094895) (lf 8781541981979301953572) (lf 69826438094895) (lf 69826438094895)) (lf 3539325)) (node (node (lf 85837127663781805736280076) (lf 78068144414734) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 918844288368394372) (lf 1071946878649925652) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 69827377979451) (lf 107757106135082) (lf 69827377979451) (lf 69827377979451)) (lf 918823944650850332)) (node (node (lf 3959808043) (lf 8781325793804024987656) (lf 3959808043) (lf 3959808043)) (node (lf 120410953392339) (lf 82466190966806) (lf 120410953392339) (lf 120410953392339)) (node (lf 3178773) (lf 9224471024023693590598) (lf 3178773) (lf 3178773)) (lf 927848737299611694))) (node (node (node (lf 3020038157) (lf 1144030864524427348) (lf 3020038157) (lf 3020038157)) (node (lf 34638307581975) (lf 1107962482066276364) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761487) (lf 1125984577425653786) (lf 1761487) (lf 1761487)) (lf 3227987)) (node (node (lf 100615582834835) (lf 7896017195049270280216) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091053) (lf 1107963581577904142) (lf 16980091053) (lf 16980091053)) (node (lf 1974511) (lf 9224480012531250675748) (lf 1974511) (lf 1974511)) (lf 783715955024183312)) (node (node (lf 105014032031895) (lf 882795691481792545) (lf 105014032031895) (lf 105014032031895)) (node (lf 44535120453641) (lf 130849266024468) (lf 44535120453641) (lf 44535120453641)) (node (lf 2072701) (lf 1098993765584617514) (lf 2072701) (lf 2072701)) (lf 837759151492251678)) (node (node (lf 26941189349391) (lf 9002749773083725561864) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704470319301) (lf 1098960780235456534) (lf 134704470319301) (lf 134704470319301)) (lf 3375389) (lf 954870335466537012)))) (node (node (node (node (lf 1597587) (lf 963870386754863158) (lf 1597587) (lf 1597587)) (node (lf 3288702993) (lf 8781532959386884407304) (lf 3288702993) (lf 3288702993)) (node (lf 16577650887) (lf 1098960780235718678) (lf 16577650887) (lf 16577650887)) (lf 3244331)) (node (node (lf 5301854223) (lf 6346364587667236257808) (lf 5301854223) (lf 5301854223)) (node (lf 12416639157) (lf 78068681179150) (lf 12416639157) (lf 12416639157)) (node (lf 16174882985) (lf 90163309232164) (lf 16174882985) (lf 16174882985)) (lf 3285391)) (node (node (lf 10268885128) (lf 6641611579735509680158) (lf 10268885128) (lf 10268885128)) (node (lf 12819226783) (lf 8781596013080202592270) (lf 12819226783) (lf 12819226783)) (node (lf 69827109511255) (lf 1098986069003108390) (lf 69827109511255) (lf 69827109511255)) (lf 878297595049787416)) (node (node (lf 6641602578041397330052) (lf 630578717441228808) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535523139655) (lf 134148203823124) (lf 44535523139655) (lf 44535523139655)) (node (lf 140204578824383) (lf 134148203823154) (lf 140204578824383) (lf 140204578824383)) (lf 900812295390167080))) (node (node (node (lf 1188989886728962057) (lf 981891933633462330) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 32439284441139) (lf 9076437672385918910476) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626206978131) (lf 7748371185964799000602) (lf 67626206978131) (lf 67626206978131)) (lf 3408193)) (node (node (lf 97316511015049) (lf 8043492064049366286352) (lf 97316511015049) (lf 97316511015049)) (node (lf 67623924883483) (lf 8781343811501069385742) (lf 67623924883483) (lf 67623924883483)) (node (lf 16980517037) (lf 891802890870865956) (lf 16980517037) (lf 16980517037)) (lf 3187075)) (node (node (lf 102814874558611) (lf 8043618185729653817398) (lf 102814874558611) (lf 102814874558611)) (node (lf 1614019) (lf 84665214124052) (lf 1614019) (lf 1614019)) (node (lf 139654554370230) (lf 1126030756914511910) (lf 139654554370230) (lf 139654554370230)) (lf 1135014318682636312)) (node (node (lf 10920724719606218145800) (lf 74770146295816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5436465225) (lf 8781343815899115896854) (lf 5436465225) (lf 5436465225)) (node (lf 3178761) (lf 1071964470836281412) (lf 3178761) (lf 3178761)) (lf 927836092177694764))) (node (node (node (lf 221197) (lf 963883583041880142) (lf 221197) (lf 221197)) (node (lf 103366442524836) (lf 738667307521572876) (lf 103366442524836) (lf 103366442524836)) (node (lf 8389369947) (lf 945840589646413850) (lf 8389369947) (lf 8389369947)) (lf 3424585)) (node (node (lf 1243039680132481045) (lf 6420178589958019465240) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107765) (lf 945833992576614414) (lf 8389107765) (lf 8389107765)) (node (lf 140203907735727) (lf 945846087204814884) (lf 140203907735727) (lf 140203907735727)) (lf 3441023)) (node (node (lf 10537353356) (lf 90162369667092) (lf 10537353356) (lf 10537353356)) (node (lf 47834058006599) (lf 2818883604) (lf 47834058006599) (lf 47834058006599)) (node (lf 1702429936701104186) (lf 1107993268392067114) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 981874339434151964)) (node (node (lf 33538124898341) (lf 693629111956094984) (lf 33538124898341) (lf 33538124898341)) (node (lf 981902380672499858) (lf 82468338450454) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3293461) (lf 1108000964973576266) (lf 3293461) (lf 3293461)) (lf 963877534318641198))) (node (node (node (lf 42334217805837) (lf 1080981571400237142) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505322647) (lf 882782497745174540) (lf 135802505322647) (lf 135802505322647)) (node (lf 1695903) (lf 891797393581326362) (lf 1695903) (lf 1695903)) (lf 3391829)) (node (node (lf 118209782161559) (lf 9297978751853001097240) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341807) (lf 78070292037646) (lf 4228341807) (lf 4228341807)) (node (lf 68727597867093) (lf 4966400038) (lf 68727597867093) (lf 68727597867093)) (lf 900809545336029200)) (node (node (lf 12819095707) (lf 1107975676205760545) (lf 12819095707) (lf 12819095707)) (node (lf 13490512069) (lf 107756703334420) (lf 13490512069) (lf 13490512069)) (node (lf 14020102025499227422780) (lf 1126030756914511914) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 954852741804097566)) (node (node (lf 61026049810471) (lf 74771757056008) (lf 61026049810471) (lf 61026049810471)) (node (lf 134154714497220) (lf 891795194289471510) (lf 134154714497220) (lf 134154714497220)) (lf 3408159) (lf 981891933230809140)))) (node (node (node (node (lf 13221568645) (lf 1080963977066709046) (lf 13221568645) (lf 13221568645)) (node (lf 7583703057) (lf 945830694042025992) (lf 7583703057) (lf 7583703057)) (node (lf 1108003719927611542) (lf 9002956946363166375958) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227955)) (node (node (lf 113810124972175) (lf 7600743184681767469072) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622761) (lf 5682272792713718054926) (lf 12416622761) (lf 12416622761)) (node (lf 16107765928) (lf 1107975676205776932) (lf 16107765928) (lf 16107765928)) (lf 3482023)) (node (node (lf 1269787) (lf 7379508364282998194206) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 9224443971639603740686) (lf 516145) (lf 516145)) (node (lf 1684415537923154006) (lf 1107994367903711270) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 878304192119652376)) (node (node (lf 810742502000967812) (lf 639585916427550728) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 43435743043599) (lf 1098993765584617492) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114783935) (lf 1108000964973576242) (lf 17114783935) (lf 17114783935)) (lf 963862690173468712))) (node (node (node (lf 110510650499205) (lf 1144016570873266234) (lf 110510650499205) (lf 110510650499205)) (node (lf 1482805) (lf 76970780164108) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 84665751093274) (lf 50033349713947) (lf 50033349713947)) (lf 3522881)) (node (node (lf 96766755176584) (lf 6420169582758764707864) (lf 96766755176584) (lf 96766755176584)) (node (lf 138001528610971) (lf 738668407033200654) (lf 138001528610971) (lf 138001528610971)) (node (lf 138554573144236) (lf 1098968476816916516) (lf 138554573144236) (lf 138554573144236)) (lf 3277179)) (node (node (lf 120409073901723) (lf 9298113888429124780108) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412161093) (lf 945840589646282772) (lf 46734412161093) (lf 46734412161093)) (node (lf 13872528070710259286072) (lf 108856349179946) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 756694358065217564)) (node (node (lf 12416524453) (lf 5682272789415183171592) (lf 12416524453) (lf 12416524453)) (node (lf 7583965257) (lf 738672805079711766) (lf 7583965257) (lf 7583965257)) (node (lf 3326217) (lf 9076743947946906239044) (lf 3326217) (lf 3326217)) (lf 1080958479508570156))) (node (node (node (lf 352271) (lf 1135020366734786638) (lf 352271) (lf 352271)) (node (lf 134153036538020) (lf 1107962482066243596) (lf 134153036538020) (lf 134153036538020)) (node (lf 6241820701) (lf 1125984577425588250) (lf 6241820701) (lf 6241820701)) (lf 3293515)) (node (node (lf 47830836387863) (lf 7600770210677578252312) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107381) (lf 1125977980355788814) (lf 12685107381) (lf 12685107381)) (node (lf 1144046262788374702) (lf 1125990074983989284) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 734170311808974864)) (node (node (lf 1302559) (lf 82468338409494) (lf 1302559) (lf 1302559)) (node (lf 963883583378350274) (lf 130849265991700) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 140204713140443) (lf 1098987168514752554) (lf 140204713140443) (lf 140204713140443)) (lf 756694358199435294)) (node (node (lf 11879686285) (lf 693629114372014088) (lf 11879686285) (lf 11879686285)) (node (lf 51132995624981) (lf 1107967979624382486) (lf 51132995624981) (lf 51132995624981)) (node (lf 3227927) (lf 1126030756914511946) (lf 3227927) (lf 3227927)) (lf 1135014320159031342))) (node (node (node (lf 112710479126669) (lf 1144031964036055126) (lf 112710479126669) (lf 112710479126669)) (node (lf 135252682399894) (lf 9076689873965052117004) (lf 135252682399894) (lf 135252682399894)) (node (lf 761889) (lf 1071941381092098074) (lf 761889) (lf 761889)) (lf 3391835)) (node (node (lf 963857191877664914) (lf 6863008536317934354460) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228309023) (lf 8781532962685419290638) (lf 4228309023) (lf 4228309023)) (node (lf 8389566517) (lf 135247849406502) (lf 8389566517) (lf 8389566517)) (lf 963877532305375248)) (node (node (lf 855771350710796430) (lf 3355787297) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 110514207752328) (lf 130849266090004) (lf 110514207752328) (lf 110514207752328)) (node (lf 16980549821) (lf 107757106135090) (lf 16980549821) (lf 16980549821)) (lf 981874339568369694)) (node (node (lf 131403519221903) (lf 74770146476040) (lf 131403519221903) (lf 131403519221903)) (node (lf 65426781003847) (lf 1098960780235522070) (lf 65426781003847) (lf 65426781003847)) (lf 3522847) (lf 1135006073083625524)))) (node (node (node (node (lf 1122313) (lf 1144014371850010678) (lf 1122313) (lf 1122313)) (node (lf 16174686383) (lf 1125974681821200392) (lf 16174686383) (lf 16174686383)) (node (lf 5973401625) (lf 9076870023447705403414) (lf 5973401625) (lf 5973401625)) (lf 3391797)) (node (node (lf 113260302041231) (lf 6198817656675055681552) (lf 113260302041231) (lf 113260302041231)) (node (lf 16711622825) (lf 675618012786769934) (lf 16711622825) (lf 16711622825)) (node (lf 16846282987) (lf 891802890870800420) (lf 16846282987) (lf 16846282987)) (lf 3252619)) (node (node (lf 50031738724379) (lf 7379517371482252951582) (lf 50031738724379) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 882787994900283412) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 140204444672215) (lf 134148203823142) (lf 140204444672215) (lf 140204444672215)) (lf 927831143637172248)) (node (node (lf 161631833489447) (lf 7305550239107557474312) (lf 161631833489447) (lf 161631833489447)) (node (lf 12322920481182758551566) (lf 1108019656671526932) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1056889) (lf 1108019656671526962) (lf 1056889) (lf 1056889)) (lf 1135014319756378152))) (node (node (node (lf 110511187435657) (lf 981894680869027912) (lf 110511187435657) (lf 110511187435657)) (node (lf 64325524299827) (lf 675616914885754892) (lf 64325524299827) (lf 64325524299827)) (node (lf 12765696388745191309338) (lf 945840589646381082) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3293509)) (node (node (lf 115459056910483) (lf 7526974227183351070744) (lf 115459056910483) (lf 115459056910483)) (node (lf 137451705688218) (lf 738668409180684302) (lf 137451705688218) (lf 137451705688218)) (node (lf 1957999) (lf 7748515306650433257508) (lf 1957999) (lf 1957999)) (lf 3391869)) (node (node (lf 981886983952621714) (lf 76968632786956) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1459212463857270853) (lf 882795691481792532) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16712114361) (lf 134148203626538) (lf 16712114361) (lf 16712114361)) (lf 819744752848519196)) (node (node (lf 828759099802157192) (lf 675614714251886600) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 50033618231379) (lf 738672807227195414) (lf 50033618231379) (lf 50033618231379)) (node (lf 3408145) (lf 1098987168514785350) (lf 3408145) (lf 3408145)) (lf 837765199141748782))) (node (node (node (lf 614443) (lf 981901277938794580) (lf 614443) (lf 614443)) (node (lf 34638307680295) (lf 76970780344332) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794263) (lf 945840589646479386) (lf 1794263) (lf 1794263)) (lf 3457359)) (node (node (lf 1252047977422454807) (lf 7822194189957278826520) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685058221) (lf 78070291972110) (lf 12685058221) (lf 12685058221)) (node (lf 1974385) (lf 9224317882944665042980) (lf 1974385) (lf 1974385)) (lf 878288798419763216)) (node (node (lf 10551816850933027127318) (lf 891797393312587802) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1646665) (lf 107756703268884) (lf 1646665) (lf 1646665)) (node (lf 1144052860663447770) (lf 130849266286634) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 783715955963707422)) (node (node (lf 12684992653) (lf 738665108229881864) (lf 12684992653) (lf 12684992653)) (node (lf 64327403610133) (lf 891795194289405974) (lf 64327403610133) (lf 64327403610133)) (node (lf 3375385) (lf 9224480037820018114642) (lf 3375385) (lf 3375385)) (lf 900818892459933748))) (node (node (node (lf 918820095555379332) (lf 1144034163059310682) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3825655833) (lf 1098955282677579788) (lf 3825655833) (lf 3825655833)) (node (lf 1925283) (lf 8781596019677272358938) (lf 1925283) (lf 1925283)) (lf 3375457)) (node (node (lf 1253401) (lf 6420223629252828135454) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 7748524301755060109326) (lf 8523341855) (lf 8523341855)) (node (lf 139104933028021) (lf 4966465574) (lf 139104933028021) (lf 139104933028021)) (lf 734172511369134104)) (node (node (lf 270353) (lf 115454224187425) (lf 270353) (lf 270353)) (node (lf 6107553867) (lf 1071964470836232212) (lf 6107553867) (lf 6107553867)) (node (lf 115457138711704186634747966) (lf 1126007667169984562) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 1134996726899245086)) (node (node (lf 130853696299150) (lf 945830694041763848) (lf 130853696299150) (lf 130853696299150)) (node (lf 12618104419557713788950) (lf 7748515298953851863062) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3260711) (lf 837769597188259894))))) (node (node (node (node (node (lf 1335429) (lf 927848737836482614) (lf 1335429) (lf 1335429)) (node (lf 3288719377) (lf 1098953083654127624) (lf 3288719377) (lf 3288719377)) (node (lf 135804116164807) (lf 9076689879462610255894) (lf 135804116164807) (lf 135804116164807)) (lf 3457321)) (node (node (lf 43432789811215) (lf 1144052856904466556) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825541145) (lf 9224479999337111142412) (lf 3825541145) (lf 3825541145)) (node (lf 565285) (lf 9224470999834437779482) (lf 565285) (lf 565285)) (lf 3539297)) (node (node (lf 84628054252200188107194376) (lf 8043537107742221467678) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292335) (lf 1098956382189207566) (lf 12819292335) (lf 12819292335)) (node (lf 136355885252788) (lf 107757106135078) (lf 136355885252788) (lf 136355885252788)) (lf 774708756306296856)) (node (node (lf 3557138469) (lf 1071965570347876385) (lf 3557138469) (lf 3557138469)) (node (lf 13758931085) (lf 1126008766681628692) (lf 13758931085) (lf 13758931085)) (node (lf 17114816759) (lf 1126008766681628722) (lf 17114816759) (lf 17114816759)) (lf 810740302842593320))) (node (node (node (lf 1188972293469110281) (lf 963872585778118714) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16174686377) (lf 639588117866725388) (lf 16174686377) (lf 16174686377)) (node (lf 8120901657) (lf 738675004639838234) (lf 8120901657) (lf 8120901657)) (lf 3506491)) (node (node (lf 82209907429036952849072140) (lf 6862900443329807499280) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 32439015923739) (lf 7305604285601620901902) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980467885) (lf 1107975676205809700) (lf 16980467885) (lf 16980467885)) (lf 3449251)) (node (node (lf 87421711769747) (lf 6862999537914772619308) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548465) (lf 1098960780235292692) (lf 1548465) (lf 1548465)) (node (lf 139654621749430) (lf 1108000964973576230) (lf 139654621749430) (lf 139654621749430)) (lf 1080953530968047640)) (node (node (lf 22542605918217) (lf 693629111150739464) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714383) (lf 7305604289999667413014) (lf 16040714383) (lf 16040714383)) (node (lf 3449251) (lf 8781541999571487998020) (lf 3449251) (lf 3449251)) (lf 837764099630121004))) (node (node (node (lf 900812294115631236) (lf 963882481382768716) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 93091568025198314593222676) (lf 8781343810401557757964) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 137453652033690) (lf 882790193923702810) (lf 137453652033690) (lf 137453652033690)) (lf 3293511)) (node (node (lf 1243022086335823893) (lf 9371648634557661675544) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8389107771) (lf 882783596853903374) (lf 8389107771) (lf 8389107771)) (node (lf 1648379043718479918) (lf 9002902910864219226148) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3359103)) (node (node (lf 85837127663781805736230924) (lf 78073983025166) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 954873085387358340) (lf 1098968476816801812) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 68727731871803) (lf 945863679390810154) (lf 68727731871803) (lf 68727731871803)) (lf 927831143905607708)) (node (node (lf 1342104577880981547) (lf 9002686722688942260232) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 981902380739748034) (lf 82466727837718) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 3195157) (lf 9224480031222948347974) (lf 3195157) (lf 3195157)) (lf 954858789453594670))) (node (node (node (lf 24740957921293) (lf 981902377450422358) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633159703) (lf 1125976880844193804) (lf 65424633159703) (lf 65424633159703)) (node (lf 2089175) (lf 882790194326568986) (lf 2089175) (lf 2089175)) (lf 3277139)) (node (node (lf 118207768879251) (lf 7379517368183718068248) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091037) (lf 1125977980355821582) (lf 16980091037) (lf 16980091037)) (node (lf 16175194289) (lf 3355787302) (lf 16175194289) (lf 16175194289)) (lf 810737552788455440)) (node (node (lf 10671579287) (lf 891802890870751265) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 134148203560980) (lf 48933166964745) (lf 48933166964745)) (node (lf 14020102025499227619420) (lf 1108000964973576234) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 878304192522305566)) (node (node (lf 61026184060967) (lf 9224110701968642834440) (lf 61026184060967) (lf 61026184060967)) (node (lf 134154714497220) (lf 1107967979624415254) (lf 134154714497220) (lf 134154714497220)) (lf 3391773) (lf 963869287243235380)))) (node (node (node (node (lf 106663500726404) (lf 963877534855512118) (lf 106663500726404) (lf 106663500726404)) (node (lf 7583703085) (lf 9224254817156718952456) (lf 7583703085) (lf 7583703085)) (node (lf 14430036119) (lf 1107967979624677398) (lf 14430036119) (lf 14430036119)) (lf 3457327)) (node (node (lf 5301985295) (lf 6420151563962208682000) (lf 5301985295) (lf 5301985295)) (node (lf 12416639145) (lf 78070291791886) (lf 12416639145) (lf 12416639145)) (node (lf 16711753897) (lf 90164919844900) (lf 16711753897) (lf 16711753897)) (lf 3375473)) (node (node (lf 12349284502) (lf 6862972508620426952734) (lf 12349284502) (lf 12349284502)) (node (lf 17114325167) (lf 9224317870850037137422) (lf 17114325167) (lf 17114325167)) (node (lf 69827109511223) (lf 108856617779238) (lf 69827109511223) (lf 69827109511223)) (lf 810737553325326360)) (node (node (lf 810742502202319010) (lf 630578719588712456) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 61028331806795) (lf 135247849668628) (lf 61028331806795) (lf 61028331806795)) (node (lf 17114816703) (lf 135247849668658) (lf 17114816703) (lf 17114816703)) (lf 918826693899681832))) (node (node (node (lf 9740205152083657228297) (lf 1080966176089964602) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 168228903354419) (lf 76968364245004) (lf 168228903354419) (lf 168228903354419)) (node (lf 67626206978123) (lf 9076536759274302636058) (lf 67626206978123) (lf 67626206978123)) (lf 3440961)) (node (node (lf 97316510998665) (lf 9297870661063897497616) (lf 97316510998665) (lf 97316510998665)) (node (lf 94905178124558541550665754) (lf 9076491716680959082510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16174915757) (lf 90164919943204) (lf 16174915757) (lf 16174915757)) (lf 3195259)) (node (node (lf 120407060603027) (lf 9297996782744185028662) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630403) (lf 882790193923571732) (lf 1630403) (lf 1630403)) (node (lf 2039929) (lf 1108019656671526950) (lf 2039929) (lf 2039929)) (lf 1144003925751349272)) (node (node (lf 10920724719606218129416) (lf 74771756908552) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7583965263) (lf 9076491721079005593622) (lf 7583965263) (lf 7583965263)) (node (lf 3211529) (lf 1098986069003157572) (lf 3211529) (lf 3211529)) (lf 954870334929666092))) (node (node (node (lf 352269) (lf 981897979403911246) (lf 352269) (lf 352269)) (node (lf 1098981675520925860) (lf 738667309669056524) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6241869853) (lf 1071941381091835930) (lf 6241869853) (lf 6241869853)) (lf 3457353)) (node (node (lf 1243039680132513813) (lf 6641539518842936737816) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094009373) (lf 1071934784022036494) (lf 4094009373) (lf 4094009373)) (node (lf 132507191861423) (lf 1071946878650236964) (lf 132507191861423) (lf 132507191861423)) (lf 3473791)) (node (node (lf 12617752730) (lf 90168610816020) (lf 12617752730) (lf 12617752730)) (node (lf 179225630408775) (lf 107756703236116) (lf 179225630408775) (lf 179225630408775)) (node (lf 13946306041455445753914) (lf 1126007667169984554) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 981891931620196380)) (node (node (lf 24741897609229) (lf 693629112224530440) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 945838390623125526) (lf 1744981) (lf 1744981)) (node (lf 3326229) (lf 1126015363751493706) (lf 3326229) (lf 3326229)) (lf 981880387217866798))) (node (node (node (lf 9887797121271134814221) (lf 1117010366271782998) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 104465954168982) (lf 7748515293456293724172) (lf 104465954168982) (lf 104465954168982)) (node (lf 2089119) (lf 7748524308352129875994) (lf 2089119) (lf 2089119)) (lf 3359063)) (node (node (lf 100615985488019) (lf 9371765728147973521432) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228341791) (lf 1071934784022134798) (lf 4228341791) (lf 4228341791)) (node (lf 68727597867061) (lf 115454224187430) (lf 68727597867061) (lf 68727597867061)) (lf 918823943845543952)) (node (node (lf 105014031999119) (lf 1125990074983677985) (lf 105014031999119) (lf 105014031999119)) (node (lf 110514274869385) (lf 108856349179924) (lf 110514274869385) (lf 110514274869385)) (node (lf 14020102025498824769596) (lf 1108019656671526954) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 954870333990141982)) (node (node (lf 61026049810447) (lf 1098953083654029320) (lf 61026049810447) (lf 61026049810447)) (node (lf 134154714497220) (lf 82468338548758) (lf 134154714497220) (lf 134154714497220)) (lf 3440927) (lf 1080962877555081268)))) (node (node (node (node (lf 11074117765) (lf 1116992774085738550) (lf 11074117765) (lf 11074117765)) (node (lf 11879702701) (lf 1071931485487448072) (lf 11879702701) (lf 11879702701)) (node (lf 5973401685) (lf 9076743922658138800150) (lf 5973401685) (lf 5973401685)) (lf 3277107)) (node (node (lf 113811198713999) (lf 5829873768000938803216) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622745) (lf 6051207674188580175886) (lf 12416622745) (lf 12416622745)) (node (lf 16644636840) (lf 1125990074983694372) (lf 16644636840) (lf 16644636840)) (lf 3506545)) (node (node (lf 2080612379) (lf 7600869293167915466782) (lf 2080612379) (lf 2080612379)) (node (lf 516129) (lf 82465922400276) (lf 516129) (lf 516129)) (node (lf 1684415537923153974) (lf 1126008766681628710) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 900809545872900120)) (node (node (lf 30239724216359) (lf 639585916695986184) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556239) (lf 1126015363751493652) (lf 61028197556239) (lf 61028197556239)) (node (lf 1148555360443678910) (lf 1126015363751493682) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 981877088682983464))) (node (node (node (lf 92919001325701) (lf 927851485340483656) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339638579237) (lf 945832893064839180) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626072694811) (lf 882790193923670042) (lf 67626072694811) (lf 67626072694811)) (lf 3547567)) (node (node (lf 10403111059) (lf 6715317487938654404632) (lf 10403111059) (lf 10403111059)) (node (lf 104466222637210) (lf 738668407570071566) (lf 104466222637210) (lf 104466222637210)) (node (lf 131957100478636) (lf 1107975676205875236) (lf 131957100478636) (lf 131957100478636)) (lf 3309947)) (node (node (lf 837756402579759250) (lf 74769609531400) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 5167980613) (lf 1098962979258581012) (lf 5167980613) (lf 5167980613)) (node (lf 13872528070710125068344) (lf 4966465578) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 774708756574732316)) (node (node (lf 11342749833) (lf 6051207670890045292552) (lf 11342749833) (lf 11342749833)) (node (lf 5436416017) (lf 738672805616582678) (lf 5436416017) (lf 5436416017)) (node (lf 3391755) (lf 9224317900536851087428) (lf 3391755) (lf 3391755)) (lf 1144008874291871788))) (node (node (node (lf 614415) (lf 1144027565989544014) (lf 614415) (lf 614415)) (node (lf 1499191) (lf 76969169731596) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 882790193923768346) (lf 8389369933) (lf 8389369933)) (lf 3391821)) (node (node (lf 47832447000599) (lf 7895918115857467949080) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107373) (lf 78068681359374) (lf 12685107373) (lf 12685107373)) (node (lf 1080995317913600174) (lf 8781596025174830497828) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 878285499884830736)) (node (node (lf 17044242358287) (lf 1107967979624341526) (lf 17044242358287) (lf 17044242358287)) (node (lf 113263121064130) (lf 134148203528212) (lf 113263121064130) (lf 113263121064130)) (node (lf 140204713140411) (lf 1107994367903711274) (lf 140204713140411) (lf 140204713140411)) (lf 878294296917508126)) (node (node (lf 103915460010125) (lf 7748326140072920563720) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135158341) (lf 1125982378402299926) (lf 64327135158341) (lf 64327135158341)) (node (lf 3277079) (lf 1108019656671526986) (lf 3277079) (lf 3277079)) (lf 1144009973803499566))) (node (node (node (lf 112711552868493) (lf 1144031966183538774) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515577) (lf 9224263826554996965388) (lf 1515577) (lf 1515577)) (node (lf 663585) (lf 1098962979258974234) (lf 663585) (lf 663585)) (lf 3440987)) (node (node (lf 963870386017198226) (lf 7822338307344378200092) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341879) (lf 9002893891570336563214) (lf 8523341879) (lf 8523341879)) (node (lf 68727329169461) (lf 137447141097510) (lf 68727329169461) (lf 68727329169461)) (lf 981874338628845584)) (node (node (lf 270367) (lf 107756703268897) (lf 270367) (lf 270367)) (node (lf 50033081294923) (lf 134148203626516) (lf 50033081294923) (lf 50033081294923)) (node (lf 139105000128700) (lf 1071964470836232242) (lf 139105000128700) (lf 139105000128700)) (lf 981891931754414110)) (node (node (lf 131404458745999) (lf 882780298319052808) (lf 131404458745999) (lf 131404458745999)) (node (lf 47834326425623) (lf 1107967979624480790) (lf 47834326425623) (lf 47834326425623)) (lf 3178789) (lf 1135014320561684532)))) (node (node (node (node (lf 22541666230281) (lf 900822190994817082) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686313) (lf 8781596009781667708936) (lf 11879686313) (lf 11879686313)) (node (lf 5973385289) (lf 9224443976037650251798) (lf 5973385289) (lf 5973385289)) (lf 3424565)) (node (node (lf 113261375783055) (lf 6346391609265000529936) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622809) (lf 675618014397382670) (lf 16711622809) (lf 16711622809)) (node (lf 16980517099) (lf 90164919877668) (lf 16980517099) (lf 16980517099)) (lf 3277175)) (node (node (lf 3959676955) (lf 7600878300367170224158) (lf 3959676955) (lf 3959676955)) (node (lf 1564861) (lf 891795194289242132) (lf 1564861) (lf 1564861)) (node (lf 140204444672183) (lf 135247849668646) (lf 140204444672183) (lf 140204444672183)) (lf 954852741401444376)) (node (node (lf 161631833538599) (lf 639585918843469832) (lf 161631833538599) (lf 161631833538599)) (node (lf 12322920481182758518798) (lf 6051225692985136201750) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1056881) (lf 1126034055449444402) (lf 1056881) (lf 1056881)) (lf 1144006675268616232))) (node (node (node (lf 110512261177481) (lf 1080973872671359048) (lf 110512261177481) (lf 110512261177481)) (node (lf 29140480991253) (lf 9076473701182937939980) (lf 29140480991253) (lf 29140480991253)) (node (lf 16846119123) (lf 1071941381091803162) (lf 16846119123) (lf 16846119123)) (lf 3162439)) (node (node (lf 29139004497941) (lf 7600761203478323494936) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548349) (lf 8781388847497343172622) (lf 1548349) (lf 1548349)) (node (lf 69826572574799) (lf 9002893903664964468772) (lf 69826572574799) (lf 69826572574799)) (lf 3416479)) (node (node (lf 1286173) (lf 891789696731193356) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 891802890870751252) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905708437688) (lf 135247849472042) (lf 136905708437688) (lf 136905708437688)) (lf 837759151358033948)) (node (node (lf 32438747504683) (lf 7231799291609604079624) (lf 32438747504683) (lf 32438747504683)) (node (lf 185823237144659) (lf 7748371183765775745046) (lf 185823237144659) (lf 185823237144659)) (node (lf 3440913) (lf 1107994367903744070) (lf 3440913) (lf 3440913)) (lf 900815593925050414))) (node (node (node (lf 9814001136677396004876) (lf 1117009266760155220) (lf 9814001136677396004876) (lf 9814001136677396004876)) (node (lf 30239992635415) (lf 945832893065019404) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794255) (lf 1071941381091901466) (lf 1794255) (lf 1794255)) (lf 3539279)) (node (node (lf 1252047979033067543) (lf 7600842268271616311320) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058205) (lf 945833992576647182) (lf 12685058205) (lf 12685058205)) (node (lf 1657395039200722992) (lf 9003083054849314373668) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 756694357259911184)) (node (node (lf 10551816850933027127310) (lf 90162772344865) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 44535120453701) (lf 108856349114388) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144052860663447738) (lf 134148203823146) (lf 1144052860663447738) (lf 1144052860663447738)) (lf 878297595452440606)) (node (node (lf 846773498580074636) (lf 738665108498317320) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 64327672045589) (lf 82468338483222) (lf 64327672045589) (lf 64327672045589)) (node (lf 3408153) (lf 9224480053213180903534) (lf 3408153) (lf 3408153)) (lf 918833290969448500))) (node (node (node (lf 918828891648401540) (lf 1144046257687216240) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8120639543) (lf 1107962482066538508) (lf 8120639543) (lf 8120639543)) (node (lf 1597603) (lf 9002956948562189631514) (lf 1597603) (lf 1597603)) (lf 3408225)) (node (node (lf 13745439023113) (lf 6862945487022662680606) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325111) (lf 8781541969884674048014) (lf 12819325111) (lf 12819325111)) (node (lf 136905641074869) (lf 115454224252966) (lf 136905641074869) (lf 136905641074869)) (lf 878287699444989976)) (node (node (lf 1351843) (lf 134148203560993) (lf 1351843) (lf 1351843)) (node (lf 1486237360290627659) (lf 1098986069003108372) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 14093889002893577470014) (lf 108856617779250) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 1135014319085289502)) (node (node (lf 130854635823246) (lf 1098953083654062088) (lf 130854635823246) (lf 130854635823246)) (node (lf 12618104419557713690646) (lf 9002893895968383074326) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3309863) (lf 900819991971561526))))) (node (node (node (node (node (lf 1597573) (lf 954863187500105782) (lf 1597573) (lf 1597573)) (node (lf 7583703087) (lf 1107960283043086344) (lf 7583703087) (lf 7583703087)) (node (lf 118211661586583) (lf 945838390623420438) (lf 118211661586583) (lf 118211661586583)) (lf 3522857)) (node (node (lf 43433863553039) (lf 5756068777307456864272) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639529) (lf 78067875872782) (lf 8120639529) (lf 8120639529)) (node (lf 16712081609) (lf 9224480007033692536858) (lf 16712081609) (lf 16712081609)) (lf 3244399)) (node (node (lf 101715094462601) (lf 9297915704756752678942) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292319) (lf 1107963581578166286) (lf 12819292319) (lf 12819292319)) (node (lf 138554908508340) (lf 945863679390810150) (lf 138554908508340) (lf 138554908508340)) (lf 878296495538143256)) (node (node (lf 1315079681447624741) (lf 115454224449569) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13758922892) (lf 115454224449556) (lf 13758922892) (lf 13758922892)) (node (lf 140204578889919) (lf 115454224449586) (lf 140204578889919) (lf 140204578889919)) (lf 819747502097350696))) (node (node (node (lf 1188989885655154697) (lf 963877535123947578) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 16174686353) (lf 8781289767206029213708) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 7231862351899992031258) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 82209907429036952849072136) (lf 7822131135164449013776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67623924949035) (lf 693632412906897422) (lf 67623924949035) (lf 67623924949035)) (node (lf 15772262573) (lf 1125990074983727140) (lf 15772262573) (lf 15772262573)) (lf 3473785)) (node (node (lf 102815008792731) (lf 7896026217641687826484) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515697) (lf 1107967979624251412) (lf 1515697) (lf 1515697)) (node (lf 136356019486902) (lf 1126015363751493670) (lf 136356019486902) (lf 136356019486902)) (lf 1116982327987077144)) (node (node (lf 26940786663433) (lf 738665108095533064) (lf 26940786663433) (lf 26940786663433)) (node (lf 130855776862350) (lf 693636810953408534) (lf 130855776862350) (lf 130855776862350)) (node (lf 3482023) (lf 9076689904751377694788) (lf 3482023) (lf 3482023)) (lf 900814494413422636))) (node (node (node (lf 900812294652502148) (lf 954876381639639118) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134702591025317) (lf 9002704739286475030540) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241869909) (lf 891797393312661530) (lf 6241869909) (lf 6241869909)) (lf 3342663)) (node (node (lf 1243039678521868309) (lf 6198817661073102192664) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094074925) (lf 891790796242862094) (lf 4094074925) (lf 4094074925)) (node (lf 1648386740299874350) (lf 9076689887159191650340) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3383707)) (node (node (lf 103914386186381) (lf 1071934784021995534) (lf 103914386186381) (lf 103914386186381)) (node (lf 954875284410613892) (lf 1107975676205760532) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69827243499579) (lf 1071964470836232234) (lf 69827243499579) (lf 69827243499579)) (lf 954852741669879836)) (node (node (lf 1417261) (lf 9076473698983914684424) (lf 1417261) (lf 1417261)) (node (lf 963886882651390098) (lf 882787994900414486) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3227925) (lf 1071972167417741386) (lf 3227925) (lf 3227925)) (lf 954870335063883822))) (node (node (node (lf 42333143965709) (lf 981902379597906006) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407757334) (lf 76970780409868) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761439) (lf 7748515301152875118618) (lf 1761439) (lf 1761439)) (lf 3293523)) (node (node (lf 100615985504407) (lf 7600878297068635340824) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564735) (lf 882783596854001678) (lf 1564735) (lf 1564735)) (node (lf 1974449) (lf 107756703268902) (lf 1974449) (lf 1974449)) (lf 819744752043212816)) (node (node (lf 105014032031887) (lf 1071946878649925665) (lf 105014032031887) (lf 105014032031887)) (node (lf 12101460473106039095304) (lf 135247849406484) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 14020102025499227619388) (lf 1126015363751493674) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 900809546275553310)) (node (node (lf 34637770743847) (lf 74769609572360) (lf 34637770743847) (lf 34637770743847)) (node (lf 14295908548) (lf 1125982378402332694) (lf 14295908548) (lf 14295908548)) (lf 3490077) (lf 963877534721294388)))) (node (node (node (node (lf 9463472261) (lf 981884785264377910) (lf 9463472261) (lf 9463472261)) (node (lf 3288670225) (lf 891787497976676360) (lf 3288670225) (lf 3288670225)) (node (lf 16577650839) (lf 1125982378402594838) (lf 16577650839) (lf 16577650839)) (lf 3162419)) (node (node (lf 43433863667727) (lf 6715299469142098378768) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639129) (lf 1071934784021889038) (lf 12416639129) (lf 12416639129)) (node (lf 16644964552) (lf 945846087204519972) (lf 16644964552) (lf 16644964552)) (lf 3441009)) (node (node (lf 101165338640520) (lf 6715425577628246376478) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114325151) (lf 9003083042754686468110) (lf 17114325151) (lf 17114325151)) (node (lf 66528440148023) (lf 945864778902454310) (lf 66528440148023) (lf 66528440148023)) (lf 819744752580083736)) (node (node (lf 774711505958748292) (lf 5534662808028219293704) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 61028331806791) (lf 137447141359636) (lf 61028331806791) (lf 61028331806791)) (node (lf 17114783983) (lf 137447141359666) (lf 17114783983) (lf 17114783983)) (lf 927833893154439208))) (node (node (node (lf 84122371432581) (lf 1116994973108994106) (lf 84122371432581) (lf 84122371432581)) (node (lf 168229171789875) (lf 76968632680460) (lf 168229171789875) (lf 168229171789875)) (node (lf 51133398212635) (lf 9224110711864247484442) (lf 51133398212635) (lf 51133398212635)) (lf 3473729)) (node (node (lf 96766755192972) (lf 5829873772398985314328) (lf 96766755192972) (lf 96766755192972)) (node (lf 94905178124558541550600218) (lf 9224065669270903930894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980222125) (lf 945846087204618276) (lf 16980222125) (lf 16980222125)) (lf 3219847)) (node (node (lf 120409073885339) (lf 9371783759039157452854) (lf 120409073885339) (lf 120409073885339)) (node (lf 1728707) (lf 891797393312530452) (lf 1728707) (lf 1728707)) (node (lf 13872528070710259515448) (lf 1126035154961088550) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 734173611149213724)) (node (node (lf 11879653541) (lf 1098953083653881864) (lf 11879653541) (lf 11879653541)) (node (lf 5436465169) (lf 9224065673668950442006) (lf 5436465169) (lf 5436465169)) (node (lf 3260681) (lf 1107993268392116292) (lf 3260681) (lf 3260681)) (lf 963864889196724268))) (node (node (node (lf 614413) (lf 1080977171206242382) (lf 614413) (lf 614413)) (node (lf 134153036562613) (lf 76968632827916) (lf 134153036562613) (lf 134153036562613)) (node (lf 6241820749) (lf 1098962979258712090) (lf 6241820749) (lf 6241820749)) (lf 3195211)) (node (node (lf 1237015) (lf 6862900447727854010392) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 1098956382188912654) (lf 8389107757) (lf 8389107757)) (node (lf 140203773255855) (lf 1098968476817113124) (lf 140203773255855) (lf 140203773255855)) (lf 3506559)) (node (node (lf 103364630364300) (lf 2818842644) (lf 103364630364300) (lf 103364630364300)) (node (lf 179226167279687) (lf 4966367252) (lf 179226167279687) (lf 179226167279687)) (node (lf 1702428837122097210) (lf 108856617779242) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 1134996726765027356)) (node (node (lf 97318390243469) (lf 693629112761401352) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972369477) (lf 1071939182068547606) (lf 48933972369477) (lf 48933972369477)) (node (lf 3162391) (lf 1099009158747635786) (lf 3162391) (lf 3162391)) (lf 1080959579020197934))) (node (node (node (lf 86321394720901) (lf 1135024764781297750) (lf 86321394720901) (lf 86321394720901)) (node (lf 135252682408119) (lf 9224254819355742208012) (lf 135252682408119) (lf 135252682408119)) (node (lf 1144034166482518174) (lf 9224263834251578359834) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3424599)) (node (node (lf 118209782210711) (lf 7822257240352062128152) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341883) (lf 1098956382189010958) (lf 8523341883) (lf 8523341883)) (node (lf 8121131061) (lf 130849266024486) (lf 8121131061) (lf 8121131061)) (lf 927831143100301328)) (node (node (lf 10671546511) (lf 2818883617) (lf 10671546511) (lf 10671546511)) (node (lf 13490512009) (lf 4966465556) (lf 13490512009) (lf 13490512009)) (node (lf 16980599029) (lf 1126035154961088554) (lf 16980599029) (lf 16980599029)) (lf 963859941058854942)) (node (node (lf 61026049777679) (lf 1107960283042988040) (lf 61026049777679) (lf 61026049777679)) (node (lf 16376307908) (lf 945838390623223830) (lf 16376307908) (lf 16376307908)) (lf 3473695) (lf 1116991674574110772)))) (node (node (node (node (lf 13221601413) (lf 1135007172595253302) (lf 13221601413) (lf 13221601413)) (node (lf 11879702697) (lf 1098953083654324232) (lf 11879702697) (lf 11879702697)) (node (lf 5973401673) (lf 9224317875248083648534) (lf 5973401673) (lf 5973401673)) (lf 3309875)) (node (node (lf 113811198828687) (lf 7379400270195359711248) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622837) (lf 675618011981463566) (lf 16711622837) (lf 16711622837)) (node (lf 1958123) (lf 90163309264932) (lf 1958123) (lf 1958123)) (lf 3539313)) (node (node (lf 32437673631771) (lf 7896017198347805163550) (lf 32437673631771) (lf 32437673631771)) (node (lf 499745) (lf 82466190835732) (lf 499745) (lf 499745)) (node (lf 1684412239320891446) (lf 115454224449574) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 900827138058944536)) (node (node (lf 1324087980348211239) (lf 639585917232857096) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 61028197523471) (lf 1099009158747635732) (lf 61028197523471) (lf 61028197523471)) (node (lf 1056895) (lf 1099009158747635762) (lf 1056895) (lf 1056895)) (lf 1080956280485314600))) (node (node (node (lf 110512261111941) (lf 954873085252239432) (lf 110512261111941) (lf 110512261111941)) (node (lf 33538661834789) (lf 1107962482066096140) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626072629275) (lf 891797393312628762) (lf 67626072629275) (lf 67626072629275)) (lf 3178821)) (node (node (lf 14161207443) (lf 6862891440528599253016) (lf 14161207443) (lf 14161207443)) (node (lf 137451705696443) (lf 7231862345302922264590) (lf 137451705696443) (lf 137451705696443)) (node (lf 138554170245292) (lf 1125990074983792676) (lf 138554170245292) (lf 138554170245292)) (lf 3342715)) (node (node (lf 981871590655615122) (lf 74771757015048) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 5704851525) (lf 1125984577425457172) (lf 5704851525) (lf 5704851525)) (node (lf 16712130805) (lf 115454224252970) (lf 16712130805) (lf 16712130805)) (lf 783715955829489692)) (node (node (lf 11879653513) (lf 675614713446580232) (lf 11879653513) (lf 11879653513)) (node (lf 7583965201) (lf 7231862349700968775702) (lf 7583965201) (lf 7583965201)) (node (lf 3244301) (lf 945864778902487110) (lf 3244301) (lf 3244301)) (lf 810743601377476654))) (node (node (node (lf 352283) (lf 963886879429279828) (lf 352283) (lf 352283)) (node (lf 31339772796967) (lf 882782497342308364) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241755165) (lf 891797393312727066) (lf 6241755165) (lf 6241755165)) (lf 3457357)) (node (node (lf 47832447049751) (lf 9297870665461944008728) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107357) (lf 882783596853936142) (lf 12685107357) (lf 12685107357)) (node (lf 1144046262788145326) (lf 9002956954059747770404) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 734172510832263184)) (node (node (lf 86440483642843358226989070) (lf 1107967980363235350) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 117661167575234) (lf 135247849373716) (lf 117661167575234) (lf 117661167575234)) (node (lf 139105067032763) (lf 1126008766681628714) (lf 139105067032763) (lf 139105067032763)) (lf 774708756708950046)) (node (node (lf 12684992677) (lf 9002704737087451774984) (lf 12684992677) (lf 12684992677)) (node (lf 46734814781461) (lf 82466727870486) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293463) (lf 1126034055449444426) (lf 3293463) (lf 3293463)) (lf 819754099167117364))) (node (node (node (lf 112711552966797) (lf 1080983768276009050) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655861) (lf 945832893065281548) (lf 3825655861) (lf 3825655861)) (node (lf 12987084339227268874272) (lf 1107970178647932954) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3490139)) (node (node (lf 963870386419859607) (lf 9298077833243826683932) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228243487) (lf 9076680867865308987406) (lf 4228243487) (lf 4228243487)) (node (lf 7852433461) (lf 107756703334438) (lf 7852433461) (lf 7852433461)) (lf 1080953530431176720)) (node (node (lf 270365) (lf 108856349114401) (lf 270365) (lf 270365)) (node (lf 5302231115) (lf 137447141163028) (lf 5302231115) (lf 5302231115)) (node (lf 2089087) (lf 1098986069003108402) (lf 2089087) (lf 2089087)) (lf 1080953531370700830)) (node (node (lf 104465417232526) (lf 891787497708011528) (lf 104465417232526) (lf 104465417232526)) (node (lf 65426781003799) (lf 7305793441184017317910) (lf 65426781003799) (lf 65426781003799)) (lf 3162407) (lf 1144013272338382900)))) (node (node (node (node (lf 40133852274697) (lf 918836589504331834) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686289) (lf 9224479997138087886856) (lf 11879686289) (lf 11879686289)) (node (lf 8120901717) (lf 9076897045045469675542) (lf 8120901717) (lf 8120901717)) (lf 3359031)) (node (node (lf 113261375897743) (lf 6420178585559972954128) (lf 113261375897743) (lf 113261375897743)) (node (lf 9150418326558640242840) (lf 8781325797102559870990) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16175161549) (lf 945846087204552740) (lf 16175161549) (lf 16175161549)) (lf 3309943)) (node (node (lf 6107160603) (lf 9297978755151535980574) (lf 6107160603) (lf 6107160603)) (node (lf 1564857) (lf 82468338319380) (lf 1564857) (lf 1564857)) (node (lf 136905775308983) (lf 137447141359654) (lf 136905775308983) (lf 136905775308983)) (lf 963859940656201752)) (node (node (lf 1384489) (lf 8781289765007005958152) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 693636808537489430) (lf 16040714439) (lf 16040714439)) (node (lf 3219847) (lf 1126035154961088562) (lf 3219847) (lf 3219847)) (lf 783720904101576748))) (node (node (node (lf 110512261243017) (lf 1135017068199903304) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987412517) (lf 693631311247785996) (lf 64324987412517) (lf 64324987412517)) (node (lf 14698569883) (lf 1107970178647638042) (lf 14698569883) (lf 14698569883)) (lf 3211591)) (node (node (lf 46731190542357) (lf 7895909108658213191704) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 9002749776382260445198) (lf 4094124085) (lf 4094124085)) (node (lf 69826572574767) (lf 891802891139465252) (lf 69826572574767) (lf 69826572574767)) (lf 3441021)) (node (node (lf 51129237020685) (lf 1071933684510367756) (lf 51129237020685) (lf 51129237020685)) (node (lf 117111747289221) (lf 90164919828500) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056315) (lf 137447141163050) (lf 2056315) (lf 2056315)) (lf 900809546141335580)) (node (node (lf 3154485291) (lf 7305586267904576503816) (lf 3154485291) (lf 3154485291)) (node (lf 185823505580115) (lf 8781388851895389683734) (lf 185823505580115) (lf 185823505580115)) (node (lf 3457297) (lf 1126008766681661510) (lf 3457297) (lf 3457297)) (lf 918829992434565166))) (node (node (node (lf 1155085) (lf 1117009268907638868) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 1071933684510441484) (lf 65424633258023) (lf 65424633258023)) (node (lf 2089179) (lf 1098962979258777626) (lf 2089179) (lf 2089179)) (lf 3162451)) (node (node (lf 1252047979033116695) (lf 6715425574329711493144) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091061) (lf 1071934784022069262) (lf 16980091061) (lf 16980091061)) (node (lf 13577380161132323012656) (lf 9224443983734231646244) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 878294295977984016)) (node (node (lf 10551816850933027094542) (lf 90168610865188) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 48933166964805) (lf 4966400020) (lf 48933166964805) (lf 48933166964805)) (node (lf 1135045110511911098) (lf 135247849668650) (lf 1135045110511911098) (lf 1135045110511911098)) (lf 810737553727979550)) (node (node (lf 1433647) (lf 738665109035188232) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 945838390623158294) (lf 64327135043605) (lf 64327135043605)) (node (lf 3424537) (lf 9224480056511715786868) (lf 3424537) (lf 3424537)) (lf 927840490224205876))) (node (node (node (lf 918828892453707908) (lf 1135043456478969976) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825639465) (lf 1125976880844455948) (lf 3825639465) (lf 3825639465)) (node (lf 15705063586) (lf 9224317877447106904090) (lf 15705063586) (lf 15705063586)) (lf 3440993)) (node (node (lf 31337759301653) (lf 7379454321087469649950) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325103) (lf 9224263827654508593166) (lf 12819325103) (lf 12819325103)) (node (lf 139104664330421) (lf 130849266090022) (lf 139104664330421) (lf 139104664330421)) (lf 734173610880778264)) (node (node (lf 1351717) (lf 135247849406497) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1126007667169984532) (lf 1679437) (lf 1679437)) (node (lf 14093889002893577404478) (lf 1071965570347876402) (lf 14093889002893577404478) (lf 14093889002893577404478)) (lf 1144003926154002462)) (node (node (lf 1450033) (lf 1107960283043020808) (lf 1450033) (lf 1450033)) (node (lf 14430134471) (lf 9076680872263355498518) (lf 14430134471) (lf 14430134471)) (lf 3326247) (lf 900827140072210486))))) (node (node (node (node (node (lf 1335443) (lf 954870335600754742) (lf 1335443) (lf 1335443)) (node (lf 3288703017) (lf 882780298721918984) (lf 3288703017) (lf 3288703017)) (node (lf 135804116164759) (lf 1071939182068842518) (lf 135804116164759) (lf 135804116164759)) (lf 3195179)) (node (node (lf 3154370575) (lf 5829855753602429288464) (lf 3154370575) (lf 3154370575)) (node (lf 8120639513) (lf 78068144308238) (lf 8120639513) (lf 8120639513)) (node (lf 16712081577) (lf 90162772361252) (lf 16712081577) (lf 16712081577)) (lf 3260783)) (node (node (lf 101165338640520) (lf 6420241643651337650206) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114325175) (lf 1125977980356083726) (lf 17114325175) (lf 17114325175)) (node (lf 2023543) (lf 1071964470836232230) (lf 2023543) (lf 2023543)) (lf 783715955561054232)) (node (node (lf 99517413531813) (lf 630578715964833800) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695823) (lf 130849266286612) (lf 1695823) (lf 1695823)) (node (lf 17114816751) (lf 130849266286642) (lf 17114816751) (lf 17114816751)) (lf 837761900606865448))) (node (node (node (lf 1188989886728896521) (lf 981886984287633466) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8855234388183685070992) (lf 9002650696090946486284) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51133398278219) (lf 738675006250450970) (lf 51133398278219) (lf 51133398278219)) (lf 3375425)) (node (node (lf 79724190736521) (lf 7895918111459421437968) (lf 79724190736521) (lf 79724190736521)) (node (lf 67623924949019) (lf 7748326143371455447054) (lf 67623924949019) (lf 67623924949019)) (node (lf 16980517069) (lf 882795691481907236) (lf 16980517069) (lf 16980517069)) (lf 3539321)) (node (node (lf 120407194837147) (lf 8043618184630142189620) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466222612656) (lf 84664945688596) (lf 104466222612656) (lf 104466222612656)) (node (lf 1144050661371592886) (lf 1099009158747635750) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 1134996726496591896)) (node (node (lf 31338833174537) (lf 74769609424904) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465229) (lf 7748326147769501958166) (lf 5436465229) (lf 5436465229)) (node (lf 3547567) (lf 945863679390859332) (lf 3547567) (lf 3547567)) (lf 918828892922937388))) (node (node (node (lf 122893) (lf 963883580894396494) (lf 122893) (lf 122893)) (node (lf 134702859460773) (lf 9224065668171392303116) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869901) (lf 84667361738778) (lf 6241869901) (lf 6241869901)) (lf 3375433)) (node (node (lf 10182981059645553180693) (lf 6346391613663047041048) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 4094074909) (lf 78070291939342) (lf 4094074909) (lf 4094074909)) (node (lf 140203907735759) (lf 9224263839749136498724) (lf 140203907735759) (lf 140203907735759)) (lf 3408255)) (node (node (lf 103364630364300) (lf 1098956383061966862) (lf 103364630364300) (lf 103364630364300)) (node (lf 1630279) (lf 1125990074983677972) (lf 1630279) (lf 1630279)) (node (lf 1702429936701104218) (lf 1098986069003108394) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 963859940924637212)) (node (node (lf 26941055131685) (lf 9224047651573859532808) (lf 26941055131685) (lf 26941055131685)) (node (lf 981901281160872082) (lf 891795194289373206) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3277077) (lf 1098993765584617546) (lf 3277077) (lf 3277077)) (lf 963865988708352046))) (node (node (node (lf 42334217707533) (lf 1080981569252753494) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802102669463) (lf 1107962482066341900) (lf 135802102669463) (lf 135802102669463)) (node (lf 2089167) (lf 9224254827052323602458) (lf 2089167) (lf 2089167)) (lf 3342675)) (node (node (lf 118208171548823) (lf 7896026202248525037592) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341815) (lf 891790796242960398) (lf 4228341815) (lf 4228341815)) (node (lf 2007157) (lf 108856349114406) (lf 2007157) (lf 2007157)) (lf 837759150552727568)) (node (node (lf 10671579279) (lf 1098968476816801825) (lf 10671579279) (lf 10671579279)) (node (lf 12101460473106039078920) (lf 137447141097492) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 114852675792889672658288700) (lf 1108016358136594474) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 927831144039825438)) (node (node (lf 25841409253391) (lf 74770146443272) (lf 25841409253391) (lf 25841409253391)) (node (lf 16376307922) (lf 882787994900512790) (lf 16376307922) (lf 16376307922)) (lf 3359007) (lf 981883685752750132)))) (node (node (node (node (lf 11074084997) (lf 981891933365026870) (lf 11074084997) (lf 11074084997)) (node (lf 7583703081) (lf 9224263824355973709832) (lf 7583703081) (lf 7583703081)) (node (lf 135804116066455) (lf 8781596017478249103382) (lf 135804116066455) (lf 135804116066455)) (lf 3195187)) (node (node (lf 96217938927759) (lf 6862873421732043227152) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622839) (lf 1098956382188765198) (lf 16711622839) (lf 16711622839)) (node (lf 16644964520) (lf 1071946878649942052) (lf 16644964520) (lf 16644964520)) (lf 3457393)) (node (node (lf 12349284488) (lf 6862999530218191224862) (lf 12349284488) (lf 12349284488)) (node (lf 9371806279240076607646) (lf 9076870019049658892302) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 69826975031351) (lf 1098987168514752550) (lf 69826975031351) (lf 69826975031351)) (lf 837759151089598488)) (node (node (lf 810740302977712260) (lf 6051171642093026263048) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 61028197556295) (lf 1071972167417741332) (lf 61028197556295) (lf 61028197556295)) (node (lf 140204310388927) (lf 1098993765584617522) (lf 140204310388927) (lf 140204310388927)) (lf 954870334661230632))) (node (node (node (lf 92918464454789) (lf 1135009371618508858) (lf 92918464454789) (lf 92918464454789)) (node (lf 168229171806259) (lf 76969169551372) (lf 168229171806259) (lf 168229171806259)) (node (lf 67626072694859) (lf 84665214222362) (lf 67626072694859) (lf 67626072694859)) (lf 3506497)) (node (node (lf 96766755192968) (lf 6346382606463792283672) (lf 96766755192968) (lf 96766755192968)) (node (lf 138001394393243) (lf 738668406764765198) (lf 138001394393243) (lf 138001394393243)) (node (lf 138554573144268) (lf 1071946878650040356) (lf 138554573144268) (lf 138554573144268)) (lf 3244411)) (node (node (lf 102815008776339) (lf 8043735281518988918842) (lf 102815008776339) (lf 102815008776339)) (node (lf 1613893) (lf 84667361607700) (lf 1613893) (lf 1613893)) (node (lf 113643749955258445950812216) (lf 107756703334442) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 878288799225069596)) (node (node (lf 101716168319113) (lf 1125974681820758024) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436448841) (lf 738672804811276310) (lf 5436448841) (lf 5436448841)) (node (lf 3293449) (lf 1126007667170033732) (lf 3293449) (lf 3293449)) (lf 981879287706239020))) (node (node (node (lf 221199) (lf 1117005968225271886) (lf 221199) (lf 221199)) (node (lf 134152768102564) (lf 76970780311564) (lf 134152768102564) (lf 134152768102564)) (node (lf 8389369941) (lf 1107970178647670810) (lf 8389369941) (lf 8389369941)) (lf 3244363)) (node (node (lf 30238650343447) (lf 7379409281792660979736) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107741) (lf 1107963581577871374) (lf 8389107741) (lf 8389107741)) (node (lf 1144046262788374734) (lf 1107975676206071844) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3539327)) (node (node (lf 12617752716) (lf 82466190925846) (lf 12617752716) (lf 12617752716)) (node (lf 179226167328839) (lf 115454224154644) (lf 179226167328839) (lf 179226167328839)) (node (lf 1702429936633724986) (lf 945864778902454314) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 1144003926019784732)) (node (node (lf 11879686309) (lf 7305604282303086018568) (lf 11879686309) (lf 11879686309)) (node (lf 51132995625029) (lf 1098960780235423766) (lf 51132995625029) (lf 51132995625029)) (node (lf 3211543) (lf 1108016358136594506) (lf 3211543) (lf 3211543)) (lf 1116988376039227438))) (node (node (node (lf 95118293082253) (lf 1135024766928781398) (lf 95118293082253) (lf 95118293082253)) (node (lf 135252279746710) (lf 891789696999931916) (lf 135252279746710) (lf 135252279746710)) (node (lf 1056861) (lf 945840589646675994) (lf 1056861) (lf 1056861)) (lf 3473751)) (node (node (lf 819742003801809042) (lf 6715326497336932417564) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228309039) (lf 882783597256802318) (lf 4228309039) (lf 4228309039)) (node (lf 66528305913909) (lf 134148203560998) (lf 66528305913909) (lf 66528305913909)) (lf 963859940119330832)) (node (node (lf 12819095695) (lf 130849265991713) (lf 12819095695) (lf 12819095695)) (node (lf 13490495625) (lf 115454224252948) (lf 13490495625) (lf 13490495625)) (node (lf 16980598973) (lf 891820483057057842) (lf 16980598973) (lf 16980598973)) (lf 963877533244899358)) (node (node (lf 91277957943850287122169870) (lf 1125974681820905480) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 1071939182068645910) (lf 1761367) (lf 1761367)) (lf 3490079) (lf 1116999922052169780)))) (node (node (node (node (lf 13221798021) (lf 1135014320695902262) (lf 13221798021) (lf 13221798021)) (node (lf 11879702673) (lf 1107960283043282952) (lf 11879702673) (lf 11879702673)) (node (lf 8120901719) (lf 9003083047152732979222) (lf 8120901719) (lf 8120901719)) (lf 3326259)) (node (node (lf 95668115996815) (lf 7600761199080276983824) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416524441) (lf 675618012249899022) (lf 12416524441) (lf 12416524441)) (node (lf 2056427) (lf 882795691481841700) (lf 2056427) (lf 2056427)) (lf 3211639)) (node (node (lf 50029859676187) (lf 6863008537417445982238) (lf 50029859676187) (lf 50029859676187)) (node (lf 401441) (lf 82466727706644) (lf 401441) (lf 401441)) (node (lf 1684415537855774774) (lf 130849266286630) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 918823944382414872)) (node (node (lf 161631296618535) (lf 7231763262812585050120) (lf 161631296618535) (lf 161631296618535)) (node (lf 12322785372643846045710) (lf 1126030756914511892) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1056893) (lf 1108016358136594482) (lf 1056893) (lf 1056893)) (lf 1116985077504344104))) (node (node (node (lf 92919001391241) (lf 963880282359513160) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538661834773) (lf 675616912738271244) (lf 33538661834773) (lf 33538661834773)) (node (lf 12765696388745191374874) (lf 84667361706010) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3195205)) (node (node (lf 14161240211) (lf 7379400274593406222360) (lf 14161240211) (lf 14161240211)) (node (lf 137451571470490) (lf 7305649321597894688782) (lf 137451571470490) (lf 137451571470490)) (node (lf 138554572898476) (lf 882795691884707876) (lf 138554572898476) (lf 138554572898476)) (lf 3375485)) (node (node (lf 981886983818403986) (lf 738667307118895116) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5704884293) (lf 90162772344852) (lf 5704884293) (lf 5704884293)) (node (lf 16712130745) (lf 130849266090026) (lf 16712130745) (lf 16712130745)) (lf 810737553593761820)) (node (node (lf 12416524425) (lf 675614713715015688) (lf 12416524425) (lf 12416524425)) (node (lf 1728595) (lf 7305649325995941199894) (lf 1728595) (lf 1728595)) (node (lf 3375377) (lf 1071965570347909190) (lf 3375377) (lf 3375377)) (lf 819750800632234030))) (node (node (node (lf 614427) (lf 963886881576763476) (lf 614427) (lf 614427)) (node (lf 31339772698647) (lf 891789696731267084) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369885) (lf 84667361804314) (lf 8389369885) (lf 8389369885)) (lf 3359055)) (node (node (lf 1252030385236410391) (lf 9371657641756916432920) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16980091067) (lf 891790796242894862) (lf 16980091067) (lf 16980091067)) (node (lf 1144045712696787118) (lf 9076743930354720194596) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 734173610343907344)) (node (node (lf 10551681742394114621454) (lf 84665214181402) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 117661570228418) (lf 3355787284) (lf 117661570228418) (lf 117661570228418)) (node (lf 140204578660539) (lf 115454224449578) (lf 140204578660539) (lf 140204578660539)) (lf 878296495940796446)) (node (node (lf 11611185293) (lf 9224065665972369047560) (lf 11611185293) (lf 11611185293)) (node (lf 64327135158293) (lf 882787994900447254) (lf 64327135158293) (lf 64327135158293)) (node (lf 3326231) (lf 1126035154961088586) (lf 3326231) (lf 3326231)) (lf 837768497676632116))) (node (node (node (lf 774704907479523460) (lf 1135026963804553306) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3825655849) (lf 1071933684510703628) (lf 3825655849) (lf 3825655849)) (node (lf 1925315) (lf 1125984577425850394) (lf 1925315) (lf 1925315)) (lf 3318163)) (node (node (lf 963870386419851410) (lf 9298113862040845713436) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341871) (lf 9224254820455253835790) (lf 8523341871) (lf 8523341871)) (node (lf 139104933028053) (lf 108856349179942) (lf 139104933028053) (lf 139104933028053)) (lf 1144003925214478352)) (node (node (lf 270361) (lf 4966400033) (lf 270361) (lf 270361)) (node (lf 6107537483) (lf 107757106135060) (lf 6107537483) (lf 6107537483)) (node (lf 69827243729007) (lf 1107993268392067122) (lf 69827243729007) (lf 69827243729007)) (lf 1116982328389730334)) (node (node (lf 130854635831471) (lf 74771757088776) (lf 130854635831471) (lf 130854635831471)) (node (lf 65426780905495) (lf 882787995303313430) (lf 65426780905495) (lf 65426780905495)) (lf 3211559) (lf 1144021519816441908)))) (node (node (node (node (lf 40134926016521) (lf 927843788759089210) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686381) (lf 6051171644292049518604) (lf 16174686381) (lf 16174686381)) (node (lf 5973385241) (lf 9224480004834669281302) (lf 5973385241) (lf 5973385241)) (lf 3359035)) (node (node (lf 1187857) (lf 6641539514444890226704) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 9076473702282449567758) (lf 1531963) (lf 1531963)) (node (lf 16175161517) (lf 1071946878649974820) (lf 16175161517) (lf 16175161517)) (lf 3408249)) (node (node (lf 50031738740763) (lf 9297996769550045495326) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564849) (lf 945838390622994452) (lf 1564849) (lf 1564849)) (node (lf 140204310192311) (lf 1071972167417741350) (lf 140204310192311) (lf 140204310192311)) (lf 963877532842246168)) (node (node (lf 26940786663461) (lf 9002650693891923230728) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165199) (lf 693636808805924886) (lf 13893165199) (lf 13893165199)) (node (lf 3285391) (lf 891820483325509700) (lf 3285391) (lf 3285391)) (lf 810742501865848876))) (node (node (node (lf 756688309946753156) (lf 1135017070347386952) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 64324987412501) (lf 693631311784656908) (lf 64324987412501) (lf 64324987412501)) (node (lf 16846119067) (lf 1125984577425555482) (lf 16846119067) (lf 16846119067)) (lf 3227975)) (node (node (lf 46732801155093) (lf 8043483061248158040088) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124077) (lf 78068144455694) (lf 4094124077) (lf 4094124077)) (node (lf 62129856700463) (lf 7748524313849688014884) (lf 62129856700463) (lf 62129856700463)) (lf 3506557)) (node (node (lf 85837127663781805736280084) (lf 738668412871671822) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 954875284611965122) (lf 945846087204503572) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 69827377979483) (lf 891820483057057834) (lf 69827377979483) (lf 69827377979483)) (lf 900827138327379996)) (node (node (lf 3959791659) (lf 675614715862499336) (lf 3959791659) (lf 3959791659)) (node (lf 185823505596499) (lf 9076536757075279380502) (lf 185823505596499) (lf 185823505596499)) (node (lf 3490065) (lf 9224317901636362715206) (lf 3490065) (lf 3490065)) (lf 927837191689322542))) (node (node (node (lf 1946296333) (lf 1135023665269669972) (lf 1946296333) (lf 1946296333)) (node (lf 65424633258007) (lf 1098955282677317644) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794207) (lf 1107970178647736346) (lf 1794207) (lf 1794207)) (lf 3195219)) (node (node (lf 87421443301523) (lf 7822230218754297856024) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992669) (lf 1098956382188945422) (lf 12684992669) (lf 12684992669)) (node (lf 1657395039200477232) (lf 9224471005331995918372) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 774708755769425936)) (node (node (lf 87421577519247) (lf 90163309215777) (lf 87421577519247) (lf 87421577519247)) (node (lf 40136939708425) (lf 115454224187412) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144052309766652090) (lf 137447141359658) (lf 1144052309766652090) (lf 1144052309766652090)) (lf 819744752982736926)) (node (node (lf 26941189349415) (lf 738665110645800968) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400518164) (lf 1071939182068580374) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3522841) (lf 954862087988478004))) (node (node (node (lf 1171471) (lf 1144050655733727352) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 9076897039547911536652) (lf 3825639449) (lf 3825639449)) (node (lf 958533) (lf 9076870025646728658970) (lf 958533) (lf 958533)) (lf 3473761)) (node (node (lf 84628054252200188107210772) (lf 7600815249972386922526) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325087) (lf 945833992576909326) (lf 12819325087) (lf 12819325087)) (node (lf 138555110105300) (lf 134148203626534) (lf 138555110105300) (lf 138555110105300)) (lf 878288798956634136)) (node (node (lf 29140078370853) (lf 135247849472033) (lf 29140078370853) (lf 29140078370853)) (node (lf 12249052440094493458500) (lf 108856617779220) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 14093889002893308969022) (lf 1098987168514752562) (lf 14093889002893308969022) (lf 14093889002893308969022)) (lf 783718705078321192)) (node (node (lf 3288719405) (lf 1125974681820938248) (lf 3288719405) (lf 3288719405)) (node (lf 16577650899) (lf 891795194558070806) (lf 16577650899) (lf 16577650899)) (lf 3375401) (lf 918834390481076278))))))
set_option maxRecDepth 524288 in
private def p28863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xda41a94ed18022391a767c26303353b3671b80dc9d9717bc18c4ec98bde188a763c36906a93b161368ec3851a03c2760c3591d7f0f2c7234ebd814e010a75dc19d03193ae61a0834506b20f2c75bc34d1d6b18f41dd4eb387960eea744c15f012d39de1578e769cfb08ac05f83ba9cef0ac41934e4985c6053a34fc69f0d72159a71dc3d7047e39aa716c3290015388600b83448d5b0cac0bd86ac91b7005c0c846bb82f611f22e7c22b0b9e036a356c0131ce114462ba85108d4710c41df469987220d3a348c039015d1a261798e3a8bc7112c2f146839c92236a340c1751c4119fe0bb8e7c870311341c0467d8b2e3a2233bc2911c5919d6145826a8a67166429945318b3214c2296c5990a5905060ba8140827f05d409f414382ea050a2bdc5950af515f62ca857c8af316542bc40a182f20282297c5990a5d15962cb8564814705e405144db8b36136a26fc59b09bd040e0bb810281ff05dc07f410182ee04022b3c5970acd158e2cb85628ad3165c2b446258d0219d22f7c6810bdd185e31286168baf18942eb45cb8c4a172a2d8c6250b61175633b85d48b9319dc2e445af8cee16ba32cc6910cb1195634886548c171a44305466d8d4619b2324c6a30c91016e35d805a8ce31aec33846538d76194a310c6bb0c41171e34485c68b6b1a642da45ab8d5a16aa23ac68308e919ee33f84748cf319f423a462f8cf611d2316c67908e90c6631783188b6718b418c405b8b66016a6f9c3291be5055e0b9815682b305cc0ac415b82e6056a0aac17302a902960bc80a482bb05cc0ae4343802e0d0a2b5c2c90ad539960bc8e769cbf166c72f434186520d021e2c32d07890f0e19683c2867f0ca419f435586560d521a9c32b06a50f1e19683c687930cb41e4418d82f606320c4c17b0311062e0bd818a832305ec0c84df5865239920a6c2df0299180635186008c630c6423a8df50c61189e31383188c670c6431986309d63057c04c4eaf87420d5a756c0a700f53aae053809883f7029c04b41f983f20c7c0fd4ea986b20d32753c1dd1d2d3a9621983bc9d47094c1f78e949d430fdc1a7466f8cb21a44337469b8d121a6a358c6890d61130e1a784c30d0a18fa74fce1503351a1634c86849d3b02cc0af80f69d3702cc0af81389d3300ec04c44c58aee131274bc15f01393a56708819a9d270b7c0a74e91843a02b2303c60703853a3e11280ae9d1b00340a444dd8b361372745c4fd0ae53a2616785689d0f11c40688e7d02b23a162f385d89ccb00447324e8381d23a06146810a9cff125426b43af890a121c021438186620ebc1c045bd88ea16f40ae4e7d8832034407f456b8b2e113c279856a96d708f41208b6a9cf717f40cc4e798d2616fe34085be9cef08441da80a29ceb02d400545e58d0217926f2c32b08f917c619580b51bc9169e2d385f09c37386c26f4e73850205d421180bb01fd180e34886029ce302cc00545dd8d461772362c495099d18ae31583188b77177435185ba8c3b1b1430e45e382ea045c2f181408b7b179c33c45a58b4a16f2345c68b0bcf1b142f34e6f8c1e1a5e35686969cdb08c4735c3bb1cd337dc1154e678bf2184c115418f82f6063a732c36f06811a3e2d2868e8c971a443254e638026002a302c5a70c09398619d83ec9cbf08441da84de8d731aec35c46398cee18e22efc5a70bbd00d601a800a9cbb0ad409c4e5b82be04d2707c0270d5317d42d4c6a90b5117f62fe8e0f0699396612d859c880b10141ab4e57816e002a72ac42f077918ae2d1862a86af0cac1ab41298252002a729c2db02951a8618c86a10c55394616a8e4f85f60c9a726c3251c970c740fa4e49810a020c46448db91a2020446d46298c520c62723c329068538e671c83189c8b05ec0dc434586520d12721c32b0015390612d8b549c7f0a941174df58b4e1a0a490c5950b3224822e7cdf50b9d1a8629885a38b461a822f1c4750bc61aec33d414d80ea0532334c6bb0cd138f666283f319ad38ee13a850f063215fc71cc6270d871b143614e378d5a173a66cccd90862334230cc2430632186435d86289c6b0a9c6974e33892e12ca718c21b05b2061c0ed461b8d46186a717c2d9049538b616c821b064d38ae24b847c9c530bec1594e27877e381670285ce9c4b0ca423e45f79c0a17da703c3f31c0e0d32710c2cf1c41187e362861e9c4714d4292435186560d422bfc5950afd38862cb84570632050c3148e1f8d76178a70ec59b09ba386e18c868f0d2218b2357c6610ba71a64357459f8ba6167c2fc81988cd71b1433546578d161b1432b4e198bf2385e34485d29c2b38341a546438cee190a709c5f30be916862d085fc9c2317f41a78e0f8b4219122cec59d033537be12e8def1c05383632186770bf5382e31e834e9c130d3c703c3bf0c7b18f4702c6ad0cbd193e34c864e9c0709741174e018c6a19722e0c6a90b8137fe12e83f11bf137f61168df70779199633b86648cc71a243314dfb833a06626fcc3bf045e37de33286770c2937d6356860e9be700540054df1833216762fb859d0c1e08ba6f7c19b1bc6183a6f6c22b0c1e16742fb81988be71aa42f94deb847a08b2309c6890c2537a6053809a8ca319dc328464d9bce193231ac6a90c69379e356863c8c131a643044de5880a0f22303c6071bc71ab42fb4de1871e0d3a6efc1e90335) (ReplayFast.packedGroup 6 0x309405b80b51735309661480b317752ed65da80b31849412e5dc80b3184d412658a80b31651411e6e280b718e13b36766822ea08b332405b8c26a087410c05b80b51749410e63780b3180941060ba8177018540fe5c280b7165d176e2d185daa07b2cbc0598b1ca07716042af5039a03a18f47c550378b82183281ac0ad007d1afe1ea90348c4b189435f45df8bbe1b0281ac3d316c540ce14482489af3352c63382a31af140c66fb83be9d9b3b34307502f814e01da816c0f9019140ae1af834a9bf3197c6fc8e370236037235ac6170d6940a60d28626a04f029c0008f55204b3fc40215023821600fa810c217064d407e1f9834e9c170fcc7058f8aa03b0fcc1a6501b829601da80cc05900ae2a8280bc00106da011280ac32305b60b64809c0af00ed4046168824aa01f37dc1dd4aed86be0d32492c2d50295243618384d691bb249448680d111b92a8e5528aa9071e2a8a470caed122a033c4704a9995322a5c1518a9095db035406988ca95130fb41e248df8212237a0ecca89151e08ec57641d183b20744193500d8aea148a544c23d04822a22805c1e915b5402622e84cea00f0db41aa50059c6e036a801c3770779400620783549fff18f41a54ffd854e10cc6fc4ffb847a3fe615384331bf93fde10c81f4968705dc5a146898b2a1a2270dc1791c351a860bb86a09ebf12547af4fdf85ce3f7a132c27704c93f761028fdc9f2f0a2c7cb4ff5801a39c27b4c27f1ed13d560068f548bb7108c2ed4fa588ae3e927d8c4991f613e3e2118f8e8573125415c4f5d892a3d7233ec4570cf919d618186749f830b7c7e04ff38536042a7f8c29702153fbe270848e9fdb0f841e28feb8002391a7f4c31f064a09aa7f3c3f706993f9610981f49fc7004c0eb818c9fc3081426e4fdf857a09d42d94fdd897e13727edc2151fb30c0c0fa461d864a0c8c124426585ee1064069850f03260404132861d0bb1176e14385308207040c1ef86690bb5386e10883b51c353f5e27084ce9fab125427084d09fa7100c1e44fd18aee145a7e7c1b303193f3629a848c9f9714d42474eb59d6a0d3a7a3c3f11e8d3f260ee80968d430a1c21186a09e7b1ae42b4469f9e7a15f2299c69f0a653f1e27385329f8b19e465dc66d07f12d0e06782791d96057259ccb3916860f5465d4b3987a60f5c59c4fc38526043a4b4c97f047a25a2777c0ad1dde02ba7e0c075029d3efe10e80b09f7b0b641244fbb85c2084c0ed4fb9892e157a7dbc4970ada157272dc0011cb53ed61ea83bc86870ca41a146af877a1abc2a64fb387de38227d8c581099d3ebe1fa8df89c770fcc12d8e3a9f5b0fcc12d8df89f570d640ce84929f5308ec11645e18a6a140209fc13f02b2179c2f04fa785f2056a7d2c2cf0acd3e8e29a84929f430e1c04c4f9f8026075c0c84f4d86be3d327cec15f01663e6e0a781329f330db41a94f978512063a7cac2150432123a7c9c211076a13722ddc287084604042dd80a49f23020417a815c9f1f0a1c29741d383aa073c19341cd839a074c1934e8b85ba3a2a7c6c56d0ab53e2e1f983ba95cf2b9c7c58393072a35ea7c5cd87072235f27c4c29303153e1e2758bf095cf2bac573838f15d13e1610b809301593e0e0c88291031906be00781af031d3e060c682d9031d3dfe21783be805303ec0144f7d88b63dee23083c89ef30e142594f7785aa04b40a54f7588d211ac26b4f7384360b4c19345cb8b96199a7b8c3f31c113dbe06e834f0baf175c3224ead814e003475680791edb0b7c0a54eed899e024c268451d8a3a3bb27b5c0b5080e0f127b4c0bb083203fa7b3c29b021d3d9611280b09ec700340a74f61881e0d5a76fc3831dbd3d7e270848d09f212c27aec4e105723aee18584ce8573138426942b789c212ca128c2b706360ae2127c2510642093a0e1cebb03853d6e1cc815b0b4e196a79ecf3d09b93d6630b822c91df0be42be48b391de03444594f578d8615f27aac0a700813d4e14384230a621a9626e868f0d493d4600b818c9e9f04ec2e080ca9e9b0fdc1318e7a9d5b00347564f4b82a2077404e4f4987de0d327a3c25d1d293c360ce8f0c9e8b125423e4f4386fa0cfa7a0c7d309761f3279fc6b90c5d397e72f8e791cc901b6099806d012d16c62d886449e7b1a3c36546bb892e1aea79dc01706813ce601e8297021d3cde22080b7078d3cd61ac84909e670c0c798c28d04d93cbe04e80991e5b085c0584f2b8a561452794c10f01dd18a635c86289e4f079c2ce4f2585fe0aca791c3cb07893c8624c847c9e3f0cb435d4f1d888202dc1e44f1b84be08ba78cc26315313aee0e28eba9e2f0b441594e57865a395a78ac4fd0ab93c4e12e822a9e230f4c5a94f0f8526042a786c231031d3c2e34d85f895cb2b941af89949e13379c7544f0787ea098c06e4f0587e20d32781c01303660db475e4e399c7215f2780c1b1048a063a77fc3ef07753bf60d9836d09213bee1f783549df300340054ed186de3b4277bc00d01593bd621d83c89de71574778c45d0ab53bbe00680449ddb0a3c29d4eeb878e0f0c00083ef1dd33aa47234271901209be138831d04dd3b9e1518e029dcb0f841a24ee384ba26e2770c491091a0a6429d464b86ce192c33d4edd9dba0f1a76fc01506813b7600083449db7379c6f04ed98aea145a76bc4991c493b5610b81f69da7)) (q (ReplayFast.packedGroup 6 0x1648255059a0b2120c84bc0552117015c64d50598906405e825805921153c362b685049bf737ec0c745f7809e425a2e7c5cf07d200042fb825b20b20f54786901701c6285c6ae80fb0096427453d50178002173c2fb905907aa3c3412d83e900b2405c07d804d14c242768588f9e9e1b0fd478683baa0b3173c2fb83e920b22e2c0048b5d0d762e3415290d500a237bc5c3909d20f7077415c50598bee173c1f48009000241641fa8f0d077e016421786bb16cd3c3612d8f0ca0b301645b25045885e3f4482c83be8bef173c1f480090bee346c1fa8ce9169a0f541dd86670d76185c68e9027854a3c6a497c0fb01b517de86783d507d2173c2fb825f07ea0eec3338617045608c47cf88ed80b2013452645f780b233c22e7c8ed0bee0f541f48009125e173c02a8d5d0d76357c1538ea51bee380a2e7c009212a409c0598c7504ba1aec63b8051219a2a942e78c70a04f0024605825d0d76303402882a5219a2a6c6f78c0703ba0e8415c492f87aa0cbc0048bc919d2236405982a30d763474221825108660f9449748ed80ae23b280bc0e313f912de24484b691db17dc1f4800911da405c81380b300b21aec628804d085e28f47da8f9f0cce08c4853502784ba002402c86bb17ca10bc0268fb5146e197c7f18de31bf5405e50980b31e0701646274a1380b22f8a476d0b3016642da46fc29f1f6d236661b80b3179117de2fb903d00aa2d722fbc057217d038e83d90070366038c80b45cf88163aba1f4c3e9019a02e408885f70b9e2364241904491b3173c2fb805921b9173e2fb83e9213e002400385cf2156372c6ab8d1504b643547818dc48b9f17dc02c8ceb21960fa412d909f019a0cbc83d8535214627e483980fb07de08c42e745f787d242ac2fb88d90906334464590e31996435464d48d989060fa406685f700b2014c02688d91562292481389da91b3427c1ea83e9065e03ec87283eb049e236411f8ca091b3033400c80fb11bd17de85583e9019a427c46c85f721c641ec4f48a19142643544fb45f7819a0164026907b13ca096c4ff8989085e17dc7f148d9a156427c1ea83e9019a0cbc00c80fb21d2438c872810907d643b4000804b21de075c7cf8f8311b209340df82d111d943be53b8a4f21aa29f2876c47f1ab543ae0258a22a1d30fa484f80fb00b2013487283d521ce03242e48615045611fc12d8ceea1cf08c411f8f9f14bd439684f83d5065e14d4851907304620fbc06485cb8b960eea871c009000e3d12858c2312161438681b822a8beb03242e085f48bef3ed40ce85f6a16308ac81b80c8a13f0fa406690b1213d437e2418cc8a1bb120c64e50cb88fe358284fd0cb213e432c02c903ea12342447cf50db852e0432865c007001211f424190caa1ab096c8664eb387de3aca865d0cb21aa436659e8059166d43561f4849521a2096c86a90cd08fe2d74217825b16c614d483983ef077e197c0268de3145a066486bc19d1fc543565c390d380b22d82868cb4d219f01645a450cd854a4152865c497215b2e3402c8b6687d3120c1f4466b8cd60fea7fdc3d31ff5371e11d83d51ff10fa685680b3081e3d841f490cb213614d402b847f1b8d432e82190c780b231221f4c009000e0fa423e50c3951e01445b143e9a15a125c7b0840f01660cbc22190c304a2426c86383d500ae43241538433125e14d41f450c980aa357a863c0570a6a11fc5c450c3a136430c29a847f1899431623f8c72a187014402c905f1549430663b805918a142f602c8b28a15b42b4602805917b942b685890ab215a42f486090c3209601645d850c3817200240038f452186301c84a81e9054a167423f8253181214d42048524a18700042178fb50cbe199c6f1861700b201340298a37152e075c7cf8fe31f0608c40ce81ad0456065c12981dd218611fc5f050c38a6a091c19381650a46119c04e50c1a07a42fe02c9048a17b303402c8be4a15b42ac85a90bb215a015c68a50ad881e3d848568535213542ee85a80b3217330dc85bc059185d42d65e490b380b22f02858c111017142be2188d1ca15b42b41ea80571a3a346411f8ff8a15b015c5a650ab8012001c71545f78bee0662854cbc104be33c2853c6171e2541b612f906ca14b096c12f8d22a1470f9484050a180b2413a84fcb5f016e2ca284ecb8707422a2a84dc4670a413c3632f86671bc6185c0cc8f0d1e2518c61e783cd0c6130ae61580b3177d426634d8fd0a12f015455f509597b602cc6235093980e02cc638509184623fe2847c3f5201e3c6a846c05900a62afa845cc2101662ec2844cc4b01662f7a843c57f210b0574841c5a70d9d420629a8502a0ff0664786822aa0fb14d4290507b83660db483c9016a00b09747e84f039aae3c84028804b1b962bfc53a82a51d5e3c0c11783ef1422183c07d9004a04f0db481350799fe6124a83bc2a5187d41d61318198a0e71484838c46706ad41be62480b317b92b6e02c805315b541b65d5825b187941a62b09068a0d70a8c1538ca4a0d308c42824cc3847e330a833c3dd16bd419602b80551a65418e02b80551ab54186190810aa0bf10241cf8356a0bb10241ce83569483012c520505b8096299282cc6650d39415e1538d54a0ab07a42ce505384be3f42828cbeb0166315a827cbd501663102826c00114ca280475e8ae8984b361405b8c569737) (ReplayFast.packedGroup 6 0x416468e4f078906038c08d904c9a27333c08d8c8a8c0f152c827847f21ae0fd412f811b1ffa344c2b68f070c0d152e82784831ff20cac2a580570d76015464d454b8a96015c8644ff980ae3fe2827c47f20c52d1e12d8b468a9710cc2a54ecd82f6003c005433387e6096c1998121023a3b32713c4311bad046e1fa90b30c2a3c6c08d81211c4d4136195804900ae29ec7318cce9e0f0f2c07e4dfb80aa37ea08dc11b1e0d412e35d8c868d6b0a24135454b8a960f2c15386b4a01b06cc007818e9ff301546a64ea588c214a22a5c535054e10cc7528ff90cc2199c11885d30c2e1784117856104a640342a546b5a10243bc1188561045a1ad42a6503d89c21232807c0571a653b9e02b8bb89db3120469c4e6f890632a26fdc0571ab937e602b8d4c9a1f0cd47824cc18c8219143098c938b423c4c6fd8e028c7b18f41a64b7580b22d5a4f7cd7b0d5f016469846079a22343c1fa825f211e125c2b683bb053e197c2ad86971db1038e85580e28beb15b4280433387e637e41df40fd8a0a13fc118852b045639bc28a40e38d5e03f4071833301664302199cbe500b20cca2d9c3f10c0e0eec32f86671bc6185c6fd8f12866730340598c7681c703f407183331b062dd41ea90f31c1617d402c838f19810cce1998c9307aa40e41af83590b66033407e8001090627ba649c0fd215927be64989ef036641e4022433381fa038c2418cc71aaa344c12d8b47009629ca07ec6af01fa0ccc827805920a10cce07e86af000243cc19982a50906412c02c8495212623640e1c1e9038518260ba8ee68667182487980fd207a1abc84a842f1f6a197c3308de70c9e403c1c78332a01f1254844433386960ccc1bd4dfb846208a46fd4ee782ee0312304c0fd0d5e038c301cee70c05181e1f8900f1c05070e3038231045a183c3088de30c12070c0cb4607831e06440ce81c50c0e065a773c05917fe02cc6344603988a02cc5ec40fda07a0f5407e86031dce0144025805920720d641af848319564134868c1b314013b9e81e83d50c063e2c32f8de707e603f47738de11a653b9e07e90f31983125469b460381fa038c69880e30bff01646bd40fda1e640f41ea80fd1f16199c30b85b3090617fc152804b00b208b41188c8b1f3e293a2ffc3d51f16197c6f383f319d2378424a8cec8b670f547c586670c2e197c6f18e371bce0fcc000825b069a066c0cc80db04560374705835906be0774045819d01f208c411d8151070e01140c7809d131d03f607e85b301c6016468545b381c6339a07ec483207a0f5435780e30012001c0008ee704b6434415290d5045e167430786150c22077c0f28e371bc617242e99049033243e40ce8cc1031e08c406480cb01fa03ec0d585ff0c061b0c2d9857f059e1522660cf451981434612d80e319322d1c848cd4d009a295a824c17302ee035a81ec6af2092424402c903ca1234244004800721a23d145b890f716d9434684890f10c2a4124152822f04b6434287cc5950b2e1522824d0910d5e4124879849516c22d7487bc42f071e3dc287ac25b20fd43ce004800708f943c63218665203a0cd47c550e7833a1242848d09101c601645bf509181c62d6a357c0550d5e3fee02b8d5e8d5f419402a84830d5e2d241ea8ff9046201245268f9f190d1abe02a8483212210cc1538dff1ff6439c1ea8ff90d5e08c42b080490bc2328c7cf8a60a1cf015c5ae4ffb80aa3fec23f8ca116c60f547fc804921cd3fee6e38ffb16c543b60b68098a123038c84890eca1df14d427f4faf84be3eba848c0e300920f5424180551a6232648488a56a1db01545ad50e983663f8a872c4311abd43762198dbca1af015c6dd40e3876e038a867c56d095d432e2bb8546a08b0fd482250b1890632aa850c47f090632c280bc05500b231da2fac4971b19038e1f490a11a664284871901707d2120c5b683d50096361c6558a6519f2038c7f18f9f03d228040ce823101f617d40cb50a187d2016480b800916ae0f542418c9501c61aec4f88d3d01f610bc7da865d0b82032402682311f3e294a839c53520e541161319044a08f38141dd5027885e3ed280bc3e9202e34cc02a83e9202e41427ebc4631fad405e1f480572141173e35a854e87d3173c82390dd202e0fa42e79047204e42945a3909f94b641be0268d56a08f41bc80b85cf204e033405c811100b2411c86a90ab1b9541be2e7805900a22bfc24a84e107423abc821c463099d409e2e7902721ba405c1f485cf204e358c12e906f215635941538e030c1e378c024819921ae296a813c0550b9e016482150178b9e30ae67580591a292d1e7cf8fe3168b08c40ce8dec8b9f2d141ea90270b9e0fa45a380cd01720444773848318553b9e12d83f50776197c3338e371bc61a5c30b8f0701b63b3c0cc85171e263c6c0b982eb01fa021c10085951f4e08dc7654c2ba13e328a5a3c4831856405c02b8b470c2a3b9c70182a721612d1e1ea86651d4a2d1a615cca300aa30aa859c3f5216542fe145826ca16717543328f07023a0efa858c009000e38ac652505984be0fd47fe50278b9e0fa482c8b45213a0f542418c9107ea0eec33390ab0c2e409c64950a79562014c64d509f80b2333a84ec483190d2d1e8558cd0968b41642e783e909062d1459b825f07ea438c5a090ab168e0a947e88e6f1e3541662e79058a097))) (q (q (ReplayFast.packedGroup 6 0xd401f403b82ee05d40bc8173115a221c0388fc1007636cc0c688c7118a232c0bf895aa15b05dc0ba817902e6000407180b301d603844b988ad110e0d140388148806b05dc0bc80410da600d2854c0eb001541fe18290be9de33bc4129897112da41fc4a64f1185be0c9c10d8f10a0ff42a44ad86090b8617246f1861520fd42a611d90e10c11424e240897aa11f0494833c2d51c513c4610e803e86d7167c4bc825306d62532778c011001e25cc766c48312b50dae82485cd1c2e1704320860907960f544b980111c8e0d641b5901d12e93afe75f8f8a9d833e2c80e8ec112e5393e02689388b3f094c4b88ef11c9e3b344a7894d0476256c007818f12da06742cf90489d9b393c4b8832d016a253411d8ecd12b5393e4b882531c9d3bc64b882530462393e4a6817702ea43840614db385b6053a694c04d12ed34960bb817502f205cc456802d1125348617a815a9a130a247274cd983d2065a470c56d092e3bc47db454f898a15dc2a748df865605ec46f847c91bb238446e4c67954e2bfc21a8b0a987730ec632cc65086210cc6d74c659b6610d46d34c3b98ce31942178c62985330ec6168c29085e309a61dccd9086a10cc6644c39802e063a358cd29187610d468b46878d0e349461c84351a291a1e3438433085e30da343d0af187d153e2a786b10d0d34166908d051a120f5c5a54d219a423c445a74d2187ba0f546904f7b812e11a404d4f59857a3d3e13e86269e2b08940564efd8456183c6f38fe69cd30c0c10c832691bf003c77e81b3093e06323edc0fb01911ad609d81328d67138425984af05c215ca2a6c3e10789151e2a683cb0d6a151c21290ad19c6001c22c845d08be435c67283e1169233ac1de865d0cce170430b80c9045603e412980f10a5242a22a6c54708b21532328c65109fd15366718007078a33ac35a8547084a116c22f835719ce1acc67890a907e2153407b46b38a8e117483e90ac8a9b0efc1298e688a8f2d243ed8cf3215a237c2a385c90c2a05ec6438fa919c5151e0bd8c8719c608ec2a383cb019642b42a3817b190e338c11d87db19e61acc78a813b000e11e42a684fd05a2156418082b308d604d22a6c7db19e615342fa90ac9e2b11e478a87d68d6704ec3598007053e046487947db82f6321c2a390ad19d21acc21790b319d51ace2a383cb215a338c0bd8c87169208ec3598cf321ae33941f08ceb077a37f432e8f4f21ed1ace856854702f6321c6718b4904761f9c27e84791e2a1564168824908c6419a2a3c54d0a8e33a4856800700060d141e384ff19ca33ac2b68cf3085e21641ea8b488a9b151c0bd8c87000615341a28f588a9b151c8568ce302f6321c27d854d21821f6a2a6d0ad09f613dc5a4847919d2338c0bd8c87000e08ec3f383730fba3dec675842f19e6119c2ac4547800e15341e48ceb0a8e33c48548ce90d6633a42a68007079233ac2a390a919c611e407b80f1051a09b418382fb0272157c6178cf308620a9c41346b388d205b41ab8abf19ce0e441f888468ca30b74124455d860a09b22a3d0ad0a9a41f42ae80070a9a0f24675837d0aea33a42c18cf30a8e10bc359865106f60e1c1ab8ce7071e16346764547885e151a35acce302f64304643455d99c6001c23c85610d6a0a7c849855d19e60a9c2a08c2f10f211ac09c50338a02149416d90328d6b1584003854d079233ac23c86b50aba209c679842f19d11ad62b08479211e33cc2ac83010d6a15848478cf308f21564180854d215a43f487f826d22030a241478500a1ff001c23580f6a1fb15848478cf308f215642a690ad1c4642b40bd82670a3643c428046b5800e15341e48ceb215a42a487e85010d6a149287ec535215942a65e08ce319e209bc85490fca11f001c2a683c919d6338c29e8251211e04d416a82b506020bec29480f719e242a45e090fd87ea2022847c53d04a2338c003854d079233ac85682ff056a0c8416885050796058c2358bc104d614a48478cf0a1f7094415a82ff026943de6718007053e0a9c879c137185d43c616882488a9b338c0bd8c870a9a430611d8b488a9b338c2a690c119d60fbc8568007000611e486b8ce51c8e2d241e583bb0cba199c2e08617019608b409d829f026e30bc153811919e63c543f350d782f64272860d0ad02f6321c00383c721670f847ac454d82f6321c2a6833b1eb3120c672454d88f233a423183ef215a338c00383c719d615342828559046233cc21783bf10f221dc33385411eb11536674846507de001c2b090b319e610bc1df80570cc230bc2e98139053e1532859c56d215b05ec643848119dd4256231855ea1270a7c23c85610a861574679508988b20f1a83cc2a719e5419e671800705120a5414980f3101a149485450598fb21f741a487e2a0a311a407b504f8266117c09b4d459a8a07b46724d1f83ce07ac68f504d87a6419a825c1e703da34da80cc2a513ad3a16742815a96870bc45a14e1b8b36386a036c00100d93ff602990189fbb0eac7ee4ebd801a3af230cc223052206e20d3c1a7034a18627fcc29304953ebe2418c98968b06445a2818c9cb3079c72c4f0785a60aca6fdc56d0ab10cce0bd8e628237046c1998d1380ae181e02a8ce88a972d1c52c411b8906152c303832b1a2637ec08d904b05463ebc847843107aa2d32689c48300ae344c0bd8f071a36) (ReplayFast.packedGroup 6 0x137a01ac473062e0c4c25d869e80631384248402f805a00d40bb817502f205cc4568885060a00ec23288bd005e00c4235817108be11a445f88bb01d603b4457807311720dcc4a8812306ae2602091c17702ea1be41f98e57130903b60bb802d02ea05cc456803b060a00c40b88035005e11ac23480eb02f2221405580ed03ea22c2076c02f02ee05d437c8173115a1bec0dd88b5025e002a075c17502ee22ec4618179110a3c540568e911182088410b88af0976135449e81cb031a2592018c02d007605d40bb8173115a00bc37c86fb215100be0ba817702f22214006802f00623c54248403b82ea05dc01686f902f222140b988ad0df600d404888bb007603ac076815f001622f401888b706a20d2402a8958807705d40bb802d007622bc0bc888502e622b404788b1037a00d201dc17502ee05e40168885014e00ec19081ae807705d40bb802d02e622b4182826a805b00b401d812902460522094c03b005a0c1430f81290256051c0af826a825704a430f812b005a0c140bb817905aa09ac0af81890da61b44746800a8313150c095802d006a05dc0478e8d031104a62a1812b007600d40bb817902520c8c16a8fd9015a15a2094c02d0c3e150c095803b060a00d40bb8625064e3d8c0708129042e085401f461f8a8604ac01d802d006a0c94190828b0c3e3d8c81a461f8c3e189609281468c3f187c04781771ec60626070812982520624005461f82ee05e444481bf111d15a644588890376223a2a1c12b007600b418282df035e3c4416f8f62835f0c940d781da825704ac016403b805a0c1401d828d08e30394135412b81ca3a0201dc00d005a05dc0bc803b014e1b4c01f86d1001603ac23486751bd100ee006802d060a00d40bb803b00de02ac038908f08e20c9c0a282e302e203ac07085431de21c0c7ec812a8a8711dc25a4471806a00b401d80ab211e01bc006830502ee11c409180e10a86002c0fa81288a8739340c4447181560034182803502ee05c40758fd901c204a477881898e0604ae0dd870682531c140dd870881c31c3c388800a807700340168305006a05dc0bc8ef7007e22247ed888b0376423c447402d82ee00b40b98179110e038403788c70156029c01d800d0dfe1bf401a8129119a06ec7ec88c881c305cc0bb802d01c23a4c46340e181c2003c0b98177005a1bfc37e803b006a04ac09488cd0ad242ba095c1c501c2003c0c640e182e605dc01686ff0dfa00ec01a80e108e2231c0c4814f05aa0b8c16d88cd11aa232c0dd88c90ad223140bf89490256150c4af896b047e3edc4b345699ce219d2238c2df03b506260b9817702f2221c01788c50062233c0008f6305aa0b6c4668139119606ec0bf88c91f0a234422c88d306a20d244b140e182f205cc0bb802d110e00d4191821d042e231c46481bb119a3d8c01d817302ee00b437f86fd025100ce1819020805b1d5c7248033005a1d5c0c4828d02e6042c0a780e105be438218ac21d03b506260198037005a0a340e2818905b606341244189838a00cc01c8037005a1d5c741828d007600d40b9818908e20b5418a8911122a243c0dd89091f0a244c1a8862488e31d5c0a74315838a06240b982d5062a1de43bd8905123e04ac0bf894912be08fc15289671f6e25aa18ac2d5038a06240b9831511f605fc0258936862b0b5418d81c5031204442388315062606ec2a185690d6e187c15586d902fe25244b5823f092e259c13685010a36156a36cc17311fa23e44808f8506a223fc312c3491276072c4b14543838a06240b982a50a86257c0bf87510ea604ac48140338eae3a0c146803b006a05e40b988a7029e0b7c16a82e305b6226c451889f0c4a042c36c8011001e00cc1f288991e3a05fc4b582a512bd1b660b981790db21b5c738462582e605e444f88ab0db21b5c0888471062a22942798763025622a42a1875b0c4a159a095c12b00151d8e0b98179113e22ac45284f3001e00cc44c817f0a0a259a3adc4710a860ee421b475780760a34006817902e61d5c36b86d91ce2042a3abc03b051a241c3ab8145006a05cc0558e51064e0c0c44e876303761d6a44ec173006a0034146810b01c23fd485681bb0eb11d5e0b987550eae2272483c03b051a05e40b9806f0dae1b6444ecff5021500ee44e817702f205cc0a4800d014e221c01d828d0ed70384085403b82f205cc36b803a8c371dac3b4800a84871af430d8242913b419c44e802d1eda00d4483890b0636052a870c7550eae002a856c7610ec6002a485c1bd051a05cc3aa8757001603841354907913a05240558f6d02e6052c18d890b03ea241a485c89d0292419c055814b06360a34728803502e607d40df890a913b05240bc8173001a3db444d80352036249418d8323114606ec0fa889ca0cf05dc0bc8173110e42cc0bc817302ee221c01a88c720ce23340dd90ad1191435e10b81f4a1830b5415950b380de3a42857c1bb119142b610b8fd89de3029c0558ef09def00fc1458f109de30c140b880eb1dee002a0d7c289035d167e0bf8c2886d70b6c124403b8db2002a01ac17902e6167c4bc836b129e3bc41e590ad006a03944a683d512e60ca40088e4700721b5c00540358b3e25e41b5894f1de20f2c856817702ea25341ea89730022391c1a2803b01da00d445e83b908be22fa01ac17702f2058c0a480710da2)) (q (ReplayFast.packedGroup 6 0x1c9e3938809019e1db238bc00701de0d4c00183410e1a1c4c38b871b0e3a1c6437e8331069203545fa472781a2034c3af46f98e7a1d1c1a48742858302fc05d8744827f001c001870d0e161c5c38d871d0dfa038437c844d12b20bc406a82c1022a04fa225c8150fe21c9c43b8779105e1d3422582f1019e0b0408a80bb027d2ff60498e4c8b3f05ec3c289130b3e20325b2cbc717a20fc45e549238e02064c38349138f4201bc39c47498f3a01bc39a47318e661cdc398874902fe244a165c2c105960b1c4914b5388ca03bc20842a185420a8c1528b0f82b2420c2bd4ae18b36083c3134ac589de0a042974a0382f609224d6c2fb1e612436003825105fa17c237fc25b0f6d1a8e4b18bbe89ab3fdc26744c380b2041e2a38107121a35247638d530d46130c57083911406359c0fc81ed0f7d130e4868d49098613541b789fc89ab1a8c08384c306b21bfc0bd8ca30a8e068c69d816716a6026404f84d48d47151c083890d1a923b1c6a98d3b09860d64003838708b611a41a586410c26015c627813900a60a7c5708b53045d041e1f78d3b020e358c26183590a8e116456284310d46197c6f3834d1aa6102c4d64ac5961e001c2328459189e04e414f8463098611841f783591a7605ec651854700fe026404e81dd042e0bf40fb84b9158a354c205826f17c6096c3af88191f4e0be459cd0830afd2b161a686410c8a184c2d0822d0302065a083cac508c201340298a6115c210042328eab020d2b1600383c9087a1bfe02b8c4e8987130c1c38d3b02f6328c2a38b65158a2ce46a9804d00a6015c5308ae1189e029c75e819d16e6096c5a98be307de057c7e486fe96e708ec6f64b5384a6096c74e8be29673130c029839f15c12b165628b0f80a62b82562c4c300ae313c562810793fa05ec6518d3b16ca08ec2a3826f17c6096c07d87d5020e1c32562c00708c2189230ec61d02f604ac0fb49a984762d92486c17b0906328a261c3531aa611e4261838f0722359c570890d03ba3dd404e490d89860d4c6a9838f07222b1457085471a76001c4d483c9121a358c0a8816d17c60fcc45149a989860d4c6a9838f1ace11e47eb490d9ace34ec2a3890d08da09bc5f18b0f13512b161a98d531a76151c22c845f121a09bc5f1825b13c320241a487fa89870d4c6a98a031ace130c22c845f108e1d9c562898513c12b162a387bf013a07b457044c39ace0d4c6a9854709861efc0f68ae1013a11942358ac48987359c1a98d53000e07740fc84c307de0f245628d6308d60fcc4c28be28987151c26186ff09b2439a562c0070792211c2368d6302da0fcc5f14a0388f2280c4258b0f158a135a587c0070b0e118c6b683c9085e358a562c1dd1406212c25c8d3b0a8e11e4267885304322b141f784651d2a1d9c12c825b0afe2f8c36684010bde358c2188158958b001c1e4884708da358c18483f303ea05b45f14a0388f2117422c845f09ae211c4c2876713c309bc5f180d51001277610a81f4935b09bc5f189a984b620324d2c38306892436003847901e203dc4c2828d013a09b44868b0e930b001c0788f3301ed26062408c1c92d7001c3824967800e0ff44b2c80306ad258e2418bfc92bf007400d87d909161e0a4acc0c1017e1be24a8c87d10be13bc3f8465182f6093c14986509293001c0018827022e42b249ec21b1c8924ee0038167026a0274099843f05fa24de16b82b4923f20c426087b89227001c0bd8912922b11fc653414982f60522489cc29120204da0a4c149121d244659c8cb919aa0f7459f490f82f632d48358c2c921710d415488269213120c6974907a09a350c1eb8b588d7f1afc6a34905966608ec62e490382f60b4c0ed4901800e43ea47fc24105521f5a47ec21303ed23ee169813691f3120c67a48d39fb21f2a466d0e51ac9232e623842f1891232600382d121f5231e0bd836a8e5f1cbc62448c598e631ec2178c82918700f4722406580c601943d348c188f205ec257821f03b522fe2418c64917b05ec12748b9856a0382017c3a7005d22d626581f68c3b05ec30e453196462d4c12d8b72850b0a1429848b184220292457c323064a0932083c293020d22ae23184d69153116c1ab461f81e2187c07b48a782be03c22f8c13505aa0ad2202c40508b617c2452c0590096293a451c25b113f066c70c80dc913b183c32f8e7c91373b4c2308ec691330b8c0a5488f911e27744f0823f1349223e4478a03048226a2447c23d047626b2444c4992075200e22d83c88ef70f84382476b865a38aa3b1c47f1a811d6e64e87578906350a397cc7d054a3162388c8011006002a384c35f20711c1684483c48dff38440cb46fb85a20c9a36cc0731f7d1a7e00b818d1e7612ac24844b79d1612da317c1671e5d18960af8e9d01e2187e146810e8bfb1b940c986e0867b000419e45d7801e3f3a2b4c3590685150e0d184d59c1e0662239c5fd03350cf619e83c688e3068c0cb436586d240021a8c36f1dbd0c5e09a82b28627175c1a641af958e2b2c1c78ac48313061c2824149855204be1528c2282570c7418d824882530d041f24123824631a486e8db48247048c6df843518d5048e218842f18d900be1b984470c5e19c421c402d805e0a34016830508e103b61a4836481d70d241cd402d82e605d4016802f1a4a1cb4397828d0ed6002a01dc6010d1a) (ReplayFast.packedGroup 6 0x50c44787d48077137414d828f0e4617f429b82e7084214e414c8295007604fc0a1c68b1dc6271209fc3250bfa0a6c1478295053214e421082e70a6e137401d80af016209cc190870d0faa20044088143011e178a01dcee10e46001c23c817b04e60c84192831d06de0db401d84b909a6133c726846308ba11ac2c3807f014e0f242b982b503b60f8c1c2813902961cc409f844b05961c9c2cb85e503561f5440687ff13860dcc40045e5841e081c3d841ab9cfa2d0c3ba403b83ee13642cf814303261f3410783ab0bca00ec0d545e583261ed40bd8c4f02fe076c3a480a7017630b4573414382f61f5440887b7041e3f7434986950bca18140d5817f0f42076c039805d12261ffc16380bb08aa050a26ec2e7084214e4001817b05320a54147829b04e60c9418e861b0faa20042168045090a204410783ab0352180434684dd1fba12e40fb87b68c3717f429b82e7084214e4003800305320a3c14d8321064a0c74389804506de0db4242861b16a60fb44b549158f7e213425e88528c37245400384790c3607dc267845d0b0e0f2415a83e302721a1c68288588c372454003847909a6186c22e8a891171186e04e800700060f241f18d05108a1f0c30d808d035d2456003847908ca11ac22f84cf079207dc45cc3e31a0a1c6c43087c304ca2152391c00701de11940794713800e02bc4f389ed136a05b407745fd8a6e0b9c2108539000605ec14c8295051e0a6c01f85fd13ce10b43ea891513da393487689b48bfb0a6c0018299007e14dc173800708f20a3c190831d0bfa0264340846508d605b40b3845f090a0d5c15983c90abe31ec34588010ff62024624880c8d1727b41318a048bfb10841478e4d0bfa0a3c2108e4d0b3e0a6c14c8003007e0b9c29c817b052a1a2c3ea87b7010a267c4c7823d13291a2e0bd888f1229167e40081930f7d1366491870c85cf108414c828f05360b9c26c870d0e321b4400f8713090a1c8c3408e4d1246167a340c479064a0c7404d809903ee11ac267459f88f239342698679097e021456544d985ce1a2c2108539000e11e4147829b00361ba437286ed0a6e121437a84d908c611944ec84cf0dee03bc36b8e4d0976033c33c81931799136600d86e5000e05ec1ab80f30dde034c6b3850f0dee117423583c901322d9472681930cf11026204835685cf0c9400c80af0d161084003800308f20a64147829b04e60c8418e895f09b2167c386871907561a0404e86fd03ee05cc25c84cf05ce161c45c42e7841e0b9c15e8e1c8d0311ac740459f864a0064057895f09b22764210820f01621a2c29c800708f205ec14c828f04e60c8418e81770bc611ac0b3845f011e0acc1e4855f0ae638442cf86811096218c3e58879097e1a22340c687034630a22cfc05d10321edc40a859f05ee02ec34045e389b22764210820f0b3601fc02e8539000e11e414c828f04e60c84192831d013a07dc25c84cf0b0e11742b982b5079204e47088e7d100220243af880d0b3e0eac20c85e29cfb05dc2cd800700062d0c3b390ad07560b9c70e4e11857a0b24417495f864a00640578299051e0a6c190831d12be1c343918e111d0239f404e4e81800e11e4232816708be023c15983c90e42248c2af868692bf14dc1928019015e1a2c210853905320a3c14d802112be12143a68e8101a6033c41b84650ec93a061a980071d0202743dd846502da117c0c9883707922d92740c325063a39f627081f69c230c9418e846b013a27ae26481f692bf001c0bd881113b20d5c079886701a6359c287887b08ba0f245b281a304ba2eca345c01908420a54147829b064a1c2c4af80210dc61f64057868b090a1faa345c7dd0e161f540038479064a0c7426c820f0756276407987e301a61a2c3da84d3032612fc5e6468b80fe07dc04784b90eba1374178868b02b9276623c8325063a118c23284cf03ee027248ac6e30fba1ed404d8193010a26423a2c915196119e6383801b0dc110b621689e68bb3057c077442d93d608f44ec4421853238443c685370a72108414d870102ee0a543c1828f0f0a001c0bd82731cfa12143ca859b07563a0407987910e8a10646b381010a1e17642ee879b0bce19e422e846b0f261d444e1842d05e20562740c7950f1a1c043c2800708f205ec23184650f36133c07787510976033c5f78bcd04ba359a73ec00302f601144474e11852a0a643c18539051e0a6c70849c398122ee411e8bea936726cc4dc823d1385108614a82990f060a6c380828f0f0a14e4003817b1c2214dc210835701e61e443a28d670a1e1e6c22e83c916ca386612e8c1997d20fc45f644218a7214dc14c829b051e0a543c18e110f1a1c043c2800708f20c9418e846508c6116407787510f361e4c06782f108421e242428795099e12ec60c8bef085709745e644218b2a1d443c6801902ee0d64210801d0752124436d8e8f00fe02740ae81f70bda179c2f784b90cb218b436688ef08560e62708c4671d4a1c043c2800702f6119c23484610f3603bc39387911adb143c6b3cbf3177e08f460e4d25803a1e224f6c25f04b627b265cc01f0e2532d640687e70452209a63ec2a7054627fa374c01b00421ba263dc9c7137e26dc48589b098d7118c2ac4c65822a2e82627c77f02fe1e72624c349024530b612d825d16491d363c280210ff51d163c280d30f21)))) (q (q (q (ReplayFast.packedGroup 6 0x5cc4bb804d00a624e44a080a71df21b5c09386d4805b01ac4b9802d001e3b32016c02d00d625cc0158979065a03d4005402d92da00b4015897902ee05e40b98001000e02dc05a812112ae253c4b88939009e096c4a08f6f014e0fbc1fb888d114225f47f9846b0a4d03d60bd8ecc80d701ac76880f512b605ec035802b12f200441968121001624e405b8edf12ae0cec0278ead128104860158979065a012400580b712ad03d6015897907c2424a035c06b1265037e3748e9b05aa053a035c17702ea05e403583cb129a03142e185ab004a0d6476f8d28818710f42f2406b92ee01ac1a280151c9d01ae0268383127100ae0bb80c3129e00ac0b98e8d12ea036470b86410b9a17042d485d10b6a25744b9817502f240741ac80df0022005c00a894d1266256c49c90411d26008c0bf8f4300d5037e0bb80c3129e00ac0b98e8d12ea036471b865f1c2e19044ae8ec0818f40741ac8ebe818700ac746897512ba25cc4b6897101be031c0bd895b129a05dc0ba823b0b96030c1e585c31e12391a06fc17702ea05e40088017129a24cc4ad81a30476008c75080c2818f38b40598e8a805725340bb896d005624cc063895b034605e401185ad0b8e3a94820402b818e256c0158e8d12ea0fcc4a783ef12ba25cc0bb8175005a00444a68ea5018617242e086150cba25c41168e4707960ef409089571d3a39f2063c02b1d1a25d41f9894f07de25744b9817702ea05e400b83431e760f2c0a6894d0bae3f040638c3901be0d2444a8037116d037e0168fc102ee05d40bc817301ea2214449889701be414207ac02d1f8205dc0ba803700e603d445d80911d21031e0e2837d02ee05d40bc8231030e031c02185c500e616d40358938829b00ac4ae89731d1a25d44b683f3129e0fbc354814d1ea2236c7e180f51d560b6c0b1814a9d5705dc0ba8179110a22dc1108349015e024445d414d92ba25cc79d8e8d12ea0fcc4a783ef02ea05e40b986d9029a224c44a834908d2225a0a6c14d00ea3a7449c804712811aa64ae8973002e05ec746897507e225f41f9894f0652094c134826712e22d140e689391ce201244ab402b92da0d640158253005a1aa4499402b92ba25cc1b7802a9d4b08ec4b846a992ba25cc0bc854312b61aa40ce8ea48d5305dc0bc86a9033100ae1ac896d005624cc4ae8973033a068c4ad8ea5987208c44a6817702f241040128ea18b56170a015c93306b23a344ba817702f200ac2d4863b069625dc746897507e6253c1f7839112823a7402b89569d270f2c0bb8173208e0362746c95d113625ca354c6a900553a2e4ab8e8180ae25da73ec94100a625da694cd29127138b64ae8e2d12e525ee0d18b728b9705dc0ba85cb018925760bb817912f624cc4a683d51cfa170c2e085ab0cba3a044ae89749d0324cc0bb8179004a0d6477f835492f725341ea8e7d0b82197477f8e8112ea25341ea8e7d0b821974741897d005a11fc711897a9d070fc41dd4e81929a39f42e0865d129a0f541dd83ef200d39f61ea86089cf341ec0cd495d86be009224cc4991f62135c10c8fd88b6316c4815447592ba256c23a4e5b85f60c140994e4b82be3ca2720c1ad031935b61968f209a4f10cc21a8d569483016402a8a4092cb000420189648633081c16283189a1309e406980fe8ad70bf47b9424385a23422060c4f30ad603041214cb9a00e11847cc4c7b845640dc3ed4c4986360c8c0fa4c29802e236c0c68231033a1f6c0148569879615a25fec2151c9606e25a9c28904da0c6c1254b138cda1b22564cdd7054a3572562c323064a092a544cea107ee190434d9052940b088c145832693b31aec0ed49c38b02126426849b380720432075c3a901d5265604684c1210d195e14b81b887370eac25f8fdd0cae0e6a4afc2f102b90b2e61682cb1625248e2578fbb0965244e0d188dd84ba2dca45cc2d7064d04be0978c208c033e4c73c860090bb0024234846101e11fbe3f787e109d621723f7c4f309d21fba33ec17508ae3cfc33e48b187ca0cec6fa488f85d6056a3ffc5090af51ec627b853a883b1074562474987723f12398c10f051a1cae23080f68e270a6c08646e99cb639c2346c29b0a751a2e287857a8a33146429d461b8b360bb425d85411c7118061da88b08bfb034408045e587fe0f222f1cac91a3e33aa29cc1ed03d22b8a225c2d105fa0c9a216c4e10d89108613183f701b500ee14c8295051e0a6c0038539084200ec22d846908ce118439183c9085a178c386874d090a112a2f1c5290bc61c9c37e80d50e39178e0bd85e30bca006c385872b1ada1c722f2c17b0dee1bbc6b686e28bc700640bd832517fa02bc1cf85e30346064c5df87d30a1e1f1a2f1c17b16ca2ebc5e18bcf09bb08f43f1444b803214a423c817b064a1c3440c880910221c9c00d86e517fa02bc77687b7073e12f45b281a3177910b629c828f0076119c2308529000e116c1e4829b0e4611a4210800308f20a6414a842d007e01141b78bfd090a0f8c268844b0e1a203440c88090f6e20444028727097a0ee4607444b8a5205ec45c819309b21ed43e987c70e4e35b2216c17b0896050c21688dd1369112e0bd870d0faa1c9c4d942e78dd232e436842cb84be39020d5cd27047a33f209fc4790b1a133a01dc2e70a72000c0bd8299052a0a3c14d85370e46137401d8485008a) (ReplayFast.packedGroup 6 0x3041bc803b0a52141c00380030a7a42b43be872d0ece1d7417682e30af60c9c36180350ea2281410d821504423ec43aa809d0b8a1d6436b8085059f06ec56e403583fa16541768f5902f200d436b82250ee905d600385290a4200ec13580f1019a03042aa8507000614f40ba82cf087e0f8c283853d05f20cfc08a86cd103e17bc05e815d0f7201fc24c81f8887f14f428380cd02ea001c07885210a52000c33b83e3a15a0bb42bd86cb0b4a1d9c7b38f39003200e43a886d701320eb4106849903f202940428758859f141c06085550a52148401d826b019a14f40ba877d10a61554418811505d614a4290803b04d603340ac85ed0d1e148401d856f064e07f4242845510f505d60ba88710efa20c4429884105d604541a4841502b20fec33685ea82eb0f8c0ba881b059e1d921f1c76d10460b3e08a867682eb001c001841502ea42b43b382ed069216b42bd4175882a19dc19f81150d92207c336834907f50306290803b0a52141c23c853d0ab6156417d826b019a116c06082cf07c610fc0ba883d10da1de44288415069216b419f443f8e5a1d1c37c873d067e10542d642cf825a43020bac52108f2156c2ac852905f600ec135845b07c6115c16781750182165406685070a7a10fc19f8f3d0d8d10fe3b687670c5a1d921f1c43f1e0e11e419dc4850961030623c85590a42001c294803b0ab60bec13580f109be116c066850710e21df4440885302e6165c21f82b31e0e0c8c15d82d105aa1ecc3fa874f08ae18b442088c308761e6c13e817f0182218419d907d07c518b620a8349075219ac316467785f22c3a2e2c915097f3d0426084bf10f5158e0bd901089bf11e4290803b0ab614a417d84df096913e60bd879b10c21ecc27c87f489bf0b4c0e888c08233252408c81150ee1113618582fd0ab5007e2b684ff003e3c34226888a8957064c25f8aca88ab0eac26f444d85b20a54450439b86920e6a186c2fb04d90ae602c8a2084cb05441f7872701aa1c320c4c74f0e6a02f43a14147a10a15e203ac6b90ac5007e786888b0ada13fc14a8fbd0ada125c779888b031212ac2b680751e1a0b6427f84871fc6051c2268295043e0c9c242800909ce14f418082ff04860bf40a6845908b603dc33e88911dde007c2b186b70d7a179c2ee82650ede1f2440586f10e3e033c7c8426584ca20d439f87fd0e2a104c2e24265882a115446786830d7e00841418100803f20fc44187d10f32205c4378729003e09920c4c56d11160ca424b84af057206247f18384857315b424b84af09fe0ca44458f0d052a23542b684ff092e12bc786829511160ae418688970012001416c831f03b601cc01f86fb0b16156c121867c861b222c2b68497095e13fc00480051e1a0a54245821b1c6201cc44b80410df6225433e42b98572124410d81b885730ca41958370830f134423382b880eb3c3444582d90ada13fc14a849711a212bc46b8075061a3ef203ac2d90cee061c03a430d8012074c7f1814f06020c34099407580120c7c180830d03b601d409948d78652125c2b6855b056223560e8838491a3125c2b6821f1cee0c9c2c5855a912f116419e4891813a026410b844a9117225c00284970ada12c427f8f0d052a121c272818d0df61174878855a8df705347db858b0df5221e1fa826310111a0e3418891110e023444548cf9536016454b48bb962a016458e48b789062fd2459c4c31b9122b65dd848317f119f67f9845f01ed149e6018c0b07222a7a229c50f0a4e114a22ac45501aa034c46888cf115a22dc46a4455916622ec068845511c623944748595075219f245dc91b1232247445bc3a90b2e19f244bc4970ada12c427f8f0d052a225c22e855b05a2228635d8248912f0a540a68fb706020b442728326912b125c2b68895087e11742ad82d11c51225614a814d11270c1c446c58304d922165d68581175103d621e80f48b9f173c78d4781814e3dea3a9c215060607da34fc1b306de1a7a374c25d03311b761968f448da7335411f8cac88ab23ac06a88d688a32c6c2288b2487bb0f745918bfb07aa30421eec455163e0f745fc45ad8d9219b41fd445587ae0f4c58c44538a1e16b2228c3f1163d113e6318059188511362268453089e114447a4453889a23cc22b8930889b1134229845511ed007e00f80210da51afe3a986dd01021e021bcc2dd06f11aa63fa87dd0eba19ee05e87b48cab313c0bf87550f661ea405ec2f5132902ee05d80bd0fbd18de6168b168ba3165471c4381889a106c33d8655070117360f481ed152d172e64e8ca107a6325a2e3c9070d7e35822e2c0bd1a1116d659f8b91047a2dba2d6c2f30afd149e58983f889f305fc488441f8b2a0bb47ab8f5886f30a5427c824a867f0be42bd433d88c60532111c45b08be02720e2c5351f9a124c11181b8829b125c6fd412187c20f1a081c52508c6148a07ac3fd0791035e20f810280d70f8419f833d1c8d00b60bb802d126605e4035897306be00942d4863b2056035c0bb802d126605e4035897306be00942d58637005625e41e2897707960dd419c40d782ee00b4499817900d625cc1af80250b5a385c015897902e602d44a7897101ae096c4b6402d805625e401680b71d1500b601689771d02255c07a802b12f20cb40bc804d00a60de449c8941014e1bcc77c40f5805625e4196817502f2)) (q (ReplayFast.packedGroup 6 0x3dc176887101aa2f4412a82cf025a04440fd87b3038e359c07687f4838f2f8c0bd8bbf038e255429e84e70ada220416686290ac907ee5f18bd102f60b4c783831d063e0bf40ed87d30326079c3cd8a9f03f63912096c871175605642f485eb0d72168c1cd84e7025a13dc1d8887e825b11e429e8559110204b47d2874e873705ec4c08bbe859f11e40bd855b106208a416787f485db11e40bd853d067e1b242d1839b17a22f8c5df82ed04aa0a842ad88230902307427b882d0763105c297439b82f6033c06a825b0e3a324478782f70fc50bb619f86cd0bde0bc40bd8bd117c62efc33b815d022201fc0f380ed033e0bdc3da419f85fa312415940ed82f60b44159831d04910306016817b0a7a1db43be80ed04de1d7c179850f0d161b242ee80c105da067c37e8727083209e4684810117a22efc0d1823b0ea21d7414890f0833f00b43be80ed01820bb43b6853d04de1d7c179868b0d9e143c2ca8f0f0eba0e6c137875f04ea05ec4a98bd1177e08d43198be303be071c0cf87590eaa1d4414b856a87371db4137875f0a1e05ec12d8c9105ef08ec16542ed8eda09bc3af850f1a7601646c542118986362a060c76d0a7a1df401680ed04de1d7c179868b0d9e143c06087690b2a001c001847902f6156c85682ed0e4e1bf4787875d057a09d4114897f1a0234ec659863303fa071c0cf87550ea212a432b80370eea084436b42ed800e000c856826f0ebe05ec5f982290eba0b3e27e824e81db03043b4877d0b2a1db40168007000611e429e80cd130a03dc078875904a60a3417b830d0ab6157c85687b1084a1ddc28484170ffe1b2436785a30cda0fe40768d011a7607a40dd8d970eaa03fe25484d081db05ec1de86670c2e08ac14082bd0a5e25a411e86331922077c65140c18efa1db4016800708f20f2c1e280ed0182157c3b883b901fe09bc10dcec3061903fe3b6800701ee1d7c2878d911a46096c60940ed8efa1db4016800708f2156c3bc80ed00760c3407b875f0a1e03fc27384f30ac61d7207fc3cb02f603fc878850481db1de41e5876d000e13fc3bb84e90a1203b407f89ad01ed03fe6cc8d2b04de307412d875e81db001c07886fd04de1c9c60e40c1800e0f2c1e2876d08261df401680030a7a155485682ed01821ddc28487ff0d92168c2ee841d0eba03b407886fd04de1c9c7c7828718260f5c07f40ed87961942060c77d000e1db401680ed0a1e03043af40ed82f60de43ae80070006155485683cb078a1db401680ed01ee1d7c1148bf31b221c9c1f986fd1b0205d6803871281db001c01680c184de03c405ec56d0d1900b628385290a4200ec060802d017a1db4076876908b6104c23c853d0abe1dc416b82fb056611141dc826b022210dc0668cbb0ce503b601680c10a42001c27b845b07920f9a05ec02d08b6141c29485210076030401680bd000e0c0c135821b02ea033423c853d0abe0f2416b82b3022219dc076421b860609ac06684790a7a116c2af82d7056600cc73481110cee21ec1da86f682eb14a4290803b017a0c0c13580cd02e6030428384790a7a05d42af82d7056639a4088867710e221e443d8413088a166c3a4417588b600b205ec02d018211e405e82d7059d02f60168521007614a4283853d043602f41d882fb056609ac1938111019a05d433b879b04420e6a1d8c02d08f20b3a1cdc097074902f60168521007614a423c80bd019a09ac17d82cf88b6157a05ec02d02ea1484060821b017a025c03f817b06f200ec29485070a7a0e6c167817305f60acc1938111043a19dc0ab87f50fa621ec3d985ef04fa0bd42cd83188737089419382fb059f116c7dc421b89c2270a0bac02d01821484294850708f214f41a3896708b6157c17d82b3022219dc43887d305ea05642f5866d07f6104c076c86109ee0f9a05ec3a5005b00b4236403583462b2a016c35702f6148406083790a52141c003800308f214f42aa803505ca0c7c18184d7013a02f4856877d0ece1d743ac857b09821b2c34780ed0ea2080420f8983005a25140f3896e81db121c7ee8774817b11e426b803b017a391400c848b090e171410d833f0d921b2c36686490d1e17bc07687bf106621341d88fe081db05d43e387bb082a0ea4076417582ea3f74415421b90e2214c3e9884110f602341cd40bd82e611e426b817b06f202f441888530fea1e6c3e98201011a086c7ac85e7111e044408a88990e9d086e0bd8181127d02f60b9817b0b2a0cfc36686c30bde02f40c4808d098205d455d8acb15d61f5c3c38235033e08cc31341898f6a1dfc1f1820f040e1f34254879c82eb0234260888f15ba0a8c57540bd903e1f743c687bf04023d6201ac0c10aaa05ec2908379007614a4283853d04d603340ba803502e6086c167859505f20cfc36686c30bde057403f849903f2062435482e3064e07f41f180bd103e3d643c643e38f723d643bf42cf8a0e05ec41888530fea1d3c3cd82eb057a0b8c13e82cf095239a43d987d3013a195404681bb15610b3e42981731f6221ec57085e702ba01fc04681f90fa5086e01a80c10a4200ec294853d07c620c4429874f05c60c9c502821b042a3ec42e287b30fa6027404682ce87c714a401d826b019a141c17c833f0d961b3434785ef02ba01fc7ed818905c60c9c50281fd0442171426d86f50106213201ac17b0a42) (ReplayFast.packedGroup 6 0xb543a3407585e2112429e815900ea17a2030c02d0eda03b4404806102f62ecc2408bf081db155c431855310da112418081730a7a09bc7f4826b0a36160412181f704e621ac3f185010f8e13ac16482f5067e2f3a030c2f104a6155c431855310da1124180817302f614f403080ed04aa0bb445e87e31ace0b242c084f1067f165c2b38c170d8207a431987c703fa07da176c86d08920bb43f182d1056604440ac85e90ce2016421c42ed89ce21b42cb817304620b24280856700761adc36085e70c6605740fe81df00fe07ee1938c490f8d03b65e88525007614d40bd8baf179e158c26e406185e2001c2ab83c90aa621b414f817b04ba2ebc5e58061179e030611e8deb0fc618542b1866500760eec274886a80c3001c2ab83c91796218c2a9886d08920a7c29e84e700c208c416485050ace0f2c35b83bb20e2179c32f8bc7179205746f3869880c308b430a866507760f2c00f402d800e11e40bd802d01da01840fd8871018209bc404825d04be142c435803b05da1f8c1bc855b0ab20a7c2b1842509f60f145e5903104590bb6137880904be05ec156c25d05d9030615680c103f621c417c8061005a001c23c853d019a261407b80f10f8e0a34186855b10460a8c0dd81590f5a17bc25486cd10ce12f42be42ad818207ec43882f901da018401680070a7a151c12e880904de0334078828d061a09b4411831b067e1f8c15e82ad022204540a58746867f0a34136831b14050bde254848e855b056476482ac859f20c4284882c8437120c61041fb80c203b4060802d03f609bc1588271059e086c2b6826f056209c417b850f067e086c273803b08f214f42ac881502163ddc132870d0e723e942ef8f68867f143c1588271007605ec87887d485ef09bc15882710076001c23c817b1032097412f82f70fea158c1bc84fb0ab20f144548b6485ef05ec176c2f7175d0b3e076802d03f609bc158827100c211e40bd855b06f20b3c40c883104521fd2167c0ed005a07ec13782b104e211e42af88a902f6156c1bc80c1000e143c10d84f7078a3fcc13788050faa099438680bf08a1086e01d853a83f700b4003847901ee03c4146830d0ab615b4076802d000e03c434680f702f62d4c176828d08f20c342af88a900c210ec05e83f101ff03fc11d823d170103fe6618b3a817b05ec2da86d302f608ec2da406181da00b4003817b00c203fc1f881fb01ee03c4146830d017a086c5a982cf195a363c5b7824105db1fd428487ec859f001c01680ed00c203fc0fd80f701e20a3423c830d0876157a10dc02d01da018407f81fb000e03c407b828d061a11e47c640bd88f202f42ad41fb87e20fdc5ea8bed1e3a07ea07fc06101da0304016847901fe09bc10d82b104e200ec4548dfb0a750ac6284850d103109c643f850f1025086e1378be90436099440c85091fe6204a07fc02d000e11e407b80f1051a0c342af88a913dd018607680c1005a001c23c806104e2261407b80f10f8e0a34186855b0abe208c4548d3119ee06ec0f487ad01fe35f2138c87108f205ec13788090a16086c435835506ae22a401d84850ab21ec41cf8867200e0e741bc885503f204343f187c70e3a12f406780bf1641086e5f4826319ed07ee02a8ba0825b2f9c2418bb280c303b40168061025a2614137880903f6084678c8ac083f704b4016898503f6014c5f541fb805a04b44c2826f1012018472680c1019e0626085871c825b018443880ed018200b429e87c7025a0be45698ac103d223bc36685ef02ba03341318270825b030403087c7068e02344238fd50749018603f80c110e20be4076802d08f205ec29e90651f4e17a42f685ef0c421694366857d097204b44c2826f1012142c435806103ee0bf4226882306f20aac15e87e280c3085c10982190dde1eb443380611cc904b6060887105f214f403f8fa70bde1b342be85e90ce211e404e87c7097a219c22d855910c6129c421844706ee10e2076c0ed005a0842076c0c1005a001c07681890562086c14f8007078a14f4137812d10322014404833f0d9a17bc0fd8fa7059e0fcc1dc880d1152354c7938d10859f358c7938d228563001c016825301ee08cc12d85470503016468d423581aa096c41182a30a8d08ce5098c0a831311e42ad802d02f60624667856d0902374a0c4c0590311067e2418db0831300b40cf40ed818200b400384790a7a03b4119855b046a03dc40c8809067e1b3436786c30bde067c3fc828104ca3c3c3ea82bd05f216540b982a31f4e01fc0858273052e393431981e103110a061508be2846b11e4119855f084a156c07683cb018200b4003853d04de03344c280f1051a09b43d882e5046a0a040cf82a310621ee40f481e7028d0a060bd8c91090215b4695423582e605ec33b815910e21f4c418887f0bd217ac2f38599082e18842d1866d07f20ef4333861704560af41408627055a14bc0ef823d192108ce01680070466086e10d80f684670a7c07680c102e600b40bd853d04de2064404859505f20cfc36686cf0bde04b41328f0f0faa0b3c7d382331e4e26a4651423380fe05ec2a38c91187a08cc11a82b10c6607f40f081f50f6d0b3e01681fb80aa067a0e3cc9104762d520cfc1071ab904b61378819067e1b342f782f917a22f8c33b815d022201fc0f3819f0f6d03b60608173005a001c0bd825305e2))) (q (q (ReplayFast.packedGroup 6 0xa7614e8531805a0c847928550853b00b414e856d08d6115214ec17b049e14c401d802d0a660a722abc4a7091d15560bd8b951b2a08ec66d45319e3a00ec016828b0522155422a812704e215b41f380f3800e03cc29285570aca1c94385871b0e1a13bc16085308acb159440987d5100a13bc05f8b988acb05ec0698bd10c6e359c05d87368aaf001c079886b101221543f184ef12b214c22aac46b005910ee1ab80ed02f601840698c03177e2fcc21d86368aa311e422f846b0abd0b064ac82c10e3514ce235852f82c613f6290826e89bf0f5438444dd8076124a24cc7e30faa115e03080ec88ab0c8418e84790ab6156409882b288a305ec7fc4067864607da032c06700ca1e9a224c93d092110fe23c90ce824f11e409381250abd0ac61828f3084e30ac4138886a887708ec82c42b1856221c42858808805f1e5c36d87010f161e4c211802e80d3006c2dd406580ce0194399406780ce018c03440678daa019c3a044398dca08a4373402f82f200ba21bc3a5109a204441587eb04522b9a20fc7950f0a1e1c3c1859b1fbd01a6375806580ca01a436f441d8dbe0074381441382f6088401b81b887f308640fb43e39b020fcc6c843c58f6e03543ac43b1952e2a540f48a9c87370e6c3ac80850dad0e6e04680830dc10dde0bd8bcd177a068c4e0433f80060eba17bc78501aa1d42176ccbf0906368215fc19d16e509ee6a980591b75083e0cf8cd6835f194428140ed96ca03b468883f31a4503b61fa83f71a19018612e8263183100b600380ed01ee0184016820f20e2119c2c1858b0b0e099404e82bf0ebe20043db808d035e09ec164888707ee2be2164c4c316090afe15f80d50ece2b9c12d825f214a0fcc68842bf96ca3864119427b88ce09ea155cc1304ba2fb213dc8010ebe162c2c382650f6e027404685cd153909960fb81f9042e0262107c0071de907ee13287270df903b6016800701da0a34078858304dd06263ac80d10e0d03b6449802c80c300b4003806101ee03c4183828d11190306076818901822b020c4c1e703d633f2076c1fb0a8d01d603f81eb03f21f1a030c76d005a03b403a858504d62024292818900c107ee8258ad2818307a4575406181da00b403a858504d620242c0876d00c2208c175817b01822f545d98bc317de07a43e381f711fa085410b82190f5a1e443778867039209dc70d40c180ea03b4016858504d6202403088230eda08a43f180c1022a231c3a340c180ea03b4016858504d60184411880904521f8c00380c1173e231c09940c180c2208c03a80ed005a1614135880904521f8c2c080070a7a03044638133110a07a430e87c6818301645e4407581da0184411800702f609bc40480c110d607ec03a82290fc6055415181e106d604ca0aac54704ba2f8a03ac061018221ac01680750aa207ec411886d05861db40aa805517a90556175853d0556188c5f585ef00a605520fdc26f06ed0626067833e80eb09bc40488230eda001c431813900ea083c0fd40c184de202403088230eda00b4003818901821544431813900ea083e08f906c818314ac1378809104621b410787e30a0208a427580c0841f1db41378809019e3c3c38e418981da0184411876d005a001c0fd8551041e0624463813318ca1d1a0c4c86d0a5606243f1420f84de2024411876d000e08a43f188c702661d1c08a81e083f709bc40488230eda001c431813900ea047c0f0cb9d04ba2eaa076c76d00c2208c1758173005a0c741928273007621ac076871d03c21f8c1488791041e07ec15f82c30f5a0bdc436420f8402083c3e389eb10cd07ee211859902f618cc3538fc7049d0786076871d007621ac2cc8325063a1db4030882305d600b415e81e104de0a2c28385810f2207dc3e382010d41078611880ed0e3a00ec4358061104600b440487270a4a08a403a855110da06262808f8681db00ec4358061104600b41468293101214943f1822900ea1544436850109d62fc4060ccff04c6366203ac8230eda001c4318139023e317c5d0826318610186016855310da018407680c10e4e1c740c4803b052601d20c4c061005a154c43680ed01821c9c0c440ed81da1db401683010aae218c176855310da112429e81fb10d600ec135880905e209ec3f182c904ea078213dc2d1140507ee07680610eda00b4180855710c60bb42a9886d089214f41cd88090e4e0bc413d871d0762078415d82c914061f8a0f0c59702e6159c35b86c10bce18cc0ad81fd00fe07840fd43b18b2e05cc14982970fc61e4416485670d6e1b042f3863302b60804103807f0f8e3f943d6439b8aa621b42cb830102e609bc7f4826b0516141c2c0824303ee09cc14687910fc61f1c38e82c905ea08043158f8e81db018401683010aae218c2a9886d089214f4076839b10d60ec44048fe904d6090c139828d0fc61c7416484230a650ec62a3825304b6098c2928d3a873700ec13583778e4e0cfe7f9871c81db151c030802d0aa621b4060880904b6098c2c18d3a818309bc7f4851b048601d643584eb0fc501863b6802d0602155c43182ed0aa621b400383c9053e05ec0308bdd17aa2ec45cf813500ea139c060407582f62f8403a880904de146c819407597c22f542a3825304ba388c5f140618eda00b4180855710c60bb42a9886d01da018440484e700e90bb608881170566) (ReplayFast.packedGroup 6 0x92c28f82dd0ab5018e016846100c5072e00380ef0eba1f543ef870b019e0f720e4c487096501f664f81e7191d018e2b3806304ca0bf40c3406380e6159c0bd809d00fa044410e81c904ee1e743ac87bf0f6e1b840b982f1075a08240ad85ed0bce169405180630e6a072c10587b5058a09d43138947128608f449f41cb8f6e1d6400380ef0e0e0b3406781cb152d09de10e8567013a07fa105c2db08a107260e4818683ff082c21f41ef8b362bc20e4c567013a01f410e8111000e0abc13b8273007607fc0f7845101de0b340e4820b89020bba0e4c567013a001c07782cd00e61e743ac87b704161f3c3838599019e2d0c0e48a96859b05ec5578ab3087e1bfc54941ff84ee00ec2b3809d043a05ec0ff8abd087e13b43e741ff84ee00ec10e807d0ace027403981ff0f3a1d643db820b0f9e313c1628599052e2d0c38341ff818208f417741ef8ace027403987b50fba1d743ea879f0fda10fc0b982f103fe166469085ed0bce182c31382cd03921fc40f7855309821fd213bc21d00fa04442b3809d00e6158c73b8221044a09dc17082ef087e08f43f587dd0faa12ac3c1443f82f6188455d42ef8bbe2c32170c79d0eb21edc3da877f0f9a05cc1788275058a2b842f3815a84ef05ec55980c1189e1ed210ec07d0ace0274039802d0736113410e80c10ab21d643df82f108c6061c204820b05de0b842b18e770582089413a84bf04ed0b862b3809d018200b423187d30eb20bc43df8273007609dc3e783930a16362a10ec567089a05ec10e822905c108762b3844d073601f404e8073043a1d643dc82f1087e082c177827704e609d42b182c0841701cc3ce81fd040e082c73b877f0f9a06dc747443f8f7e1ee41ca858b0ace0e6c04e817b0aa617147478f99049e03fc16042ef8f3a05ec16282e1849e0b0213bc5670eb205cc016853d0ba2118c3e9421d8ace113403e8073005a05ec29e829d05de0874170875503fe11ec3a8819304ee151c4b78c8f0392174421f447b80e6159c3aa839b005a14f41108e7704e600ec14b82910eee1bf4160859902ee0b1431386c30af210fe231877c85c30a742b3844d073601f404e8073011a1ea4170843f1cee00ec24781b7015d10fe14e839b02f60884562878d0582064c0bf8c8e85c3159c0038e8f044a39dc01d81b709261e3401c819301de1c640678bcc843b08743b0407d80fa061a10ec08d103d061e016847908b2425203ec56700e611e40c384b3013a000c0bd892500fa3c541cd8065144e120450f4187830e00b4231858b094e17120c3c1870ace162c04e83530ab208740bd843f05ae0acc18e856305c20b0221fc05319950b8611e80531b990b063da87dd011a1d720c3c18705ae162a0c3c29f0ace01cc159831d063e158c0c3421d82f615ba0c3c09d000e052c10e8e6105820e6c057803901de02ec0c342c19552015c580421d813a000c03e80ad07360194512418796e22d445b08b211cb22a32039c567005a001c001847902f611ec0c3821d00e601bc160846108b2118c2c5855f026a12a417082b3087e133c18e82fd1c5e02742e280af007218a41a2862a8c5337d41f6448d84ba097c5e6444d8ebe200404687b6858311ec0c382c1014e000c039834100de00b423c817b0c521244246803708c2118c2c5844d099e17141bc856d07da18ae05d8b7909062d022accae701821efa160c2c10c5624f42ac831d007640f41fc462b892218a6254858a889b11340fc42c1830e0b042b3802d0b5b118404e42c19d1e0b022acc5591279166e0f48ad48b13264c0f48990889b11e47f2844d0b1212a426741878ace00b42c584a90b5a166c0c38fe508c23d72311c4811a31061e23c81868c432ac40f48aae8c3b32f42fac0591931177e56f81e9159916b601684610b5916ee0bd85b59996016464f45ad8ace02640fc839b0b1612a42d685c515d605ec55d847b00ba15b4586823d049e15422d6c4630059166e1d180988af323bc2bc87770a161d7a23dc47b095a162a160c2c10919162e016847908b231aa23dc47b0952087c48184791de511ee2b3802d08f6001c23c84af05c2276418f845908c6157c1598e4902690e6e1cd87670dda02043df4587800e03bc04b817b06ee161c01a8aba8b0f0e6c3418767019e20022c1c29d0f7d15be5868481157515ae5788483157500d601a899c8acf11940164559807612322a8c6e31cbe1faa224c0030952129c03d42c18076112205dc2c101761cda017c78d124200ba299c0ff1afe2dac65445319966120c6bb44ef90021edc260881888ab05e40bb86d087c7096c1f1429d83da07ac2a3412783f2049c42787190f7e13bc05f855516c607ac547412782f62b9c05e80ff01e615541eb823d168103ce0bd8395071e076455c40bb858202ec38540758a0603ca016c075005a11e4234845f08d615442ac82ff05ae0acc092832702ce058c1358529024e09c42b6853a824f11e409384cf03f217142b24127800608942548077024e129c0324127898629ea03ac02d000611e418e832500760a7414682930a4a14c478e853308d211ac0b3816306ae1154093827103ea08cc4598f750aca171425484a70bea159c80980af00ca29c45148a6107e601d22b3c003007201dc0328a6714e229fc51a8e3b14a115962618dce8a670a7414b84dc85cf0b9c36d8d250e01)) (q (ReplayFast.packedGroup 6 0x261426b4121824218dc016825108f215c46298d711a5e207c485844308ba11644b388231ade0e3c1a48d731036133c24282cf0a42130a32ac02d02f6052464a41218caa19ac09090650483016462041218c6e00b4128800702f6315c69982a9104e11440908b6d049e09046c4466b8caa18dc0168251000e05ec22184590a9a093c3358c571a662db447f8d88848309043eb466b80b23b6232dc48118b919560bd90651845194631b802d04a205ec6118c95121632aa324c47909ae0b8231bc02d18c2015469e463380a22a92316ce971daa3ac20f5c62d03da07ac674462d958e07a456c45e38972178c0f6900a8c5702d4200816d0c3d18a622e845b09ad18860168d6c8c37347c58446098c1234c482b8c448c13186c30482a91b05186e62a82a518d90f0e1f083c28c17096c63d4609854e0a8c6aa45fd8d3a177e2ea892e8ba30da4035451783d2145a2dcc02d0ed516ae1f0801e8b4f11ac02f45a5877a380419c459b8b5e00a22c5c3bf1c0a24ba2bccd790ae315c415482a518a515c671a8c428adf0a9472c451784c63b3c78585168acf0904369455b9c820c9a2acc40b06ad0a1e123832682030a1c080455789062dea2a9c19b070e3a9a28fc45d20fa0fb227cc3ef1d3913b607c80ee89d30fcc06e44bf805a3c8215bc2fd1171085e14b80370219022e14582168113125415b4087810e227c0458f6e810f021c3228089069d021e2d08087033512de235845d027112ae1f88eb688f7175423ac89d01b511be232846906ad11462288d93086a3612228c431086636321eecb91016e2cca1d0c60f045507be1d081ef15850e866a281e703d6341a1ccc45d20f90e36016832b1e410e26271848e86c709dc0d881ad064d085e10a81b88427084c10b901a863314d41b8849285870b0c30d42e1874a15620f0c2e103c1051e17c8146862f09f418c42f181661892177c4950d650b86066906c817b0f2c05e42dd883217f2166c2f902b90b1e10c88b4858b02cc45342b387420d4a015c02b12f1069e0d181a6855f14d427f82dd210109de12385710bc109d605980f084c33b7c1c181d71fc63e7c2448e331ea2005c1a284b71e75095e7078196827b379c09e834c81b31204831405f88ca14a2011c65f07e638dc011815101ba036407d805f04ae012c5ab825b1691095e515825b145d017e071865f07e638dc011815101ba036412b80fb00be2d2a12bc3f31bce0d34101c3591dbd069611d8aba8283038c5ac805916ed008e1f9865f1bce3aa4011865f1bce0fcc6f1801901c603141a6813d04b60d3c159838715ca027404c81dd032e06740d18491194e3f8c7b2411380aa3502062c0e3018a340a02dc05b1865031607180a380b2339202fc25b16d1016e02a8ce48047197c6f3901f07e6197c71b85ab070e016c026805900ae014c1c48023169203ec06d80d905e2056c2f485ed0bce387c2d2805f06b200a4012820d0145017e07d865d0b82000472383cb018a1f6c3048275058e0504237862700be026455f405f83fa006413b40238cbe379c000834d06b204f4723825b04ae09841e58b570cba170432f8de31c6e16ac07d80c50fb6182406c82c702b617a42f38e1f028211bc31381a5032e080c011405b80b60fcc32e85c10cbe38dc6f3800100be0d341ac83611c8e0f2c09e826105660abc07d80c501b2044c7ad42b39bc638dc044808b01b200840cb42af8cbe0fcc6f3834d027a096c5b6413d9bc638dc06d80210331017e1f98b4d0cbe38dc2d580fb01b60364044805f07320d841d6802480bf0bc432e85c10cbe379c000865b0b4e056c08980c507963ba202dc3870cbe379c1f9865d0b8200046f08395071a40741ac8e47079604f402d8b4d0fb608ec67c405b8cbe378c0d18cd9032e07740f1809d150e19742e0865f1c6e16ac07d80c501b2008c089805f0146016c2dc413d8002197c6f3901d06b2391c1e583f31bc219742e08de31c6e0abc09e82b301f603143ed860901b6036413a82c704c2044c0ad85e90bce387c02d814119b211bc81442b3967a0acc5b6413d8002197c6f3901d06b2391c1e5836307e6012c024813d166e2d5c159c6670c2e197c6f1800121e904f6025865f0cba170471b85ab01f603143ed80db01b2017c09e823104c2008c0ad819d0b4e30e423a42af958e00041a0865d0b82197c2d5801901321b645a68c29191509de76f80b0843b0c2418180ee84133b441b7820884170bf47fb420989ee124a03ec461115500be14e817b00f900b601788970059061e0b981770df902f605e895109d21fb2093c2fd13b900be017802d08c2118c21640bd89e62542039c4612085018e3d0817f0fa900be2c5820b064a0c740fb8063051a0a2c190802d08c6082428e80730ace0fbc017818709260d64230809d015e37d47cc83ed12d613e405e82c1024e1f0c3b4808d108902f62ac817b0ad607fc05e80ff024e3ada0ffc7dd09821ed20c3c1f70ace00b40038461013a02b40388459062e061a017c20b00c60a2c016851d0aae159c1058325063a07dc04b806305160a34001803f064200b4231851d0a7a11841cd8459030e0acc088802f043a07fc33c421d82f6263c240899e841700b4031821d063e082c7f4421d843a018c19382fb030d0876031802d063609ac105c40d04d90826016847902f62b141448b530486) (ReplayFast.packedGroup 6 0x20240f082350ed90466090802d07e60fdc39782a31ac5039e0168251103e001c00180e7215a046422c88a908ba208c418817108a61fe429480f701aa143c2934171823200b422e84590886001c128800301ce42b440f84790f72135c48f808d087e12042418b0d0a9a2bc208cc17108c604640168251104e001c00180e7215a20c40c482f903f2393422984b90ff20e2436685ef043a042a1c4c02d04a2209c09080070afa15fc29f850704ba142c4178687105a1ec41e3421d819a312417c802d04a2056408b84c082e3001c01682510006039c85683c9086203dc0b88453031105c60b880070792039c21880f70a3608740fc8fd91fb60e2210ec171005a094400383c9104e19542b887b903d2163426a41718232001c07383c9086203dc146802d04a2000c856898504da0c1c0c440e7805a094440f81210c6e15c4073846f08ca05c441183050ff2169c12d80610a4d039e016825108be209c08c86370caa11ac418881f01ce03941ab88230a521fe4091850f0a7208747138dd88a732aac1c88c74843b242c2198dc8823300b41288007000611e408c86710cd6087426b8539103e42b43dc891f08be209c35884d51ad2356421a8c4a89ab00b412881e715522c044858b10843b001c23c81f9043a135229cc1190cd611e429c84d7095919ae003846b08c603c229cc121005a19b42a38673054e357c57185390cd519c608c8121000e11e40a880f101de1164231845309ae0624256866d0ce20a9c339cc4715420a7433546718a8e00b46288539023e1f2a336c121005a0a8c1528c77187e2ab40f4866b87261efa256c121005a19c415182a51901114e23c81f91892393473484ce831300b4128881f08f21ee426b891f011a2aa45808b1112162b7208cc02d04a2001c00184ad076e18dc0c480e1103e42b408c882708b21174411883101a2106422987b9011a233a229c1f90cd612e422987f88b072a5c5ec839117b50466003802d04a218dc00190ad103e04643dc808d0b062b8c550843515b1160e0168251103e001c31b8003215a04643dc808d084a0f2433686730ff2033c2c1890b153519ce0168251103e001c31b8003215a1ee404683c908f209bc2318fd309ae247c551890b160119b640f87b9011a00b423c8ad103d222ac5884119884a001c01682510c6e000c8568c490cd61fe406781190b0704840038ba503c22a441c88fd31745046608c84c182961cea0c4c4ad0c6e04840168189072a1304335866d0a8e096c400875f023e311c2c18aa08cdb048401682a3054a31dc5568c3f04b620042c1c39112ce1822260c395084a18dc090802d000e160c15182a518ee2ab461f825b03ce11343df84c104dd160e00384250792048423c8583054e1514550846309ae1f4c14e8c4a8b070e54090854704b6109431b802d000e357c5718c51089a047c137876709833f4c1c88608872b0484016839505460a9c5f24395824200b45cf82a517590626256863703122a641ca845910961dc404186f3098202343e544c188f207e42608ebb21ad13067268c49024200b4128817b043239a40fa812b19690e5654c84ad076e0484016800708f20f241ab860908ba0e540fc8c491c9a12e42678e6909820e440288bda8983001c00188470e22214c38c841908a50e5623c84d708a20e542c14451805a306c1528bde831312b431b8121005a11e4260896708ba1164304866d0a8e11447f48fd909ae0624338853903da0a9c5504671824200b462582a71ad106260c487c68cdb12b431b8121005a0a8c1528c77155a30fc0f3839108a21efc335cfe91fb1130625686370242001c23c83c910961c843b880cf101a09bc7f484631fa63f6443c84d70f9602342608aa305462b7231bc00708be11941e444ad805a11e42218571086211bc232846b02e20c1418484d70c6e173432a8721101a218c06984ac8c6f15c4016844304a2001c001882701c2208c3fc87b90caa034c0f383b0886315c401684430242094400380030c6e209c85686550cd610c421a8433180a15bc57f44318cda10c45858153182919b65838153181919ae01682510886209c32a8571024219ac5d68e59155919ae3358aa70ade2e9a335c42f174a39645524655805a19444658c508ca3349c01688cc8c6f00b422181210b9a18dc1538d5f1aca2f94571843102a61dc231bc5cd0ae200b422181210e5e31445cf8c47154210bc12d884b0ee220340468fe911a51736090802d05460a940288aac8ae300b4221812104a21a1c2a388270a130a8c83b44ad805a094423c84d7095a17343df87b90c120e5454c44ad824200b4128833118362f7c15281e70f711146393825b03f6239a198c02d15f62c445848a9d15ba2b2c1528fac8553278440040bf904202fc3eb428f8f7a1f0c19887ba84831efc3e383490f75060e0bd88790a42150443b84ad06f21ebc0c187e6824304840038f7d0552015c12082a8824300b4090828f08861422154c02d0886094462b82a908a2209a284c4830ca10aa631b8c57055234ca147c28f0ca2120c090428f824205ec22e845f08b2259c4b590b1024200b4128828f1046120c32a428f851e04840bd907d21410b3e40f88530a822142147c637005a094426182cf103e214c2a0850f0a122144400884f051e1ec2167c12102f639bc23c817b071e0fdc2418bb3195e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4128851b011e20c20c4c01b02aa14ac2c6852081ab00b412880d5106211ac0c440eb869203ac33783fa831300b4128801b01aa20c428d882d08c6208c20b80e702aa163c003818904d603c4100809d012e131c209848e8403006c28381550972039c0168251099a132440f80991056104c1d587870d4a0a120c4c007005a094400190ad00360354418851b105a166423188230a0e055425c80e700fe0484139828d051203840c487d702020bd43dc84cd0992207c41583ab1ea504060b9815d0bd6179c2ee8627046e19fa06ac01b0a0e055425c80e700fe04840168251000e000c2ba859500d21ee40f9808f105a148423290ad02e60be42bf86c90d9a1b0c2d185ef059a03341358273051a0a2431380e10fae08e47c7408f82aa039c016825100d21ee40f9801b0a0e12e403f8007000600ec13580cd02da42b417c908680d315d40aa80e708f207741d184d68037055423c801b1eea006c0aa80e7024200b4128800700d2033413787f908ca117c12d88231d5e0f240764069805a094400d80e7012a207c04786e7075a01fc003800301aa0ac42ae907f01c200ec3c3882d041a01a206ac02d04a21fe40168251003611ac41880e708ca05b4411850f0465006e090802d04a2001c00190ad003620c4080830b08c611748388823086a26141e487f901da035412e82328203055407480e680370554073801b01d30e8c04e401b800e00b41288003215a039c03f820106ba1fe413780cd059a17ac2ee85ef05f216540b9815502f60c0c4c281f104da42fc074832100760a243c380e1105a1f5c2118101062e39cc00d87a30e761b9c03781da86bb001c0168251000642b417c81550972039c03f812104be143c28582cd104620b42f7803b0d9a11641c44201800e00b41288003215a0be40aa84b901ce01fc090857f0d9a17bc166815b019a09bc3fc825b00aa151a0aac4d504020dcc016825106ba208c0738121000e111c3fc85271062143c0aa845f02da0f2441381e1183e10cc6094155805a09441ae8201088e1fe426a83730242001c07b81548a4f00b423585930616027226ac20106ba039c223852908d61644132809c888f039c1bf816d072d08061ae8201088e13062338528888f00b412882010ff20dcc1ae8823000e119c418850f08d203dc119415583c201540aa420188d2094c1b9802d04a20d74073807f0242001c00190ad0402119c41882f9059a17bc36684350a0e15fc22d88030ae2209c82a8654886b001c762826e840300b4128835d1046001c00190ad06e6039c03f82e506360c74183830302ba20c43dc85e70bde1b34100845b0792209c073802d073e15c432a8123020e07a41f8857d18f210d46e24201906216540b9802d02f6141c84d857f097a20ac243907d0f0e092c2b982010fae38447a74373805a09441ae882301ce048400380cd06e6096c3fc839703120dfc146845b100609ac41383030caa0e7c3dc812303d20fcc02c8dc4872f09bc23583050a4200ec135437f813a0c0c1324373805a09441ae882301ce001c001857110060f2422f8223215a099406a83030ff10d760168251000e000c26087b908c211948568265063a0c0c3fc835d019a033c085870e86bb00b41288459104e0d742b88401173a2f4c21a8bc886bb00b412884631062039c03f80070006119485682cd0bde1b342f686590bd6168c2f4865308c213043dc8265103e135425d882b06061fe42ca831b05f205cc22c88270242097412a857b0a7e20bc2b984a709ce207429683a706e6111c416839706fe16f4242835d10351356016825109821ee4230846504ca0c0c3fc831d08c620c40038003215a0be422c882701ce01fc09083890d621b3412d85ef059913060ee80e708ca16b2083c02d0862041c0f48ddb086a31fa218cd5d03d2373a1cec0070ef50d06090802d0e5e0a8c1538d648313001c001818901c1087639381fb0e39086e13882328313208c06890ac8307038440d801d0dcd039e07384690312039c016825108b6060c413821b154a2ab4217817118cd086e10d8431005a09440c187b901ce079c0b88570843700b412880e708b6060c41381710ca9060e2188189030507b609082a5202d060e23780e708b600b40b881830c120e7425685cd154219540f687ca830700b4073817108ce118408c8253043a0d640c18579043605262418148843705ec10d421d88de039c1c38121005a3a7c260821c830711bc090802d01ce05c4397846708c2116c1c3800302f60d0472383cb1d6a382c1f882a10982311c6108c510caa060c08344c1854a079c55642a182421f2c3ac87d305421952218c18901ce0e1c01681dd03f2119c2658431073a1824237846102e204641298fdb1e6a3a7a237c121005a41dc2a34431805a0944073845b104e06240b8865500b218ca0c4c05503110f1e2f1861a83130484073802d04a2062422d8651104e0a9c7fd4235890615e20c4c0e702e3001c7be40e7824200b40bd80e7046a062483582a3054e05c422f8767022a1d0c72987dd04762d9a11ac0e7005a08d43048121078e10c41528aad072231da218caa10722311a1e3c02d05460a9c6af839115c508d64b3835708ca102c2184189831208767fe8c468313173407341719096039c09082a3023e195431b8766823304840168251000e14a407b83950232) (ReplayFast.packedGroup 6 0x1bfa013c46701d205ec0138061012608840dc801b000e116c234813505aa039c7aa814e81cf03a4034846108d20874016845b121a14a4013835508f20e9426884870435024e0308027005a000c02080f11c8902460018041000e024404580e70306000c020808b08aa08a415e8093083a06ec2a38d351a76221c5ea4093908220dc41d84bd0d11024622a87b70ff61c343fc88190dca20441d9827f05d20af425e8e1c80c300ac074401d800601043ea87d90e161b8c00e808a804f047c2308107004e024410e8187012601fc001804506aa006c088802d02f6130409080d502e2008407684d90556018413c841912aa300c5f18bf3183e2efc12c82a503461e243bf875106c2077c2de81011d0e10a41e88dfc80431e4438e8021106d048610e89b509b226d44db801b0222022c3c287b710121d7c14181e51d0a0b72013c107000601142308387005a0b9c2488121012e08740ee8467004e132c4dc89b7138e14a421289c1054a153c4e2412182ce006a083c003008a041c1738461023e11a410e89b700a2263208fc06901d104660348528820f00b405780f1863e0c8c15a80e98036001c22d84690271039e3dd8707003a1b8206ac74d0e19022e0a189e7028627b44da406980560bec1354027812a006c0038027027100ae016831d06420ad2013c02d012a243200dc02d0242039c00d80d500560774013838700d20e5412d80e907de3a5404540e981d20354090801b00d20e5412d802b004e0e1c0ee802d000e0d543048e9507e6200c1a040e981aa048400d8069072a096c01580e7004e0e1c0ee802d06b203a2034c02b01ce009c04a838703ba035400d802d000e01a41ac846101ee094c074ce9f01170e7c304406981ce009c0158095000e0e8c23080f706061d4c1638490804f00ac01380690606022c074840d217e137413640e981ce022c0b6809900d20dfc013800701e20a342098030811700ac0348303004e09ac33a84dc80d3035400d802d004e0d4c304802b03ba039c03f812100d20e5412d880105520fbc23184591146206440682eb0a8a047c4478c770bde0e3c366857c80d3006c0168027023200ac0ee80d501ce01fc0908007019a05b407b83ef081a118c2008459068201a4045825d03361d7c40c880d0bf617e4175815d0a8a195408f86650c2617a40748c77077608ac3348427083608f411d83de8117006c090802d09862b22034c0d5003604840168765108220e43fd8545023e097464240278232035400d802d004e068c083836f0af2120c08c40278056039c0bd8069004e19d4045816d1d31009e0348149004e06dc083402782920354090801b00d200ac10a812f0e460e5412d81dd032a17ec2d7835901ce1224013809f0d01052608c801b00d200ac10a802d1c8a0dbc11a412f852e230a034c0d50036039c03f8121000e04bc03484b902921d44175815504a6096c12e895f072a17bc07b86cd08c615fc3cd415581ce052404c809f025e01a41ac81190056077406a801b005a001c3c28155072a156430484730a860fbc083803901e1055601581dd01aa006c01680cd04de09ac0ca905d0b1a00ec2fd86090a42190c7a4414981aa006c073812102da11941ca839704b61e12034c02b003612b413283f908d601a2097c02b01aa006c073807f024205ec18d831d03e60c0c0b7830b095a1e143a880690452096c12e825512be1e0c2f584850496168c3cb84e70a59046600d8121005a05ec835812f121d041e00d8121005a31f480c89ca80d31e543cd84bb0f1900ae0738069020e00ac0b880e7044619543e54107805a07b400d402b81ce0e8c00d802b01aa12b425e81e902e2039c11184670caa21e2015c14902e200ac3e680e7020e04620a4c0e700d301a404e41198446195443a41078382006a074c01b005a0522070c1ff0fe9035600d81210a8e0a8c237408f8826124a015c02b01ce006c016800700d2027404b85ad08ce0e7c0b8909b0c12046421a826f063a03c4209849300721cc2034c0e70446006c090800708f23dd4232816d08d611a425683c9072a0e5c047402b8036039c0908007007601a4256802b08ca088c0b7816d08d611a41e4826b072a023e277825b0ae100ae00d8069095a121c073807f024200b4003809d012e0e1c112848508ce16b41cf8803044615c430483410232094c04783cb1c163ad41f882a105d207a40f1802b0caa21e43b88793077a165416686670bce185c7ac822a811f039c04e8007005a16b4401846700360e7c3048119068215c411184ad0076000c7238579011e09b413782e5019a035442a87c310b20fc408340d58036039c04e800710060d042b8807f079a0f3c06a8655077207a43e340d590f21dc441c859502e60d6c2de408f803600b40018e470af215c41a080e7013a0e1c01d812102f6141c29a808f072a0a8413482e903d2078c193802b0caa0aec43c883910b21e4c2ca835b0b960684318408f8236382c7b883d3118901a607380e908f23dd200dc15500361634034801b0a5211940168251106201a400d85290ff20bcc28381550972039c03f8121000e000c856857f07fe1b342f7857104b6257a034c01b0a0e055425c80e700fe00b4128800700060354188808f105a06242318465106242b403487b90afe07cc36486cd0bde0b34066826b051a176c070408f8036)) (q (ReplayFast.packedGroup 6 0xf240b882c90986362c6ae856f1bad05c60138357005a151c0768d011a5a0a94411416f9806344412d8d8082ab052400e801b08ca14ba0a4c02d000e006c01a80a502660b8c2b98037003a11e422c843d0a42019421a80f704e23c3c28181091c92042c1f28edf00720574726862900c102960168936806f006c0168007026a04e417182b4806b007401a8037016202920a1c0790422097c1d84065803609d4290826f00c902c600d800708ba0c0409c40a5863e0c7418d801b000e029417d813908b209d427e40a5804e006c003817b0e46040c032845902720adc124809d1cfe018403c80c101120b2c12e825f175e2f3411d80e08113009c04e817b0faa13bc226817080f31f4c3e7850b0f6d0186013817b0aca08cc0708061038e3402032c1030e46087410d403782d2006a01ac01b02d20c6c00e801b000e00d401b8065026604e40a7843d06a20f92032c31d006e042c18d801b000e0bec07b840108b20f9409a8351029d00de016831b035e15ca01ac31d021d007601b801d005a05240aa84f7004e006c0038003006a117c232816906ae0ad41b88137068a0e0c0a74035829200b400e848b090a00ec013801b000e00d415a8327096e04cc362814f04ca07440a18226806b00dc00e816f090a009c0bd831f1eba05d4032815d03f20e6c2e28acb157615945758a8d04ba00d45b94065806e00742428027003602bc0588143127500de00e803b02de05ec1bc815509ee052424584850036001c0018209006e00fc0528065063e02240a180bb00f1019600d802d000e0ad419380650265029600d802d000e117c0b482b5064e04dc032c0ab029d00de01d836d0032122c4b58027003600b401c815d006e1194235855d02c605a436282b5064e07e421b81fd05c2171426d85650d261a5434784990b7e181421c8179076a029420f827d035209742cf80850f6d00de0ae803b004e00b423c817b006e0e140448923063e134c170839b056a09b42c984370b8a180421c86e2806f057401d801b005a001c02e8ff3006e0ad4136813908b203da01bc02702f63d740ba81f90b8a19241cd81710aa100c62e2856a803b00740aa84f70006391c0138353029205ec1bc803b0036019401b8043092200c411284a9094e0c9c0b4817503063c540a7893a8307000c723802706a605ec02e8ebd03f20b840c1856b030f009c16085bb0476313c5b081e716a1060e0018e47004e05ec0708183053a1f4c3dd828f0f7a1f0c62787bf0b2a25841d383808307000c723817b030610fc1478ab4830708ec6278a8703d22a120bac01b000e05d201bc03b004e006c003817b006e121c0da815d064e05a47ae81f907360b84044805d0aa205c42e28175860212da0b8c1a51519022623c817b03b63de2032cf67003b009c1a9814902aa13dc0bd83790076006c003800300ca053c0b7896b003a01c403781430112121c1128045064e02bc0b4837f01de104410e87170122008421d80d48123009c1a9808b055226f200ec02706a600b4001847902f60104224815d09222ff4722893d09a60c7c0fe82b504da164c3918411012200720b7c53502a90576013801b02b3059c04c414388f201c403784b280cb055429a817b06f2055427b80bb000e000c0a4803b0036019402281b5064e05a403cc13508b2006c13a826f043a22ea032c01b004e05ec1bc815509ee02ec49d803b0006391c23c80651c8a0884243893d00ee3de2032c00309223a3c25484a700f201940a141498036001c0a44155803600b4003857302930b8c16b904e82870b9c4c3413182c609d2013c461004d03a602c8d2e804f03a409882d5004e006c003816308b604d2098c027003600b4003816301d203dc05ec2fb0569020605e80810fbd04be3ef87d70f6a1e7c0dd85c6824317c409c411f863e0c8c15a4107863e0ad2049c02d05a20ad2040c0bd12a213ac42d403d805a36646ee82a51ad5009e08f84610982024c040802708c200b423c846704e2116c234817101d200ec242890d09a200f41fb83f503f60f14086803902ea025c1e38d4e807b009c233847908c2024c138848501d211a4016845b121a13440b8803d0102041c40888190f6e12f41bb8c0f200e0fc4600410781d211a4016845b121a05c428787d310f2064c0768bd317962f341cf842f03d5024e0748093020300ac0854075803600b40988125119201d2049c46108d20874119403d804e118404987850916119c138823308d203a410e802b007a0432049c469012503c61f180ec812702040138461003600b4003845b08ce03a409a82d5056a0c7c049823304e2143c245879a8127087409782f681031184040846710e102060138461101200b423c857508b6024c3c8808104e2121423480e910ce24343e384d1032612f45e6825f19f90206013846101261e4422d85750a522024016810101e203a4234802b121a1db44d987c70dde025c0c98081159d0406431801b005a001c0bd8137119224043f182d305ae1eb4436817f0a7e3382049c45b004e11842ba8093091609c4078803d21b503c643185750a52202401680f1104615146ce8d2d04b6307a078c5750a522024179801b022200b4092821d121a1db45f18bd102b21f1c0f48b388127006c00384690269009e0138ff10125039e1378ff30a41024e2498ff3004d01862618d8b0862) (ReplayFast.packedGroup 6 0x214c3b387dd0f1a01e43d44085803604443b688710fc61eb43c8807982e6055c17c827d040e3b2a039c02710a220f4436806f882a03aa017c021000e19f2010c01d08f205ec017803b0136008424380370372122c0378f55120612c2037c17b005e00ec010809b006e06e4001848b0082009c7cc848700de006c0038479024e134c0398459015a119423182e1026a171416a80711ca209246fa8723011212342b280d10a6a04a42aa807880e701cc0138357005e0084243809b05f6033a039c09b005e00ec010848708f200747b984b0806f00b408f4021800600dc022802706a6026c017803b08f201cc1868723092200841058e8f05ce022c40086e50f6e02142c48999133a01f41544021813600bc01d8073061a1c8c0018037008a009c1a9801b005a059c04e890d08b210f410e80910466008422b80d480e7026c017803b004e006c01680bf00e6027409282fd121a0994264845904ea0462039c02f007602fc0018037008a026c037802700e6082c74782e7073614d44cf4073892200de04d806f005e00ec013802d0152121409280730a6a02fc09f81f9006e0b5415a831f060202bc2e2839b161900de017803b0136158c03790c3006e02ea092c027003600b423c81670132027417e890d04ca1174776407380e600bc04d803b061a1c8c05483710a760e742088485003a00b423c80cf024a0ad2067c09b004e11e418082ff05fa135c2e2815b08d901ce01780a9090a026c013801b005a001c23c83570812102c232845908c601cc137890d026a171404e82d5056a0c7c057839b0b0e2a743a88785019e1c02054c003007e00bc04d8027003600b423c8f99090a0dbc0a18167013a02a417e890d201207da0a1c02f090a026c037803b004e00b423c817b02860ad418082ff05f60bf426785c50e460b841248089091a159429a80d1006e15540e5415b85c21c8c013801b084a116421e83310a520874226842b0ac9050e00e8479024b0b4c258409b805e00ec00e80270036001c00181250272026c0ad816902ce11ac23280bf04d60d5c0ba8045090a050a0bac02f024a026c01d8007003604e40b38169026e000c24581b500820c9c0a280ac82b7001c00d812502c604e204dc0070036049409c8027005e00ec0ad848b090e391449e82150442026c0b1802708f2134c1a982e1000e006c09c802d1fd211ac2e28465017e15941e4848d103220343fc8809055205d42a283f51b7d056e003801b024a04e4013802f00760074016816302d2059c2358465017e09ac1ab8143090a3a3c173808b103220343fc82a90a8a283a0a1c02708f2133c0fc86490b8a159424688010e1a205440c87f90f0a20443db817705060814161412588be00bc22c803b004e006c003800308f204cc13a812504d6056c22e84d7099e121c10c8485008a0c9c0a181450c5d056e092802f08b2006c13a803b04d608740038133003a05ec22e843d0a5214ec119815b06d614120bac02710021edc3fc87a10376160a0adc01b04ea00bc01d826b0a52009c1328357013a192410e84fb093205ec1568088824b006c0038133004e007423c831b024a02640328131029d049622e831f0036116413a802706ae11e4092830303f2133c0a1c02f090e000c294821d090a3bbc02282e70121049618f8007003604cc00e802708f204941cd90b3015a04c603884b4824b009c324830f004e11e426b831f05ca109400d8111005a001c001812515ba2b2c5888afb054a42b4418815b0bde1b342bf85071bfe09bc5848275078225aa092c027005e007401680030b8a121c24280451dde0b9c4d0899913360e3c16740d3804e05ec55d843f15722adc1c787be817f02fc00d40d18036001c06140bf82c605a405ec26b0b4d01e60bd824f003600b409282d5017a072a037c17b00de120486c406f89ce00bc00e817b049e00dc037885f09e21f7a037c02f09ce00dc4b5801d02f6093c037807907b60f5c1ec8567005e25ac01d853b003a1fc42cb870b005e1c8c05f80c188b2117429440bf8a0e009c3ee803b003600b400380bf08ca146409c875d0fea2434067867a817f009c3ee850702ee1f8c29480d31f8a1634602838b181d01be273802f00361474098806e80f31f5440a84f3100900de01d8007006e0f9c2f2853a80df05ec273824f005e00ec013801b000e1474034826f04d60d5c28d8305060604e404e8037017e1924013847909ae05ec273824f047e1d743f180e10e1603442284037803610f41f3402f805e00dc0378078812700b40bd8cb119be0a94650407984de01d6232846b0a4101be00d8163005d00de017801b02c600bc22f8036807b1f8c275803c806f00bc037801b02d211ac0818093006d01be017801d000e1404235846502060f24138803707ce01d2032c17b05be01bc18a402f803a009c00d802d000e11e403281350272243401582d5118e0ad4280830105f6148c26b80ef00c2009c23c84d7013a01e4060808902860974160802f053a06aa032c45900c902fe05f870e82e3120c6ba4155809a2d720a4c0591629019622e8064814b001c25b403784de001c00d813908ca09c405240358036001c827401d803a00d4235845d006d02960b88232803b052400d816302aa00740a4846504e2148c1198155003a052423282710a4600d40528171803600b4003845f02ce))) (q (q (ReplayFast.packedGroup 6 0xf2201cc00308f900d661b8c75006a31a40428ba518ae01e401c825f001e40340d9823100e608ac1ac860f008a38dc07c8420810b000c637832d00f200e40078e74807330dc03c8089002e274462b8c75006a31a412e8085174a0fdc09e860f21ea17ec2ea8038810b000c03c8089002e0212044cc7518c6274401a8c6906be315c0458ba504be0222045cc6f016a01841e4845f0c3d02261fb8fe70c82385c01c408598de02d4196800a80f3309c637807900c201a4631803b01030e641e14079984e315c63a806918c600ec030803518d231bc2a68fed165e02d41ac823b174a01ce12f8efc80df0abc124908080d3120c6134061986e01bc6318c570006018463980690902309c00b8e25165e08fc5a284a51c420f2c03483ef006a31a4637869f13a201cc2008ba480e71f6c09e85c280d331bc0348c5680df30dc03090c480d3097412d8c75080e2e92032cde71bc60d34031cfab0331010e0218b2e80c331bc03083ff18e901860018061184e31bc1f7803518d20cb40318c6307c2005c768845900162cbc4e88eeb016a19045d28e1701f61082031c00318ae31bc196847d006a31a4031806513a240342eb81b309f6127c247406584ba00d4634835f15da11cc3208613045e0704623406384ba018c4e885d7094603f2031c35f15da39ec320819d0d361454295848f093613fa030cc6f00c231d42038ba518ae096c2418c6307c23b44597897b13a10186637848318c60f847688b2f13a2010e0d188dd18ad00f62cd85fa806b00d462b403b890231ca01acc6f006a309c2dc8f1f092a31dc6388c47080a2e9486a8c36807324bc597403788b63b4a01ac4831136318a019cc57174a30dc5a380319482311a017c3ef20e500ae81e842d0a561442013c0031c550076812804080370f041f24007854a37c2001c01b000e00ac001801d0043058c07b401d8042009c23590610039009e017802b000600847f98525004e11e426b827102160a4c030402f804200bc726810a805b097412d8c0a803b006c01680070162117472e40038056008401980e7004e00cc017845300420a34018802b06ae007400d800702f60394236843d0c92000c18d82fb04d20924099814f006a03841a883e50a0a1a3407f808101e6430c40f823b012500d6003802101ca006c00182fb02660a340bd831b0492009c017803308a600ac1ab864908f2135c01e839b00ca104c0c34003804e00bc019845300560d5c01880210c92006c072846d087a11e426b828d003a001c0bd826d0a42000c09980370076231c2828ed1006a04bc01c80ff07360904209829d030d00f6017802708f200cc22984d715ba0164580403b800e0084072801b000604cc0158033051a09b4290802f006211e400e8fc121660cfc25740378042039400d802b00660a341368521004e11b421e803a800700ac0198021051a09b4290802700360394236843d005a00dc12182b505a6000c01dc53507cd000e01580330a42009c017845306ae008432480e508f2135c146801d02f6141401a8003082600e4160818701fe0a741204039804e11e4019802f08a6135c015835701a6076482c80e115f5000e018801d000611e41d784b0806b11e400e833a80670084146801b000e0c1c13580e508ba04e409a80371ca100c601580210036001c08481630c3d00ae010801d0036001c0bd846508b204e409a802b006e0b545018031007214140198657021a103429d84928067000c0188039006600840218035081a3fc201cc031004211642328007003604e409a82d50056042c0a784011dbe0f9201ac02f004e00c41a9847908c61164232802d000e006c09c890d09ae00cc1cd803501a500ce017845908ca001c00d813908f204d401b801d015a0194098403180421164232802d000e006c09c890d006e00bc01380310d220e6a018c02108b21194003801b027200ac087802f0066102c013847908c61164232802d000e006c09c890d09ae034c2008031116200d6003801b0042119422c8139005604d416a8a03004e11e4231802d121a135c017801d0a0a1a340ec808101c22c32019c021000e006c2328459020204e2018c007003600842328459027200ac09a802708f2118c016890d09ae00dc728802f02f61034081810d13660e6c1b78485006100be013801b005a001c017846508b202744868138805f008400d8007005e059c0ae80390c3e0422017c021003a009c00d8007005e00f401d803502ce057409c809d0826117401989851fe500ce013809d00ca01fc283852906fe0c0c01984b904d60aec16d80cd00e6165c042808900de1d94420881b0a82051a01ec02f0042006c01e85250a420a34183826b08ba3a6a01ec0270036018c01e8165013900f60318303061600f2031c02f0042018c01e828d0aba10d201ec2710079018e052801a807b007400d8e9d00d200bc010806310463c3c43585010079018e00d8e9d005e009c1ab8021000e05ec01a816702ba08cc0328f0f0272085c21e82f701e2018c71e4069804e0d5c428886d107a205443e83490a1a05ba017c01b02ce009c017802b0042023c04c402f806e00ac03f801d004e006c088802d024a059c243809d05fa243413284c908960ad425c82bb05a600bc034830d019a141c0398597010a022403787d90eca21043c480790f490226013801b0222) (ReplayFast.packedGroup 6 0x110419e413180a2356a035c13108062594035820102ba14840c78f810a6e093209ec10d027a0144108421788fe3022108c40517b504f60868131027a0144108421388fe3622108cd33008e152a09ec10d027904c60f18130827b0144674404f809e00da098c131027a043455c413d8262043409e4131826204341034131821a0144098420d84762d32105caef00a23502104cab9040f014464d410d80b204340298405152d081612e8b4482bb100c100835509161482086d08d00a604340ae8b4703fd058e0b18744814b098c76780a520e90806201907083ff013402982b883fb014c02c8ad483f70bf415a41ed8646084a092c125173502fe02b80be80730cb401c40f5816e03d2086c059021907ae47c8c88821b078c08641e788fe34e2086c10d03cb014c558410d80a604320f1c3fd1d8d077e3208de71c2e11d20edc3cb2059076612984ec8397295406a89f2838f0f8476841c580b234d20ddc0b702f106e602c8d3e836f065c7098184836b012c53441af89022f820c1c5b9030506ae12d8b72830702b40c141a980b236120d2c04d14a5068602c8b58832b01644f94189881e3a720c3c1810331060e0c1848300b212040bd8d468307120c2408dab02f70f9400f415b82b63fba0bcc057006d05de02a8d5682eb012c53a411380ae044a0b7c05502dd05ce1f78aec829f0e3c0a78cd882e3015c6d34109890604220b7c04914b105a62418b5882cf41f422c814c82c712040b8415d80b22b4a04ec3290139056e27d801e82af12042418daa829f383481541478a6a41f475185228287120c6d3413f8656034a09ec48315dd04c62418d40825f120c6cf40278656009a094c4831a7d049e1f782c4824b038c5da411f84b60fcc74a41198796007c2e5410d89062b52084c4811a8d0406241848115e503fe24181ee81fb012402a804f144103ee2418da481e702d403940f1802a269205fc04d00b228f204ec0110015026e6f3902a80570e1c1ac802a806f00c401b90b680d7100c83940638bc2161478b4037813a01ac0188037013602b4031803101e209441db8443017e10bc127865b054a1204482892680c702b4047832901a603cc02c853518a231046258b29085e0e3c11d8e0907de14941298063074103ce02c8c4480d7026c01b803100d6431a047ccb906d2023a035c09d00d6020606783e121de128404084591db903c62408c4c80c7379c6f18063069503ae29a8f61081e426a073c23b0455000e00186dc81bf000c06f40e180063b5a06ac0031df1034e0018f4481a3000c72b40cf80063892058c0031ce102be0018e4280e7000c6f9400b8006002a01bd0b9006e3c0c0184037815e026c04e80370062034403980cf00060674069818101620dbc6fa8491093a3892058c9cd016237dc78940d38346033e06783f10122034c7bf40cf98aa2374596407398c231b412e83f1019e275c76883cb00e62cd2068ccb906d2034406a89cd134608ec78986150cca3bec7bf40d5885e0da40d18edf1d8e0fbc1df80d38cbe01346f186e9147d034606789d68163273c1f88f7e80d700c42408059189900de04e809b006e01ac01880d1090227541a880b080d700c4863832900620f84768806b06b2034c4e689cf1346097411d8efd136202d438240d38346000c7a280d304ba2dcc85e40d398b63154620838f1c2a3362035c06b08b23fb2067c1a318c2237459a4037997200dc06780d18902068c59988dd18b900de65c803718b2274c4898b30819f12044ea4037806e174205fc481190502ee00183291e8902c60268a44815f02b404d40658d2e0192056c329004d026e04d844e815315dc28b40a583ba06747ea8fef0aea14ac289409b8062120c04d40659e56019204ec03101370164610409387e6024600a83831d71018684c8640806717f47e8403180c200cc1308030810b0fcc12d8e7a80770fcc12d8e6a8067309c01d8c57186e0214030803306de309c29a849302062cbc0ce825316e5023e29a81c509260a2c0814085984e00ec6138c57165e30dc4e881a300662dcc03cc253008714d408140338066010c34f8060806731d461b8c5704ba00cc613804300c23b4465c83cb18d20fc45978073847639aa021c03318ea30dc030804318ae01a40398c6880d3005c660806880e7226c0304069802e16cc2b48f04808730dc4e88c750086309a030cc6300c201cc0348b2f218a237c634803307aa003c01985d7201a06cc29a8f0105b23f2c249821f06b20c9c81c8eb7174a0fbc134852480e731d40198c3718c60184034807918d2003c62b80730b6501e6001832b001e00cc071800a80c3318c862806918ae01e463189d1186e00cc29a808500c231a41af87091d6e2e941f7808ba0fa14941838267011309dc1b1832709ca3f2a030c53500c2094c12d8525081e2e92042c073006501a60348c6280f3318c63a89d100f231a42418c270066038c623832b0006398c520407980660fc41af8eb700e70f54597406180060cac7a286bb18e231dc8668c46806b000c6f24033806600d434f8078806b274461b803300e62e940018c5704b600d403c8c6f165e005c0308e25010231cc11f8b4518f60f2c252834480e700cc61b8c57006a01e46378061016a0f2400b845d0a52094c134826703a62d12019c073006601e2039cc6f006a018405a8f6b0a3e)) (q (ReplayFast.packedGroup 6 0xb8e03583e885c3199406342df865a034c01242a9855232da16ec5351fdd0b661c182ee80571a5c01542d789022c0c02c8ade8263014c2408130846f08dc6ad42d58902015c6c4404f809e08847fe8ad885a7015c5c442cb94320d7c6d74207840e0b2c558420780a6081a167c05921d5011e0238a58859b14ac7f742cb80b22ae2164c0b70441093e02c824e858f057c09942c3804a32f2160c02f193d0aee0178cca847b08f45ae42b980b20692094c05902510ade0178cd2856300bc66e4113822600da157c05914f90ab61f883f314750aae0128cbe8553016464b42a18906009214ec04d14c50a5e02c804b146105d602c8174828701640a1428f814e00348114285814e003401f428380b2012c51c427980b2299213bc059009629f2139c3f30b150956189892e805f12e4017424180b20952017c02f004e0826012861c83cb0904664402f805e425c01b402f804a08240178cb90be900be10481e504e6082413b827904820a0c2178059166e276c6438c971f6a197c71b8697021a0a145d8904504b6328c017892e850b03ac1788ca307de4012141c0591949079602c81e484f3016464a4277913609ce10480250be908261048025197a326c6558cd1191632e415281e921aa2ee42ce82f104ba103c667426784e63a5a0ddc3f720a5051e19680b50015030e05b80c280c301846f040d583b21492037c3cb06b23ffc72a4025804a01bc05b809121163082048c055016e00da012c5b500de16e40378091028e00946528c9517620cb46438c9b071e2a2465180d5192e096c1a389db2056191408685a1033205460ce8318804b051c85381470122325c0378025080e09e41cc810c804b326c1968ca300ae00dc06a80b1192a329464b802513b5035606a824e804b0e3c1af902b009a18ec31f8641149216a43428613098a0774012414780b201bc0a38bb90b7232ac66890d51915051e13b806f0122322c65581e900aa00dc0a38cd11e6e05741f6414780aa00dc152859d1bde094c667811f880e3a72037c06f193e0164665806f84fa01bc048811f17620fcc1338c9a823f01bc0dd8059195601440258bb907e6322c55c8a4b03d2096c44f80a7023e05447d0406f84fa051c048828500dd099e64b838f08fe3ad47048ca1079610bc00f8ca480df325c1c78b3707aa0a0c75a8ca307de043429a852504ce0f94037428387e20a0a142c059028d0a0e1dd8edb0cbd051e64d8147044107661f78eb6828f07640dd8cab0506333c028804b1572292c0af80a70132025c1c381dd1916029429a81471f2a0c2c0fb428380a2012c55c8a4b02be029c04c8097070e07747a38c8a83b3024465b41bb8376327c02c8ccb037702440dd8c9713b632740ec835f071e40ac31d863508fe328432086630c7e193c1418ca5003e0f2c8018338850710bc72a833706f5076664d81bb80b208840488cb71992277c0288ab903b22ee40dd870883b3024465b89df06be332414189df06be0762141c3ef07e23a746678c8b04a609a40f48e9f070e18b20ecc34d0c82198c1dd81bb87aa2cf2036c25309f100960af809700da027c14f802503b208ba048c5b5012206ec64a403387ee00ca140c059195509e620383c883770164655809184f2326c04881bb04f2326c0268073149109e602c809104f203441104091812209f613e8c9c8123024464d8c8705060a045d84283871e0fcc12d901f03be2cda140cc9b00ae308419480b119360054127427d80b23322048c05901220ca413c80b1043d09e600a825484ef014455c409197720fcc048825484eb096c80e83f303bd02a61fb80a884e73cb475841959136065211ec04d00b228b20cac483047a09cc12e819503462dcc0d042738906028a138c6671efd065665c819484b3013402c8988848301ac120805904b109960698b8e84b3226c035875684ab012c525424f809a2922125c23b1e25090602c8c9c847f185c6494213842635c2052c47f09063332035c40500d6417c052423d80b2352211cc13d1aba01640268a60846f013452f416f817e05bc018423391da089e527804b19d1063e0c78a69009635020c7c059031d088e19281f68067098c01940f58906322a052c0a5044603d410f422380b20296052906501ea31020f1c4831911029603580a507fa3aba052c2270466089c05281e30b7203d4111805518fd078e6ae81e31a9201342418a61168e328a113c0f5044208dc052825d04de2f7c2dc822717ca15dc07a8be504722e7a11bc0f50442029413780f504ba16e41138251047a35646af80310aee08da11ec057017e2d1c01b40a5814a0a0467840a5814a03d45e480571739029607a80a50b72089c12f826f0a12094449680591a2e15dc68e40a584de029211cc251046f0a9c496422788c641c2052cced0b7233cc07a8c2f04a20292112c1f7001a07b2111c05521aa3212110c059043f0154018421d80b2416a10dc0591ae1079e0f38d2e84232a040268dd4840335040c7c04d14a904f602c804b14f504764848c94821b11fc2418ca0814b0a9c2bb80a5023a173a052c25f0aee245c235892c80d7043409e80a500d62c12052c1e3027a043405284051535029609e810d15d2097c56c818f160e38fc3078de30d2e080458080a5158d080609e810d21aa2b1a0c7c10d027a2b64577805508fe00c4581815d9e3a) (ReplayFast.packedGroup 6 0x9840c64159814e0e8c0ac418d801e0632031c0b500c506360c681b1801e0ae20c6c21d1a6500ce00b8032831306c47c4415b831a056c6ad81890ec5062e196818a82b7056c009818d03123e7c7f181b5168e0a4412682db05a206ec0d99014837706ec23f8be100ae0b1c62641bb97ae015c1638c42836b06240c681e6832735c40718d84831b056c009805903123e7c7f181d7115e0a4412682db031a06cc809418d9f3e3f8c148824d05a20b6c1098b47031a015401882c7042d06365fb82c7043d062e05a8332831309840ad417585c602ba0adc15b001e34e400d869f08fe34ba0adc059001e006c6c4869f08fe35c20aac4971e3d04ee009818c823f012c53540df886600c2007c01b11be05bc00d869f0036003c09b80df0036047c52a8a5914b611fc0718a5f0276014c510411f85fe037c00d800f02aa171c1f581b30bae403408f8f81039e093418e82931f2e07dc022835902b602c400581751a7e2d646a1827517ad05d623f80e31ac1056e3c7880703261f120aac13b0402038c837413b801e06cc2eb900d1e023e040e981651f36224422d8db30269037e06f869f0035037e00d88df01be06d2083c1d91d39037e02580bf01be006c0078107026e4034118800f03663e0402c8a7702ea0a5c0b782ff03860f5414f803b1f3a28e2083c01b201a06cc0ad811e81bf012c06f801b001e041c02a80d1148d04de068816e820f006c00782a50386015400180d11485037e0da804b01be016453e801b201a08c402c800f054a070c116860f1bce05d409b8a7b020e29da09bcd0f0b65041e083811f801e06cc8068f81049a0a547f7410783660b7200dc01b055a006c19140cf964602c459940279ece40f479c8fee8037006c01380cf11360802067c89b0369011e12d82728067096c1f981df05c20b92013c027006609e45294033804e012c01940278036009c24b80cf031d009e00d8027008e295c52a8329002e05bc0588a3705ca190c33280c701a2296a023c1b5002e016453e82a50386016405d8a76804f006c025804d004e0cb46a08017001602dc0b740279a820ca400b8d5702de35345ae80b117b6096c1f985df05c9006e00d82ad0646006e08380470036009c8484107808e009c00d80bf8096037a023c01b008e02fc13c80df027e0abc152805100b2288c53b805503d24354018859d1bde28e4129818914f5037e02c8a6e817f012c0234063880e022a023c01b065e011c52b8a6314a628b403582e314b60f5452c80571caa11fc51e865f0cce08dc6f1861703fe018c530831b04ba1ba470182310336067414f81dd031612dc0ea8fd51f3a29748228a3680c701ac51680eb214628dc118860a808f00cc00d804700d601346a640478036011a030cd4f16b635548138d4c808f0134023816f1aae35346af8b5d07aa01846ae806307de0fd41788bda80c709741dd865f1bc61a5c3748fd10a2a06741668d5880c3355c5ae83d5065e11fc11b80eb20e62f6c1f790a304b639b200dc01b0b72018a00dc01b020e012c122401b80c6006c030816f04f20cb402c82ff14fa0a940698a7703d243542ce8def1472094c08f8a7a80c3006c1af8063065a29645318a53145a11fc0298a5f1442034c52e838f205602fc32080b70d36018451b825b04aa06ec1f7808b14c1018605b815f0c3e0fbc2038a6104ba018200dc04b00c6006c019c04d1a65006e0b7847f02aa02dc1af832d065e01340238d5f1ab6034c6ac8137047209740198bdb0486037c0af860f0d56109430f822b2196006c834413781160fbc2038bdb04b60952045c3990791018e031808b01c605d2045c06301c6427a031c08b0646018a083c2591315022e031817500c60d7c083813b07aa1c24045410786be0a5c1ea827501173adc1f7804b00b2088417f86251471018e84f808b026e2d5c1ea89f106be3adc1f784ab1a761c24529847f1a72041c83e856d00c6238209bc137055b09144c4413786be04dc51683d508fe12ac75b8a5f14c20fbc29a907d0a4a16142b69101011104de1af815504ea05bc083c35f07aa04da045c10702ea022a083c16f0116041c1568323809601644c542ad86be0a5c1ea847f1d6e012c255832f00a2016415690a314f10ab61f782ad05e228a2045c08b213d090e6f38de30aa640aa045c16f047a0f54121898906be1c2423f8eb7095628dc52f83ef01162982121c23d07aa090c122c04d13ed090e1af8709026f3adc1f78136811714d40454137808e01343128bda820f05bc0838175020e087414b83d500960bfc02c8137054a29f209dc04b145d04de118822d1bfa185421285c9019604ec09b813505a2059415a410782de0bfc1188323048e09140838243213e0cc4115825b02c10cc63078de702c200ec19a901c82c328dc0268bda820f3e74083816084872d5c69a89f109be2f520b0c32702c23e6c1218f28864711fc11b431b94a63c4c53040a997e202a46cc41b580b206d218cc3910726368a18bc25b1be10c3e2c8830e862b14a422c8138862736b46dd831181c602ba186c6ad00ae310a0c6c1cd03190bfe167804685f331140588bd880d3355c0348d5c85ef074c2ad42f58442422a177c38f069619341bd42e988ce3f52173cbff1af636f486a8db6808f07fc0238ad885cb17ec30a90f4858f02cc16341e580d60792167c051059d)))) (q (q (q (ReplayFast.packedGroup 6 0xcb4004800d03e207cc03d8327028a23ec8174133823200240c1815d004a16040f881f3064e39dc135814500be04ca0aec32b0c3904661108037065a0ca402b811882b73ebc69f4155851a0a2c142414f86060c1404b414d87ee097c12a4149a11a2b1a09dc00f0306081a08dc2a3054e357a08ccbdb1a66350408d8d56821f0a8c83c410d8796007c68241079a2a003c0c18cc881df03bc0c4810e81e700bc64740e988223414076885681c316040b340df801e096c10381870455032e8468ce900a22b1a058c0b70ef500e600780250072000c64e4039801e00e465180a9194a02c4061c00f01760092058c42f004a081c64b810d00ae138401b8fcd1f960d647038bb100ca0fbc79c82c480cb18f47bf4039801e009424a8039193a0974054800f194a10bc1f883bf00ca197a054c00f030602a401280c301c2003c0c180250196328c64e81190161032e2c084bf0652325c0b3810c8187060c00782df015314f40548183001e0e3416040b1801e00ac012408f86d202c400780c3011e32e40658edf01be0654030829c81bf286406acdd7122601846af40cb801e030c04783690162032c0ca8b8c819701845b340c386d23b7c1088369090202c600780930566081a054c00f1932060c6aa409f82da025a04dc325042a0a3a030c0610906086c44d803c8127003c158403d807a120c030402b87e23a0c2558eb50056197a01ec21b0bfe015401e809b001e00dc0598092807b00f40d4409b8136086a049c059043a024c5f5409b80e60872045c00f006d01ee0ac844280f310bc06f406d8176082201ec2c9007a1dec10d403d801e058c01e806103060874079848105b2366c6ca80a91afd01860078280807b030c1104033941626ec50490d513e5006e0a683011f6d003e00d803316da003c0c6801304c205d45bb400f803600cc5b68b7f16ba003c00982611f3e3f8c0eb8f8316ee08c40ce81b313560d7c01e8b8501c637b4042805100aa094c58e8a8b1c9600c201ec01b00662dfc5b6800f04c22ddc7f181b313560d7c0ce81d700262d741db832d01a62e1c0f48cd900aa095c2fd903f013e190c31c807b15da0df41f78f23067100ce0d8803d003600cc009826102ea068201ec15b03620984030817b00c2006c0d881d70bae3f8c0ce826100da00f40d090d300d201645af89a7085e01e41af833705dd01b60eb85d702b63e7c13083711ebd018600d803303622d1c030406980b22d6a030c18b029100f65c18b7d16ce2e5c0a789ae80672dd400dc033007a006c009826100c201a400d81d700260812034c069003600cc01e8261002601ac1a3815b168e01b407583131b9101b60ba8bf680d3006c019803d04c2004c030c06b032602ba01ec01b04c2004c019803d168e05d402c830d17ad00f600d8261002600cc01e831101d100f603581c4803700cc65c801a8067056c0c68013006609847cf8fe303ae08c401e8d7b1a9a367c02381b3141a08146dd853500c236d41ea860b01162ffa030c15b0006055403182e6807b06347f181d704c200cc0098069040a00f40d9806d013601846d68dc9142e014402a8b4507aa0d7c582803104a6041a04dc06d031a056c0238535011709a4081406d831a004c0eb8069040a00cc0368b47181501b60c68fe30366056c01e806903ae098401980130a6a2d1c5a28c0517ee26fc12983d506be035201ec18d0026075c03482050066056c0368d5d0442062c0ae803c80db056c0aa8063007b01a40c68033007a2d1c5ed403d865a034c0c68fe3036601a40ce82610066004c01e82a5168e070c603403d859628646e88c0d007a3362034c18d1fc609840198d7100d201b46c283f107aa3adc1af90d080db09846b88fe3033a06cc5008f4d03162faa034c18d04c200cc6b88fe302b6362c0348d8507aa011c29a81b314020d7c3848beb04d20352034c15b0066362c0c682611ae234cc7f1819d076e000c6c38cd900aa17ec6128643036628040b9808a80c300cc0c680131aae357403485b307aa3502019c18d02b600cc130801f02aa0f92023c0131e02073409d8191035a0a1a019c047006601640298ad6808f00cc023818d0026056c780806d006606d404d8f9f048e0bdc11880591a9e34fc21783d501c601846fe865d053e18242e081650d6a032a04dc18b00b22d1c5ec404780b23552019c18d21d201b40c681bb039e00cc02c8261008e014c571404795b6014c56a83d500f100ce0c6806d0376073c009805900660d7c02383d504ea3adc1f7807917ca075c5a2825300ae3a74628407986be10bc72a85a50cbe0dd404d40478026056c0eb8205168a01e46b140338376063403680590026011c6b28d4b0066015c1948be501623142023c1bb031a01b40e780590026056c78081b51a8610bc02b8c43008e2f5c05981d31a923f8c1b182691c95074e1f8823f04e1073e0e7801302b601644ff89f9085e09844f9805707aa038c7da89cb0b6619744fe8b471f3e3f8c1b185c1136e08c413480c901f217620ddc06d037606320e7c05900a6264a0ddc15b031601640098b4703ae08145a2807917c501b6357818d21d206ec0e780591a7a27c469a805707aa014c3848c411caa2b4c5ea865f1bce090c0368aec839f06ec0c68059039e062c5ea41cf93e20d7c1968fe301a6067469b8029071e16c20ddc0e9036b) (ReplayFast.packedGroup 6 0x1d61f0807500ee003c02b80b1006d01de7688a1880eb01dc007808100ea0054068803700ae03545c6407587c2006403a86451dd6003c22d843d08be00dc79780fc80ef02ec0494075801e185c0e3808100ea01dc03c8241194901e62d081a30dd22a0c0268dd680ef003c4d78a1d0496278a03ac06100e3298c0268d5e80cf339c67289e517821c24675405f890200fa027c47f007f007402c8cee8043016400ec00d1916188c00e8d03004233a200ec0f5001b089c1308d0308fe346400e8d1501c6004c0be800d015e342a00ec227007e340c035801d1a15010602e823280432294039889b004100fe1f080f08043342c00a8edf070603c41ac8ee50796345481c860711b10076241800d991611fc68c8ce9019608cc1108013001a034468a400d808e059467c82611a06038c006800b13d100365a683d501c600643848bc91f3e075c11880ef04a609a473583f11a35002e006800b21d211dc00e805f004200fc03f804109ae133c10c8fd90a52103402f804100420cb401f807f08ee007426b84cf04323f6429481f506120bf418e804f216a04cc22c80371112054c3438772808300742c68020807f008402f801d009e052405380411d6201d4020801d00be029c04c8477001a133c03380e5007d019e23b801d00be133c0538021001a0ebc2914041803a017c6f481f3014e026401080710179008602f801d0972013c19683290656017400c802100fe029c6f48041216a104413780ed1092202c37883ad014216dc361806710e61324300886880cf0bcc2bf825f03d5010602f8021014e43b2010c07700ce017c00e800908ee0034020831f064a138c13684d303da118c010404180ce017c00e84770082134c18581f48083138400e403f8082122401f407780ce013c196814900be0cac20880ed08d621243b7808d01061f24378830b015607d2033c04f00be007423b84d7099e312410c8fd903ea0bf418e832d0292081c195824900ce10440768849101620943f2822900f20e4467b406786120bf4196800908ee03dc22c81390abe00dc0a5868700cd01d601b832d0652160422182510d0e20a42bc810f03c5019e4148773022a1d2a02fc05f05d2007202fc469003a013c19680090652019c1d1845b07ca081c624813905fa0ad40fa8fe5064a0854124810d00bd019e00e804f006e0e8c2fb401d809e0cb400483290656003403d83a5014e01f407f809500ce07b40fb8467029e04ac23080f70a520f9400e807480cf0cac03d83a500fa0254194832d01fe029c02780f30012003404b8077028a092422d83e50272019c73b810d042a017a04bc32b00f60e9403e809501fe00240e882fd02cd01f619583a5014e11a404b407b809e03cc03d800d014e37a404c830903ee07b4758809a80f7120c0fc832b074a05241948d0303de0c643e04079841a33e203ac32d06520cac28180e880bf1f843c7817f0f55013e027806106520472027c05f014e013c03a807d00f201ec04f800d021609a4082410b801208940b5840d01ed04160f681f681ff0c74111407b814e3a24758845b00ce3a6a03cc07d00be0cb403d8159006e094407f8057023620a403c90c881ff017c0ac803701fe120c196832902e103fe02f8159065a03060bc8cc880fb030403e40fb80b202a2060c18300be0cac0ac820880fb00dc0c182f480eb017c053804f065a0cac03a810500fa03040af846501f603fc0c18107197a333c1f8825d101503fe07f832d21be03fc01b810b1716375c6e38cce82170cb4221832b04ba202c40783f1024503fe1968329065632dc6cf8da71b5a060c1f884431876219207dc15f02f10306004872b013101d6053807480fb053c136407582da217404c405f840e0ca4241820b040e120c19481fc809f013c18e832100be01c429b807500fa148422e813b040e002409082b5023200da03ec04f001a017c03880c1051a0a2c02283590a6e0a24129813b040e0c84194847707de03ec23981dd00fa03fa07dc46308b20cb4194832b07ca428c2b985330fe61fa43fb87ef0a7e3702060c537020501c60388155020501c614c829b0509017e196832b082209bc02f807100be0cb41378329115a0cb41958411065203ea02fc3290d460cb4137832b082203040968d81198a096c02f880a81830cb4194820e809f0cb4194832b009e104413780c10216083c195827b025b0ca41f9880b04b614c2085c3290d450306196804f04de0cac208832900e2030407dc0fb116e2eda07dc32907e2202c12e812c81830cb419488ac80e30cb4194832b04c6202c1fb83f505d9017e196832900be067c194832b07e603ea02fc32912c5013e027815d00e2017c103407182ba013c038805f814e37a404b816504d6119c02f407182ba002423b800d018209ac72d830705f60c1409c8459021601c429040c18306057400485a7026a030409041358b4e0574027800908ee003418783010a4614a422c81351fe601c600e80712166058c02284850965058e23b81c8803b0074245902282bb013c3c0820702760cb4221803704a204660ae811910510576194823482330cb419488be809f046409d8c4903f6013c099c1f9001a04cc0fa80ab042a408a099c0090606163c184831482330024053811902660574033816302ca02640b3c45b0271058e04d81f680cf0bf403382b482bb)) (q (ReplayFast.packedGroup 6 0x29403582c3196e025431082d9048101be01a80750006009424180239a8201cc0118da8806b00d40068bb90902120c0378c088103003c150406f80ea2fda01ac06f065a00d4040406f80b201a40378bd700ea06ba037c06f09060b7a037c06b00dd020e24180751a7d01ee16b820680f312040698b9480e732dc0c18dae80d301ac6438095193101260058a6c808f002c53c403d80d632f424084831b7201d46cf403b881a3a72000c001039500de000809c806b0004199400b8002002a019c00100e500b614b823c80474354030400d801e0032004c0090039006e0578001a1560002004c05919e50006000801b19e600b4004803507e6006c0198001003a3dfc01188ed06a2279201ac0331136000403b403380120004062401b80420006000801b0282002200dc01b005a096c004803307e600d42fd8de308f500d60078033006a009401680090036096c1f981df069e0e1c73c403580360024016827504b60fcc0ef834f07520edc06680b9006e106c043811101c6039c01d860f06ce38dc6f1864709d2066c2f38d208067000400d802d04b6003c00480e3019a00d40c180e70c2a00ec0238cb9007a12e40194047801200040718d9f0012038c0dc403d8cca00240718cb91416281c5048f7f00a60fbc75789968077006c016825b12f500d600480e30551000600d8009006a00b401d82751136096c01e80e704762dcc30a819d034617240008a0d00b227d201ec00f1136006c0048035005a00ec13a861c807700d4004802d0036096c00780e300760fcc01b8085069a381c32084451c2e184c82484e901b608ac11782eb04fe13d40c082bd01ae252c0d3403b913601a45bf403586b200b47f583cb006e226c00d825b001e00d45bf8cbd01ce08ec30a860b0b92283415f8000806b3fac1e58037113600d40344037803600b412d800907e63e2c705865f0cce0e1c71b8de30c2e03740cd8f4b01bd00d602c8feb0796226c016800f0012006c01a8037007608ec127403781523fac1e5889b001e326400d802d04b6002407386150cca013472a8a72806b02a41e5800f006a326400d802d04b60024073823b0c2a014c30585c90cca032472a80f9141e3d5457e40358796002400d802d007608ec04a401b801200b400d8035001e018464a8183113634f469883f300f601f410180648037002407183b71a5e01840234009807a00dc030800900d600ac00d8b56806f00dc03c803d001e00240358c990072326a01bc0490012120c2408037010601d41694083890600dc024805716ed012600480b70902120c01b804880f300f4004800f012101261ee80751655011603a8b62807b002468980b72171006e241803c80130124041802d019a02e400d8045172600245c790d516bd0026022800909720992022c045001201e406982b6810701e45a78c8d008b120c0224079801e30aa02dc00f004100de022805b016e05f401b807501b1016e05b817d022500f6022805b00d633d401e8d2e80b702dc0be807505aa00da022c045009333ec0308d34808b30ac0228da700b2350a022c02d04b62dcc0d1819d047608ac30a80450b92002400080d314350116016825b16e6068c0ce823b0456399c30a8ddf0b9227e4000c00106de3b440ed8044805b012401680b3016a016c03c800f0181016e01680b302fa00dc02b8049005a02cc05a817d02ee00da024c0491136038c01680b300b6003c089405b805a038c059805a8093012403cc097003901260498083201e020c03c80950306024c07180971a822d746af811b047610cc0248dfd14b20f2c078409780ae024a04ac00f193600e464a4093805a02cc04590ba810700b4059822080f301e402a860280f337e4301402d805a020c0078bc50106003c07180790106003c02b800c810700b40418bf700b22f5a041c483005a3b9c092408185060582016c02d012600b444d806f80b22f62016c08121c60094056808300de301c606801d17b607a4152859d0902094c0168043181101be04090e3004a02b402c8bdf17ca0e3c2408be100ea2f740b080f100de3b7a049c89b17fd020e5e1806117a901e65ce80b71795013e03a805e806b01e400e401b8036007e00f80350c4203ec0834035801e060c00f81e50b720aaa015c00f0105007e00f80ad001e060c07d8cb6803f003c0c180fb092e00d465e82c3014a007c07083cb0056333a023ccfb01c633d200dc01d0466024c027809500360164023909c812b013c056844102f5024e00e80ad014501de03b801c810700f464a4081801e01fe130823280ef0164673407580ea01dc007800d00f30164671407780ea02c4832803680eb0f84768807907de0f840358075001e1dec1a180b5016e0d6400683ff00ae01dc61a407580f201d429e807f002a03443bd845904a200dc05a8081054e118c232826f00ae00740168929122e24b408b853f11e22264495407f80fe020c119823d02c2096c0468c9b12f627da046c25b049e25ec12c4083880201e203fc079080201d4152806d009608cc02c8a391316068c18b406d80d601b203ec233043a069403dc0611a6501e62a680b707c203c40b7407580ea007403a85ab0ef602dc02b8c3e80ef30c45ce81e1164e09544e4407580d6003c03a81830c42082203ac06b00ea360c035800f00ea331c5c183e11da2283c04089131b85) (ReplayFast.packedGroup 5 0x4e00d8005800a0004009802f01a6327a009c013001e010452640258006000464e800f19d50036000800d19ca003c64b400d8002226c006807f190d00360088095000300342418001031d003601b8001030601c4000807d005600b400689f70346244c5b982390902094c0218d5a801b05f4000807d005600b40b78035001a0134217808d004a28dc1b2802905e200441c38fb2806b000417f400d8006427c000c4830066000400680111a820654697400180660034008832b0212120c015805d01d62f5c5ac8001034606ac697400d82fa00ac019800d0212120c00589f3034600d46a48b5911ba34ba01ac17d005627cc0d181831a9614d46a080350796140c118803906b201941f7852504a637b469740399f4618647e640358056068c72a865f1bc606641298102805700842418ce5006608ca014c0370066099a008c03d005201dc0158329002a004401a8b5b00ae00dc17c89f5034606ac6984011805200442fa402b802200ac64c803580b200a2015c1290053004465e8033025d008e0078483049d005e1f886430cca3c141a78e83077e106c1d484450c9500363ad8003800601ac0068011801e016c673400d80060044035815b0046000e001800d00d600ac010800d00d600ac671400d8022005c00180611211000e001800c802f004447c8483065a034c00b4011806e004401a817d00ea04c401c401180ea00d4014801100bd00f605f9090806b01ac01a8077001e01b201ac0c300fe01a400e401180c23b62006c0170102005c150800d0022062c4764017802e0064014c62b0021009651689891226298200bc017004a00440148183006a00f401c81ef15ee0a946f7810100c62bd201ecad5007301d403d4035802e009400c802900a200d4240807500a2014c6ad4035802227cc5ac84811226351c0318d488053005c012801d009e028a00cc00b006e063a00bc00f00b6339400b814700230044010801880230064008800f0047016401e4019802201ac673806b001e326424080831aa1004601180110052006400589e4805308cc008c0190046004403a8095090627cc005818e8023025424089fb021200441a88136804700640108023001e0b7c240804b00b2011c50a4023801e000c0128075006a120c02c8022803300d403780450006016403a801904b600e40d18b7302d1006603a801900d63394676835f071e40ac31d8b490b520534014815119e101160378035008a003c01f807308fe01fc672407380b201ba022c045007e1204034c05900d1011602280590129011612d81a309022dcc02c8045021101be01a800d003a096c0378073034612045b98b8880e7))) (q (q (ReplayFast.packedGroup 4 0x9c12d83171c7e068c30786150042379c3328015018d009e000800f0012003400280230346001c12982a5090201540128fa9004e0ca400a8043019d009e000800f00120a9411682311f5200a4000800f054a14d42f080270a46158433085750ba61522014c0090902155a012c00d0002002400280230346183c30a860d1bc619942f9847119b206f40c28231004a055c013c53521023acc29240258086003c0048329047601e2003c00f0002001c0064023806600860048483140d006e01080090906006a010c009001e120c010823b0012120c44d8b768043003c006800900020a94116860f0c1a378c2f9801d032e007e0de8184803b226c004800d0346281a00dc0131b5e00340478013803e0032007c00d00c20002006c02b0013000402d80090066090400040098012016c000400980020084004800304f900260028cb7000a0aec000800900160902004c005001204fc008800113be0d7c0308207004e2cf41ea82751d6e049c5dc400981160154000400580b20006000800f1692000c01280010046004c008801b001e2794006835f000a0cbc1ea84ab00ce33c47808535011209a42918525003a16141f780650011008e006847f0002003c01f40018002321c00980950021006e00680010036321c00580231935006e007800b0465) (ReplayFast.packedGroup 3 0xc009800500b2372c000800300960054002800b006628ca005c00f001a002400082a50016068c11d8fa90c1e18346f185f3003e11c200ac00900060004002814280170004001800b000a0164508400b806e002400080030016120c08f8005800a0054005800909060004025803714d10056006800f0002001400a801b04b6012c010c013001200344c58a7d0346001a00dc00d0012000402a801b009600c44c582cf1472068c00382530075006e000801304ed00560078001001a00240028483002a008c0d1801b04762dcc1298025045a07040df81b68037004c0198b7c802b003c0008009001a001400d8011054a)) (q (ReplayFast.packedGroup 2 0x43e430a825d000e068c00c8059142224d400e8017002100160008005002601640198dac802700040028019027a003c000800d0096016412e802080170004009800b00b22e32005c0090002004c0028059090600540058dd6802b0004009804b006e0122005c001001e002400680131226016450c40058002) (ReplayFast.packedGroup 0 0x12120c0048001001e000c006800b054a001470186110ba6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28863 : (runProg 6 (evenMask 217) (s28863,get4 s28863 0) p28863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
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
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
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
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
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
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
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
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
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
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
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
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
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
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h83 h85 h89 h101 h111 h115 h116 h118 h121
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s28863 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4482,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1206 32),(R (R Z6831 u89 89) u101 101),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u111 Z2228 111),Z7366,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3510⟩,⟨⟨Z308,Z4730,Z308,Z308⟩,⟨(R u32 Z1426 32),Z7035,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7485,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3763⟩,⟨⟨Z590,Z5202,Z590,Z590⟩,⟨(R u96 Z1602 96),(R Z7148 u101 101),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7586 u83 83) u89 89),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4058⟩,⟨⟨(R u50 Z898 50),(R Z6569 u101 101),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1950 u54 54),(R Z7262 u74 74),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3248,(R Z7703 u89 89),Z3248,Z3248⟩,Z4260⟩⟩,⟨⟨⟨Z161,Z4526,Z161,Z161⟩,⟨(R u96 Z1244 96),(R Z6889 u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2260 48),(R Z7399 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3591⟩,⟨⟨Z375,Z4772,Z375,Z375⟩,⟨Z1477,(R Z7070 u85 85),Z1477,Z1477⟩,⟨(R u118 Z2768 118),(R Z7509 u85 85),(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3860⟩,⟨⟨(R u5 Z638 5),Z5416,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1648 96),(R Z7184 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7615 u83 83),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z4102⟩,⟨⟨Z991,Z6747,Z991,Z991⟩,⟨Z2022,(R Z7296 u89 89),Z2022,Z2022⟩,⟨Z3328,Z7734,Z3328,Z3328⟩,Z4322⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4586,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1327,(R Z6938 u101 101),Z1327,Z1327⟩,⟨Z2340,(R (R Z7423 u85 85) u89 89),Z2340,Z2340⟩,Z3647⟩,⟨⟨Z478,Z4917,Z478,Z478⟩,⟨(R u32 Z1522 32),(R (R Z7096 u83 83) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2807,Z7535,Z2807,Z2807⟩,Z3879⟩,⟨⟨Z695,(R Z6121 u85 85),Z695,Z695⟩,⟨(R Z1761 u114 114),(R Z7211 u74 74),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z3109,(R (R Z7644 u85 85) u101 101),Z3109,Z3109⟩,Z4154⟩,⟨⟨(R u5 Z1056 5),Z6775,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨Z2110,(R (R Z7320 u83 83) u85 85),Z2110,Z2110⟩,⟨Z3412,Z7795,Z3412,Z3412⟩,Z4392⟩⟩,⟨⟨⟨(R u5 Z250 5),Z4670,(R u5 Z250 5),(R u5 Z250 5)⟩,⟨Z1377,(R Z6980 u85 85),Z1377,Z1377⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7443 u89 89),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3701⟩,⟨⟨Z541,Z4985,Z541,Z541⟩,⟨(R u96 Z1560 96),(R Z7116 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u118 (R u116 Z2867 116) 118),Z7566,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,Z3994⟩,⟨⟨Z762,Z6361,Z762,Z762⟩,⟨Z1825,(R (R Z7234 u74 74) u85 85),Z1825,Z1825⟩,⟨Z3158,(R Z7670 u85 85),Z3158,Z3158⟩,Z4210⟩,⟨⟨Z1151,Z6803,Z1151,Z1151⟩,⟨Z2170,(R Z7340 u85 85),Z2170,Z2170⟩,Z3451,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4490,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1215 32),Z6844,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u111 Z2232 111),(R Z7374 u101 101),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3521⟩,⟨⟨(R u5 Z315 5),Z4736,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u96 Z1440 96),(R (R Z7042 u74 74) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u116 Z2673 116),(R (R Z7490 u83 83) u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3823⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z5222,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1606 96),Z7154,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z3005,(R Z7594 u83 83),Z3005,Z3005⟩,Z4068⟩,⟨⟨Z930,(R Z6719 u85 85),Z930,Z930⟩,⟨Z1978,(R (R Z7269 u74 74) u101 101),Z1978,Z1978⟩,⟨Z3252,(R (R Z7709 u89 89) u101 101),Z3252,Z3252⟩,Z4274⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4536,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1255,Z6899,Z1255,Z1255⟩,⟨Z2301,Z7404,Z2301,Z2301⟩,Z3615⟩,⟨⟨Z385,Z4779,Z385,Z385⟩,⟨Z1486,Z7078,Z1486,Z1486⟩,⟨(R u118 Z2775 118),(R Z7513 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3866⟩,⟨⟨Z650,Z5658,Z650,Z650⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7190 u74 74) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7629 u83 83),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z4116⟩,⟨⟨(R Z1014 u52 52),(R (R Z6753 u74 74) u89 89),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u48 Z2035 48),Z7303,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3351,(R Z7744 u101 101),Z3351,Z3351⟩,Z4338⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4628,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6947 u85 85),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2351 48),(R Z7427 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3654⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4923,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1532 32),(R Z7100 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2822,(R Z7539 u101 101),Z2822,Z2822⟩,Z3883⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R Z6177 u74 74),(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨Z1770,(R (R (R Z7215 u74 74) u83 83) u85 85),Z1770,Z1770⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7650 u85 85),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4170⟩,⟨⟨Z1100,(R Z6780 u83 83),Z1100,Z1100⟩,⟨(R Z2135 u121 121),(R (R Z7324 u83 83) u101 101),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨Z3418,(R Z7801 u101 101),Z3418,Z3418⟩,Z4400⟩⟩,⟨⟨⟨Z267,Z4680,Z267,Z267⟩,⟨Z1405,(R Z6993 u101 101),Z1405,Z1405⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z7453 u101 101),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3708⟩,⟨⟨Z548,Z5000,Z548,Z548⟩,⟨(R u32 Z1574 32),(R (R Z7120 u89 89) u101 101),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2958,(R (R (R Z7570 u83 83) u85 85) u101 101),Z2958,Z2958⟩,Z4010⟩,⟨⟨(R u111 Z766 111),Z6393,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u116 Z1847 116),(R (R Z7238 u74 74) u89 89),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z3182 u54 54),(R Z7684 u85 85),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z4226⟩,⟨⟨Z1161,(R (R Z6810 u83 83) u101 101),Z1161,Z1161⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z7344 u89 89),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3462,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4498,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1221 32),(R Z6856 u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2239 u108 108),Z7380,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3557⟩,⟨⟨Z335,Z4743,Z335,Z335⟩,⟨(R u96 Z1450 96),Z7053,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7499 u83 83),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3830⟩,⟨⟨Z618,Z5237,Z618,Z618⟩,⟨(R u32 Z1629 32),Z7169,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7603 u83 83),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4080⟩,⟨⟨(R Z934 u114 114),(R Z6735 u83 83),(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1990,(R Z7275 u74 74),Z1990,Z1990⟩,⟨(R u111 Z3256 111),(R Z7716 u89 89),(R u111 Z3256 111),(R u111 Z3256 111)⟩,Z4290⟩⟩,⟨⟨⟨Z180,Z4550,Z180,Z180⟩,⟨Z1307,(R (R Z6909 u74 74) u101 101),Z1307,Z1307⟩,⟨Z2313,(R (R Z7412 u83 83) u89 89),Z2313,Z2313⟩,Z3619⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4907,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1508,(R Z7083 u85 85),Z1508,Z1508⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z7519 u89 89),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3870⟩,⟨⟨Z660,Z5800,Z660,Z660⟩,⟨Z1723,(R Z7195 u74 74),Z1723,Z1723⟩,⟨(R Z3077 u52 52),(R (R Z7634 u85 85) u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4126⟩,⟨⟨(R u116 Z1030 116),Z6764,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u48 Z2047 48),(R Z7308 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3359,Z7752,Z3359,Z3359⟩,Z4354⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4642,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6969 u83 83),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2361 48),(R Z7433 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3668⟩,⟨⟨Z519,Z4929,Z519,Z519⟩,⟨(R u96 Z1546 96),(R Z7106 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2835 u115 115),(R Z7545 u101 101),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3974⟩,⟨⟨Z724,(R Z6261 u101 101),Z724,Z724⟩,⟨(R Z1812 u115 115),(R (R Z7223 u74 74) u83 83),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z3134,(R Z7657 u85 85),Z3134,Z3134⟩,Z4190⟩,⟨⟨(R u118 Z1137 118),(R Z6785 u101 101),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2143,(R Z7330 u83 83),Z2143,Z2143⟩,⟨Z3425,(R Z7814 u101 101),Z3425,Z3425⟩,Z4416⟩⟩,⟨⟨⟨Z288,Z4690,Z288,Z288⟩,⟨(R (R Z1412 u83 83) u89 89),Z7007,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2464 48),(R Z7464 u101 101),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3735⟩,⟨⟨(R Z560 u67 67),Z5127,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1578 32),Z7133,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u50 Z2964 50),(R (R Z7576 u83 83) u85 85),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4028⟩,⟨⟨(R Z771 u80 80),(R (R Z6449 u85 85) u89 89),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7244 u74 74) u89 89),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u118 Z3202 118),(R (R Z7689 u89 89) u101 101),(R u118 Z3202 118),(R u118 Z3202 118)⟩,Z4234⟩,⟨⟨Z1184,(R (R Z6818 u85 85) u89 89),Z1184,Z1184⟩,⟨Z2203,(R Z7350 u89 89),Z2203,Z2203⟩,Z3467,Z4462⟩⟩⟩,⟨⟨⟨⟨Z141,Z4510,Z141,Z141⟩,⟨(R u96 Z1236 96),(R Z6862 u101 101),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2249 48),Z7393,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3564⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4768,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1457 96),(R Z7057 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2718 113),(R Z7503 u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3854⟩,⟨⟨Z628,Z5248,Z628,Z628⟩,⟨(R u32 Z1642 32),(R Z7178 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z3031,(R (R Z7609 u83 83) u101 101),Z3031,Z3031⟩,Z4090⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6739,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z2001 u47 47),(R Z7290 u74 74),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7730 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4308⟩⟩,⟨⟨⟨Z185,Z4570,Z185,Z185⟩,⟨Z1314,(R Z6924 u101 101),Z1314,Z1314⟩,⟨(R Z2319 u47 47),(R Z7416 u83 83),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3639⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4912,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7087 u101 101),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2787,Z7524,Z2787,Z2787⟩,Z3874⟩,⟨⟨(R Z670 u69 69),(R Z6053 u85 85),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7205 u74 74),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u116 Z3093 116),(R (R Z7640 u85 85) u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4142⟩,⟨⟨(R Z1036 u83 83),(R Z6768 u89 89),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2084,(R Z7312 u101 101),Z2084,Z2084⟩,⟨Z3393,(R Z7773 u101 101),Z3393,Z3393⟩,Z4378⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4654,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1371,(R (R Z6974 u85 85) u101 101),Z1371,Z1371⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z7437 u89 89),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3684⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4959,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),(R (R Z7110 u85 85) u101 101),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2840,Z7551,Z2840,Z2840⟩,Z3984⟩,⟨⟨(R Z747 u47 47),Z6313,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1818,(R (R Z7228 u74 74) u85 85),Z1818,Z1818⟩,⟨(R Z3152 u121 121),(R (R Z7663 u85 85) u101 101),(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z4198⟩,⟨⟨(R u118 Z1141 118),(R Z6793 u83 83),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2152,(R Z7334 u85 85),Z2152,Z2152⟩,⟨Z3432,Z7832,Z3432,Z3432⟩,Z4430⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4706,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1419 32),(R Z7013 u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u113 Z2517 113),Z7470,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3758⟩,⟨⟨Z565,Z5194,Z565,Z565⟩,⟨(R u32 Z1582 32),Z7138,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2985,(R (R (R Z7580 u83 83) u89 89) u101 101),Z2985,Z2985⟩,Z4050⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6465 u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u5 Z1886 5),(R Z7253 u74 74),(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨Z3233,(R Z7696 u89 89),Z3233,Z3233⟩,Z4246⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z6822 u85 85),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R Z2212 u47 47),Z7355,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3503,Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4484,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1209 32),(R Z6836 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2229,Z7368,Z2229,Z2229⟩,Z3512⟩,⟨⟨Z309,Z4732,Z309,Z309⟩,⟨(R u32 Z1430 32),Z7036,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7487,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3764⟩,⟨⟨Z591,Z5203,Z591,Z591⟩,⟨(R u96 Z1603 96),(R Z7149 u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7589 u83 83) u101 101),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4062⟩,⟨⟨(R u50 Z901 50),Z6585,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u118 Z1969 118),(R Z7264 u74 74),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u111 Z3249 111),(R Z7704 u89 89),(R u111 Z3249 111),(R u111 Z3249 111)⟩,Z4262⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4530,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),(R Z6893 u101 101),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2261 48),(R Z7400 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3595⟩,⟨⟨Z377,Z4773,Z377,Z377⟩,⟨Z1483,Z7073,Z1483,Z1483⟩,⟨(R u118 Z2769 118),(R Z7510 u85 85),(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3861⟩,⟨⟨Z645,Z5432,Z645,Z645⟩,⟨(R u96 Z1649 96),(R Z7185 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7616 u83 83),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z4106⟩,⟨⟨Z992,(R Z6749 u74 74),Z992,Z992⟩,⟨(R u111 Z2023 111),Z7298,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z3333,Z7737,Z3333,Z3333⟩,Z4326⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4598,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1333,Z6942,Z1333,Z1333⟩,⟨(R (R Z2346 u101 101) u110 110),(R Z7424 u85 85),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,Z3649⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4920,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),(R Z7097 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7536,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3880⟩,⟨⟨Z697,(R Z6127 u89 89),Z697,Z697⟩,⟨(R Z1762 u114 114),(R Z7212 u74 74),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z3115,(R Z7645 u85 85),Z3115,Z3115⟩,Z4158⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6776,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z2130 u121 121),(R (R Z7321 u83 83) u89 89),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3413,Z7796,Z3413,Z3413⟩,Z4394⟩⟩,⟨⟨⟨Z261,Z4674,Z261,Z261⟩,⟨Z1380,(R Z6981 u85 85),Z1380,Z1380⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7445 u101 101),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3703⟩,⟨⟨Z542,Z4992,Z542,Z542⟩,⟨(R u96 Z1561 96),(R Z7117 u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u116 Z2873 116),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z3998⟩,⟨⟨(R u111 Z763 111),Z6365,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1827,(R (R Z7235 u74 74) u85 85),Z1827,Z1827⟩,⟨(R Z3179 u54 54),(R Z7671 u85 85),(R Z3179 u54 54),(R Z3179 u54 54)⟩,Z4212⟩,⟨⟨Z1155,Z6805,Z1155,Z1155⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7341 u85 85),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3452,Z4446⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4492,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u32 Z1216 32),Z6847,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u111 Z2233 111),(R Z7375 u101 101),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3540⟩,⟨⟨(R u5 Z316 5),Z4737,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u96 Z1444 96),(R (R Z7045 u74 74) u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u116 Z2674 116),(R (R Z7493 u83 83) u101 101),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3826⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z5224,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1607 96),Z7157,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z3006,(R (R Z7597 u83 83) u101 101),Z3006,Z3006⟩,Z4070⟩,⟨⟨(R Z931 u114 114),(R Z6723 u101 101),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1980,(R (R Z7270 u74 74) u101 101),Z1980,Z1980⟩,⟨(R u111 Z3253 111),(R (R Z7710 u89 89) u101 101),(R u111 Z3253 111),(R u111 Z3253 111)⟩,Z4278⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4538,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6904 u74 74) u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2303,Z7409,Z2303,Z2303⟩,Z3616⟩,⟨⟨Z391,Z4782,Z391,Z391⟩,⟨Z1489,Z7080,Z1489,Z1489⟩,⟨(R u118 Z2776 118),(R (R Z7514 u89 89) u101 101),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3867⟩,⟨⟨Z651,Z5661,Z651,Z651⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7192 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z3052,(R Z7630 u83 83),Z3052,Z3052⟩,Z4118⟩,⟨⟨(R Z1015 u52 52),(R (R Z6756 u74 74) u101 101),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u48 Z2038 48),Z7305,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3352,(R Z7745 u101 101),Z3352,Z3352⟩,Z4344⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4630,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R Z1355 u89 89),(R Z6951 u101 101),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2352 48),(R Z7430 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3656⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4924,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),(R Z7103 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2823,(R Z7542 u101 101),Z2823,Z2823⟩,Z3884⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R Z6179 u74 74),(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7217 u74 74) u83 83),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z3128 u57 57),(R Z7651 u85 85),(R Z3128 u57 57),(R Z3128 u57 57)⟩,Z4172⟩,⟨⟨Z1101,(R Z6781 u85 85),Z1101,Z1101⟩,⟨Z2136,(R Z7325 u83 83),Z2136,Z2136⟩,⟨Z3420,(R Z7802 u101 101),Z3420,Z3420⟩,Z4402⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4682,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨(R (R Z1407 u83 83) u89 89),Z6994,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2437 111) 112),Z7454,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3716⟩,⟨⟨Z550,Z5001,Z550,Z550⟩,⟨(R u32 Z1575 32),(R Z7124 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2959,(R (R Z7571 u83 83) u85 85),Z2959,Z2959⟩,Z4014⟩,⟨⟨Z767,Z6397,Z767,Z767⟩,⟨Z1848,(R (R Z7239 u74 74) u89 89),Z1848,Z1848⟩,⟨(R Z3184 u54 54),(R Z7685 u85 85),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z4228⟩,⟨⟨Z1164,(R Z6815 u83 83),Z1164,Z1164⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z7345 u89 89) u101 101),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3463,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4502,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1229 96),(R Z6859 u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2243 48),Z7381,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3559⟩,⟨⟨Z336,Z4751,Z336,Z336⟩,⟨(R u96 Z1451 96),Z7054,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7500 u83 83),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3831⟩,⟨⟨(R u5 Z620 5),Z5239,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u32 Z1630 32),(R (R Z7175 u74 74) u83 83),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7604 u83 83),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4082⟩,⟨⟨Z941,(R Z6736 u85 85),Z941,Z941⟩,⟨Z1993,(R Z7277 u74 74),Z1993,Z1993⟩,⟨(R Z3259 u128 128),(R Z7717 u89 89),(R Z3259 u128 128),(R Z3259 u128 128)⟩,Z4294⟩⟩,⟨⟨⟨Z181,Z4558,Z181,Z181⟩,⟨Z1309,(R Z6910 u74 74),Z1309,Z1309⟩,⟨Z2314,(R Z7413 u83 83),Z2314,Z2314⟩,Z3620⟩,⟨⟨(R u65 Z443 65),Z4909,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7084 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z7520 u89 89),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3871⟩,⟨⟨(R Z665 u69 69),(R Z5981 u85 85),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u50 Z1724 50),(R Z7199 u74 74),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R Z3078 u52 52),(R (R (R Z7635 u85 85) u89 89) u101 101),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4130⟩,⟨⟨(R u116 Z1031 116),Z6765,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2048 48),(R Z7309 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3363,Z7753,Z3363,Z3363⟩,Z4366⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4646,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1360,(R (R Z6971 u85 85) u89 89),Z1360,Z1360⟩,⟨(R u48 Z2362 48),(R Z7434 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3672⟩,⟨⟨Z522,Z4931,Z522,Z522⟩,⟨(R u96 Z1547 96),(R (R Z7107 u85 85) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2836 u115 115),Z7548,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3976⟩,⟨⟨Z735,Z6285,Z735,Z735⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7224 u74 74) u83 83),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z3135,(R Z7658 u85 85),Z3135,Z3135⟩,Z4192⟩,⟨⟨Z1138,Z6786,Z1138,Z1138⟩,⟨Z2144,(R Z7331 u83 83),Z2144,Z2144⟩,⟨Z3427,(R Z7815 u101 101),Z3427,Z3427⟩,Z4418⟩⟩,⟨⟨⟨Z289,Z4692,Z289,Z289⟩,⟨Z1413,Z7008,Z1413,Z1413⟩,⟨(R u48 Z2469 48),(R Z7465 u101 101),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3737⟩,⟨⟨(R Z562 u67 67),Z5158,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1579 32),Z7134,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2965,(R (R Z7577 u83 83) u85 85),Z2965,Z2965⟩,Z4030⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6453 u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1873,(R (R Z7245 u74 74) u89 89),Z1873,Z1873⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7693 u89 89),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4236⟩,⟨⟨Z1194,(R Z6819 u85 85),Z1194,Z1194⟩,⟨Z2204,(R Z7351 u89 89),Z2204,Z2204⟩,Z3488,Z4464⟩⟩⟩,⟨⟨⟨⟨Z158,Z4514,Z158,Z158⟩,⟨(R u96 Z1238 96),Z6865,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2253 48),Z7394,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3566⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4769,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1458 96),(R Z7060 u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u118 Z2762 118),(R (R Z7504 u85 85) u101 101),(R u118 Z2762 118),(R u118 Z2762 118)⟩,Z3855⟩,⟨⟨(R u5 Z632 5),Z5250,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1643 96),(R Z7179 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z3032,(R (R Z7610 u83 83) u101 101),Z3032,Z3032⟩,Z4094⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6740 u101 101),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z2002 u47 47),Z7293,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7731 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4310⟩⟩,⟨⟨⟨Z186,Z4574,Z186,Z186⟩,⟨Z1315,Z6930,Z1315,Z1315⟩,⟨(R u111 Z2333 111),(R Z7419 u83 83),(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3642⟩,⟨⟨Z471,Z4913,Z471,Z471⟩,⟨Z1519,Z7091,Z1519,Z1519⟩,⟨Z2795,Z7528,Z2795,Z2795⟩,Z3875⟩,⟨⟨Z671,Z6065,Z671,Z671⟩,⟨Z1749,(R Z7206 u74 74),Z1749,Z1749⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7641 u85 85) u89 89),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4146⟩,⟨⟨Z1044,Z6769,Z1044,Z1044⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7313,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3394,(R Z7774 u101 101),Z3394,Z3394⟩,Z4382⟩⟩,⟨⟨⟨(R u5 Z218 5),Z4662,(R u5 Z218 5),(R u5 Z218 5)⟩,⟨Z1374,(R Z6975 u85 85),Z1374,Z1374⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z7440 u89 89),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3688⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4971,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),(R Z7111 u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2862 u52 52) u54 54),Z7561,(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩,Z3986⟩,⟨⟨(R Z748 u47 47),(R Z6353 u85 85),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1819,(R (R Z7229 u74 74) u85 85),Z1819,Z1819⟩,⟨(R Z3153 u121 121),(R (R Z7664 u85 85) u101 101),(R Z3153 u121 121),(R Z3153 u121 121)⟩,Z4200⟩,⟨⟨(R Z1142 u85 85),(R Z6794 u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2155,(R (R Z7335 u85 85) u101 101),Z2155,Z2155⟩,⟨Z3433,Z7851,Z3433,Z3433⟩,Z4434⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4718,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1420 32),(R Z7014 u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u113 Z2520 113),Z7471,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3759⟩,⟨⟨Z567,Z5197,Z567,Z567⟩,⟨(R u96 Z1599 96),Z7141,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2988,(R (R Z7581 u83 83) u89 89),Z2988,Z2988⟩,Z4052⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6481 u85 85),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7254 u74 74),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z3234 u47 47),(R (R Z7697 u89 89) u101 101),(R Z3234 u47 47),(R Z3234 u47 47)⟩,Z4248⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z6826 u85 85),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R Z2214 u47 47),Z7359,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3505,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4486,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1210 32),(R Z6837 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2230,(R Z7370 u101 101),Z2230,Z2230⟩,Z3515⟩,⟨⟨Z310,Z4733,Z310,Z310⟩,⟨(R u32 Z1431 32),(R (R Z7040 u74 74) u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u116 Z2671 116),Z7488,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3821⟩,⟨⟨Z599,Z5206,Z599,Z599⟩,⟨(R u96 Z1604 96),(R Z7150 u101 101),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7590 u83 83),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4064⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z6601 u101 101),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1972 u101 101) u104 104) u110 110),(R (R Z7265 u74 74) u101 101),(R (R (R Z1972 u101 101) u104 104) u110 110),(R (R (R Z1972 u101 101) u104 104) u110 110)⟩,⟨Z3250,(R (R Z7705 u89 89) u101 101),Z3250,Z3250⟩,Z4266⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4532,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z6897,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2295,Z7401,Z2295,Z2295⟩,Z3613⟩,⟨⟨Z378,Z4777,Z378,Z378⟩,⟨Z1484,(R Z7074 u101 101),Z1484,Z1484⟩,⟨(R u118 Z2770 118),(R Z7511 u85 85),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3862⟩,⟨⟨Z647,Z5592,Z647,Z647⟩,⟨(R u96 Z1652 96),(R Z7186 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7617 u83 83),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z4110⟩,⟨⟨Z995,(R Z6750 u74 74),Z995,Z995⟩,⟨(R (R Z2026 u101 101) u104 104),(R Z7299 u101 101),(R (R Z2026 u101 101) u104 104),(R (R Z2026 u101 101) u104 104)⟩,⟨Z3335,Z7739,Z3335,Z3335⟩,Z4330⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4622,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1348,Z6943,Z1348,Z1348⟩,⟨(R u48 Z2349 48),(R Z7425 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3651⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4921,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1530 32),(R Z7098 u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7537,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3881⟩,⟨⟨Z705,Z6153,Z705,Z705⟩,⟨(R Z1763 u114 114),(R Z7213 u74 74),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z3121,(R Z7648 u85 85),Z3121,Z3121⟩,Z4162⟩,⟨⟨Z1095,Z6777,Z1095,Z1095⟩,⟨(R Z2133 u121 121),(R Z7322 u83 83),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨Z3415,(R Z7799 u101 101),Z3415,Z3415⟩,Z4396⟩⟩,⟨⟨⟨Z262,Z4676,Z262,Z262⟩,⟨Z1385,(R (R Z6984 u89 89) u101 101),Z1385,Z1385⟩,⟨(R u112 (R u111 Z2434 111) 112),Z7446,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3704⟩,⟨⟨Z544,Z4994,Z544,Z544⟩,⟨Z1572,(R Z7118 u89 89),Z1572,Z1572⟩,⟨(R u118 (R u116 Z2879 116) 118),(R (R Z7568 u83 83) u85 85),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,Z4002⟩,⟨⟨Z764,Z6385,Z764,Z764⟩,⟨(R Z1843 u52 52),(R (R Z7236 u74 74) u85 85),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z3180 u54 54),(R Z7672 u85 85),(R Z3180 u54 54),(R Z3180 u54 54)⟩,Z4214⟩,⟨⟨Z1159,(R (R Z6806 u83 83) u85 85),Z1159,Z1159⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),(R Z7342 u85 85),(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,Z3456,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4494,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1218 32),(R Z6848 u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u111 Z2234 111),(R Z7376 u101 101),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3553⟩,⟨⟨Z320,Z4739,Z320,Z320⟩,⟨(R u96 Z1445 96),(R Z7049 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7494 u83 83),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3828⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5235,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 Z1608 96),Z7167,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z3009,(R Z7598 u83 83),Z3009,Z3009⟩,Z4074⟩,⟨⟨(R Z932 u114 114),Z6732,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1983,(R (R Z7271 u74 74) u101 101),Z1983,Z1983⟩,⟨(R u111 Z3254 111),(R (R Z7711 u89 89) u101 101),(R u111 Z3254 111),(R u111 Z3254 111)⟩,Z4282⟩⟩,⟨⟨⟨Z178,Z4542,Z178,Z178⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6905 u74 74) u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2304,Z7410,Z2304,Z2304⟩,Z3617⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4904,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1490,Z7081,Z1490,Z1490⟩,⟨(R u118 Z2780 118),(R Z7515 u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3868⟩,⟨⟨Z654,Z5662,Z654,Z654⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7193 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z3074 u52 52),(R Z7632 u83 83),(R Z3074 u52 52),(R Z3074 u52 52)⟩,Z4122⟩,⟨⟨(R u116 Z1028 116),(R Z6761 u74 74),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u48 Z2039 48),Z7306,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3355,(R Z7746 u101 101),Z3355,Z3355⟩,Z4346⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4634,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6959 u83 83) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2359 48),(R Z7431 u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3663⟩,⟨⟨Z512,Z4926,Z512,Z512⟩,⟨(R u32 Z1534 32),(R Z7104 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2833,(R Z7543 u101 101),Z2833,Z2833⟩,Z3885⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R Z6185 u74 74) u85 85),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z7219 u74 74) u83 83) u101 101),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7652 u85 85) u101 101),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4182⟩,⟨⟨Z1133,(R Z6782 u89 89),Z1133,Z1133⟩,⟨Z2138,(R Z7328 u83 83),Z2138,Z2138⟩,⟨Z3422,(R Z7812 u101 101),Z3422,Z3422⟩,Z4406⟩⟩,⟨⟨⟨Z284,Z4686,Z284,Z284⟩,⟨(R (R Z1408 u83 83) u89 89),Z7000,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u111 Z2453 111),Z7460,(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3719⟩,⟨⟨Z557,Z5005,Z557,Z557⟩,⟨(R u32 Z1576 32),(R Z7125 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u50 Z2961 50),(R (R Z7574 u83 83) u85 85),(R u50 Z2961 50),(R u50 Z2961 50)⟩,Z4018⟩,⟨⟨(R u111 Z768 111),(R (R Z6401 u83 83) u85 85),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u116 Z1854 116),(R (R (R Z7240 u74 74) u89 89) u101 101),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u118 Z3189 118),(R Z7687 u85 85),(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z4230⟩,⟨⟨Z1167,(R Z6816 u83 83),Z1167,Z1167⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z7346 u89 89),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,Z3464,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4506,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1232 96),(R Z6860 u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2247 48),Z7382,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3560⟩,⟨⟨Z346,Z4758,Z346,Z346⟩,⟨(R u96 Z1452 96),(R Z7055 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7501 u85 85) u89 89),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3832⟩,⟨⟨Z621,Z5241,Z621,Z621⟩,⟨(R u32 Z1634 32),(R (R Z7176 u74 74) u85 85),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7605 u83 83) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4084⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6737 u89 89),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1996,(R Z7287 u74 74),Z1996,Z1996⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7727 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4298⟩⟩,⟨⟨⟨Z183,Z4564,Z183,Z183⟩,⟨Z1312,(R Z6915 u74 74),Z1312,Z1312⟩,⟨Z2315,(R Z7414 u83 83),Z2315,Z2315⟩,Z3632⟩,⟨⟨(R u65 Z447 65),Z4910,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1514 u85 85) u89 89),Z7085,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z7521 u89 89),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3872⟩,⟨⟨(R Z666 u69 69),(R Z5997 u101 101),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u50 Z1726 50),(R Z7201 u74 74),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u116 Z3080 116),(R (R Z7636 u85 85) u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4134⟩,⟨⟨(R u116 Z1034 116),(R Z6766 u83 83),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u48 Z2050 48),Z7310,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3375,(R Z7769 u101 101),Z3375,Z3375⟩,Z4370⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4650,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1362,(R Z6972 u85 85),Z1362,Z1362⟩,⟨(R u48 Z2363 48),(R Z7435 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3675⟩,⟨⟨Z531,Z4935,Z531,Z531⟩,⟨(R u96 Z1548 96),(R Z7108 u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2838 u115 115),Z7549,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3978⟩,⟨⟨Z745,Z6287,Z745,Z745⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7225 u74 74) u83 83),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z3141,(R Z7659 u85 85),Z3141,Z3141⟩,Z4194⟩,⟨⟨(R u118 Z1139 118),Z6790,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2145,(R (R Z7332 u85 85) u89 89),Z2145,Z2145⟩,⟨Z3428,(R Z7816 u101 101),Z3428,Z3428⟩,Z4422⟩⟩,⟨⟨⟨Z293,Z4694,Z293,Z293⟩,⟨(R u32 Z1414 32),(R Z7009 u101 101),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R Z7466 u101 101),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3739⟩,⟨⟨(R Z563 u67 67),Z5163,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1580 32),Z7135,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u50 Z2966 50),(R (R Z7578 u83 83) u89 89),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4034⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6457 u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u5 Z1875 5),(R (R Z7247 u74 74) u89 89),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z3211,(R Z7694 u89 89),Z3211,Z3211⟩,Z4238⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6820 u85 85),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2205,Z7353,Z2205,Z2205⟩,Z3498,Z4466⟩⟩⟩,⟨⟨⟨⟨Z159,Z4518,Z159,Z159⟩,⟨(R u96 Z1241 96),Z6883,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2254 48),Z7395,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3572⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4770,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1463,Z7064,Z1463,Z1463⟩,⟨(R u118 Z2763 118),(R Z7505 u85 85),(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3856⟩,⟨⟨(R u5 Z633 5),Z5256,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1644 96),(R (R Z7180 u74 74) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z3035,(R (R Z7611 u83 83) u101 101),Z3035,Z3035⟩,Z4098⟩,⟨⟨Z989,Z6744,Z989,Z989⟩,⟨(R u111 Z2020 111),(R Z7294 u83 83),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z3320,(R Z7732 u89 89),Z3320,Z3320⟩,Z4314⟩⟩,⟨⟨⟨Z187,Z4582,Z187,Z187⟩,⟨Z1316,(R Z6934 u85 85),Z1316,Z1316⟩,⟨(R u111 Z2334 111),(R Z7421 u83 83),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3644⟩,⟨⟨Z472,Z4915,Z472,Z472⟩,⟨(R u32 Z1520 32),Z7092,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2796,(R Z7531 u101 101),Z2796,Z2796⟩,Z3876⟩,⟨⟨Z689,Z6085,Z689,Z689⟩,⟨Z1756,(R (R Z7207 u74 74) u101 101),Z1756,Z1756⟩,⟨Z3105,(R (R Z7642 u85 85) u89 89),Z3105,Z3105⟩,Z4150⟩,⟨⟨(R u5 Z1045 5),Z6770,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7316,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3395,(R Z7775 u101 101),Z3395,Z3395⟩,Z4386⟩⟩,⟨⟨⟨Z247,Z4664,Z247,Z247⟩,⟨Z1375,(R Z6978 u85 85),Z1375,Z1375⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7441 u89 89),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3697⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4979,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),(R Z7114 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2865 u52 52),Z7563,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3988⟩,⟨⟨(R Z749 u47 47),(R Z6355 u85 85),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1820,(R (R (R Z7230 u74 74) u85 85) u101 101),Z1820,Z1820⟩,⟨(R Z3156 u121 121),(R (R Z7665 u85 85) u101 101),(R Z3156 u121 121),(R Z3156 u121 121)⟩,Z4202⟩,⟨⟨Z1148,(R Z6795 u89 89),Z1148,Z1148⟩,⟨Z2156,(R Z7336 u85 85),Z2156,Z2156⟩,⟨Z3434,Z7852,Z3434,Z3434⟩,Z4438⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4722,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1424 32),(R Z7015 u101 101),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z7473,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,Z3760⟩,⟨⟨Z568,Z5198,Z568,Z568⟩,⟨(R u96 Z1600 96),Z7144,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2991,(R (R Z7584 u83 83) u89 89),Z2991,Z2991⟩,Z4054⟩,⟨⟨Z883,(R Z6485 u85 85),Z883,Z883⟩,⟨Z1924,(R Z7256 u74 74),Z1924,Z1924⟩,⟨(R Z3235 u47 47),(R Z7701 u89 89),(R Z3235 u47 47),(R Z3235 u47 47)⟩,Z4250⟩,⟨⟨Z1201,(R Z6827 u85 85),Z1201,Z1201⟩,⟨(R u111 Z2226 111),Z7360,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3506,Z4476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1212 32),(R Z6840 u101 101),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2231,(R Z7373 u101 101),Z2231,Z2231⟩,Z3519⟩,⟨⟨(R u5 Z314 5),Z4734,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u32 Z1432 32),(R (R Z7041 u74 74) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u116 Z2672 116),(R (R Z7489 u83 83) u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3822⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5208,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u96 Z1605 96),(R Z7151 u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2999,(R Z7593 u83 83),Z2999,Z2999⟩,Z4066⟩,⟨⟨Z920,(R Z6714 u74 74),Z920,Z920⟩,⟨Z1977,(R (R Z7268 u74 74) u101 101),Z1977,Z1977⟩,⟨(R u111 Z3251 111),(R (R Z7708 u89 89) u101 101),(R u111 Z3251 111),(R u111 Z3251 111)⟩,Z4270⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4534,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1250,Z6898,Z1250,Z1250⟩,⟨Z2300,(R Z7403 u101 101),Z2300,Z2300⟩,Z3614⟩,⟨⟨Z380,Z4778,Z380,Z380⟩,⟨Z1485,Z7075,Z1485,Z1485⟩,⟨(R u118 Z2774 118),(R Z7512 u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3864⟩,⟨⟨Z648,Z5603,Z648,Z648⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7189 u74 74) u83 83),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z3050 u115 115),(R Z7627 u83 83),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4114⟩,⟨⟨Z997,(R (R Z6752 u74 74) u85 85),Z997,Z997⟩,⟨(R u48 Z2032 48),Z7300,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3339,(R Z7741 u101 101),Z3339,Z3339⟩,Z4334⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4626,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1351,Z6945,Z1351,Z1351⟩,⟨(R u48 Z2350 48),(R (R Z7426 u85 85) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3652⟩,⟨⟨(R Z482 u9 9),Z4922,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u32 Z1531 32),(R (R Z7099 u83 83) u101 101),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2821,Z7538,Z2821,Z2821⟩,Z3882⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z6159,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1765,(R Z7214 u74 74),Z1765,Z1765⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7649 u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4166⟩,⟨⟨Z1096,Z6778,Z1096,Z1096⟩,⟨(R Z2134 u121 121),(R Z7323 u83 83),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨Z3417,(R Z7800 u101 101),Z3417,Z3417⟩,Z4398⟩⟩,⟨⟨⟨Z263,Z4678,Z263,Z263⟩,⟨Z1396,(R Z6990 u89 89),Z1396,Z1396⟩,⟨(R u112 (R u111 Z2435 111) 112),Z7452,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3706⟩,⟨⟨Z545,Z4996,Z545,Z545⟩,⟨(R u32 Z1573 32),(R Z7119 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2946,(R (R Z7569 u83 83) u85 85),Z2946,Z2946⟩,Z4006⟩,⟨⟨(R u111 Z765 111),Z6389,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R Z1844 u52 52),(R (R Z7237 u74 74) u85 85),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z3181,(R Z7683 u85 85),Z3181,Z3181⟩,Z4222⟩,⟨⟨Z1160,(R (R Z6807 u83 83) u89 89),Z1160,Z1160⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z7343 u89 89),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3460,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1219 32),Z6855,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2235,Z7379,Z2235,Z2235⟩,Z3555⟩,⟨⟨Z334,Z4740,Z334,Z334⟩,⟨(R u96 Z1446 96),(R Z7050 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7497 u83 83),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3829⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z5236,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1624,Z7168,Z1624,Z1624⟩,⟨Z3018,(R Z7602 u83 83),Z3018,Z3018⟩,Z4078⟩,⟨⟨(R Z933 u114 114),Z6734,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1989,(R Z7274 u74 74),Z1989,Z1989⟩,⟨Z3255,(R Z7715 u89 89),Z3255,Z3255⟩,Z4288⟩⟩,⟨⟨⟨Z179,Z4546,Z179,Z179⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6906 u74 74) u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2312,(R (R Z7411 u83 83) u85 85),Z2312,Z2312⟩,Z3618⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4906,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1502,(R Z7082 u83 83),Z1502,Z1502⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z7518 u89 89),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3869⟩,⟨⟨Z656,Z5733,Z656,Z656⟩,⟨Z1712,(R (R Z7194 u74 74) u101 101),Z1712,Z1712⟩,⟨Z3075,(R (R Z7633 u85 85) u89 89),Z3075,Z3075⟩,Z4124⟩,⟨⟨Z1029,(R Z6763 u74 74),Z1029,Z1029⟩,⟨(R u48 Z2041 48),(R Z7307 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3357,(R Z7747 u101 101),Z3357,Z3357⟩,Z4350⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4638,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6963 u83 83) u101 101),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2360 48),(R Z7432 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3665⟩,⟨⟨Z518,Z4927,Z518,Z518⟩,⟨(R u32 Z1535 32),(R Z7105 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2834 u115 115),(R Z7544 u101 101),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3886⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R Z6245 u85 85),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7220 u74 74) u83 83),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7653 u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4186⟩,⟨⟨(R u118 Z1134 118),Z6784,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2141,(R Z7329 u83 83),Z2141,Z2141⟩,⟨Z3424,(R Z7813 u101 101),Z3424,Z3424⟩,Z4410⟩⟩,⟨⟨⟨Z287,Z4688,Z287,Z287⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7001 u101 101),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2463 48),(R Z7461 u101 101),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3721⟩,⟨⟨(R Z559 u67 67),Z5061,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1577 32),(R Z7129 u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2962,(R (R Z7575 u83 83) u85 85),Z2962,Z2962⟩,Z4026⟩,⟨⟨(R u111 Z770 111),(R Z6433 u83 83),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u116 Z1860 116),(R (R Z7241 u74 74) u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u118 Z3193 118),(R Z7688 u89 89),(R u118 Z3193 118),(R u118 Z3193 118)⟩,Z4232⟩,⟨⟨Z1172,(R Z6817 u83 83),Z1172,Z1172⟩,⟨Z2189,(R Z7349 u89 89),Z2189,Z2189⟩,Z3465,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4508,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1235 96),(R Z6861 u101 101),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2248 48),Z7392,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3561⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4760,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),(R Z7056 u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7502 u85 85),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3852⟩,⟨⟨Z622,Z5247,Z622,Z622⟩,⟨(R u32 Z1639 32),(R (R Z7177 u74 74) u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7608 u83 83) u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4086⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6738,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1999 u47 47),(R Z7289 u74 74),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7728 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4302⟩⟩,⟨⟨⟨Z184,Z4566,Z184,Z184⟩,⟨Z1313,(R Z6920 u85 85),Z1313,Z1313⟩,⟨(R Z2318 u47 47),(R (R Z7415 u83 83) u101 101),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3633⟩,⟨⟨(R u65 Z450 65),Z4911,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1517 u85 85) u89 89),Z7086,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7523 u101 101),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3873⟩,⟨⟨(R Z669 u69 69),Z6045,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u50 Z1729 50),(R (R Z7203 u74 74) u85 85),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u116 Z3087 116),(R (R Z7639 u85 85) u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4138⟩,⟨⟨(R u116 Z1035 116),(R Z6767 u85 85),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2083,Z7311,Z2083,Z2083⟩,⟨Z3392,(R Z7772 u101 101),Z3392,Z3392⟩,Z4374⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4652,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1368,(R Z6973 u85 85),Z1368,Z1368⟩,⟨(R u48 Z2364 48),(R (R Z7436 u89 89) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3680⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4936,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),(R Z7109 u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2839 u115 115),Z7550,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3982⟩,⟨⟨(R Z746 u47 47),(R Z6301 u85 85),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R (R Z7227 u74 74) u85 85) u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z3147,(R (R Z7660 u85 85) u101 101),Z3147,Z3147⟩,Z4196⟩,⟨⟨(R u118 Z1140 118),Z6792,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2146,(R Z7333 u85 85),Z2146,Z2146⟩,⟨Z3430,(R Z7817 u101 101),Z3430,Z3430⟩,Z4426⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4702,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1418 32),(R Z7012 u101 101),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u113 Z2516 113),(R Z7467 u101 101),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3756⟩,⟨⟨(R Z564 u67 67),Z5176,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1581 32),Z7136,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2984,(R (R Z7579 u83 83) u89 89),Z2984,Z2984⟩,Z4046⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6461 u85 85) u101 101),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u5 Z1880 5),(R (R Z7249 u74 74) u101 101),(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z3222,(R Z7695 u89 89),Z3222,Z3222⟩,Z4242⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z6821 u85 85) u101 101),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2209,(R Z7354 u101 101),Z2209,Z2209⟩,Z3500,Z4468⟩⟩⟩,⟨⟨⟨⟨Z160,Z4522,Z160,Z160⟩,⟨(R u96 Z1242 96),Z6887,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2255 48),Z7397,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3589⟩,⟨⟨Z353,Z4771,Z353,Z353⟩,⟨Z1466,Z7066,Z1466,Z1466⟩,⟨(R u118 Z2764 118),(R Z7508 u85 85),(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3859⟩,⟨⟨Z634,Z5266,Z634,Z634⟩,⟨(R u96 Z1645 96),(R Z7181 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z3044,(R Z7614 u83 83),Z3044,Z3044⟩,Z4100⟩,⟨⟨Z990,Z6745,Z990,Z990⟩,⟨(R u111 Z2021 111),(R Z7295 u85 85),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3324,(R Z7733 u101 101),Z3324,Z3324⟩,Z4318⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4584,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1317,(R Z6935 u89 89),Z1317,Z1317⟩,⟨(R u111 Z2337 111),(R Z7422 u83 83),(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3645⟩,⟨⟨Z475,Z4916,Z475,Z475⟩,⟨(R u32 Z1521 32),(R (R Z7095 u83 83) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2797,Z7532,Z2797,Z2797⟩,Z3878⟩,⟨⟨Z694,Z6115,Z694,Z694⟩,⟨(R Z1759 u114 114),(R Z7208 u74 74),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z3108,(R Z7643 u85 85),Z3108,Z3108⟩,Z4152⟩,⟨⟨(R u5 Z1050 5),(R Z6771 u101 101),(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7318,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3397,Z7781,Z3397,Z3397⟩,Z4390⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4666,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1376,(R Z6979 u85 85),Z1376,Z1376⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7442 u89 89),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3699⟩,⟨⟨Z539,Z4984,Z539,Z539⟩,⟨(R u96 Z1559 96),(R Z7115 u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2866 u52 52) u54 54),Z7565,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z3990⟩,⟨⟨Z761,(R Z6357 u89 89),Z761,Z761⟩,⟨Z1822,(R (R Z7231 u74 74) u85 85),Z1822,Z1822⟩,⟨(R Z3157 u121 121),(R (R Z7666 u85 85) u101 101),(R Z3157 u121 121),(R Z3157 u121 121)⟩,Z4206⟩,⟨⟨Z1149,(R Z6798 u101 101),Z1149,Z1149⟩,⟨Z2162,(R Z7339 u85 85),Z2162,Z2162⟩,Z3439,Z4442⟩⟩,⟨⟨⟨Z300,Z4726,Z300,Z300⟩,⟨(R u32 Z1425 32),Z7034,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7484,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3761⟩,⟨⟨Z588,Z5200,Z588,Z588⟩,⟨(R u96 Z1601 96),(R Z7145 u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7585 u83 83) u89 89),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z4056⟩,⟨⟨Z894,(R Z6525 u89 89),Z894,Z894⟩,⟨(R Z1945 u54 54),(R (R Z7257 u74 74) u101 101),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z3236 u47 47),(R Z7702 u89 89),(R Z3236 u47 47),(R Z3236 u47 47)⟩,Z4258⟩,⟨⟨(R u32 Z1203 32),(R Z6828 u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u111 Z2227 111),(R Z7362 u101 101),(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3508,Z4478⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28863 ok28863)
