import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s21159 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 8855256894083166552088) (lf 2113570) (lf 2113570)) (node (lf 135802102669491) (lf 1044926383820439590) (lf 135802102669491) (lf 135802102669491)) (node (lf 8255135827) (lf 1125991174495322132) (lf 8255135827) (lf 8255135827)) (node (lf 3260709) (lf 9224416979728653418564) (lf 3260709) (lf 3260709))) (node (node (lf 31337759285257) (lf 8043555122140730982430) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058205) (lf 7748371176069194350600) (lf 12685058205) (lf 12685058205)) (node (lf 1712289) (lf 8781596017478249103382) (lf 1712289) (lf 1712289)) (lf 3227987)) (node (node (lf 12080971941) (lf 9371864822732938641460) (lf 12080971941) (lf 12080971941)) (node (lf 118211393167559) (lf 1098976173398310924) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104933028021) (lf 16509747226) (lf 139104933028021) (lf 139104933028021)) (lf 702640709056036880)) (node (node (lf 3288719405) (lf 17247191054) (lf 3288719405) (lf 3288719405)) (node (lf 16174948497) (lf 1071947978161569806) (lf 16174948497) (lf 16174948497)) (node (lf 115457138711704186097745982) (lf 8560181054193896308774) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 1117012562409111587))) (node (node (node (lf 24740957921293) (lf 8855148809891132719132) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655833) (lf 1071965573770756166) (lf 3825655833) (lf 3825655833)) (node (lf 6241820701) (lf 945864778902454292) (lf 6241820701) (lf 6241820701)) (node (lf 3359023) (lf 8781695123058330501190) (lf 3359023) (lf 3359023))) (node (node (lf 1270046982769180699) (lf 7527109338470707314718) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325111) (lf 9076743914961557405704) (lf 12819325111) (lf 12819325111)) (node (lf 66528037642313) (lf 11006148634) (lf 66528037642313) (lf 66528037642313)) (lf 3195235)) (node (node (lf 57727112241161) (lf 9371927876426256826426) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 1071972167417741324) (lf 119310502109321) (lf 119310502109321)) (node (lf 140204444672215) (lf 97867541135396) (lf 140204444672215) (lf 140204444672215)) (lf 837755296490479644)) (node (node (lf 11879653521) (lf 141303753916430) (lf 11879653521) (lf 11879653521)) (node (lf 119311307530437) (lf 945864778902454286) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105585) (lf 137450094542886) (lf 2105585) (lf 2105585)) (lf 6862891436130552741904))) (node (node (node (lf 82209907429036952849072136) (lf 8855247889082935050268) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622825) (lf 882780298318807048) (lf 16711622825) (lf 16711622825)) (node (lf 8523604055) (lf 1108013059601661972) (lf 8523604055) (lf 8523604055)) (node (lf 3391803) (lf 134154512400466) (lf 3391803) (lf 3391803))) (node (node (lf 17044242358287) (lf 8043735266125826129950) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 163852) (lf 1564857) (lf 1564857)) (node (lf 1007723) (lf 1044932977064558618) (lf 1007723) (lf 1007723)) (lf 3506545)) (node (node (lf 128104447385737) (lf 88519813054472) (lf 128104447385737) (lf 128104447385737)) (node (lf 6241755149) (lf 127550328307726) (lf 6241755149) (lf 6241755149)) (node (lf 9445854497302812229816) (lf 9224263839749136498724) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1134993975837745182)) (node (node (lf 31339638579237) (lf 88520752578582) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653068499) (lf 738672804676943892) (lf 135804653068499) (lf 135804653068499)) (node (lf 3514795) (lf 8560235103986494619698) (lf 3514795) (lf 3514795)) (lf 7600869285471334072336))) (node (node (node (lf 47830836387863) (lf 7896125283639350624284) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845856947) (lf 1071931485487005704) (lf 16845856947) (lf 16845856947)) (node (lf 761945) (lf 6567779563046216957974) (lf 761945) (lf 761945)) (node (lf 3162439) (lf 135255903092846) (lf 3162439) (lf 3162439))) (node (node (lf 270353) (lf 8043708252224643252268) (lf 270353) (lf 270353)) (node (lf 46734412161093) (lf 891802890870751244) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144046262788145326) (lf 13288128538) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3187075)) (node (node (lf 12684992677) (lf 10804740108) (lf 12684992677) (lf 12684992677)) (node (lf 5436465229) (lf 134148203429902) (lf 5436465229) (lf 5436465229)) (node (lf 1144052860663316666) (lf 9224480012531250675748) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 981886979388424227)) (node (node (lf 1098981675520925874) (lf 127554154201114) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5973286937) (lf 891802890870751252) (lf 5973286937) (lf 5973286937)) (node (lf 3277079) (lf 9224480020227832070194) (lf 3277079) (lf 3277079)) (lf 7895909108658213191704)))) (node (node (node (node (lf 40134926016521) (lf 9371864807339775852568) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617327796375) (lf 882803392157089842) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139091) (lf 1044932977064558612) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211559) (lf 137452107808836) (lf 3211559) (lf 3211559))) (node (node (lf 84628054252200188107210760) (lf 7895990176750040891422) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091037) (lf 91268592222216) (lf 16980091037) (lf 16980091037)) (node (lf 1958121) (lf 9076843001849941131286) (lf 1958121) (lf 1958121)) (lf 3391829)) (node (node (lf 1324083581899038754) (lf 7896134305132256542774) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 117661570236615) (lf 1071964470836232204) (lf 117661570236615) (lf 117661570236615)) (node (lf 138555110105268) (lf 1126030756914511898) (lf 138555110105268) (lf 138555110105268)) (lf 819734300642795536)) (node (node (lf 3288702993) (lf 97867339808782) (lf 3288702993) (lf 3288702993)) (node (lf 185823505580115) (lf 1044932977064558606) (lf 185823505580115) (lf 185823505580115)) (node (lf 9445881521099734106302) (lf 8560235097389424853030) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 1144052852273938467))) (node (node (node (lf 1206988891270283277) (lf 7379454319987958022172) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 8120639541) (lf 17248878696) (lf 8120639541) (lf 8120639541)) (node (lf 14832853197) (lf 1098987168514752532) (lf 14832853197) (lf 14832853197)) (node (lf 3506479) (lf 134153707094086) (lf 3506479) (lf 3506479))) (node (node (lf 15944730714125) (lf 8043618172535514284062) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 130851011411976) (lf 12819292319) (lf 12819292319)) (node (lf 1621361844068098088) (lf 1125990074983677978) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3342691)) (node (node (lf 89464347790445215167578120) (lf 9372026965513663807564) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 8560262138234951729288) (lf 1108013059601661964) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17114783959) (lf 7748515306650433257508) (lf 17114783959) (lf 17114783959)) (lf 1080949679992365084)) (node (node (lf 1466419) (lf 10804740116) (lf 1466419) (lf 1466419)) (node (lf 1098999269854716114) (lf 1107994367903711246) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3219847) (lf 7748515314347014651954) (lf 3219847) (lf 3219847)) (lf 9371648630159615164432))) (node (node (node (lf 114361021759633) (lf 7527091322972686172188) (lf 114361021759633) (lf 114361021759633)) (node (lf 67624059232283) (lf 74768132980744) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967070935) (lf 16509747220) (lf 14967070935) (lf 14967070935)) (node (lf 3375425) (lf 9076870056433054236754) (lf 3375425) (lf 3375425))) (node (node (lf 52228882915343) (lf 8855419026968287068190) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 738672804676943884) (lf 1548473) (lf 1548473)) (node (lf 69826572574767) (lf 1107983372787269658) (lf 69826572574767) (lf 69826572574767)) (lf 3342709)) (node (node (lf 8560118005452542083208) (lf 882794046778015752) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1695823) (lf 738672804676943886) (lf 1695823) (lf 1695823)) (node (lf 69827377979499) (lf 9002956954059747770404) (lf 69827377979499) (lf 69827377979499)) (lf 1144006672784883747)) (node (node (lf 64324987412501) (lf 1044917585579933718) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164759) (lf 1071939182068416532) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326217) (lf 9076743938051301589042) (lf 3326217) (lf 3326217)) (lf 7600959357463881646096))) (node (node (node (lf 1252047979033067543) (lf 8043735265026314502172) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124061) (lf 7305586267904576503816) (lf 4094124061) (lf 4094124061)) (node (lf 1827033) (lf 9224110709665224228886) (lf 1827033) (lf 1827033)) (node (lf 3293511) (lf 9224480053213180903534) (lf 3293511) (lf 3293511))) (node (node (lf 1319057) (lf 7896026214343152943150) (lf 1319057) (lf 1319057)) (node (lf 117111747322053) (lf 882796790993436684) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153054011731804336) (lf 1126008766681628698) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3391869)) (node (node (lf 61026049777679) (lf 97867339808780) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965257) (lf 801730896981164046) (lf 7583965257) (lf 7583965257)) (node (lf 68727732084797) (lf 97867675353126) (lf 68727732084797) (lf 68727732084797)) (lf 981894675969933347)) (node (node (lf 1499191) (lf 141303216979994) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 1071946878649925652) (lf 16711885015) (lf 16711885015)) (node (lf 3473689) (lf 8781541999571487998020) (lf 3473689) (lf 3473689)) (lf 6862900447727854010392)))) (node (node (node (node (lf 110511187435657) (lf 6346391615862070296604) (lf 110511187435657) (lf 110511187435657)) (node (lf 7010591510958326464662) (lf 17248436274) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 137453853442267) (lf 1125997771565187092) (lf 137453853442267) (lf 137453853442267)) (node (lf 3375401) (lf 9076897070334237114436) (lf 3375401) (lf 3375401))) (node (node (lf 972865490711134344) (lf 6863008537417445982238) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228341791) (lf 8781451894593591590920) (lf 4228341791) (lf 4228341791)) (node (lf 2023663) (lf 9076870023447705403414) (lf 2023663) (lf 2023663)) (lf 3375457)) (node (node (lf 12282355879) (lf 8043681238323460374586) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 1044943972181000204) (lf 44535120453641) (lf 44535120453641)) (node (lf 69827109511255) (lf 7748380198661611896868) (lf 69827109511255) (lf 69827109511255)) (lf 981863889644052496)) (node (node (lf 7583703057) (lf 115459526115342) (lf 7583703057) (lf 7583703057)) (node (lf 14631469267) (lf 1107983372787269646) (lf 14631469267) (lf 14631469267)) (node (lf 2105473) (lf 9224317884044176670758) (lf 2105473) (lf 2105473)) (lf 7822104113566684741648))) (node (node (node (lf 43433863553039) (lf 6862972507520915324956) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639157) (lf 17248977012) (lf 12416639157) (lf 12416639157)) (node (lf 16980353237) (lf 14093533204) (lf 16980353237) (lf 16980353237)) (node (lf 3309875) (lf 9224471024023693590598) (lf 3309875) (lf 3309875))) (node (node (lf 51129237069837) (lf 9371783745845017919518) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 90162369511436) (lf 17114325151) (lf 17114325151)) (node (lf 16712016073) (lf 1044926379994693658) (lf 16712016073) (lf 16712016073)) (lf 3342697)) (node (node (lf 101716168335525) (lf 9298140911126400680014) (lf 101716168335525) (lf 101716168335525)) (node (lf 7181393999) (lf 16778215436) (lf 7181393999) (lf 7181393999)) (node (lf 1144050661371592886) (lf 9002893903664964468772) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 783713199668355102)) (node (node (lf 1378133375436873762) (lf 108862456250388) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 65426781003847) (lf 1126015363751493646) (lf 65426781003847) (lf 65426781003847)) (node (lf 3285391) (lf 9002893911361545863218) (lf 3285391) (lf 3285391)) (lf 7895918111459421437968))) (node (node (node (lf 46731190542357) (lf 7822257242551085383708) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584834534455804051482) (lf 675614712372822024) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967038159) (lf 1126030756914511892) (lf 14967038159) (lf 14967038159)) (node (lf 3506497) (lf 130857453863016) (lf 3506497) (lf 3506497))) (node (node (lf 104464343359638) (lf 7379517376979811090472) (lf 104464343359638) (lf 104464343359638)) (node (lf 1515697) (lf 97859890528268) (lf 1515697) (lf 1515697)) (node (lf 13503584176538449985582) (lf 1044942872669356058) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3309943)) (node (node (lf 1433773) (lf 17248092168) (lf 1433773) (lf 1433773)) (node (lf 61028197523471) (lf 1107967979624251406) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727731871803) (lf 8781695104366632828964) (lf 68727731871803) (lf 68727731871803)) (lf 927837185984806947)) (node (node (lf 93091568025198314593222676) (lf 90168610816026) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571222) (lf 108856348983316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3440913) (lf 9003056040948131495986) (lf 3440913) (lf 3440913)) (lf 8855364976076177129488))) (node (node (node (lf 118209782210711) (lf 9298140883638609985564) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 801715503818293256) (lf 8389107765) (lf 8389107765)) (node (lf 1810649) (lf 8781451902290172985366) (lf 1810649) (lf 1810649)) (lf 3195211)) (node (node (lf 1351717) (lf 7600977388355065577518) (lf 1351717) (lf 1351717)) (node (lf 14228717765) (lf 11140382732) (lf 14228717765) (lf 14228717765)) (node (lf 2007157) (lf 1108000964973576218) (lf 2007157) (lf 2007157)) (lf 3539325)) (node (node (lf 91277957943850287122137102) (lf 1318924) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448521) (lf 11006148622) (lf 14027448521) (lf 14027448521)) (node (lf 1153060609606975676) (lf 7748515307749944885286) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 981897974504865827)) (node (node (lf 30239992635415) (lf 747687708901818404) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 882796790993436692) (lf 16711885001) (lf 16711885001)) (node (lf 3244315) (lf 8560235113882099269700) (lf 3244315) (lf 3244315)) (lf 8855148807692109463576)))) (node (node (node (node (lf 109961364504713) (lf 7526983236581629083676) (lf 109961364504713) (lf 109961364504713)) (node (lf 9076653869361651826838) (lf 17248583748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869901) (lf 1071964470836232212) (lf 6241869901) (lf 6241869901)) (node (lf 3375405) (lf 9002956972751445442630) (lf 3375405) (lf 3375405))) (node (node (lf 32437673631771) (lf 8855256897381701435422) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341879) (lf 9076689871766028861448) (lf 8523341879) (lf 8523341879)) (node (lf 2023591) (lf 882795691481792538) (lf 2023591) (lf 2023591)) (lf 3490145)) (node (node (lf 22542605918217) (lf 8043744288718243676218) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 1107994367903711244) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1684415537923154006) (lf 9076545771971115532324) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 711652306357305368)) (node (node (lf 16174686383) (lf 141303216979982) (lf 16174686383) (lf 16174686383)) (node (lf 46734814781461) (lf 1071964470836232206) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056881) (lf 9076843010646034153510) (lf 1056881) (lf 1056881)) (lf 5829873768000938803216))) (node (node (node (lf 1187857) (lf 6715425576528734748700) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 1126030759531855982) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 1126015363751493652) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 9003056058540317540434) (lf 3359031) (lf 3359031))) (node (node (lf 120958896832669) (lf 7896134291938117009438) (lf 120958896832669) (lf 120958896832669)) (node (lf 1056831) (lf 114700) (lf 1056831) (lf 1056831)) (node (lf 136904835670185) (lf 1125991174495322138) (lf 136904835670185) (lf 136904835670185)) (lf 3342703)) (node (node (lf 97318121808009) (lf 88519812939784) (lf 97318121808009) (lf 97318121808009)) (node (lf 181426532859980) (lf 90162369560590) (lf 181426532859980) (lf 181426532859980)) (node (lf 113643749955258445950812216) (lf 108862657576996) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 963857187447529502)) (node (node (lf 12215287987) (lf 2105364) (lf 12215287987) (lf 12215287987)) (node (lf 65426780905495) (lf 15972810766) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 8781541989675883348018) (lf 3350935) (lf 3350935)) (lf 7600833256674315042832))) (node (node (node (lf 1243039680132481045) (lf 9150422815860589019164) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 138001394393267) (lf 891787497707831304) (lf 138001394393267) (lf 138001394393267)) (node (lf 14966972575) (lf 738672804676976662) (lf 14966972575) (lf 14966972575)) (node (lf 3195205) (lf 9076870068527682142312) (lf 3195205) (lf 3195205))) (node (node (lf 1318945) (lf 9371864816135868874792) (lf 1318945) (lf 1318945)) (node (lf 2105521) (lf 130849265893388) (lf 2105521) (lf 2105521)) (node (lf 132507191861423) (lf 1107993268392067098) (lf 132507191861423) (lf 132507191861423)) (lf 3449251)) (node (node (lf 1417261) (lf 1125988426656464904) (lf 1417261) (lf 1417261)) (node (lf 130856783577295) (lf 108856348983310) (lf 130856783577295) (lf 130856783577295)) (node (lf 139105067032763) (lf 137449960325156) (lf 139105067032763) (lf 139105067032763)) (lf 1144009971319816227)) (node (node (lf 134702859460787) (lf 97865192325146) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973401625) (lf 135247849275412) (lf 5973401625) (lf 5973401625)) (node (lf 3178773) (lf 135251876560946) (lf 3178773) (lf 3178773)) (lf 6198808653873847435288))) (node (node (node (lf 117659959230615) (lf 6862945487022662680606) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685107381) (lf 1071931485487054856) (lf 12685107381) (lf 12685107381)) (node (lf 1777873) (lf 9224254824853300346902) (lf 1777873) (lf 1777873)) (lf 3342667)) (node (node (lf 99517413531813) (lf 9298086850338686091310) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 891810587452260364) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1675407239156768820) (lf 1099005860212703258) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3473791)) (node (node (lf 16040452263) (lf 137449758998540) (lf 16040452263) (lf 16040452263)) (node (lf 16174948557) (lf 801731996492808206) (lf 16174948557) (lf 16174948557)) (node (lf 69827243729007) (lf 9002893904764476096550) (lf 69827243729007) (lf 69827243729007)) (lf 1080981565829988387)) (node (node (lf 93694038668630720082395158) (lf 801732003941990438) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241869851) (lf 11140382740) (lf 6241869851) (lf 6241869851)) (node (lf 3359007) (lf 9224317900536851087428) (lf 3359007) (lf 3359007)) (lf 7895990173451506008088))))) (node (node (node (node (node (lf 1122313) (lf 9150404799263056248856) (lf 1122313) (lf 1122313)) (node (lf 105015642841255) (lf 17248337958) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107586587) (lf 882803388063301652) (lf 6107586587) (lf 6107586587)) (node (lf 3309861) (lf 130855037943876) (lf 3309861) (lf 3309861))) (node (node (lf 48929945329673) (lf 6715398556030482104350) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091061) (lf 8781388844198808289288) (lf 16980091061) (lf 16980091061)) (node (lf 9445732885817342951584) (lf 9002956946363166375958) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3277139)) (node (node (lf 12081004709) (lf 9150548929844295155764) (lf 12081004709) (lf 12081004709)) (node (lf 13893181639) (lf 891820483057057804) (lf 13893181639) (lf 13893181639)) (node (lf 136905641074869) (lf 16778215450) (lf 136905641074869) (lf 136905641074869)) (lf 711647908310794256)) (node (node (lf 3288719377) (lf 90170758299662) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 1125991174495322126) (lf 1728595) (lf 1728595)) (node (lf 115457138711701987074490430) (lf 108862791794726) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 1135026961187029027))) (node (node (node (lf 42333143965709) (lf 9150296715071022415900) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639543) (lf 1157555959406379078) (lf 8120639543) (lf 8120639543)) (node (lf 6241755165) (lf 1044943972181000212) (lf 6241755165) (lf 6241755165)) (node (lf 3408175) (lf 9076843028238220197958) (lf 3408175) (lf 3408175))) (node (node (lf 1270064574955225115) (lf 7600896314765679738910) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819325087) (lf 8781695088973470040072) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642281) (lf 1071946878649925658) (lf 66528037642281) (lf 66528037642281)) (lf 3228003)) (node (node (lf 57727112224777) (lf 9371864833728054919240) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 15570108428) (lf 128106595131529) (lf 128106595131529)) (node (lf 140204444672183) (lf 8781451909986754379812) (lf 140204444672183) (lf 140204444672183)) (lf 927827290380066844)) (node (node (lf 16174686377) (lf 137449758998542) (lf 16174686377) (lf 16174686377)) (node (lf 121510330785989) (lf 1044943972181000206) (lf 121510330785989) (lf 121510330785989)) (node (lf 3162371) (lf 9224443984833743274022) (lf 3162371) (lf 3162371)) (lf 7379400270195359711248))) (node (node (node (lf 82209907429036952849055752) (lf 9150395794262824747036) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622809) (lf 1044909887320064008) (lf 16711622809) (lf 16711622809)) (node (lf 6376054815) (lf 1126027458379579412) (lf 6376054815) (lf 6376054815)) (node (lf 3473723) (lf 135254024044626) (lf 3473723) (lf 3473723))) (node (node (lf 34636696870935) (lf 8043744273325080887326) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564849) (lf 130849265844236) (lf 1564849) (lf 1564849)) (node (lf 1957999) (lf 11945787418) (lf 1957999) (lf 1957999)) (lf 3539313)) (node (node (lf 6789194545579406164104) (lf 738678858701897736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120960239378628) (lf 163854) (lf 120960239378628) (lf 120960239378628)) (node (lf 9445854497302006923448) (lf 8560235096289913225252) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 1144001175226703902)) (node (node (lf 33538661834789) (lf 738678859641421846) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609976631447) (lf 891795194289242132) (lf 122609976631447) (lf 122609976631447)) (node (lf 3547567) (lf 115460666966066) (lf 3547567) (lf 3547567)) (lf 7379517363785671557136))) (node (node (node (lf 47832447000599) (lf 8043699236229295472668) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548349) (lf 1098953083653881864) (lf 1548349) (lf 1548349)) (node (lf 1056857) (lf 90170020102166) (lf 1056857) (lf 1056857)) (node (lf 3211591) (lf 137454926381166) (lf 3211591) (lf 3211591))) (node (node (lf 1319071) (lf 9298140892434703007788) (lf 1319071) (lf 1319071)) (node (lf 178125984563269) (lf 11006148620) (lf 178125984563269) (lf 178125984563269)) (node (lf 13577380161132323012656) (lf 1071965570347876378) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3219847)) (node (node (lf 103365905588388) (lf 90170758299660) (lf 103365905588388) (lf 103365905588388)) (node (lf 7583965263) (lf 135247849275406) (lf 7583965263) (lf 7583965263)) (node (lf 138555311210682) (lf 7231925408891845099558) (lf 138555311210682) (lf 138555311210682)) (lf 1135009369000722467)) (node (node (lf 1098979476296319140) (lf 1318938) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120901657) (lf 945846087204503572) (lf 8120901657) (lf 8120901657)) (node (lf 3326231) (lf 7748524331441874059332) (lf 3326231) (lf 3326231)) (lf 8043483061248158040088)))) (node (node (node (node (lf 40134926082057) (lf 7896134288639582126104) (lf 40134926082057) (lf 40134926082057)) (node (lf 135801968418983) (lf 1044932980890206258) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003676356819) (lf 11945787412) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260711) (lf 9003083072441500418116) (lf 3260711) (lf 3260711))) (node (node (lf 84628054252200188107194376) (lf 8043564129339985739806) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9298010295745849426076) (lf 7305712368694143107080) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 2023657) (lf 130851950936086) (lf 2023657) (lf 2023657)) (lf 3539285)) (node (node (lf 1324087979945549858) (lf 8855401025763917086774) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1646665) (lf 1098986069003108364) (lf 1646665) (lf 1646665)) (node (lf 136355885252788) (lf 1126035154961088538) (lf 136355885252788) (lf 136355885252788)) (lf 837748699420712976)) (node (node (lf 7583703085) (lf 107762944606222) (lf 7583703085) (lf 7583703085)) (node (lf 185823505596499) (lf 11945787406) (lf 185823505596499) (lf 185823505596499)) (node (lf 9445881521099733975230) (lf 115459861659686) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 5756068777307456864272))) (node (node (node (lf 1207006483456327693) (lf 8043537106642709839900) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3825541145) (lf 1071984265468428392) (lf 3825541145) (lf 3825541145)) (node (lf 16980353243) (lf 1107994367903711252) (lf 16980353243) (lf 16980353243)) (node (lf 3162419) (lf 135253218738246) (lf 3162419) (lf 3162419))) (node (node (lf 33537051025429) (lf 8855274911780210950174) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325175) (lf 9003083039456151584776) (lf 17114325175) (lf 17114325175)) (node (lf 1621357445551554600) (lf 882796790993436698) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3178857)) (node (node (lf 89464347826477860678582280) (lf 9372062994310682837068) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769480) (lf 1126027458379579404) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17114783927) (lf 8560172045895129923620) (lf 17114783927) (lf 17114783927)) (lf 1116978477548199964)) (node (node (lf 32439284441139) (lf 90170758299668) (lf 32439284441139) (lf 32439284441139)) (node (lf 1098999269854716100) (lf 14093533198) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3227907) (lf 8560172053591711318066) (lf 3227907) (lf 3227907)) (lf 6346391609265000529936))) (node (node (node (lf 936845490254913672) (lf 8043600157037493141532) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 34638576115739) (lf 882780298318823432) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967070927) (lf 16778215444) (lf 14967070927) (lf 14967070927)) (node (lf 3408193) (lf 9224444009022999085138) (lf 3408193) (lf 3408193))) (node (node (lf 52231030431771) (lf 9150566932148176764958) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 1044917583901540364) (lf 1548465) (lf 1548465)) (node (lf 62129856700463) (lf 1125997771565187098) (lf 62129856700463) (lf 62129856700463)) (lf 3211639)) (node (node (lf 8560118009301034123400) (lf 891801246032773128) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449731143) (lf 801723200399654926) (lf 7449731143) (lf 7449731143)) (node (lf 69827377979483) (lf 9076743930354720194596) (lf 69827377979483) (lf 69827377979483)) (lf 927836086473162787)) (node (node (lf 64324987297813) (lf 10805755926) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 1107967979624251412) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178765) (lf 9224317890641246437426) (lf 3178765) (lf 3178765)) (lf 7600977371862391160848))) (node (node (node (lf 1252047979033116695) (lf 8043744272225569259548) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107771) (lf 7748308125674411048968) (lf 8389107771) (lf 8389107771)) (node (lf 1827025) (lf 7305712376390724501526) (lf 1827025) (lf 1827025)) (lf 3342663)) (node (node (lf 303139) (lf 8043618181331607306286) (lf 303139) (lf 303139)) (node (lf 116561924391109) (lf 891803990382395404) (lf 116561924391109) (lf 116561924391109)) (node (lf 1153054011731607728) (lf 1044950569250865178) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3416479)) (node (node (lf 11142112670088899641358) (lf 108862456250380) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436416017) (lf 882795691481792526) (lf 5436416017) (lf 5436416017)) (node (lf 114852675792889672658288700) (lf 8781451911086266007590) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 927853678659469347)) (node (node (lf 31339772796967) (lf 134151224066074) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384921) (lf 1098968476816801812) (lf 14564384921) (lf 14564384921)) (node (lf 3490073) (lf 9002902928456405270596) (lf 3490073) (lf 3490073)) (lf 7600770210677578252312)))) (node (node (node (node (lf 110512261177481) (lf 6420178592157042720796) (lf 110512261177481) (lf 110512261177481)) (node (lf 9076653869361651925158) (lf 891820489163980868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 137453719216338) (lf 891820483057057812) (lf 137453719216338) (lf 137453719216338)) (node (lf 3408169) (lf 9224471022924181962820) (lf 3408169) (lf 3408169))) (node (node (lf 972878685320454294) (lf 7600878300367170224158) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341883) (lf 9224254817156718952456) (lf 8523341883) (lf 8523341883)) (node (lf 1958087) (lf 9224443976037650251798) (lf 1958087) (lf 1958087)) (lf 3408225)) (node (node (lf 100067236446375) (lf 8043699252721969889338) (lf 100067236446375) (lf 100067236446375)) (node (lf 48933166964745) (lf 13288128524) (lf 48933166964745) (lf 48933166964745)) (node (lf 69827109511223) (lf 8560036937906308562980) (lf 69827109511223) (lf 69827109511223)) (lf 1080943082922598416)) (node (node (lf 11879702701) (lf 127554154201102) (lf 11879702701) (lf 11879702701)) (node (lf 14631485651) (lf 891820483057057806) (lf 14631485651) (lf 14631485651)) (node (lf 1056895) (lf 127554489745446) (lf 1056895) (lf 1056895)) (lf 7895891089861657165840))) (node (node (node (lf 43433863667727) (lf 7527055294175667142684) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 16778535034) (lf 12416639145) (lf 12416639145)) (node (lf 14832803997) (lf 1071972167417741332) (lf 14832803997) (lf 14832803997)) (node (lf 3326259) (lf 9224480031222948347974) (lf 3326259) (lf 3326259))) (node (node (lf 85837127663781805736230924) (lf 8043681222930297585694) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9371806279240076607646) (lf 97859890429964) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 136905372803273) (lf 11140382746) (lf 136905372803273) (lf 136905372803273)) (lf 3211631)) (node (node (lf 92919941079177) (lf 9371927887421373104206) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486246157188972620) (lf 1099009158747635724) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 2039929) (lf 9076680879959936892964) (lf 2039929) (lf 2039929)) (lf 819741997224189982)) (node (node (lf 102816619602099) (lf 115459526115348) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 15570108430) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293443) (lf 9076680887656518287410) (lf 3293443) (lf 3293443)) (lf 8043492064049366286352))) (node (node (node (lf 46732801155093) (lf 7896044218846057807900) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751533025091634) (lf 738665108095533064) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 17114587351) (lf 1108019656671526932) (lf 17114587351) (lf 17114587351)) (node (lf 3522881) (lf 134155988795496) (lf 3522881) (lf 3522881))) (node (node (lf 122056529404054) (lf 7600878305864728363048) (lf 122056529404054) (lf 122056529404054)) (node (lf 1515681) (lf 108856348983308) (lf 1515681) (lf 1515681)) (node (lf 17114734831) (lf 13153894426) (lf 17114734831) (lf 17114734831)) (lf 3342711)) (node (node (lf 1532077) (lf 1071945231127920648) (lf 1532077) (lf 1532077)) (node (lf 100949364644900102929432590) (lf 90162369609742) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69827243499579) (lf 130852890460196) (lf 69827243499579) (lf 69827243499579)) (lf 963865983540641827)) (node (node (lf 101716973740197) (lf 91270269943834) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 127550328356884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3457297) (lf 9076843017243103920178) (lf 3457297) (lf 3457297)) (lf 9150512881256066826256))) (node (node (node (lf 100066162573463) (lf 9371927859933582409756) (lf 100066162573463) (lf 100066162573463)) (node (lf 4094009373) (lf 882780298318921736) (lf 4094009373) (lf 4094009373)) (node (lf 1810641) (lf 8560172038198548529174) (lf 1810641) (lf 1810641)) (lf 3244363)) (node (node (lf 1315075283132653602) (lf 8043708253324154880046) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 14228750533) (lf 1107976775717404684) (lf 14228750533) (lf 14228750533)) (node (lf 68727597867093) (lf 1126015363751493658) (lf 68727597867093) (lf 68727597867093)) (lf 3359103)) (node (node (lf 11879702695) (lf 2105356) (lf 11879702695) (lf 11879702695)) (node (lf 16174948559) (lf 1071946878649925646) (lf 16174948559) (lf 16174948559)) (node (lf 1153060609606779068) (lf 8560172046994641551398) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 1080977167783411747)) (node (node (lf 65424633258023) (lf 801730904430362660) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564270233) (lf 891803990382395412) (lf 14564270233) (lf 14564270233)) (node (lf 3277083) (lf 115461874925636) (lf 3277083) (lf 3277083)) (lf 6715371531134182948888)))) (node (node (node (node (lf 109962438246537) (lf 7600770212876601507868) (lf 109962438246537) (lf 109962438246537)) (node (lf 9076653868811560468630) (lf 1044943976006484038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 1098986069003108372) (lf 8389369947) (lf 8389369947)) (node (lf 3391789) (lf 9076743949046417866822) (lf 3391789) (lf 3391789))) (node (node (lf 50029859676187) (lf 9150404802561591132190) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228243487) (lf 8560235080896750436360) (lf 4228243487) (lf 4228243487)) (node (lf 1630375) (lf 891802890870751258) (lf 1630375) (lf 1630375)) (lf 3514795)) (node (node (lf 57727112241189) (lf 8855419042361449857082) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 1126008766681628684) (lf 114912455614661) (lf 114912455614661)) (node (lf 1684415537923153974) (lf 9224119724561060380708) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 981868287690563608)) (node (node (lf 11879686313) (lf 134151224066062) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158293) (lf 1098986069003108366) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105599) (lf 130853024677926) (lf 2105599) (lf 2105599)) (lf 6198808649475800924176))) (node (node (node (lf 9346855575561) (lf 7379508363183486566428) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622745) (lf 1157562559160598638) (lf 12416622745) (lf 12416622745)) (node (lf 6376087639) (lf 15570108436) (lf 6376087639) (lf 6376087639)) (node (lf 3408183) (lf 9076843034835289964626) (lf 3408183) (lf 3408183))) (node (node (lf 120958896832669) (lf 8043708244528061857822) (lf 120958896832669) (lf 120958896832669)) (node (lf 466993) (lf 91262015406092) (lf 466993) (lf 466993)) (node (lf 1117024664621220008) (lf 882803388063301658) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3375473)) (node (node (lf 128104984289445) (lf 88519812956168) (lf 128104984289445) (lf 128104984289445)) (node (lf 181426532859982) (lf 97859890479118) (lf 181426532859982) (lf 181426532859982)) (node (lf 113643749955258445145505848) (lf 8781541981979301953572) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 981871586225446942)) (node (node (lf 12483723443) (lf 130852689133588) (lf 12483723443) (lf 12483723443)) (node (lf 103367511432038939215151126) (lf 16509747214) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3416479) (lf 9002902918560800620594) (lf 3416479) (lf 3416479)) (lf 7527055287578597376016))) (node (node (node (lf 1243039680132513813) (lf 9297996768450533867548) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325107) (lf 945830694041583624) (lf 12819325107) (lf 12819325107)) (node (lf 17114587295) (lf 747680004065935382) (lf 17114587295) (lf 17114587295)) (node (lf 3260741) (lf 9224444021117626990696) (lf 3260741) (lf 3260741))) (node (node (lf 270367) (lf 7527055302971760164908) (lf 270367) (lf 270367)) (node (lf 2105505) (lf 134148203429900) (lf 2105505) (lf 2105505)) (node (lf 17114718415) (lf 1126007667169984538) (lf 17114718415) (lf 17114718415)) (lf 3473785)) (node (node (lf 11068316686594672459788) (lf 10804641804) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1071978771065200838) (lf 115454224056334) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 140204578660539) (lf 9003083054849314373668) (lf 140204578660539) (lf 140204578660539)) (lf 981883680853491747)) (node (node (lf 134702322573477) (lf 107762944606234) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385289) (lf 137447140966420) (lf 5973385289) (lf 5973385289)) (node (lf 3277077) (lf 137450899849266) (lf 3277077) (lf 3277077)) (lf 6862891440528599253016))) (node (node (node (lf 117659959279767) (lf 7895963155152276619294) (lf 117659959279767) (lf 117659959279767)) (node (lf 12685107373) (lf 1098953083653931016) (lf 12685107373) (lf 12685107373)) (node (lf 2105561) (lf 8560181045397803286550) (lf 2105561) (lf 2105561)) (lf 3490127)) (node (node (lf 98967590600869) (lf 9371873826633658515502) (lf 98967590600869) (lf 98967590600869)) (node (lf 179225630408775) (lf 1044932977064558604) (lf 179225630408775) (lf 179225630408775)) (node (lf 1675405039931916340) (lf 1108013059601661978) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3506559)) (node (node (lf 16040583343) (lf 10804690958) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 882796790993436686) (lf 14027432081) (lf 14027432081)) (node (lf 69827243663423) (lf 9076680881059448520742) (lf 69827243663423) (lf 69827243663423)) (lf 1135024762163740707)) (node (node (lf 93696104730989123407855654) (lf 882796797234806822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626206978075) (lf 1071947978161569812) (lf 67626206978075) (lf 67626206978075)) (node (lf 3490079) (lf 127556503011396) (lf 3490079) (lf 3490079)) (lf 7379517368183718068248))))) (node (node (node (node (node (lf 22541666230281) (lf 9371765728147973521432) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015642841239) (lf 1157555957258895398) (lf 105015642841239) (lf 105015642841239)) (node (lf 67626072694811) (lf 891810587452260372) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326245) (lf 134153572876356) (lf 3326245) (lf 3326245))) (node (node (lf 84626873552489231146975240) (lf 6862972508620426952734) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12684992669) (lf 7231871349203642138632) (lf 12684992669) (lf 12684992669)) (node (lf 876579) (lf 9076743922658138800150) (lf 876579) (lf 876579)) (lf 3293523)) (node (node (lf 1368103) (lf 9372062981116543303732) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 1044942872669356044) (lf 14430052551) (lf 14430052551)) (node (lf 139104664330421) (lf 1099009158747635738) (lf 139104664330421) (lf 139104664330421)) (lf 774698303698001936)) (node (node (lf 7583703087) (lf 91270269943822) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 882803388063301646) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204578889967) (lf 9002902911963730853926) (lf 140204578889967) (lf 140204578889967)) (lf 1144034160575987747))) (node (node (node (lf 42334217707533) (lf 9297870667660967264284) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639465) (lf 1126008769299300422) (lf 3825639465) (lf 3825639465)) (node (lf 8389369885) (lf 13288128532) (lf 8389369885) (lf 8389369885)) (node (lf 3440943) (lf 9224416980828165046342) (lf 3440943) (lf 3440943))) (node (node (lf 1270064576834273307) (lf 7822257243650597011486) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325179) (lf 9076842994153359736840) (lf 17114325179) (lf 17114325179)) (node (lf 62129453998121) (lf 1098968476816801818) (lf 62129453998121) (lf 62129453998121)) (lf 3260771)) (node (node (lf 89462576903014139050622984) (lf 8043708269816829296716) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8560262142083443769540) (lf 1071984262045827084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712130743) (lf 9076599815166644076580) (lf 16712130743) (lf 16712130743)) (lf 954848888546943004)) (node (node (lf 16174686353) (lf 141304022384654) (lf 16174686353) (lf 16174686353)) (node (lf 134704470319301) (lf 13288128526) (lf 134704470319301) (lf 134704470319301)) (node (lf 3187075) (lf 9076897053841562697766) (lf 3187075) (lf 3187075)) (lf 7600761199080276983824))) (node (node (node (lf 96767761850504) (lf 9371756723147742019612) (lf 96767761850504) (lf 96767761850504)) (node (lf 1531963) (lf 1098953083653816328) (lf 1531963) (lf 1531963)) (node (lf 8523604047) (lf 15972810772) (lf 8523604047) (lf 8523604047)) (node (lf 3522875) (lf 137453047332946) (lf 3522875) (lf 3522875))) (node (node (lf 52228882915351) (lf 8855401012569777553438) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 134148203380748) (lf 1564833) (lf 1564833)) (node (lf 62129856929871) (lf 1071954575231434778) (lf 62129856929871) (lf 62129856929871)) (lf 3178869)) (node (node (lf 8560118009301034123428) (lf 747686057956655112) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14765654221) (lf 134148203380750) (lf 14765654221) (lf 14765654221)) (node (lf 9445854496202495295672) (lf 115459727441956) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 927833887449874467)) (node (node (lf 29140480991253) (lf 738672810918182934) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 1044917583901540372) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178761) (lf 8781596032871411892274) (lf 3178761) (lf 3178761)) (lf 7896026197850478526480))) (node (node (node (lf 47832447049751) (lf 9371864809538799108124) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124085) (lf 1107960283042840584) (lf 4094124085) (lf 4094124085)) (node (lf 106390194915959185433296928) (lf 8781388851895389683734) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227975) (lf 135256305746036) (lf 3227975) (lf 3227975))) (node (node (lf 1319069) (lf 7600869301964008489006) (lf 1319069) (lf 1319069)) (node (lf 178126521434181) (lf 1071946878649925644) (lf 178126521434181) (lf 178126521434181)) (node (lf 111225898279995991730552880) (lf 1098987168514752538) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3244411)) (node (node (lf 1433647) (lf 141298250317836) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 137447140966414) (lf 5436465169) (lf 5436465169)) (node (lf 139654822838458) (lf 7305712385186817523750) (lf 139654822838458) (lf 139654822838458)) (lf 1144016568389681187)) (node (node (lf 1098981675319574692) (lf 2105370) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14564384981) (lf 1044925280483049492) (lf 14564384981) (lf 14564384981)) (node (lf 3408153) (lf 8560181070686570725444) (lf 3408153) (lf 3408153)) (lf 6198817661073102192664)))) (node (node (node (node (lf 1188989886728896521) (lf 8855401009271242670104) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 135801968418967) (lf 11946696754) (lf 135801968418967) (lf 135801968418967)) (node (lf 122060556427474) (lf 1071954575231434772) (lf 122060556427474) (lf 122060556427474)) (node (lf 3309863) (lf 9076870048736472842308) (lf 3309863) (lf 3309863))) (node (node (lf 119307280507017) (lf 6862999530218191224862) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228341815) (lf 8560090965708674318344) (lf 4228341815) (lf 4228341815)) (node (lf 1908935) (lf 137449020801046) (lf 1908935) (lf 1908935)) (lf 3424599)) (node (node (lf 1324087980348203042) (lf 9150548930943806783542) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 57729259987013) (lf 1107993268392067084) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554908508340) (lf 7231871364596804927524) (lf 138554908508340) (lf 138554908508340)) (lf 927820693310300176)) (node (node (lf 3288670225) (lf 108862456250382) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 1071954575231434766) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445881521099197104318) (lf 8781596026274342125606) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 5829855753602429288464))) (node (node (node (lf 25840603766799) (lf 8043555121041219354652) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639529) (lf 1108013062487457896) (lf 8120639529) (lf 8120639529)) (node (lf 14832853149) (lf 1126008766681628692) (lf 14832853149) (lf 14832853149)) (node (lf 3195187) (lf 137452242026566) (lf 3195187) (lf 3195187))) (node (node (lf 51129237069845) (lf 9150422816960100646942) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819226783) (lf 9224470989938833129480) (lf 12819226783) (lf 12819226783)) (node (lf 1621361843598065704) (lf 891803990382395418) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3211625)) (node (node (lf 89464347826477860678565896) (lf 9372081008709192351820) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7181295693) (lf 15972810764) (lf 7181295693) (lf 7181295693)) (node (lf 140204310192311) (lf 107763145932836) (lf 140204310192311) (lf 140204310192311)) (lf 1134992876326117404)) (node (node (lf 1378131176279400482) (lf 91270269943828) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1761367) (lf 1071972167417741326) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 107764085456946) (lf 3252619) (lf 3252619)) (lf 6862900443329807499280))) (node (node (node (lf 936845490254913672) (lf 7379535384781250838556) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 67624193450011) (lf 9126920200) (lf 67624193450011) (lf 67624193450011)) (node (lf 17114587355) (lf 1099009158747635732) (lf 17114587355) (lf 17114587355)) (node (lf 3440961) (lf 9076897078030818508882) (lf 3440961) (lf 3440961))) (node (node (lf 86441664369572614550798358) (lf 9298140884738121613342) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548449) (lf 1071939182068416524) (lf 1548449) (lf 1548449)) (node (lf 69826438094895) (lf 891820483057057818) (lf 69826438094895) (lf 69826438094895)) (lf 3252619)) (node (node (lf 8560118009301034107016) (lf 945844441561317384) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5302181903) (lf 891795194289242126) (lf 5302181903) (lf 5302181903)) (node (lf 69827377979451) (lf 9224317882944665042980) (lf 69827377979451) (lf 69827377979451)) (lf 981879282806915107)) (node (node (lf 93089501971846011145191444) (lf 1125988427595989014) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571270) (lf 90162369609748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211535) (lf 127555295051826) (lf 3211535) (lf 3211535)) (lf 9371864802941729341456))) (node (node (node (lf 100615985504407) (lf 8855419025868775440412) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074925) (lf 8781325793804024987656) (lf 4094074925) (lf 4094074925)) (node (lf 2105567) (lf 7748434234160559046678) (lf 2105567) (lf 2105567)) (lf 3457353)) (node (node (lf 319523) (lf 9297996778346138517550) (lf 319523) (lf 319523)) (node (lf 116561924391109) (lf 945847186716147724) (lf 116561924391109) (lf 116561924391109)) (node (lf 9445818464106941382832) (lf 14093533210) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3473789)) (node (node (lf 11142328850567662002214) (lf 115459526115340) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7583965201) (lf 891802890870751246) (lf 7583965201) (lf 7583965201)) (node (lf 14020102025499227422780) (lf 9076599816266155704358) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 981896874993221667)) (node (node (lf 65424767508519) (lf 135250735710234) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711885013) (lf 1107975676205760532) (lf 16711885013) (lf 16711885013)) (node (lf 3522841) (lf 9076689904751377694788) (lf 3522841) (lf 3522841)) (lf 7895918115857467949080)))) (node (node (node (node (lf 110512261243017) (lf 6715326497336932417564) (lf 110512261243017) (lf 110512261243017)) (node (lf 9076653869361651925142) (lf 1044942876494856260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 137453853434066) (lf 1044942872669356052) (lf 137453853434066) (lf 137453853434066)) (node (lf 3424553) (lf 9224480030123436720196) (lf 3424553) (lf 3424553))) (node (node (lf 7969822190145161576584) (lf 7896026205547059920926) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228309039) (lf 8560181037701221892104) (lf 4228309039) (lf 4228309039)) (node (lf 1958055) (lf 747687700647411738) (lf 1958055) (lf 1958055)) (lf 3440993)) (node (node (lf 1384489) (lf 8043708259921224646714) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 1071965570347876364) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528440148023) (lf 91270471270436) (lf 66528440148023) (lf 66528440148023)) (lf 1143993478645309456)) (node (node (lf 11879702697) (lf 1318926) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 1044942872669356046) (lf 1744981) (lf 1744981)) (node (lf 1056893) (lf 8781695105466144456742) (lf 1056893) (lf 1056893)) (lf 8043465042451602014224))) (node (node (node (lf 1216014783430656015) (lf 7600842270470639566876) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639129) (lf 17249026170) (lf 12416639129) (lf 12416639129)) (node (lf 14832738461) (lf 1098993765584617492) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 127557442535506) (lf 3391797) (lf 3391797))) (node (node (lf 12617777309) (lf 7600977379558972555294) (lf 12617777309) (lf 12617777309)) (node (lf 516153) (lf 115454223958028) (lf 516153) (lf 516153)) (node (lf 136905372803241) (lf 1071947978161569818) (lf 136905372803241) (lf 136905372803241)) (lf 3244399)) (node (node (lf 97318121824393) (lf 10805583886) (lf 97318121824393) (lf 97318121824393)) (node (lf 181425459019852) (lf 1108016358136594444) (lf 181425459019852) (lf 181425459019852)) (node (lf 66528440393833) (lf 9224254832549881741348) (lf 66528440393833) (lf 66528440393833)) (lf 837756396002107422)) (node (node (lf 102266796671155) (lf 127554154201108) (lf 102266796671155) (lf 102266796671155)) (node (lf 65426781003799) (lf 1099005860212703246) (lf 65426781003799) (lf 65426781003799)) (node (lf 3318163) (lf 8560181060790966075442) (lf 3318163) (lf 3318163)) (lf 6715371526736136437776))) (node (node (node (lf 1243022086335823893) (lf 8043618171436002656284) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 11585104751533025091610) (lf 747672307484491784) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967038111) (lf 1126034055449444372) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 135255500439656) (lf 3547567) (lf 3547567))) (node (node (lf 999903581619609750) (lf 7896026211044618059816) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 2105529) (lf 115454224056332) (lf 2105529) (lf 2105529)) (node (lf 140203907735759) (lf 1071964470836232218) (lf 140203907735759) (lf 140203907735759)) (lf 3375481)) (node (node (lf 1532079) (lf 1157555955245629448) (lf 1532079) (lf 1532079)) (node (lf 122059751022790) (lf 91262015455246) (lf 122059751022790) (lf 122059751022790)) (node (lf 13946306041455445885018) (lf 134151425392676) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 981880382318559267)) (node (node (lf 134702591025331) (lf 97859890585626) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973401685) (lf 213012) (lf 5973401685) (lf 5973401685)) (node (lf 3490065) (lf 130853829984306) (lf 3490065) (lf 3490065)) (lf 9372026932528314974224))) (node (node (node (lf 117658348617879) (lf 9372026939125384740892) (lf 117658348617879) (lf 117658348617879)) (node (lf 8389107757) (lf 891787497707880456) (lf 8389107757) (lf 8389107757)) (node (lf 2105565) (lf 8781532967083465801750) (lf 2105565) (lf 2105565)) (lf 3260747)) (node (node (lf 1315079681179164706) (lf 8855364992568851546158) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1630279) (lf 1125991174495322124) (lf 1630279) (lf 1630279)) (node (lf 68727597867061) (lf 15570108442) (lf 68727597867061) (lf 68727597867061)) (lf 3383707)) (node (node (lf 16040468655) (lf 141303216979980) (lf 16040468655) (lf 16040468655)) (node (lf 14027448465) (lf 1107975676205760526) (lf 14027448465) (lf 14027448465)) (node (lf 1153060609204125884) (lf 107763280150566) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 1144027563506122787)) (node (node (lf 65424633258007) (lf 1044925284308811812) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 945847186716147732) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 9002956971651933814852) (lf 3391773) (lf 3391773)) (lf 7895963151853741735960)))) (node (node (node (node (lf 109962438312073) (lf 7895918118056491204636) (lf 109962438312073) (lf 109962438312073)) (node (lf 1515577) (lf 13288874054) (lf 1515577) (lf 1515577)) (node (lf 6241869853) (lf 1107993268392067092) (lf 6241869853) (lf 6241869853)) (node (lf 3457325) (lf 9224317901636362715206) (lf 3457325) (lf 3457325))) (node (node (lf 50031738724379) (lf 9371765731446508404766) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 115457848393736) (lf 8523341871) (lf 8523341871)) (node (lf 1108016365787725990) (lf 945846087204503578) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3539297)) (node (node (lf 26940786663433) (lf 9150566947541339553850) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 1044950569250865164) (lf 128106595147973) (lf 128106595147973)) (node (lf 1684412239320891446) (lf 7231925407792333471780) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 711654505380560924)) (node (node (lf 11879686289) (lf 135250735710222) (lf 11879686289) (lf 11879686289)) (node (lf 64327135043605) (lf 1107993268392067086) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105597) (lf 134151559610406) (lf 2105597) (lf 2105597)) (lf 6420169578360718196752))) (node (node (node (lf 82209907356971112272592904) (lf 7600869292068403839004) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622837) (lf 1126035157578367094) (lf 16711622837) (lf 16711622837)) (node (lf 8523604059) (lf 1071984262045827092) (lf 8523604059) (lf 8523604059)) (node (lf 3424567) (lf 9224416987425234813010) (lf 3424567) (lf 3424567))) (node (node (lf 120958896832669) (lf 8855364983772758523934) (lf 120958896832669) (lf 120958896832669)) (node (lf 96718788214909369626001440) (lf 107756703088652) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8255299691) (lf 891810587452260378) (lf 8255299691) (lf 8255299691)) (lf 3457393)) (node (node (lf 101716168319113) (lf 88519813005320) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 107756703088654) (lf 1679437) (lf 1679437)) (node (lf 113643749955257345633878072) (lf 9002902910864219226148) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1080950779503992862)) (node (node (lf 12483739827) (lf 135250735710228) (lf 12483739827) (lf 12483739827)) (node (lf 119311441748119) (lf 16778215438) (lf 119311441748119) (lf 119311441748119)) (node (lf 3449251) (lf 9076689894855773044786) (lf 3449251) (lf 3449251)) (lf 7600842263873569800208))) (node (node (node (lf 1237015) (lf 9371783744745506291740) (lf 1237015) (lf 1237015)) (node (lf 138001528610995) (lf 1044909887320129544) (lf 138001528610995) (lf 138001528610995)) (node (lf 778329) (lf 1044917583901573142) (lf 778329) (lf 778329)) (node (lf 3293509) (lf 9224480049914646020200) (lf 3293509) (lf 3293509))) (node (node (lf 270365) (lf 8043618180232095678508) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 747687700647411724) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114718383) (lf 945864778902454298) (lf 17114718383) (lf 17114718383)) (lf 3506553)) (node (node (lf 1351112876781576228) (lf 10804690956) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 130856783569094) (lf 127550328356878) (lf 130856783569094) (lf 130856783569094)) (node (lf 139654890217690) (lf 9076870031144286797860) (lf 139654890217690) (lf 139654890217690)) (lf 981884780365135907)) (node (node (lf 846777897163571364) (lf 108862456250394) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5973385241) (lf 747687700647411732) (lf 5973385241) (lf 5973385241)) (node (lf 3326229) (lf 9003083062545895768114) (lf 3326229) (lf 3326229)) (lf 7379400274593406222360))) (node (node (node (lf 1253401) (lf 8043537107742221467678) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 1125974681820807176) (lf 16980091067) (lf 16980091067)) (node (lf 1777825) (lf 8781541974282720559126) (lf 1777825) (lf 1777825)) (lf 3162451)) (node (node (lf 98967590600869) (lf 9371927869829187059758) (lf 98967590600869) (lf 98967590600869)) (node (lf 179226167279687) (lf 11945787404) (lf 179226167279687) (lf 179226167279687)) (node (lf 1675407238955171892) (lf 1126027458379579418) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3539327)) (node (node (lf 1071961176731410598) (lf 88520752545806) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948553) (lf 945847186716147726) (lf 16174948553) (lf 16174948553)) (node (lf 69826975227999) (lf 9224254833649393369126) (lf 69826975227999) (lf 69826975227999)) (lf 1144031961552699427)) (node (node (lf 101717107957927) (lf 891803996489564198) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087579) (lf 1098969576328445972) (lf 6376087579) (lf 6376087579)) (node (lf 3178789) (lf 8781695121958818873412) (lf 3178789) (lf 3178789)) (lf 7600878297068635340824))))) (node (node (node (node (node (lf 40133852274697) (lf 8043618169236979400728) (lf 40133852274697) (lf 40133852274697)) (node (lf 135802505322675) (lf 1107976778603741222) (lf 135802505322675) (lf 135802505322675)) (node (lf 8255135771) (lf 945853783786012692) (lf 8255135771) (lf 8255135771)) (node (lf 3162407) (lf 135253084520516) (lf 3162407) (lf 3162407))) (node (node (lf 84628054252200188107210772) (lf 7600842271570151194654) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091053) (lf 7748380183268449107976) (lf 16980091053) (lf 16980091053)) (node (lf 23757406242) (lf 8781695096670051434518) (lf 23757406242) (lf 23757406242)) (lf 3342675)) (node (node (lf 30239724216359) (lf 8043618185729653817398) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430101703) (lf 13153894412) (lf 14430101703) (lf 14430101703)) (node (lf 138555110105300) (lf 1108016358136594458) (lf 138555110105300) (lf 138555110105300)) (lf 783705503086960656)) (node (node (lf 3288703017) (lf 91268122460174) (lf 3288703017) (lf 3288703017)) (node (lf 185823237144659) (lf 891810587452260366) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204578824383) (lf 9076689888258703278118) (lf 140204578824383) (lf 140204578824383)) (lf 1144046255204073507))) (node (node (node (lf 42334217805837) (lf 9371657643955939688476) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639449) (lf 1071972170840522834) (lf 3825639449) (lf 3825639449)) (node (lf 14832853205) (lf 1071965570347876372) (lf 14832853205) (lf 14832853205)) (node (lf 3457327) (lf 130855172161606) (lf 3457327) (lf 3457327))) (node (node (lf 1270064576834289691) (lf 7896044219945569435678) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819292335) (lf 9224416946743304585224) (lf 12819292335) (lf 12819292335)) (node (lf 66527500509225) (lf 1107975676205760538) (lf 66527500509225) (lf 66527500509225)) (lf 3309923)) (node (node (lf 89464347826477860678582308) (lf 9371900864724097204300) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8560226109437932765320) (lf 1099005860212703244) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905775308983) (lf 7305793448880598712356) (lf 136905775308983) (lf 136905775308983)) (lf 981870486713819164)) (node (node (lf 8855234388183685070992) (lf 88520752545812) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 990910679573217476) (lf 1071965570347876366) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3195139) (lf 7305793456577180106802) (lf 3195139) (lf 3195139)) (lf 8043483056850111528976))) (node (node (node (lf 114359947894920) (lf 6863008536317934354460) (lf 114359947894920) (lf 114359947894920)) (node (lf 33539064487963) (lf 1125974681820692488) (lf 33539064487963) (lf 33539064487963)) (node (lf 8523603999) (lf 16375513108) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 9003083080138081812562) (lf 3350935) (lf 3350935))) (node (node (lf 34636696870927) (lf 9371909846634584522782) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105535) (lf 137447140917260) (lf 2105535) (lf 2105535)) (node (lf 69826572574799) (lf 1098976173398310938) (lf 69826572574799) (lf 69826572574799)) (lf 3277173)) (node (node (lf 8560081976655523119240) (lf 801729253485199368) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 120960239378628) (lf 137447140917262) (lf 120960239378628) (lf 120960239378628)) (node (lf 2056315) (lf 8781596025174830497828) (lf 2056315) (lf 2056315)) (lf 981877083783626787)) (node (node (lf 64324987412517) (lf 747686058896179222) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211661586583) (lf 10066509844) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 9002956961756329164850) (lf 3211529) (lf 3211529)) (lf 8043618164838932889616))) (node (node (node (lf 1252030385236410391) (lf 8043708243428550230044) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094124077) (lf 675614712641273864) (lf 4094124077) (lf 4094124077)) (node (lf 1827037) (lf 9076536757075279380502) (lf 1827037) (lf 1827037)) (node (lf 3260743) (lf 137455463252086) (lf 3260743) (lf 3260743))) (node (node (lf 1319065) (lf 7600878309163263246382) (lf 1319065) (lf 1319065)) (node (lf 178126521466949) (lf 1125990074983677964) (lf 178126521466949) (lf 178126521466949)) (node (lf 13577380161131920359472) (lf 1107994367903711258) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3309947)) (node (node (lf 26941189316623) (lf 91270269943820) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448841) (lf 747687700647411726) (lf 5436448841) (lf 5436448841)) (node (lf 2072701) (lf 7748434242956652068902) (lf 2072701) (lf 2072701)) (lf 927851479636181027)) (node (node (lf 1098981675520925860) (lf 130852689133594) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384969) (lf 11006148628) (lf 14564384969) (lf 14564384969)) (node (lf 3424537) (lf 108864805060676) (lf 3424537) (lf 3424537)) (lf 6420178589958019465240)))) (node (node (node (node (lf 1188989886728962057) (lf 9371909843336049639448) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 105015642742935) (lf 11946434610) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967399051474) (lf 1107983372787269652) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3326247) (lf 9224444001326417690692) (lf 3326247) (lf 3326247))) (node (node (lf 828750302635278472) (lf 8043591150937750011934) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228341807) (lf 97865662087176) (lf 4228341807) (lf 4228341807)) (node (lf 1908903) (lf 9003083047152732979222) (lf 1908903) (lf 1908903)) (lf 3318163)) (node (node (lf 100617059377319) (lf 9371909859828724056118) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 1126007667169984524) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 7305658340891777351716) (lf 2023543) (lf 2023543)) (lf 963849490866135056)) (node (node (lf 7583703081) (lf 141300532297742) (lf 7583703081) (lf 7583703081)) (node (lf 14363033811) (lf 1098976173398310926) (lf 14363033811) (lf 14363033811)) (node (lf 9445881518900173848766) (lf 9002956955159259398182) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 6862873421732043227152))) (node (node (node (lf 43432789811215) (lf 6641611578635998052380) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639513) (lf 17248927854) (lf 8120639513) (lf 8120639513)) (node (lf 14832804045) (lf 1044950569250865172) (lf 14832804045) (lf 14832804045)) (node (lf 3277107) (lf 9076870049835984470086) (lf 3277107) (lf 3277107))) (node (node (lf 33537051025421) (lf 9297996769550045495326) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325167) (lf 82464848592908) (lf 17114325167) (lf 17114325167)) (node (lf 16175145161) (lf 945847186716147738) (lf 16175145161) (lf 16175145161)) (lf 3309929)) (node (node (lf 97318121824421) (lf 8855419053356566134862) (lf 97318121824421) (lf 97318121824421)) (node (lf 7181393997) (lf 16509747212) (lf 7181393997) (lf 7181393997)) (node (lf 16577650871) (lf 8781532974780047196196) (lf 16577650871) (lf 16577650871)) (lf 1144000075715076124)) (node (node (lf 1378133375302656034) (lf 97867339808788) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 52232641470535) (lf 1108000964973576206) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260675) (lf 8781532982476628590642) (lf 3260675) (lf 3260675)) (lf 7526983229984559317008))) (node (node (node (lf 29139004497941) (lf 7600896313666168111132) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924949019) (lf 1125974681820708872) (lf 67623924949019) (lf 67623924949019)) (node (lf 14967070879) (lf 1108016358136594452) (lf 14967070879) (lf 14967070879)) (node (lf 3473729) (lf 9224480037820018114642) (lf 3473729) (lf 3473729))) (node (node (lf 86441664369572614550765582) (lf 9371927861033094037534) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105533) (lf 90162369609740) (lf 2105533) (lf 2105533)) (node (lf 13503521126143666798638) (lf 945863679390810138) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3277175)) (node (node (lf 12550791341) (lf 1044923633363648520) (lf 12550791341) (lf 12550791341)) (node (lf 7449731087) (lf 10066509838) (lf 7449731087) (lf 7449731087)) (node (lf 68727732002907) (lf 127554355527716) (lf 68727732002907) (lf 68727732002907)) (lf 1144008871808172067)) (node (node (lf 93091568025198314593337380) (lf 90170758299674) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191327264458147414166) (lf 97859890528276) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244303) (lf 8781695112063214223410) (lf 3244303) (lf 3244303)) (lf 8043708236831480463376))) (node (node (node (lf 118209782161559) (lf 9150566931048665137180) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074909) (lf 738665108095582216) (lf 4094074909) (lf 4094074909)) (node (lf 1826977) (lf 8560090973405255712790) (lf 1826977) (lf 1826977)) (lf 3162443)) (node (node (lf 417827) (lf 9371783754641110941742) (lf 417827) (lf 417827)) (node (lf 13691846853) (lf 1044926379994693644) (lf 13691846853) (lf 13691846853)) (node (lf 1153054011328954544) (lf 1071972167417741338) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3506557)) (node (node (lf 11142328850567662002190) (lf 141301337702412) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 14027448525) (lf 945846087204503566) (lf 14027448525) (lf 14027448525)) (node (lf 14020102025498824769596) (lf 7305793449980110340134) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 963883575726948387)) (node (node (lf 34638307680295) (lf 137449758998554) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368537) (lf 1125990074983677972) (lf 14564368537) (lf 14564368537)) (node (lf 3195163) (lf 9224263857341322543172) (lf 3195163) (lf 3195163)) (lf 8043492068447412797464)))) (node (node (node (node (lf 92369178460297) (lf 6862900449926877265948) (lf 92369178460297) (lf 92369178460297)) (node (lf 9076626847213796245654) (lf 13154656324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869909) (lf 13153894420) (lf 6241869909) (lf 6241869909)) (node (lf 3457321) (lf 115462009143366) (lf 3457321) (lf 3457321))) (node (node (lf 972878685320454280) (lf 8043600158137004769310) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309023) (lf 108860778528776) (lf 4228309023) (lf 4228309023)) (node (lf 2023623) (lf 801730896981164058) (lf 2023623) (lf 2023623)) (lf 3473761)) (node (node (lf 26940786663461) (lf 8043735281518988918842) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 1098987168514752524) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826975031351) (lf 8781397866791225835556) (lf 69826975031351) (lf 69826975031351)) (lf 702645107102547992)) (node (node (lf 11879702673) (lf 2105358) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158341) (lf 13153894414) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056889) (lf 9003056034351061729318) (lf 1056889) (lf 1056889)) (lf 9371630615761105649680))) (node (node (node (lf 1216014783430770703) (lf 8043564128240474112028) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622839) (lf 1108016361022341230) (lf 16711622839) (lf 16711622839)) (node (lf 16980353181) (lf 1108000964973576212) (lf 16980353181) (lf 16980353181)) (node (lf 3424565) (lf 8781695129655400267858) (lf 3424565) (lf 3424565))) (node (node (lf 14765260957) (lf 8043699237328807100446) (lf 14765260957) (lf 14765260957)) (node (lf 516145) (lf 127550328258572) (lf 516145) (lf 516145)) (node (lf 132506789159081) (lf 1107976775717404698) (lf 132506789159081) (lf 132506789159081)) (lf 3285391)) (node (node (lf 101716168335497) (lf 10805583892) (lf 101716168335497) (lf 101716168335497)) (node (lf 181426532761676) (lf 82464848642062) (lf 181426532761676) (lf 181426532761676)) (node (lf 66528306077753) (lf 7748524313849688014884) (lf 66528306077753) (lf 66528306077753)) (lf 927828389891694622)) (node (node (lf 102266796671155) (lf 1318932) (lf 102266796671155) (lf 102266796671155)) (node (lf 65427317907527) (lf 1108013059601661966) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326211) (lf 108863597101106) (lf 3326211) (lf 3326211)) (lf 6420241635954756255760))) (node (node (node (lf 1243039678521868309) (lf 8855274910680699322396) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12685107379) (lf 882780298318872584) (lf 12685107379) (lf 12685107379)) (node (lf 17114587343) (lf 1126035154961088532) (lf 17114587343) (lf 17114587343)) (node (lf 3178821) (lf 137454523727976) (lf 3178821) (lf 3178821))) (node (node (lf 122058542678175) (lf 8043618178033072422952) (lf 122058542678175) (lf 122058542678175)) (node (lf 1450145) (lf 213004) (lf 1450145) (lf 1450145)) (node (lf 140203907735727) (lf 1098986069003108378) (lf 140203907735727) (lf 140203907735727)) (lf 3424633)) (node (node (lf 12483674284) (lf 1107974028146950152) (lf 12483674284) (lf 12483674284)) (node (lf 130855844044998) (lf 97859890528270) (lf 130855844044998) (lf 130855844044998)) (node (lf 13946306040904549089338) (lf 135250937036836) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 1080959575597105187)) (node (node (lf 103915996995749) (lf 97867339808794) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973401673) (lf 130849265893396) (lf 5973401673) (lf 5973401673)) (node (lf 3522833) (lf 134152364916786) (lf 3522833) (lf 3522833)) (lf 5829873772398985314328))) (node (node (node (lf 963870386419859607) (lf 6715371534432717832222) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107741) (lf 1044909887320178696) (lf 8389107741) (lf 8389107741)) (node (lf 1810593) (lf 9076680872263355498518) (lf 1810593) (lf 1810593)) (lf 3293515)) (node (node (lf 1315079681447600162) (lf 9150512897748741242926) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1468220762757857351) (lf 882803388063301644) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1675407239156768852) (lf 1071984262045827098) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3408255)) (node (node (lf 12819226791) (lf 135250735710220) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 1125990074983677966) (lf 14027432137) (lf 14027432137)) (node (lf 2089087) (lf 8781532975879558823974) (lf 2089087) (lf 2089087)) (lf 981902372551442467)) (node (node (lf 65424633159703) (lf 17248321572) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278171) (lf 1044926379994693652) (lf 51133398278171) (lf 51133398278171)) (node (lf 3490077) (lf 9076743947946906239044) (lf 3490077) (lf 3490077)) (lf 7600842268271616311320)))) (node (node (node (node (lf 900812294652559497) (lf 8043492070646436053020) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825655849) (lf 17248600134) (lf 3825655849) (lf 3825655849)) (node (lf 8389369941) (lf 1126007667169984532) (lf 8389369941) (lf 8389369941)) (node (lf 3506477) (lf 127556637229126) (lf 3506477) (lf 3506477))) (node (node (lf 50031738740763) (lf 7379535385880762466334) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 9002956938666584981512) (lf 8523341855) (lf 8523341855)) (node (lf 1908841) (lf 1044925280483049498) (lf 1908841) (lf 1908841)) (lf 3162467)) (node (node (lf 31338833174537) (lf 9298140900131284402234) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 14093533196) (lf 110514274869385) (lf 110514274869385)) (node (lf 1684415537855774774) (lf 7305712384087305895972) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 774704900767768604)) (node (node (lf 16174686381) (lf 135248588226574) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400518164) (lf 1126007667169984526) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105593) (lf 135251071254566) (lf 2105593) (lf 2105593)) (lf 6641530507245635469328))) (node (node (node (lf 82209907429036952849072140) (lf 8043591149838238384156) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 74768132964360) (lf 12416524441) (lf 12416524441)) (node (lf 6376087583) (lf 1099005860212703252) (lf 6376087583) (lf 6376087583)) (node (lf 3473719) (lf 130855977467986) (lf 3473719) (lf 3473719))) (node (node (lf 1302559) (lf 9371873817837565493278) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 127550328307724) (lf 1564861) (lf 1564861)) (node (lf 909419) (lf 945853783786012698) (lf 909419) (lf 909419)) (lf 3482023)) (node (node (lf 128105521160357) (lf 725162012505718792) (lf 128105521160357) (lf 128105521160357)) (node (lf 5167947789) (lf 108856348934158) (lf 5167947789) (lf 5167947789)) (node (lf 9445854497302812360920) (lf 9076689887159191650340) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1116979577059827742)) (node (node (lf 1482805) (lf 137449758998548) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1126030756914511886) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 9224263847445717893170) (lf 3482023) (lf 3482023)) (lf 8043564121643404345360))) (node (node (node (lf 30238650343447) (lf 8043681221830785957916) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845889723) (lf 9126969352) (lf 16845889723) (lf 16845889723)) (node (lf 778321) (lf 6125057705276382412822) (lf 778321) (lf 778321)) (node (lf 3342661) (lf 134156391448686) (lf 3342661) (lf 3342661))) (node (node (lf 270361) (lf 9371864818334892130348) (lf 270361) (lf 270361)) (node (lf 1613893) (lf 801730896981164044) (lf 1613893) (lf 1613893)) (node (lf 140203773255855) (lf 1044943972181000218) (lf 140203773255855) (lf 140203773255855)) (lf 3539321)) (node (node (lf 11879686309) (lf 88520752545804) (lf 11879686309) (lf 11879686309)) (node (lf 1712209) (lf 130849265893390) (lf 1712209) (lf 1712209)) (node (lf 139654890217658) (lf 9224443983734231646244) (lf 139654890217658) (lf 139654890217658)) (lf 963872580610506787)) (node (node (lf 9002857885867424759972) (lf 115459526115354) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901705) (lf 882795691481792532) (lf 8120901705) (lf 8120901705)) (node (lf 3211543) (lf 9076870038840868192306) (lf 3211543) (lf 3211543)) (lf 7526974227183351070744))) (node (node (node (lf 13745439023113) (lf 6862963501421172195358) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 6125057697579801018376) (lf 12685058221) (lf 12685058221)) (node (lf 2105553) (lf 8560235088593331830806) (lf 2105553) (lf 2105553)) (lf 3195219)) (node (node (lf 11544101029) (lf 8043618184630142189620) (lf 11544101029) (lf 11544101029)) (node (lf 179226167328839) (lf 1071954575231434764) (lf 179226167328839) (lf 179226167328839)) (node (lf 139104933028053) (lf 15972810778) (lf 139104933028053) (lf 139104933028053)) (lf 684626310546522128)) (node (node (lf 1450033) (lf 10804740110) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 11140382734) (lf 14027399313) (lf 14027399313)) (node (lf 115457138711704186634616894) (lf 7748524314949199642662) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1080983764853276707)) (node (node (lf 101717107957911) (lf 945847192018108454) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626341195803) (lf 1107976775717404692) (lf 67626341195803) (lf 67626341195803)) (node (lf 3195173) (lf 9076843027138708570180) (lf 3195173) (lf 3195173)) (lf 7896026202248525037592))))))
set_option maxRecDepth 524288 in
private def p21159 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101c4f245cf8b4216742cd892f126224cc264854d11e6055448a45ab818200dc00085ab0b9d21d606e80510456022a439c19d00910ca6226858e80970e040d2804a864f0c9c23c832890cb0a242b9437786ee10a424144e58b32139242ec37f0091209e2ce823d0a021502404c2770ad91f3603782350f99108e233846b068902ce0708023084602ca3eac1c7039630123e6c3eb0125183e307810a8dd30d14176412d845a04b22eac69b0ba91b6e0c8836d007d1b2e1e380748c730c7c17745f78d3617da05ec0bd10e6217404f8826817b02f4458809b12410d1e1748346817b027404c88ce802316842cd847505b60b3c00880bd10e9185e18f8018802311fc23a8345002225cc2d0859b08fe0b6c16c802300921f52309c6bf0c2d179e36c85e68bf3193415e45eb81be022c02185e58bce1b642e845d78dea18e22e9c6dd0b871a6c2f545bf8b7e174a2ddc6f50bf1164631684f38dc61b2a0d6c0ed03590bde0758e8301e9063e19182ee802300442cd82cf05b2058c46f8ec3031d08a62e185d6831f1f3477b8ebd10c9013617b80139cf2121a008c0f10b3e166c495859d125a1684494847b08ea0b6c16a82cf00221284251892311b2004c3e6818f01c2013407c890104e202f44328229012e202402789b8845308a4001801510120f8c027808b03a218d42f2404d8b36167c49585a11252004425089230946236400987cd08ea0b6c167804c831f166c2cf892b0b4224a400884a11246128c46c80130f9a1674496847505b60b3c27a890101f2013646f8ef7031d004e23f82db05b2004c02640118b3611d416d82cf00223bec0c7c0bd10c900460c78a290b36167c495859d125a168423f847b08ea0b6c16c82d511b212ec00884f3124e0eac191804d012e1f34404800512a1004651485a10b3e166c49588d9045a12ec0788010831f28a42cd80f10b3e24ac2d0847505b60b3c27880bd10ca3bec46c84bb045a00462cd859d125a0b3c23a82db017a219413b842508f60b5400887cd031e000c77c418f8b42166c494818f0b3a24b42c8812d0c2616ec374856e802316842cd8929031e167c495859108fe0b6c16c804d0006004409688090c2e0f8c2df86db0a793bee2cd8efb120228a423f82db05b203e40a088df009a3bdc3e64efb8b3e166c495859d125a06fc27a850914611a7e34f84869d2f121c74b83369df3001477c46bd8b7e1af277cc09710113bde01089728cdb1b6c35f866c9deb03c40f34ef3828203fa778c0f902c53bbe17e82e51ddb3a143304eeb83220db42734ee98dd61ba2347c6030cbb1a3c32e4ee787ea0eb41c945ed8b8617b232bc4870cae1b8434f4ebd88ea0b6c16780bc8d070e2c2d7c0010d061adc2d745c58dc21712307c60f1d7a0bf2216c42d01753b960cd80f902853b8e163846d01ad02e607280b89dc311942bf86f30d2113be1c7840c86fb16841be84ee9dbf11b423782dc9dbb1684277464b8c960af236bcedd05791a662e1869c8b7b16f436b461b8dd6186a21ac0e5086a02ea344c6eb0d1117062e0869908c93b7632486f38dea1bca2f7c5ef0bbf1b8c2ef4edb8806353231ac6eb0c693b661f885428d9b029c34085f18d9a17c276bc25d040606f24b2c4b90a89258e4b2896305b918de36c8636811f039c04740d181c6034276ac0e301ce1f9204ac0e707e60252769c0e3054603422e6c5cd0dc619c2768c6730d011b9e34786e69d9f1b342e745838b2611142c14ecd8b26160a765c595084a0af4059864b0beb1bac2fa4ec98d9a1b92763c60902111a8635084869d8b182c2f0c6b70bc13b0e23f82db05b20122334c68f0cd116e62dc860e9d83183c75fc2ff1d7b16e43354ebb8182029c01b85ef1d6f1b8c2e6462f878e01ea2aec55d0b4216742cd8eb709c205542af45b18c5e16c475cc5af00013ade2ae847f08da3ad624983549d670ec4758c2ff071620be33186e30cfd19ce36686728abb16742cd882f0ab93abe17385a58cae16942d1c5a300013a660768e988c0b16e43024ead9d0a19f2740c0011d0203da2ecc6e10bb120be23a846d105e1032755c0a901490436076810c8d0b1a3c34246a5890e0e243528ea98d6e1a0a304c4870c121b8c3504ea78d0a1a3c318410d82d20432752c11b02153a5607681f3090e3a540d8482f8b3a166c2af8261142216742cd855f04c220ba751c153020520be1fa882f145d3a86054805a9d3f39c431645a982a603fa0d6c1ad0c5a16a4304810a9d370e942834e9983e606c2422c6a5090d17f637085fc905f091407685a10b3611d416d82d5059e12fc74d833d13ca3a6405d8973067e286417983a5146226e40f080a90392040c4208845029e13244174e9993ee3a745188e991d2a121a74ec59f0b3a0b5416781dd0a113a6e07685ac9d33071c0d745cb8dc2172a74bce730ce53a563528e938d6e18ba2d5c6cd0b553a36746833a9d231a3c33b45ad867219cc2d68e8f8b560002746c8f90ce53a2e17f8e899cee19c2743c33905ce19bc742c6e10cad39ee73d86088b6b121c35385b38b6a16cc0004e8380023a062fe86e10b4539fe17f8e7d8cc639ee2d485a78b4e000273cc6a11cef1b8c33148f98b5a1a8e351848691ef167c2ce88e511ee13d447c4e75878e0e4a739c6cd0d4539c637186089cdf03b40864e6d81de06b2735c10f0289) (ReplayFast.packedGroup 6 0xab406b4015802a08fc04b44a98a6a12a2785c34b066d3c261d882fe9e0f01f400e4f0587d6025a781c39507ea0e42705cdaf1df6382a780c1f302153bfe0fb810a9dfb0eb4520c395071d28be5208b0302420c54517810a9df7076c0dd4ef984fe064c16e4ef78ace13e251ac5650abe10ac51a496f92de25b416e4eeb8a6a12b2772c5050ac53b8e0f98e6c89f314d427c437d86fa068c17783791db93b661cb8bfc9203075c4804ed187de024a765c19f09d53b1e0df81009d8707cc4fbc10b022a27da75fc6b30c1527de4fb81009d7b07a40854a77861e29da752c3b105f91b5e36b85809d3b08e40a54e83869239f61d683089cf3076c0dc437d86fa068c0cf80fe9ce70dec4394c05872a0e4253ac5630abe0aac1944a3b886228d614185748d8f08dc2a0421b869a1b1a10bc21b0582085a363c6c705f528c618682e2945f0bf428a84ac9453027c01b4a23872a0b9a50fc121021528661d282f294230e941c74a059d0a0b8a501c5a505c527de0df8e6c93d30dcc27549e59da20e224dcc66905f926962bb851e93430e6c1c3499983ea25924cbc32305e1263e18f82f093030d2c17f42f986960be24bac1f71cdd1a9e35986a68027004c17e4973867a0e541794965838e39b24aac30b12a30e5417849338a3a129c0854931861a0bf2497c8090b0124b618a82fc92570c5c53a49298a6a13ea370c6e1090d249e17e882f905e0e1a492c07f00d2178475c49238b6624863188e6c920309640dd48fd9cda014c1c348f9839239b247bc34d1cfd23c60df850a91c70c3c17e48e1824603ca46fc6850c0523661c38ea71cd91afe1cc86be919f08240de487585e635d2404c5c10df51bae12286a68dc714d41cd84fa8dc31a141c346d99d120cda363c33706160cf417746c58b4e39dc17e46bf870e3ab417346b788060e2a356c34d05fd1aae35e86908d4f147c1c5857707ea159234dc0dd1d9519ee1ee88748cab1654404459f8b3e259229ec5970a7914ee2cb853a8aff164c2bf45818b26160201ec0e1007914e62cb853881e703ac07940f581d603d2021c0e1008500fe070803e89cf1664273408b81be022a043c0df010d021606f80848113037c044456b8b2a15aa2b7c5950add15b62ca856c89c7166427146458caa1912323c69b0cf517ee34d85fa8003191c00046338c8e18ca2f1c6470bc5177632385dc8b93191c2e446278d7e189a30ec6bf0c391a3636c868c8c7b1b6431e46418dd6190234ec6b70d8d17ce35b85f28bb71adc2ed46978dc61ab22e3c6e30b8d1a5637086c48d271b8435544878d4e121a232c69d08c91a4634b84648ca31a54232464f8d2611922dbc69108c90af632882bc8b37193c15e40018b6e0002066c0db019901060708040835f03bc0d7410b81da042a084c0ed0211033e06d80ce8653166c19448658b3e3b622cec59d10c921ce074887290bb03a442e46db81c21b6a45fc5991dd510b6072842c8b4308e4772404781d2011a022c0e9008901260748048816f039405b40b581ca02d206ac0e301a913b62d084ec89d7168427544e98b4213a204bc0e7012d024607380908127039c04945758b3a15d22a2c59f0a89163e2cd858e8a87167c2a145418b3e150229fc59f0a7d034e07180d281af038c06b458d8b3616322c5c59b0b1516262cd85888ae716742b945718b3a15c2025c0e900951f3607387cc8d3304ac326c2bd0c9a185636c86148ca70af423286990ca5192632482bc91630af432a86528d6b03b47524677876219da1aec4871ce61ad21abc35d08d60d5a44ac16906a216aa3e5c41107211bd625f833685ab12f416a46218dea18823e2c34b1cfd1b9e1fa833a8cef100475845578aae1b9c33b47c19d120cea23ac4bd0af211d23ddc03b00691ec673e82fa8f5f0ee417f46e58a6a1472367c2ff0a3a199c359c6b70d9d03de07580f68d5300c401987b08cc71f140168894836303bc0d8455d8dc6198c17d447f9ce2196223dc4c1080e0cea23ac55711f21b92236cebf0c650b6e104807a85b3182408542d58af21342167c6e30d65077e3548486817723742a688e2802311fc23680111d6a0d62008c97305b20b6c23f80491dc6166c2ce80110abe055423a85a102a60d142ae899701760b1c270826108f6077c07f833f14062864247849b02660cac17742c78f761f2c01987ae83bf0b541678e9d03be28bc4fb8a1114620d3c0e387c0817725cc2cd859d0022157c0aa85a109c215740a9899708fe11d41a2826105b63b8c16780bb00760b1c07f88bf069e22c401688f1004620d245fca0502662552163c5a10b36138416a82cf1d3a077c5178a31069e23dc01688b0802300442d0859b08fe11b4249835509c205444cb8475068a104416345cf81da3b1a163c475059e0b6c05d897313ca28d420382c711c2219c0138924858f0d3450f401188ea11b420882db1dc60b6423f8049058e173c008834f069a27a451d8a23080e126c0be87bf917a1ecc01987be917b00bc018888a8023166c16c82c7133226044d2834b080e263c24d849702fa26842bc8011099623f22e7c46d08fe0d6423a841105b63b8c16780bb05b201242ce859b0b9e27a44ba89991476101c498886712661f3c45d854d004200b448a88e1029e23ca2e7c47508da10442e78a34916316842cd88bf117a132444345cf8b9e)) (q (ReplayFast.packedGroup 6 0x11247a14f5f880a0e2a1bfc017003a0dfc4394b39967203045e64279837209e40de4f0b897e3c2a7aec19106da13922f2c22f07c602242f280409eab0f9c1e64f2d805a0a6c0674ead84660654087814a88b708bc29c42a388b60352038c071037a3b4c15180d707863ab2038c2a900e2035c756c44f0725258e20283888ee7119c23983588ecf3ab417246af8cba1aba3a2c5c500191c361d983868e17177432f4379886e02e20d3c3790e16069c0bb817312c61bfc3b3816103ca1c34389c9e904761d12386c0ef15fa1c2c0d38b8b02f21c4c0b98045151e00ec4a3870c8ecf0de407f89628e8b005c42e8f2c894b15c42ba84670856163c2b243798e16069c0bb817312c61bfc098810f06f207920d3c70b01de125424d81a71eba0d3c1a68db8834f3d7c385849512c6069c0ab815f09360d5c27487730e16258c0778dcd1baa2e2c3ab87510e06011442e81330ece12943a247518562116c06b4707885615ca0d3c155034d14de1878536834f258c38581a7026216a20d3c70b12c6054c0d380ff025e04cc02241a782a63d7c3858963034e1c1c09780fe8e0f125427441a782a61c2c4b186ff0e0e0a840d381e504f2040a0d3c12f034d1c1e38589630dfe0de424d8113025e12540f2835705463d84381c7070e6e3d5438147078ea21c1c019870c8ea300b47aa87509ec303bc5c54f5f891e1c2a7aecb8d06962e1a3c3c54d0aa61e0a3abc7871eba1d5c26687729ebb132426387509eb711342ad858a8f0f1dd43c384cb0eb13d663ba8743005e1c521f8c3f107da0bc21bbc44906ed3d5e22a8f0c9eab00c401787309e2f3c5c2b54f5388020e227a8c03900353d3e081823901fd27a609e8100927b0f941e9476b807600323a5c1330e090de61bc80ef0e161254389cdd5069e2e2a385c0ef01da35a2384c42f05b91c1607f827f02010de607780ed06f212546b4437992c6058416580ef0e0a27a4275874b06f20e043b5870d004a2bf2382c9630e0a05840ab82791d451c164b1816104c60b2c15f815502fa24f42a38f29008a03ac0778b8b15fa2a3c01d87090e0a1c4c385828d0316094c7a6c15d0c3a190a49ec2cb057e05f40aa816501de121449e83370ce20b3c6ea8ddb05aa12646ec493d867a0b2c0778b8b15fa0cfc6d682ef10ba03bc4b1816101da35a47948a8f1bb60afc49e803b15f924f6242870d006a1c2c7a68eb70e2a19c449e4f4d88ae16327a5c45709bd27e60168714801f01fc007401587e600524ebc4b90299271e18682e493871cbc04c876493830e3c78783928c9b03ac07680050456193409249af870226ae0d2804886ef0f9c1bb49a7890a25a61a7833a92c703ac0778d208e831d042a6874292bf08cc3f64071855201c422a80d492bb113c06b494789360d5a2e6c485069e0cec2e68036927f058c0ab493d8aa60cea0e7c635039d1fb60cd827b03c91c5e1ce82e48e03177434346ff81de1bfc07689f90fda257c4a380e501d225a44d789890e2e275a37fc7011e7603ac07686ff12ba25f449e893e8dff0b4c07180e5059a0b5c16280eb0dfe257c4d589cf1306258c06080a90e391c0623780e901c6039424080e701da26b44c289d312ce02a4380871d007603040178945138e1c8c00c807506020d5249fc9c3127e257e07480e71e9925764b38f3b12bd24f607480e501da00ec38087191e76269c05489c08e33274c05489ac8e2f02a401d87008dff03a40738717135225044bf896100fe00ec37f471781ca039c38c895b127625ec054807f0e2d1c6607180e501821c7438c8939015224f238cc0e301ce030438c8f4b00fe257279dc0e301ce3cea7a6c133002d3d2e07480e3018200ec381480b90160b9a4f9c261081d202e75683888fdb03bc07589f28f2703a407180e710161e4c01787ec9e9312142d34f4780d60bfc2f1866a8a2b39c473b82fd0a2a042a1f4c3e90a853c961f2838d07a1167e1e4838e848309042cf452d88a60aac296858a9df304842568f25021512be2578edc890710a421783908023004477c437780220dda16ec0110905079600882dc83c7079416481e29e8b145c2684ee19e7a2332477c09b10b523b647688ef0a9623aa347c2e50d1e03d2489c115020122de223829f1dc12206223829f0ca5195e32b82e68fc3207402f87e090c7218c45b8099122521fe4088881013a21fa7a1c38d0819195e075865685b303b416c460f81da0ee40fb860e9e8321dc46a80610fe53cfe0f88e6c87970f2c1094f3d923e02644384f3b841201ca79cc40307113cde2de865086bb0d7416a4f3586160b9244cc39705c9146644c85189e672114798ce931cd917be06080a70bde01aa797c8a71122018c3f4404d8a220132796c133003914662bc85189e57046c0844f29826603fa793c1cb01e93c962dc86b09e4707a40df81b89d8f04547634f1981d63c62790c5350a313c7e06080369e3b19a417d4f1b82d2042235fc33f0d7d3c6632b82e49e2f3ba43274f1588020e2a44cc6b310892006400806111313c4e2ff8e710215281673d810a8abb0cdc2ae86708af70c3429b456f9dda0bea29bc2fb140a1982273c19106da09dc21280dd0dde1b042b6856f09c6139c29b857b0579137e26f858e9e2308dc2a142bb81c21a4432885bf0bce010415d808a808f012402381a100393c3e21384109e1b) (ReplayFast.packedGroup 6 0x38c072816f051e0a34149888b112e02f42fbc46f058a13742f3c52b0b1d136624082d709ae13aa0b7c0530132074407480e30f6600f406c80e5059a120423b82d702de060c0c8888b119213ac25b84c309b2135c45988bb017a15941b584450ae6160415d8808873f15ac466416f80a60264071816f111e02ec07487b301b2074413485f90bce0af42ea86370bee22c434586f10dfe0b3423b86510aea13c428288c1084202ca0b7c0d900a602640e882690bf2179c05d804f02de022a059c0510166280c1cf465180a6026401e80e30576195446644b789020b5c25b8edc8c6f001c1b584b581160eee054804283a3038c2cc859711923df4465416f81c6014c04c80e90f6602ec24082d7000e22cc0b78599095e23220b7c05301c6026405d80e90f66013c13480d901ca0af42fb80b310c6120423b834480a702ec16980e901c6036407282cd08ee0b5c40f87a705220eec438857509e205bc28084ff107e21a4132822700a60f7449b824710563df443681910bf2179c31b808b03a2000c00380f113ae217a123c005031a3d8c045416f88ee0b3407283bb10e215d4071881f052202ec24082d710de12d476e886d0ca205bc1338265048e20b441f868d1056128c50581db02c51a3616682d71de105be07280e90f4e06441f1822f0b2e13c4071881f08de036416288b10c921b7c310845b0a1e163c0b7802d005e20dc7a5886682df130c072816f09ba20da328c0e5077621c423b82cd0ad315942b944b588ee0b342b9856507f711bc162848b1edd0eee1dd85670ac50eee01e8a3284931584519404d81d2039c00c403d88de038c07282c501ce151c01e858b009a148c290807704920fec05d84b5013221ac1dd884a896b038c0738077112e230c1ffc06313950fee07180e700ee22a448c8907077701944e542498a8e11bc162858b0a1e163423b82cd0ae6038c06c80e707f610141ff824907aa154c2ca8569013612d479788a707b2194434683ba8ad3038c073807701ca205c42382b980be272a124c0e301ca0ae2026c03d08ee0b342a3857301c60394124804d0573027c04e8551104901362a3846f058a162c287858d01d203942df82b9009a12d404d87a106da0d9442b84d5109d01361ea83e3045e11dc16685470ae6154c2ca83ff07f603a406c80e509020b5c02685c1093e1b7476e85390ad2194c2a5809b0f42064442b454b81d2038c3d6819111550ae62a383d508de0b142c684c30b16143c2a582b88b7f038c07288ad013621622a9c0e301ca23ba2a5c0e901ca12d404d829b0f4220c41b684d710ad12d607480e30f5a0db41b288ab09aa228a1eac0e301ca039c3ed809b0fd10ae615b82b907fe0fec07180d901ca120416b83e3009a170424f86c11dba138c455809b10ad09262a3846f058a00f42c684c308ee0b342b980e901c6036424082d701ce0f5476e8553049222a43e3891f100e247448d859504ee08bc1f1819106da12d411485ed1162031c061824d8db602a4043424981d2038c06c8249049a02ec04c88cb119a1ecc2a588c88aa703a406c80e501ce2154438886f0f4e1f8c4368249049a152e2ca822f03220db445884b58d86138a1eac54708de0b1401e848b0b150aee04c8425119902ee07180e501ce1fbc04c87e2809b165c11783e31e6e14ea01ec477059a151c2b980e901c60364072848105ae039c05e85930aa6152c45487c7123e21544038447084a3b840268189032206340c180bb1236235c4768ecb1dba12d425b84d9123a244448a83e3000e0dac0178691057616fc054803c809b039442a8477059a151c2b9891f084a09dc07188a9088e0a7c073880701d21f1c2c980d909020b5c1ea82bd11621bf4766850f1efe246c76e804d123a12cc488836b07c2194a026c0e510aa11dc16685470ae6247c212854901c622a422380e7100e03a43e385930dfe036428883e3123217041b583651222013448a830114393dfe06c88b10d86039c40380e90f8e11f4169836d1eba194c24f83e30a8624721eac0e31152111c14f80e7100e03a43e3859308fa0b4c06c822b044208bc11388d7120e247447f8f7d12360db47bf85431eda143c29389171d9a24641ea88089eff127c25c84e512221b041f085c09efb120416b84b51db93b8623b82cd0a8e15cc07180e5017a154c2a5846f09020b5c26184eb1236131c1ac89148b3701042df859a8aa7038c07285530a9a3b822a5c0e301ca152c477c8ef115d3dee118821893430ec44d04557897e093c203847b0af2155a36ccf6b0cd60bea17cc34b05e20bcc185833d0db20be25e0c2af09ba05f424c858e96732ce45e045af8b5e0e227bccca101822dc27bbc25703753dd62f880a280270c340094f7384763dc61f780969edf12242c74f6d847a140c2a24f6b81da00027b2c4bf1ec91b367af84050d993da634b85fe9ecf016c04e81ae9ecb0d3c746495f83b61432487c2a10206257c080490b86962604744847a85c70b8c19682fa918f0e641c448c58bb618021e5c2d301c60b140738073079601d2406c0e301ce242c462805f1019203e07180e7121e231c02f880e8fd7038c07387eb00c622e2365c0e301ce1b2a7b1c5e70bf1234613b856a8ff711f4237849909360f4a2d8c5b103611f0e07480e711a21fec00287c29ec30c5c186894a84b309642af4f43884e))) (q (q (ReplayFast.packedGroup 6 0x14c3d680af06da0dac45584af113d02be02883d5015e16fc1f1822f0186038c0728053102e107407487ad007a036424082d7016202f421e85c108ca1bec11485ed018a13ac2618581056e18dc05d889f000a12dc43c40c581c603a402987ad00a20f540728817015e16fc1f180c3083a036405880bd087a22ac2e082cd08ee15a407180e5017a139c2a940b180a20f5405785bf07c608bc06180e301ca014c40b841d007a11bc06c82cd08ee0b1405985c10dba1bbc062858f0a1e02c429c40c589020b5c04380e300a6130c061805107aa02bc2df83e301ca205c20e80d90166170436088ab0a96138a05dc5ed045212d2059c3fd00a102be06180e300a6014407280bb016602bc21d843d114e058c05e40c381c6014c072848105ae16642c988ab017a0fec76e40b381c6014c072881700a20f5423e82d307ba0f641f088a5114e227c0b180bd0166152c06180c50a8615147b6852709fe2234448855304e2013c11382990d350316059854b01c622ac05d80e90f5a0b5c162849f097221e4002822b008617442ea86150d8204ac2728105098613240be88848187038c07487ad01ca205c240847700460d1c45040b389020b5c05940bb81c603a43d6848105ae0db41b588ab113e02ce2598edc815f014407180e500a6205c20e80e90f5a0f5406c848105ae170432784650dde17d434482290bda02bc4558edd1efa12cc43c889f031a08ac31b40af80a2038c0728053102e107407487ad07aa00f41668477032202bc058c4f10aea19542a940af81c603a43d680e5102e1bfc166847711a222bc2ba84ff0a022294446822704de18dc059405380a611dc166856900a600f4124405381d20394028809b0f42014c42b84d9106200b44ca405380a60394028809b07aa00f423e846f05a6038c16280e7017602bc05885bf0a46058c423807700be27342c285f88163130c07480e501361e84418802d06da06442cc843f07aa1bfc06c83e3016217042db86290d8216ec0b884e51e5a128c02f8a048163039423e82cd090211dc20d841707ee216c42885750912124c4c9899109420e94192884c815f014404d80e5017620c407487a1087e0f5423782cd08ee0b142c7858d015e143c2df83e30162106c42d857509e2116c294852b0daa214c42385bb00ca3cb205dc46f05ae2f02058c05107aa0f8c11780e901ca026c3d0836d0b3210fc06c82cd08ee170436e853909e215d42b140af81ca026c1ea80e301ce148c0b1884700ee0ae2029c0e500a2026c071829f05360a5c05e88310bee211a028c05309020b5c028891b011713ac043c4891db901460738053100e014448e83e3045e022c072885501d21f1c07188a905a6036416b819106da02c4043826f04e602ac05788ff11ba17ac001800511ae03e42d0848f029902c6073880701d21f1c07188a901ca0a7c06380c305360a5c05e85e511d6241c1fd8003000a3ab446b408781760db40c88653057a02b405885d50b861b6c06080868177064406580c9018a0af42ea85c304990146045805301ce201c072885501d21f1c07188a9007a11f416980d9059a11dc09680510456088411388d7120e23fc7be8523123602f41b68447017615d42a082411e7a143c488842507c222da05dc0e7100e039442a80e31152036427885030a02245c79e842107ba3c5a045c05301c6039424082d70b32164c48d80bd09a613aa028c05302de04b404580e7100e039442a80e90f8e038c454803d01b20b3423b82bd0c96170c774805111ae001433d8917017615d479e84250ca90146029816f025a022c07487c7007a3df4028836d123505be07188a901ca0a7c14b80bd0a46241a096c0e500a6215407188a9059a11dc137827711fe15f479e405181ce201c072885501d21f1c07188a908fa036415e864b0b863ba40968911048202ec48b842107ba014432980c5010d04b62e185d507c218da05dc4f109fe3cf4212856a811703a43e3818d0322235c7be891a80a700f407480e301b2039405d8053013209a43d9808b08ba118c23083dd07b20f841f188c1118622cc465812d02c602f40b781d1116206340c8887d096e23220e8c47d01c608ac113887d111e140c120416f88fa0b4c07186fd0de215fc287854109e213fc1cf416388fa11bc16982c50a4217e2096c0e301ca0a3414988970a4602f2045c0e300a6026407487b304d202ec01e82d301b20394166816f10fa00140c6822b03a202f414788c90b320db4123828d112e148c46584a3011617ac021804f0ba2223c2de86150a7a04b42788ef4811708ac0c6800501c6039416682d7004202a443f808b02c617a407886130259091e115818d000a0af412385d507750a3e07480e30f66036424082d709d6135426c88bb11160d9445e828f126a166a0e8c0bb045603a407180990f660634002826901b2120416b85930526091c45882bd01521bf42ea804308be0db42c088c9098613aa0b7c0e300a6026407487b3017600f406c80e5059a11dc0e8816f056a08841178227112e232c4478f7d11920db429180bd0ac2143c29388c3088215fc37d85c1057615f628085748ac3038c07280990a4602f407487b306da09a423e82d301b2209c2a186c7057623342b0849f09e228f42b586ed0dde1af42e0857d1eb9148e23e846f05a60b1429185f99ede150a0b7c0530132) (ReplayFast.packedGroup 6 0xdb61bc87268457069c07580ef01da0014115818d024a09b413386110eb61d842eb81b306cb07e43ae4043832e1c440cc877f06da06540c9846908ce1d343a382d1059605fc07580b90e4e0084139815b0c3e17540218003000a025c38d435388ce0b2c05c403f86ca05fc07580ed00620a74266816d0c52189c2ea86470df200fc1a9858300420ec43a6815f16dd201e07580ed02e605d45b3834f1a2d1b360d38261048a03ac0768807017e01c424a8d110dfa346c3668491092634641d885e8900f03ac076849516ce1fbe4d787028fd30e0402447e384b609842c547db82be03fa3ddc90f03751ec618a87b086ef0ddc1784339867e0ce21bbc2f306ee0e423b5c44b05b91c2617882ef07ca1c22171c30d05c51bc607686f08b6305a43dd424981da092215ec0ed1129031607080c4831b063415e42bb8b260aea15bc2d1056d06b608181ad01fd0d1e0ba81e4862f0c5c091876a813f07c41d980ef1d720d1c04f85b08c9f03bc32747cf8282040203bc07d00ed1f1e333866b1d2616e476144d987621362198c3b301de39fc1988346813f178404f806a89b313641c3867f0d0e39c4319868b1dc51f060f889f68d1706fc0d5868a89b30ec426c8e988f670ec41c347ad897e2efa3d0c403068d1d9e2dd80ce896f3dac25b4725869619da2aac5790aa91c4e25f84c11a111c2e07680eb1a291bf607680eb19291bee201833a8def0e7449441ad837e04540d646f383e60432378ce7b02191bbe19f8af08dbf103401e459b8dbe166a376c4c11a991b7e07785b28dbb030405346d5898212fc73146c78806279423145b181de16c22b4c1bf0ad2142a361c3970d4917061cb87670b811b0626084bf192514e629c80f48d5707cc724447f88fe15f234dc0c11d7217840354691880e0ce2347c0c10d1b15e43a1468b9226042a304c0ef0c1207c41cf8ec70215141e2868507047a0fa2344c0ed0b691a0e0df850c8cf7072469e466d8c561a544944249873209222fac0eb023617d232ac11b0af9194622c83588c9f07c4491464d82d200da28ac5151c8916c60f885b0863319b418c464583920e7a290c33f0a4118de1ce8ea08bf312fc0ef400f862e003a2fbc1230af917d673d8f1a8bdb12fc243435d897a0d722f5c2870abd17a607680eb1a1d17960f8810c8ba707d402945d187360e222e1c34d0f821ab22d5c3ad0d590956198838a81bf0d342d540cb81ba037c02a40898196174c04440b3816609522e0c3971e7116fe33c8f0a8a43148475045bd81520e74392457f818215fa2dbc54b0236181c2fe857c8b5f16142b240bd81d6072c05e45a5802e217400e45a187320e5c623459d872e271a20ac4151d3e152a2cdc631035d16460e48f3e8b033c4c2be457f877201aa2bec1c501e915be08c856b9e2603d22b4c5330959158608d80f48a97046c2a54553822a3c022a5c1f1021514f608d8f268a7707141cf4539918a0162294c12305ed149e46f8f268a471814793443d876610f227fc33d09fd091e123801a8a431c2c1734519811e005a28ac4bd1c7d140e18a8123001d14061d982fe89ff0c2c176443b876610ea124c5a5049113ae1d982fc811f023c04983f30035139e2258f0e8777036c1dd44e583c6079c13084df846206f226ccea7070d13562c886e489a70ee45ba44b988ce11a41d544b78cbe0b9225acb5f06962d62259c2350125109e1c78427072511962328b45038a2e3a213c427075512be32f82e688ff3cc43004465838e072c59d446388060ce2230c2090371117e0cb817c88bb03ac2da445b848a06ea220c30f05c910fe0cc817c887b000434386b688770fd47584425861a0b947768ea4884315bc172441d84c206ea126c30d0499105e20185ac882b071c79f44138cd2197417143ff88fe0b921fdc25703c90fde19785ae87c313045de43dd8802130435243d982360c3434743d58d0e258a1ddc59311010be625f82f8873f03bc7994371897a1462062c59901890d1e0778682857b038432642bb81b622da15cc0ef00010ade0998712845303ac2d9414986de08a2064c4c30191032e1f180ca828f05241688146855f112479242a5855e137a095c2a502550ac61f68f6c85470ac415142b5854a3d6a149c4370b390a3e18682778a2a12b2126c3971d4a0ec44174249862e0b92123c23f012509061ba804884530dc417741d1882a119c209417187720bf20b7c3df094214ea0b1c23b03c104b606f82270c9504ae2ad844d0b19032e117853a8193041407180e505ae0b140b4817d102503161b686ab117d030e74f810a817b3a842ec85a281770eb403a40b38c8a1bc2058c34d1d1902be07480e311761f3c01688f281170f141c940538af2147a028c1db075100f64f1847d05a603a407180d901ca0b3423b80e7007a0144029809f013a1f5c3cc808b104216640c8836d016602bc26180b1017a159414985730b02209437b86f90de6106c1358ee90d7a16dc2b584e507c613c424f8545104502c60288053013e027405780e501c6022c41080e501d2038c3cc86ff08fa0b4c2448493092a124426e84db0a86204c40d8823006226744c68993130a128425185150b4d02be07180e500a2014c04f809d01ce1f5c23782c5015e163c294852b00ee20741ff8814815f00f42b28a328117120416b808a80a703a4071848105ae)) (q (ReplayFast.packedGroup 6 0x1c0c24a8b668253069c0dd80eb01da12142af8a350856141424a8493081a0e3c5b385e9075a170a092c0b5034e06ec092877306ae10342f3855f146a1414183838e824b069c07580ed0e062dcc5b387570416163a05ac0eb016903860d3808712ba06f402586ff01d606ec118815704fe07940ce819f01c202d6225844d09c202d2070c1d10822270406684730a5a13841838354819b03ac208858d0ee602d6381875716e5021e0d381bd05520afc02581a701d603b421681bd040608145b386fd15ba317c060806f819a1c72025c1a7037a01bc154804a80df069c0dd81d303ae1bfc0f2815f02ad012e0d381bd02ae0b0c0d380ed0556080c025806f082211ac22580490e0601745c08ecb0ead01be0dd81db1469012e233847300963ad402ec08709c1012e07684730ee60124765870300871d5c5c04041825e1f6a01fc1a70082012c070804b02520104021803f034e1bfc12d814f03ca074c07d8131047e1c6c01f86ff034e096c0f280410086053c0e980fb027a1d6c3a680ed008a1c4405a87270042013c55d404b8082010c01f81a70dfe0a9c0ae81e503a608cc02581250ec1012e01f8043054e1bfc0d3804102ba079411b87810b2e07fc037873b03a608d438d875b00ba03bc1328291025a012c320825082bb075c0adc1550375049e0da81a681c3095c0eb81b480971cec06d8043054e010402e803f034e1bfc0f2821d03a608dc119875b0f02012c3c180e1024b053c07e40e18e761d8404c836c80df0a9c068404b81d603bc13884f5039e192a020c04101d62dc2020c06f0086059401f81a70dfe03ac3858179009607f4104820b03ca095c3b080410506158c2c487850f0e033e6af8c690b9a03046544041834e00fc03786ff0e16012c0fe81e50086043c3a3820b041205e402e875b044a03440d382570ec2098c07580ef0e76036c14880cf0c96190402082530e4e151c14485890f0e1e12067c9d101822712025c70b00de0174021803f034e1bfc07580ef0eba038439d80db052e04a412b814f03ca1d3410e80cf0c7e18ec2eb86130c3a18d4025875b04da19240ad81cd13a202a40c6404b843a0a5c07580ed047608f411c871b0f021d1c02f8597024a049c115800309461c44025877e81c3069c0de81a700de1d740218179007e1bfc07582571da63d5c786875103ca123c3bb846b08b21e1403c84ed0ee2145c121877f0a62131c6ae40cd81522f72037c043034e096c036c2a70379017602e871103121d340a8804280bb010c066877f031605443a640438eaa010c0c281830efe033438840438eaa01bc01f81a70dfe03ac07680430e22017439d802d02d6189430a863d00da095c12d81e5043a033c3ae8233046a1d1c38d80050249033e10e81a701de03b40fc81fb00ca017c28787770e36090c3c085130f0a114c3f1406d8eaa03b403780430e22017439d802d02d6188c320862101c200fc37f80ef0ec2010439380b906f21e0c2ca826b0c92087403681e481730a140ab406d82521d843aa806f00861c4402e873b005a069c01f809501da0aac101878516aa2e0c04c80b90f0d01763aa806f00861c44070803f019e03b43a8878500ba05b426184c9099a1dfc3b883730ca101763a887850b261d840d386ff01de189431186210c7a190402e81290552034406b81e500da083423482630e361924129822f044e1e1c3c088270eb504a60de81a680bb069c07780ed05820874068805d03fe0d92067c06f007e069c37f80ef01da095c12d8ed303ca035c02e821d03fe11643ae877103f200c431f862702d501be14e829b0f0a1d4439d404380861d54076806f02d9033601f87e8808700fc0218754812b069c37f82610aca055c2b181bb037a0a1c11882ab03c901be3aa803f0c421aec12080490ee20d7c1c0877f0996138a021c06f0fd21dfa020c09904d2094201fc0ed02fe0b2c0218755007e1c440ce8095019a1cec3a88785053a0102066c75501da0a6c020c04102d902e61498726812b00fc38881a50efe010c3aa806f8986132426587850ee20dd422b835880831d3407586230c360104393827302b901063a680eb017210dc3c1827502b900fe0218755059605fc07680410e8e066c0d1874d0efe00fc39d802d053605ac31485d50db600840128727086a1db2020c2c300de0344168806f012a010c3aa817f01d603b439d802d053605ac31486250baa18540668b67008204a4092836b093e08b424c876910ca1e0204ac005012a1c6a066c1150fb501be08a80430eaa0b2c0bf81a701d603b404780cd16ce057c3a6803f0e76261c03740cd80861d54016803f0e75023e104811280df160c037403f80861d5416181a700e21d4406b87850872116422a83530ee21ddc01f872680df017407080ed005a0a6c0b5822b0c52188438d85fb0c92033c10f84430eba01bc3bb40438586069c0ba8199032e06540c9877f0e9a166402180d70e7603343c2858f0b1a09843b0829104ce06f4106808e819b0b0c0218193032e1c440ca874703321dfc2cc80d70e761d340d3829f02aa1d84133808f00ba03340dd45bb9a32346c2bc8d16819b0b2c0bf80cd031b02d4393408f8e221d1c0c6871b05a2023a04ac003001202543b440cd888e0a7c07081a701d600840ad86190c3616ec32580cd043e02643ae81b30ec1160e13a82730f06) (q (ReplayFast.packedGroup 6 0x3e407e803f07260e440de83e5040a14bc29683d309260c1c246806d09d21d5a07ec203022501be0d3806f04ae02e60eb828b02b602e2037c04b034e1bfc02081e504b605dc0ab406d9b46101c65a404b802203b46d080ed080e32ca01fc03f1b22101c657403f8802100c65c401181da03f40378d9d024a012c0d3801100da098401f8f0f12bd04960d3801100da098405a803e81fb012c0d3801104b6095c37f804103ca074c0fe81b880df01bc0768af080df00fc0d3801104c201b403780ed01fa3c3c43a40fd834e004412b803f085a03b4130806d19663c3c2de8bf881df02a45fc40e182a603ea05ac42b082101be2148410809701b40d3801104c2096c01f80eb01da01bc37e8b6701ae03840e880b50256345c0778125019e317c06087370096133421f873081df1d0c3ba8f590066117c3ac40b5834e00fc008806d01c2096c06b806f01d603b45b386fd04ae091437f8491056a03bc07e817503ca07fc05a40fd8d9a1382077c0ed01d6346462f80c10e8603bc0f48219046e03f2077c1a703721ccc28b85130e721cfc11e848907d103860d3801100da01bc130824501c200fa067c3c9019d03861a480eb01da2d9c37e84851e1e0744208838f08e60cec1aa8675078e17cc36e8c5e80df01b40d3801104b6035c0378011007e1254095406f8022055403740cd83fa02d609481b880df125405a849b00dd02d603681a70022098412d8257007e1bfc1048073011e08fc066406f816a01bc036849907a503360f281a30342033205ac06d034e0044130803f010f11c4208406f80da069c0088261048a03ac16d849900de0d241ac837306ea126c05a80ef010e2dd46338ca71d7603043a184c90e7902d607587390efa1d4c3bc870f099200b45b9408781d603bc05a8b49010e31a205ac0eb0772326c6a0868f16d901be0d3849905b603ac24d806e80db069c008825b04ae00fc37f80eb08961134227844901c202d40dc806d0936125416d849903fa07940b9806f80de03bc3ab89af0e062db42698b4881df31946ae83b91a7501b6008803f08961134227844901c211ac0d3826104b6095c12286ff0dfa03bc09781e502ea01b2097c011007e112c226844f01c2069c37e80b5037207a412280eb01da07fc100823718be34645b380fd8bde03043a185110e7d03be07580ed01de2d9c4d58702816b069c01f80110366112c226844f01c203ac07680b5047203f40898d1481fb055400840b5802200fc225844d089e112407081a704c2096c12b82450dfe079405a80fd02ea05cc03686fc81fb03ac076811301de06943818b6681df03ac07684e10eae345a05ac44f032a06840d180b481c3069c12d82570dfe03b407081d303ca057c020804381fe06540d081a30e06138402140e1834e096c12b86ff01da06e40a980fd046607940ca81a103461c0c2708757025e2e02037c0eb0e721dbc3be8753099a00cc5b9406d81d603b45b38d17034e05940be8199032e01b462f804b00de1dd409280cf841a01ea037c0eb01da345c1a8802f1a1e1c5424b812480971d0c025873680db030475d87430097131c39e4011807e069c37f804b01c204f4067801100da05d40bd806f01de07940de86fd041a05fc0dd844d08d203b40758d19034e0a0414181d9030a05e45ee854115ba270c28880a90e5505fe01f804b01c204f406780ed01d60044036806f0a8e2d9c242817f1a2227041d683c70b8617a20bfc54707060742077c1a700960384067806d00de07fc0de406f827a03ac0768b6718be03bc0374179889a11243bd877d0a9a1d7a037c17b02ea069c37f80eb01da1bf40dd81bd15ba08c40f2828100dd05ae0de8f7b037501b6067804b027a03ac076806d02d6317a077c0c1192901b6025813d01d603b40678d17034e03bc036817c81df069c008804b027a03ac07680cf16ce05940de8807041a269c68c80c78ce20b3c16a4011807e012c070813d01d603b40678b6702ca069c68d8179037a08340dd82a7046206fc37e8add0022345c0be834f134e065c0ca86710cde3adc2ec8035007629fc00b807d17ba02a402a401181d603b468d86ff00222b7437e80ef098605d40f2826305020a0c2af8bdd089a0a9426b80a90e3a1c7c39087290e46031c0c5836304a6138c35e864282f3033c025813d01d603b462f8179034e1bfc0ba817b037a06ec118821903ca1614141825882f3012c09e80eb01da033c0b5cb6702ca345c0c186fc819f069c025817702e61bfc067810f83ca07f40de40cf834e06f4164804b02f205dc01f81a70dfe0824105810f065205fc00881a705060a04131804b01c204f40b280eb04b2033c0c28b39031205ac396418981d603bc0c4872f0e921d3c3b28099030e0a447a68250831303ac2a6872102ba02a456480a901822ac20c2c7410e69033e07580cf16ed060e06085cc82ff06ec0d3416d81d6318c6ab8f790d1905ae3c487630132057665385791945049e0d381d303fa049a09ec1a702b6069c09e81bc829f053c6b88d7907362fc20a7c14f1db22fd20a7c39d0732363a09ec1a703a6075c37f82a703ca0044096c19501fd04a60ff823b00e5049607580ed0b750386025803f089e3c32043c5790eb227e43a1404b807e012c0d386ff01d603b40de808712ba03840ab81bb046209fc0f2819d033e02d4092812909b6) (ReplayFast.packedGroup 6 0x8607480e301ca008c163802d11b60084419402d805a00c445a43479d520682194ce7703250c9616a838a854b3aac2f881a6836307147504179854a120423e81b106521b2c1a38325009a05e405d436d82fe24821b5c46f08ee10421a3c1a905a6038c16280e7091e122c1a34365838a11fa1a3c21300e506c60d8830b0177038c07380010cd602ec17e41b1865206a416980e901c60b14073807500e600641d683c9042606c4000866b05fa123c1a341b181c6039c039807503d20eb41a681b1048a00f41fa8f4305da0cf41b141b1875a11b40d84363869a1ab4744833486bf120423b834505dd0a161428f2686bb046417b4353897e0d2c2ae434792760c544c94329854a0bd419480e301ce01cc2978074819327f4510846f01d2039424082d7058a26341ad817d02d203243ce802f10690ca623e846f01c6039c1e68074854b0a9450e431d863a0bc2183c40305b70e2416ac0010d0d0b460f48072856b03a4072803b01521e7a152c49b03520f2a137c33f04e9009607180e70549008e07480e304de008c01280270f5600cc3db402581d2038c072879d00661e62011c0e301ca00940178023102109be15a802304dd0ad607480e50f72009c3d2429d88de12041aa80e305121e4c484805f117105e614e817914250ac640187ff0a222012152c20d00e50a8e29a8ef8800b11f416980e901ca120416b80e702960cac4a587a30fba0014414429d82f2285418a894885371b9414bc6b303410a261a6828914410a4e162816a8523018c03287e684df038c0728835005a206a0c8c2fb000219aa042c2ef06161b62027c2d3058a086423784c30b1e12041ac80e901c60394073834f11ca23d43fb87bd106a221c47d88e7009e09bc2cc819105320212145c0e30fd6224a057c0e901c61efc057428986960d3c4c64287869a0bea142c17f0c050a06237847702a61b7a13ac39d02f509ce25e822680230044502427180221ec2134c0110f89099600883dc84c700442fc425380221b0a128c0110d35090e00885ec81630044058423f80223a0206fc01101bd08e60088416845f004421e422d80221b12009c011002508ae00883f6844f00442da4225802223da110c0111ec9087600886a484130044746420180221b820ffc01106b907f6008837083f700442d641f9802211d20efc0111d2d07460088924839f00442d341cd8022168a0d3c0111d1d06960088eb8834700440ef41a1802221120cfc0110d3d067600886a283330044243419380221a82000c011000106360088e7e83170c3c0c14189824604844f84185892e05aa0c1c011140505fe00885b282f7004475741799ec2253c1878a1a82db0fd4122803c82b710bc1d4413d87e2150a070c13901c2007a098c30d1ddd04be19f8e86825b049c049412b8ae215d420484310721049e1f583ef071d021606d805f04423d8c0424125855201e4069410f8b1a12442c540fd81fa38742038cdc81fb100c2008ce881f3100c05140ed82be04e407f40eb83b61eea070c19d01fd034618686d8819b048418a860e812b13cc7388e77076207cc4998ea480df2d6c2038bb080db05ec1a340438086012e20184071bf1010e66d8401199d004602181a7083a01b402581a7008600441fa82610ac602541c88ee5147501b602181a704c201bc036801107ea159437f81bd055607940af812d02ad025607580ed0dfa100c688406f834e010c13084df0839012e03681a70086098437f804b02ee05cc087406d834e010c00883f504c2158c02ec2831eed012e0d3801107ea010c1308565119e0a8c2b180eb012a055c16182cb008206740dd81bd0416125424d8357094a1c0c282839116a6100c5b74043834e034407580110086023c0de825b04ae0fd41c881b900de012c37f8495091e12640368589056203840b981e5019a05b402e40e18086069c0758011011e0fd41c983ad0096126c24a806d01c20d5c06881bd04b612642c4806f0fde1d5a070c0eb16a62ddc4858b6c81a3012c24a80eb008603845a98ca901a2069c008808f07ea0e4c296804b041601bc036815d069e1d0c3ac8775005a11441ac83750e2903860088407034e03ac0088043011e0fd41c9804b041207a41d68c6916ee030403585e10cce1ab424d8d4081ab10cc05b40d18222012a047c08f1952100464e408f880e3b6a037c04b034e01bc101820901a101be0d3804b00de1154047817702e6034403c81a70dfe11840de823b07f5023e0d3804b00de11ac24a894701d60044021806d0ea21d5c07080d1011e068c06a40e18586035624784ec80df035c03780b984b606f2037c20304120352036cd5f080e328a02ec0eb1ac232a46348b7701821ccc39f85130e85010e021804b034e074c093813101c1010e0d386ff008601b412b825b03ca01042b9801107ea03b4218805c80db069c03681d7037501b602180f90ae101761c8803e808701bc021805d034e06f402082031dbe058405c405d802203b401f804300de11ac00883f5034e0e4c0de845108a603f416182a702ae01b402e8eca80db03b43ab84e100d9010e0378011034e1bfc076825704b60794020803f034e00441fa825b0dfe095c0f2804102be03b41c9845108a6115402140fd87260f0c1e0821881f33bec0d3406f8dfe01bc0af816103ca05440d3825b02be00441fa80ed0376))))) (q (q (q (ReplayFast.packedGroup 6 0x13c441889d113613242888a36809f11f416985430136039c030804f05621fcc2518a2c8193026c07180e7021e2004406409f8136038c073809f019102be04d80e301ca039c08f806500c63b543eb8107015d047e162846f0042163c16980050432026c07180e501ce203c3f084c9015e07dc51b410f8136038c073880d00ca018c3f8409f8136038c073829081030204055846f05a60b3423b809f03ce0e943e5409f8042001416982c50372126c10c40818102008423e82d3015612342a18005059a0b1424d8185043215640dc8e9b03cd0086010809f010202ac08f8021013e05e4245847d05a628442a2810f0a5606261308a35083905e6010809f0a5e002208fc09f004211bc23b840d0101027e04f84910136126424b811f13be279c4ee83b304d105561948500823f026c08f81cf034a39dc754815513fe289c15e899082db0d2c23d415581360ecc7af89811471047e51282731441027e010836b07220e4c1ca83ad078a124424c852f037206fc1b8818d034a0d3425a85db12b63a844bd4021800a0b4c16284990422026c23e846f0042124424b83cf023e26144bf898d1322027c4c4402189321244010849702aa0014055817f0c620b4c162821101360e947a1811f130a25ec4c4859113350556055847709020d141794021815600841c882e906bd008601e8499059a02ac24b82d307220e940f081530156122c16980e905ae039c081814505de005c010411f851211bc24083590136039c145829d00ca01843fe410f88de0b140de85310ab6043a08ec07f034a176c02a40d9861a060a055c47709020d0c05540c99112017c3fc40ab8156285a050c09b034a17cc05040ab93c6026c00282d301c6039416280e712e20cfc055897b015220643ef806100be218442487fb019102ae19f809b01c603940608819015226da050c0c1014205b405540c98a5e086205dc4c1080207ea056c39502f502ae0608f75034d026e00289ca8107046c14740578c0a068a029c33f02f5014675085db0349013e4018061121900be002898512fa264c4c4899b082a260a012c00502d2013a003c051005a001416982c50422001c506800505a60b14108802d004a07d424b8a06800f03a40738006804b03a407181f1004a21dc3da802f11a5001e3e187b5000e1fca028c2d301d20b5c0738019029501367388192804b001416980e901c60b1407381a903e208443f988770f6a018400388d506021f0a010c47d0902122c195400984c206f2002c179004a05e40108261007a01441fa8009000a0c2c23780e3090211dc0738075081a3d0c49c893b075a1b2c374894b12920cfc1b1402181c6039c03a83ad001200141858021009a255a028c00506160132010c0e301ce01cc0f4805300a20014185804d00420024002817f0c1a1b44085851d094e12244a7405381c6039c03981e90012001418580570c161acc029804d12b1015e07180e700e607a40108009000a0c2c074810b021a045400f893a80a30024002830b009a254a010c009000a0c2c0bc8f3b009a2512004c00502f23cec07480e501ce00840288009001602bc3c5405182f23cec0108003000a0c2c4b389ad0e32026c04189fd061e07344fd85cb0bb20bbc178833d072a00ac00380568043001423e80e908ee039c01080ad13be02ac08a8009001604644e789a900a2276c1d383990f2101460bc8005061611f423b810100a20bc2056c00502f23cec23780e909020b5c16280e70d96277418a89e112fe12244f3835b02fa0d440b487f7000e1ef2055c02102f2277c07180e700ea01cc1d681e90216183434280ab07ea00f4130840113dd02ae1c589de813703a407280e70f36001c3ec408382f23cec16982d7091a052a010c0830d960084002817908de03a407180e508ee039c004800b0f161e3404d80990f2a27cc3c74083800a05e423780e901c6039423b80e70042002408f800b024204743c5878d013602643ca878f04c2103c06787e30f2e111c14f81890b26001406c83130622020c0718179019e26fc1e185791379020e05680ab0ca5008601180e301ce0b44085400582f23cec07180e7000a1b2c03a83ad004226444bf89851ed61a1c1928f5f07ea268c040c2610079008607180e702f2001403981e900ea0eb401286cb1e7600844e989df13da26a47b583250d0e1b4c1fa83870a3a00f41ca839b0a6606cc28589ea804305e407380e3000a01d41d686cb004226cc19283f5080a00f413089be8043038c073800500ea0eb436583790042038c073817900e601d401286cb08de03a40728477007602a43cc878b0f4607340408083060217142e587a5001a00a40158361030e103401e87a70fc606cc20c87a9056a09b41dd4005817625ac4d880bb13ba02a40bc8f3b0042000c05d800509120322010c0bb02f23cec07480e301ce00844fe894b00e607a400b8115002102be38c89668043039c071817900ea0eb4365846f01d2120423b840d050200f413081550796013430b8301068600841b9895a80430b4c16682d7058a0084057896f080225e21e5c0e701c601d41d686cb12820dd44a643c3937612244da417982f228321e0c34f070312fc37d437992c225b41bac40306490dce4bd898b0d7e26421b8c0c9058f27740c4c9b1015225aa016c02d03122802016c119024227d2011c17f0c19) (ReplayFast.packedGroup 6 0x9f417f42b183d20ac403d853f1206145c3a88904881b3bac7b480f487ff0e54139412589723c3a05ac3a505a228442868449024a02d214dc3b105350fee0188137194612446534321875a0c821fbc41d04c20024282849314e90fce65c8c5b04c200f21f8c25503310fb6085830d07fd091e0e285388033091c00c43eb959a2c541dc8b34812711e4049431b9d82042a11ac401080e32fa06bc0d700e901861e383091cea0c6c2278061071d024604b8091046a18ba1f4ca871536046c54043a988ce11a41d443e78042113c73a4025804a01ea1f2c50708560b421efc11b02f10f7626a88f887b708044aa813687a707d41b642c9897e0d2c104411f83c6139400482c90506047a1e8cf0b1d1226021e7c1f712ea3afc28f402f873a00ba1e6c1210955056e178815b05dd0f2e0ca8e6a878713ac4aa870c84ff0ec4356425784ae09fc0ab40fb82be03ea1decf2301e90eee0cf81a30bfa16e407a8f2302150e9e26081a28717008c77f4385876e194a1bbc37703450de61878a42856b130422e40d18cb228c415a80d086ef197c33582e286e70d340c8437189821a220cbc127084d04ae1228156802f007400b819710b9017602e812a84f70ec41cd827a81bb0d3433b406b81820ecc03540db81b60374051436f898212fc72d436b870a0cd21b4c1bf1dee06ca1b1c3e7079d0a5e29a82970a3503260de856303760a0c118805e80d3032403443618982089a1afc403080e372a114c2290485030e0f980c286b3046c1ac857c80af015c2be435b8a4e17421acc2290c050d1e0bf8242868b100c2e840c3818625921a1c33d0d8d0ca620083288677048478d432b9e0207cc08a851b0a6612ea17fc5090a1a0fb47884277862a048434b827681671544059856c850306ec14081b8829b0da40a642e9897a155213ec27d05d10a6637289290a6a12a427c8f21095a0da420f829907b60bfc0cf84c5088a152449742ad855a0a9c0394329868e0e2a181c1c9060505361ef814c811307c40f980888427084c6dd87d51a3d0c0e0e28d5a85432e5c19f8ab8826b07cc0fb81348427084c0e281c71851084e33d8be0838307040e183028247158c226855e823f06cc53a82a1042503ae0758123023d0c864dc819886330c8417883ef0031021e224808707a50c4e201822083ab07540ec805e84770d3c514828e803f007c11d8ed086230c3c01840fb827203ea182c33f03bd048e08c812317ed03ae52e80eb14a50c0e2c986d686032f8c61a81c7180d0ba62ac870685cf11ac23c83ce85bb3a2c19a42d7839624a408d85230d910b562ee86c885a7046c2b542d1874a0e42166c3c7058f00841c7406187460182092c55902490b160e28f66857b0c3410a8930856b0cb40c942b1877a023403c40f981ba036c07c409b8982026a157c4c1069a026a14fc39704c90a76372806b0bc61b4a149c449082103a618680e885230c34752428f897e25a2145c4bd03310a261f983ef08f211c4374834285030a8408181010466018a13dc2d5070d09ce0e4866d1dc508de11b852509622192136c34f097e0cfc19b41b3836629d2084c4c1080e07ea006c00d0211097e0f98a1e843308641868a76843324ac66f4215875a29041724211869a15ea018c34b1e3a090a009c4c100250036018800c841b1ebc1dc86670d66174a067c071019d079612e8565055606f20eec1c5039232920c2c407098208220bcc1f30b0105c60f9836c800b001473c416f84f6097c02f414d89420c640b74143897e3a1a09bc3291d4904d663583b118d904961c6850c823f2f740908be4821f07140f98a6481d7046c52a40e986520bea06bc12501ad039e07381c503963742073cc3f038e3022072c33f1b59008603a807b07de0082071ce6f1d8a01aa064c62d0cfe23f2063c4bd069e031c19d40af826a04dc02f40ab871e139c1c940a1874a020204fc3e50799026e2008208810302041c74005800a03aa040c00506ed01b6002806c80cb00143844063800a1fb2030c00505b9017e00281e4809f26942b2403d841a06f2017c2e7005b3a140cf402580ea008611a8096800f001418f83c70612001c1788e7509060dbc1d0876a800f0c0c1774005800a008404d800713da27741dc818d069a25fa003c0ab0042026c00381cf1cee00944bb899d137a02a4050402582e20c2c1af4007800a277416380a113190016246804f007a039c05580e90c2e0b4c16b80050b52126c0a54005858a0b34031800500420b4c10a80e7015603a430b809b08fa11bc24082d7029a126c249802d09da05f402f83d1060a0e440ee83a5005e001c4a2802512a5013e2468493009d017e02f8060809f02ac0108005009e0abc18282f0809f120416b84ed058a001401082d300c6085406480e7015603a430b849b029605f402780af013d018e010800509360a4c055806305a6039c074861709360b5c246814b0b51018e07380ab01d2185c010800508fa11bc16982d701020f4424d814300ca018c02fc05f01350196237800508fa0f4407380ab01d2185c16982d7058a08640a1806100c71234016c02d129e250c08d894480c3026c07180e71e81017e02f806500c63b5202fc09b01c6039c3fa805f10f5013e23e82d30a860b14237858f0136013c40788e9121a235426484a31455013e23e82d30a860b14237858f01c6)) (q (ReplayFast.packedGroup 6 0x20e1df836506d201840ae81dd06f6020c1b88d0a8107046c0418cdb084e32ea041c11b010605e40f984c5085107761b2836900c20574249871303ba0efc19d811b032639c42498f01087107762268cc882bb0da40308365088a02ae08d83ba80c30da41b283bf1952329c2608061192e0afc64d80ab192a1254651834b041a316423d8c9905262f3465281e303ba14d4018864503fa0ac453740ab86ca32a40308c970982329c0f98bcd0822018464b83bf06d20d9465482bf193602ac1498c9882530fd473a406180c2326c1b28ca909820da40558c99033a0664339866904362d4a055c4c1059501861b28ca90982329c1b483bf0936124c64a8ca302ba0a2c64c8293194a14d414b81fd03d207dc1d681b904f231641c780ab03ce04a41d080608517124c651836519520a2c5a9437b8526115a1b4c365077e0d8467e404786f6011a1b2c17d093e12546594031862a00c20bec17d0922127a171c35917ad05f61b483bf02fa10dc1f2849305c6046c1b2842d01a10d964ec89d5199232ec65e8bcf0532028466342e3877e0da40be843707ca124c041845902360d94214810b05c618342098ce685c7046c780860d0cd219741718bd088b307cc068c35917b1020e6648cbd010603421f2c45f0677041424e811b06760f941b282d9097e2f5a1f2c1f309010cee6628cbb04c618142dc833b08b20f9222fc45f08de131a22fc4bf08bd10e666284bf087e2b4221bc41d037e00240f482d302f90da61df8cf484b30d1c67b4257883a028427282570506137412c417d82fa325424a84a882fb05f424884a882fb327c0be8c9706d2326465381f3179a028465283dd87ba3bf41394369993e05f464b82bf08710b2e23580e8857f125c24d8493194e325465184bf03e6064c73884d882fb0984004841d06d2326c21b8c990142139415f82cb04ae0a0c088855f09ba05f21b4cacf16a6107400484970936124c6538c95194612fc26d834f0c1a181c7488695066e09b41b4833d1932286465244d38932125c65644cd892a124c65642998396046c16b8efd053109de13b81ce88b30e944c744118c8a32921dfc48f0916122424684d3077e32dc65a8cad090e32ba1dfc48f0916122424684d3099a1284244848b0902122c244848d09ce11642758cef08de33141d881f308220efc66a441188222f5a275c4bf0332064c3348e7113020ec465f86f316b511666738ce3197a12fc0f98459073d139e244848b09da122424684e7091213ac67784f5876208945af44eb897e098427544ed9a0e00240f486f116c513ae0cc81930cd239c44c083b1037a07a40868b5a89cf338c25f81931ce200240f4810d16b1133664a8ca7193a326c65184cd07622604333866b1d263aa435985b909b6325c0f986eb1d31136e00481e909b304345a944d389a6122425044d38912123c26984d7868e32d2269c4d3091a122c67384891a0e12fc0cc86691d2226041d6839307ea0a3c5b144d389ae1234244848b091e134c26c84db09aa33145eb84e383e6137e0e2836c89b3122c24484d7091e123426984d519aa11bc26c40f7889203da26cc489098d134e67184bf09b233345e884db09a632f226dc41d0142047a26ccce3097e10fc56944d78912123464d8ca309ab12fc26444d383e614ea266cca9194e327464d8725194513261a5818c898f10fc56c4235998a2d5c6658235044113162608bda897b2d645b28b5f0e4a2d6a23fc0fd08fd12ee1a781fe896b08845a94485890a2d8a258c6691d22086a158c3ad056112ae1d8822516ad12a61a38ca2894f0ec4112437780020dda250c713044d127e2378226890f0ec4134448588020882210c42105f60e5433283910ce61b9a0c6c18d09073b9c104445d861a11740c8832d0305082e105800889030d1c683447f84422d6223ec3611a1506ce02e841d03660022145c28b1d2209b4567447b869603a223cc34b01350fce2a383f307661ab45aa44778afa2f6a19dccc514e20cec5ab447582360b64238c1e9001111be25f8cfe88db07a416c441f801210740f4841e88d70d345a9415586960552234c3230481119e0e28e6c88c33dac2df445f887e2b5a221c4430011116e25f868887c70ec41128b5481130f8c0444459838a2f42213c4c1084d115e0c981a31ce2181431983e503e6042c08d8bd311f233e21f2ccc1198e14f45e742d187620c92149c3a514220b441f2829288ab046417f42558cfe0952194c4c10651114e1d88f1488a30e64218432987620ca2226c11b034618142be8bd888270c34209444b999605e45ed444982b2055a223c227088b130468140838d2e33040418cbc888707a413081bb037e0b4a216c42d198510fe19f81fb1e06195a21ec1bf08b510e664d8437959e10d619f80d888670e5c218c227045605ea217c1f3073d10b60bc8bd48853046c16c442783e60b6220fc1bf0add01ce0398f5700f10f6e75487b2877f0ec41ed43198346067c78c86050d260e542b480f484830074046815a81c30c7c4c7815b077e0c641f7830901c2090214cc0f50bfe18042fe8e770d2e13cc34e829883371f1c20f414b8202040c0cd814b04663a8c0da441f89b210664aa8ea4882f07cc1b6817f037e18342a98100882307141cc88d8881f22643578eea85ff008c78041e1942207840b1823100f109f60ed8e790376) (q (ReplayFast.packedGroup 6 0x8c408f849702d60b0c0968145828a169208fc41d019e0f1c249838f07ee047a115c2bf1b6d070e2468db7001207a437884891c4d06ae25f81de826b16142d780f98abe10ac2ba40c581f22eac0d5813504da03e4245849106e608941eb81cf1d6e3dac35c8679069a070c06285f501d1031671b8169097e0a3c267803507fa0fe406241c39b8a17d46e041ab826a09b407c81a5039e110c1b985e11ce20c2c2458261001200f40f48c7f0216030403381151e0e0c720c0c4b1033104d615f826d01f2073c7388135091206046e18f01023638d20c0ce3b1b920d6461b4135839e39c475b8225069a151c0c0813502d238fa0c0c22506e60f5c0e78eb71ed61ae433c834d1c9205a425f8461051e00dc268836707f20aea09ac3ad05ea39bc01b81e905d204d2086c169069a39dc73882cf0d5a3d1408640f984da08ac16980f90d1212fc2488bb881f306942f980f902fe18343018f6b0d0e100c1688bb7133e046c22186b51e560bdc0798b9103d607bc0c081c3035608bc35b8649014e0ebc3b342d38916100c1688bba845709b4000866b0cf20afc17c834d04fe0dcc20182d306160cd419e822b072a0b84175849106c90da62488dae85f309b400086790cd60d3413f837308060b4c1858335067a08ac1ca82e109160bae1758e0685d302fc03d42d3880602c2165c63905f2263a136c26d175609b470b848d1c6a17d4165426d84da0b4c5d282e906d2090e0bf860d17162ecc08d82431e022ee42488bba86d30ba419dc17f0c1a0b8c5d942d384da0b4c174833b09260d960008679078205fc3018dd51ca2046c2be8c4486770ba4158849308863942169c33b05a6000433c817f0c1a0f047138db71c3e046c78084911c550b4e19d8261001206ec0f481bf05a6387a1a1c11b1d790cee24483338626389a18ec10502320fa218dc44317450be61ca834285d30c1c1ca831c85c7046c238810a857f05fc3068261001206ec0f481bf1cde08fc0b28448856311c4378426d84da379c1588dad091a37ec1ac8c168563098400481bb03d206fc24682d31bf5060e2018001030619e418583351d060c92136c2bf056209b455a8493091a2c842fa8b1c84db0ac415f80010cf22eac13682cb892638fa15fc1a51d520ac420182bf118e2b0215fc0010cf20694754817f057d0ac615884031c2d0afe19f8183066a0c2c1a48e7d07e10ac60d28ea9184a231c70b425183e2094214dc03b062a04843a281cc852f07c43788d2e85171d14330427983e21bc2132c315079909666208491187909562488b08848329740bc8c3c846b10643d9420d80223c8c17b40af877202ba0fec1f31751079e0ac81e683f331ec2fa8b4c83cf06fc11f41dd970e05e454541d583e61bc20bcc11902bb008c78d40e986b230ca057c1f704a100fe04183bf097e057401f834b02f20754200872503ba090c3348e910d0a0bec1998f5301d20c2c19e839505d602ba0eaccb90932121c6854179807e057404183bf03aa05e423c811b097e173c0b48b6482f311e467e403f8986020c03081e702f200fc07e8221097900fe0f3808300c2126c01f822116a9079e0ae806101060efc0ea81e7092e11fa0f3c1e7090a342a0f3c1e7023612fc0c98e711e36067c2fe819d1d92130c0fc81fd08020ba42b38265072a08d40f980c3073e1a0c5b041fd88ee332a0fcc11b097e064c7388f1b03fa09145b2840103f107f608d846d0379079e67e840116ba031e0b480c683ab0184041808f0969057625f84c3010601841df8c9d02ba0bd41a581d5195e126467881990cd23a4456a8305199e086c25e41d599d6046c25f85cf02d22d6a0aec061193a0efc675815d0236020c67983a70b723c6c5ad415582aa341c24a8cb682ef05dc24b849119c505de683849319cd0446088817703aa06da0eeccb1093233ea0bcc4d319ce126c65b415d995e126c66e408380c20d1c041809501a20574248849507c632da0aec095196a126427a8d0681a332bc24a8cee812b133465a849b19c5020e1a3815d00c2020c650817903ba079c0fe809509220b8a04ac11b01a20ec404a81f304aa0c6a0fec11b0326015c04a8bd909222f5a0f3c06119d9077665f8cc5092212ac6644179868e020c0ee8ce1068e0574650811b092e124c683817917ad077666284931979057604183bf193e33dc07b8cc1092233ec0f984df17a502be655849919b1020e0ae808300c202bc0ee8499092a341c67784f519c507766578cad196a2d5424884a7196d03de658849519ed02be0048261037606fc057815d010601841df84c30486098c334860503ba044407b41dd995e32b41f9849c82ab12642488cb4815f020c64a8495194612fc0ae8c9b00c2327424c8ca707620efc64f847b193202bc1308009083a29d428282f8815f3b5c25f8c9d194a0fec14d830b062a05540f48a6f18b209e4057824082bb020c24d849309ad020e0418061077e32840ae844319d633dc66f849119f60ec4130800903d22d7413f81dd0ccd057665084bf08ea0efc0418105098612740308ceb19be0d2c1308009007a14ac62e843b0ac9020e249846f010611d40ae41dd9d521a9a0aec3bf09260962041c493194612fc0c98e7109b50186030836509221282030c36500c2089c2608713092a32e2030c36508fa0d941b4806102ba046c04184c10895) (ReplayFast.packedGroup 6 0x7f62608e6683f313046ed41d98daa089a0d8c41d001209840ed81d902d60b0c153893e800f0f1c1c78e751e1e001c0d841ed8412067c1a48e851e6a0c220f5c3471ba9079611381dd897e2ee20e0c49b0381070e00083a71bb5070624983471b350086003802082e713046d040b3883602ca088c173022106c61e383e681930794064418d84660f2a078c4c10d21003e078800e8113088c044417b844235aa0bccc7718ea12ec63c4167892636520a6cb95069e37f20a3c00f1a89050e060829c80d3199c73b85e100d104d625f821d12e607ea094c23912e60c1a08bc4030105043e25f8aa8821b0cc411340f5897e389a079c0010cf20cfc19c8f0302f503ae5d7800716a1008e0b280231cdd039e1a6843100020dcc112867905c20daa007c00f0105033e2c285eb0269031620182c8816f0d2c1c040b5869e1bd203fc30f000208b432f83ad1482110200cc34b097e1082007c07f0032003c121401980fe0cec007c0c5001e135403f80188123033c0d9401989122ee2007c07f018a00640488119000602d4010841f02fe180c30680b70afa05fc30181191e4e073c2e38b8f01d62d2c5c483c5001e28445c240b7966e2cec2a58b40804339d41e3840b071e035c0108f710582257205ac48d01232cfc0bf860d01222e8c1718359170d024608c817f0c1a000c244810b083e122c0fe80f2803301fc526807f018a041407380b5012203d424b8007063e085c07580a103c611944c783a3074202dc29f8019135e043409480a9107620e4421884103e607ac0a6410d968a2d0420a8b36820f0d1c5d340e780fe02d40738b93167a2e1424b81c5173a07cc736862b091a17f432a8b9481cf02d4073807f018a03d424b8107021a0714087811682532adc2db8aae822f193c5a7410f838a39d41e3840b071e035c1ca807d0a422adc08d8246821b03ac5598e75078e0cfc1fa838f09260e540a18b8c820f01fc5a140f5970e2cfc1ac8ba281d72e445c48b4b02360e2a073c0b500fe12345c38b3f038a12242458ba7175212fc21740b580fe031408280b5045e0c6a05ac07f012312345d2408b897e04340c9407f8252022c06281050002073c0bf866b1ce2180c03f8091069a039c3568287031a0eb425f838f072a041c0758259021603d418a810f09222982048c117012204640bc80b506b2051c2498c24828f313c24b8c26816b05fc30180b5092615f461140b58afa0902048c11701220d6452c849714c9024654a8497154901fe0e78e710252022c03f834d03620464138835d021606fc0f481b91b9901fe04581050252051c062816700fe107c048849302fe180c4708159039e39c479581650a5206fc2e3821302ae02d46d3831715f102462498db480ff05e408c817f0c06073c2e3807f1b9e30347938ddd014236bc18b8afe80ff05e408c80710886388412082cd190e030403f87e5024e02420b3c1290116059c0e081c309262a2a0e1c1290116110c2498a9483832a442218aa282cf17d43788471151904a6062812902ce0d34112818d075a12fc1c78395020e122462241678252022c062848902cd06c615f8a8e82cf0d340c684bf039e39c40b3811906ba042c0df81e9037237520b3c18d097e0afc5484129811603140e1848d09120ae40b38679025206c41d683c904a229a40bc8c7c83630e4c1fa828f1c4d059e0e78e710de607b2094ca9902f238ba079c1dd1b71036e1fa8220811703cc06280db0116039c0b38128820f05fc30181cf1d6e069474985db038a15f402d836d035e0264083803682cf022c11283ad071e0e541a6818d097e06942ed849102ce0d646224167987a06c45924129811608941d6838f072a06942ed812906b23122094cc4103622ca2073c225075a0e4c1fa834d039e39c40d481f30d6a0db40e280e701422afc15d8c148117073c73881170252059c04584970382152c1ac8bc283831244710408b839e39c415c86790bca0a3c0fc83f50115059e0e78e710382059c2a58359179507060e78e710bea179464441298572045c0d285db0cf204a41e4859f09220e4c1ca83f5051e125c61381b1162904a6094816706b230ac2498c4e82cf388c2498e58825317d414781291c45045e0e78e7103e63c041b6811b038a30ea06dc1a50be6151c0b3834d044a0dcc0c683ad061612fc1c983f501b6045c24584891cc1045e0e78e71034a3a4c15c86d303e63a6478083b706da092c08a81170382006c4d7832a82cf123424581cf1ce20ae433c81671c5607b60f9836d038a12246134167869e12fc379833716320cf419f818f1bd903ce062822b057e0b3c1a68f6b034a073c0bf818d044a0dcc33c85f30c0612fc1d683d707260fd419a80db06ce0b4c6ea80f3092228446ec8c0b1b9a375c507829881e739c46d58c0306d22bdc504811b0d6a3cac7558db3068203cc14a81ed02ce099c1c242d3861a0cfc57d42cf869a3dac0c682250cf212fc1d6839307ea0cd419e818f1b5a0cfc2448afe85770cfc16e8335075a19bc1c78e8514450a761dc81f71e8d09b61dc81f7053908ae06281c3045609b415d81cf1ce20b3c08d85f5092e124c6388eff1bbd0b3e63781cf1ce2125c6e9897502d2124c6e742bb9cea0f1c00383f5071e124c1ca80010cf20aec2fa8aff1b5e0cfc25742bb851e373a136c0c5020a08be20e82610012)))) (q (q (ReplayFast.packedGroup 6 0xe4a0b3cecf1d6e1994338821a829b0d44784411f8d0e08d2075c40505a103a62128bec818f030413640bb862a08b2053c1cd045a3a1410a4033891a029c0078227098200cc72e835918ad00ce2608455001e06a40198aa702360bfa053c0a7093602ec24681c5044e12fc2948166814f126c24980a68177089c0d48033151206a401980b5892a043a053c34717f501be0a386ed044d013e1b08e3c804300cc0108cc2806700cc037804f00420bd4053841702ed029e18f82ef067a125c05a80a716c502d625f811e80df124c0108083094100ce03780210066089c25f84310732124c5eb406f8042334a027c49b004232ca019c00719d90086249804f0066008404d82ca809f00cc010849308060c7c037849705e20b2c31c8395097e0cf41c4867f0d021a1c27986730c660cd41a48309075a3d0c36a8e6103e6013c74c406f893605f41654033892606c4003803300420c7c02582ef067a02d4084806f1c9502d6003831f0936125c177833d016a031c05d80da818f0c7c177833d092e06840fd81df0c121acc1fa8349069e03ac18481f31d2a0eb402740b596fa3634053c34f035500ce003849b014e126c2468007006638dc6c680e91a8d00ce010849b0066001c037833d0c7101be0ce8673016a01bc0fd40338a8e001c01940a7897e14540a38d8c8067362c0a38e44804300cc01084930136126c3448403014e2de204dc4bf1ba900ce0d88021892e026c201849b00660084063849303ba0a840fd40c7818e124c0a681f301b612fc0c18b2c829b0c4c73040c789260c4c6cd4021972e124c0bc8d750806036c10481f30041026e249809a81771aac6c6409b800e01d6113804b897e38fa019c007035a00cc025835f093601d404d849303d9026e04d848d0982031c5bc8b89043a046c05d825305c20c645c740c78d12029e249817a8137000434388c7182101d60038d6706e2372a025c4970936012c260824f056a01d45b38e9516e901d626086891a3207042498d16809700cc0d6849b009601d4183839917dd01d60258403091a01d40bf860d08a2315c780811b188501d657a833f10160e64600404b800e012c6888d4d00ea125c6a5404b856a001c7224033800e06b4025849b00662e1411084931b5d00ce0198d3516d6343404d84971a65026e06384931a5d00ce24b803316f62e7403a8b9e8067088c2498197091a07fc127822b014e026c0d1834f029a00cc2dc8f2b1aed08ae2f8819c8447001c6fc8da91ae201d424b8df683ff088470741c386c237e20e0c34f0aad06b60e081c3035a2b8c0c1c33f0305070e0e081c3035a100c00786ef101607561cc8bf8838712540e081d5038507b6691822116d1070e24d81c3097e354a0e1c4030d12070a0eac4030936003c0be81c38412366c1a78b7e835b34b40d6800f092a35d20d6c007035a003c24d8d7706262dea0e0c1c1000e3514249800f000e126c6c68b7d097e0d3c1828aec8383001c6f941b1800e370a0d6cd2f1a520c4c5b54197898212fc707417d897e366a0bcc4bf1c050476054811c82d304842e7412f867e0422027c245009d04961c98125071d047e0f980db85b23b1c1cf4075898201d2056c1f3035901d61278e9480430d3c7064007892e02b400381c10926036c08f848d00e20f1c0108e7500ea0e3c204827d024e0eaa08fc105036206ca06dc4930382001c11384bf1baa105c7304047863e18e40238616815b124c0ec402d805a0b92033c4c11c11001e0e08493000e003c11584930382001c056806701b602b400382b10381036e0078105023e3192033c4970382001c056817d0182069c76780db039e177c0bf860d0926003c6ae81f712ea3bfc0338165022a098403e8157091a0dfc0cb40ad892e02b206dc34f0c9902b624981c1000e003c05680db02d204bc63380211a6505a663080211a3904be0e081f3000e124c05680db001e075437880211a5d036e007817901b604bc0e18d22825f07dc00786f102e202841818be881b70a5c68e40ad8382124c003800f02d202b46338d5d01b639d2056c00f015a318469183c71cea12fc1c783f5072a04bc56f40ad83e61bc463283c715ca0e3c19f80ac82d307042498007001e05a40bccd2504f235720b4c1f70de2354a003c497000d05762608428800f08bc003849302d1001e2468007052612340ae84930382088c0bc823303fe0f1c73a838f07ea0e540f68d35025e2b9a0f6c0c703da34ba0bcc179078e39d41c783f5072a0904121836f048f046c10642438776046c700812f1655090626080c703da0eec08d8dfc82f31b040bc42238482090a0bcc3bb02f2046c639419783ee05fc378860d1506287c6a840078926001c0b4c227097e13047344007838212342498169032e001c12181fe832f0904003822282d305a40e0849302ba090c0ff8071032d07fe63281ff18d1090e0fb8001074e1bc46af416983821234249815d00e209040b48197878e065c03a424183ee00041d3817f0de2183435a8e5a82d31b040b48179877610fc08d8aca82d305e40b48c74847313046ac41c383ee1bc20aec1c302ba08be1f0822682bb0704117849302ba08e20eacc6703aa31920aec11b06b2089c0ae84c118a108e61138233897e13046af422f891a124c1b7822684570d1c5b942238d82089a10bc4c1191907fe1a7816903fd) (ReplayFast.packedGroup 6 0xdc402981311655021e2788125075a08940d74019800e1f3c0d580ed03ae074c02f825b037a08141038125010e0342005c0190016022c004841d03d206fc05d810b067e061c04e8537069a2d020c3c33f14ba0844524410b947e027455f40bb873a0004053852100720de2045c4f1030e04941d68013067e04240d04013957e004c563400b8032022c004841d03d206fc0058a57157a305414d8b3c8017001c26a8f6b02fe069433586b10c1a176c0c7810b00b602a40cb83ad00aa08940058a4a811713c409283ad06e22a4c05d8e00803313c424481ab011613c409283ad030e006419f83d10212314200cca3f00322b0a0c3c39d06e2029c02981868357122424581b2811706ac244848b167a30640458c1c83572c1c0d28f6b0bb619ac02d83ad044a26040d541af86e22e7a0d5c489173106860658c42832f069411681918bb60eb402dc0a9071e0e4c1ca83f500b610f4152418f96122c145178491161902e610380b8829b2d1c0098b4081a30e4425c80d0803f050477987cf0646063c4cb8e73003d04ae095849119fd037e2488e5e810b0d2c230833d0109037633c86871b860534661406983e20ecc03480dd01bd061e1878a46830b130453e41839c322a7c6418e4d019a38e204ec09d143d05de2c380f981f21592067c585146a033c081414d88c625cc79c41359776066c5d5412b9a02066c6764127898238b208fc34d030904760b2812a822f00ec145828681cf064c07381a082230504234410d88da06d2073cea91cee0f0a06fc60d0c621f02059c26b01650346003817681630adc018408f8062344201bcb71006e34e42498196806f00dc018808f1a22051c058408f806e023c06f834d022e3acc6ab408f81be03441a6808f1d65037e248819681bb1a141e140b18dda02c2068c2af1ac102c604780b0806f00dc0038d38806f00dc0cb80d1006212440cb84890142355c68a8d5517ce353c0f983dc806f00dc068819704ae348206acf51006900de01b80d1800e34e46968197069a04d42bd84891a9d032e0008038813b16e401c407d898201f2018c4950062065a03ac3611c3900c624a81d9092a00c403a82610222026620e81e702ad01d61058261001229d410184a5050606ea01cc65f0cd60af201bc239030100c60188495032d00c624a81e5013201d406a80390062027424a834d000600dc1148c44806f06942ed81cf1d6e05fc3188603020a0714065857d06da08fc0d7811503d20a3410f8267030e123c089819100c2059418680371e3e272434c409d868e12547014099868e12546ea40758132125403a409981aa00e424a822701ce05e201fc00100fd00e624a81eb092a079424a80d5007e00c40308099068e00e472f4099874a0bc4185837280730d1c1a681c705ee04540e381cf1d6e0ae43358c45006e00e201fc49503ca125406a807500e600fa01cc2fb0616006c00e8039006a059408984b307de0bc203fc66b023d01f61a681aa806301f40188347092a2e3203ec03101aa2a3c1a68271091e373201fc1050106018401f849502aa03445af80dd1a1101ce1a680010cf20c1c2018395066a13fc1b9403186c200c2025c4071d5500c60188c4b092a00c406a804b149e2d945df81a50002176c74986790f5a0d2c78583110322082419e8b9f0616084c176404b806203540f681c502fe0db40f486030afa066408a811302ca037c01b86c0806312540f28495010600c404e80d5000219ac025848f00e61ab41d682c70726113c4ae80d70582049c04b40739866296c0fd8c2e8097035401881c505ee045401bc1cf1d6e06942ed817f0c620db40d781e902260594039807d00aa02641a680368063020c04e80d5034a178424c848f0062086c0c1810c8063123c24c81c502fe180c2be8115039e3adc2e3863105ea0db40d7822703d2044c0b2804b023a00c406f834d044a135401a83eb007629b2018c14d133200c2025c1c503fe012c08783d3014201fc2fb8c72829b077c642411d839e3adc0008679029a13545998aab023a323a0a6c23b1c8d04365e28a5103f62f2204ec0d5021a020c000866b043a1264247814d02fe089c318846703d207140d285db0c0615f408a811300e601f402a809d01520b4410a421d82fe18c4000866b035e071424c848f029b086c0a683b1187a02ec530421b9882313c53281fb86a209c2086c0d50106000433586790932043413f81fa81ab126c10d80d51a82326c2038d1f049e2f841528ae08437126c06a82b51c59084e1ca82c483c71bdc16a8636826b0cfc571410783921b8a06ac0d5093636da06ac0d5093634e206ac49b0436020c06a81071742100c24a8135174d041e04184950666385a06ac0830142084c0f180d5092a041a06ac22301aa125458a82630442177431983f5180a0b1206ac223015212541ab8e27043a0d3c1fa883d01aa0e42111c495068e309a10dcb130436379c0418c25038a14841cc8e168437125407a821a843b2e941108e268437001c6f3843f1625085625f8b3483ff12fc73041fb816e32420fac1e9046e23c4736418b867e062a0f6c03f1a11034601f80d08063320463f803114d5077e71d85031541070600083d483630cfc2ae41ad861e0cfc1a941ab890608920cbc3471aa5060e0fa857e82f70c3c0c98e7705fa3bf40164019861e00620bbc391127a)) (q (ReplayFast.packedGroup 6 0x305c52f8ac10316309200fc013003e297c5608c45184a12fc1a58b4302ce16c200fc013003200762488417189100660028c0a8027004c00ac019044e12fc00a4019800a375a009c01f0392004c00c839b060e0db4000859b05b607bc364801c803307240008417044e166c1318e430982091400c401f800a004c0d28ea91b860d14661401d816613f200cce3f019e391200bcef302821f3c191816102c60072009c0130046001c714801700320d1c7028e5f067e03642448e5280332c2c00084d500722ccc2448b26802f001c7148085002b105c00c4013804607240098227097e005c00a8171000e09bc6f684911bd100560038b03002a2c541ce849104e62c6200bc1c9002e05c41378e030922381a00bc1c902e2072400b839d096e3dac0d2836d06ee0c3c36485db003e13ea009c02303921a2425f8025082e06942ed8081072a3a84009849108dd0096596848909222c8c04083ff165d008e0038005004600945808dbb1b620cfc23080d91bba12246e84025800a008c57e80e504ea36b2011c023000a07aa011c007000a36dc248802301020e54244800515fa37646618dcd00a209dc0df8a8f01f6040c4f4816102de002a011c00503f21a2200fc08900b1006606f8e64802f09545864015800e2c442448b1480272cbc0288d00800b004c002400d84c2003407c84dd083a055c0e9815f001500360eb8f76801705dc02f400983321a1409486b718260ec460e4005800a002c004800d044e11142d08306801b2c7c676812f1c89002e00680230012005c004800b0032007c076802f01c2009406b808d02b6005407f870502a6013402f402f805e263c7688046805f00bc113821703fa0f84093807f03ee178c0358444805f089c676821703fa0f840938e41018e38d200cc01f01da0a040eb80b900bd003600680190047019c1134019804603fc0818f4f022a075c00c813b00be00bc12d81568033002400580230206041407f8e9d032a00640ec402f82ca01b436a85ce8047008c24481d8804704140a5816103a6012c0e9815f02c2017c12d804d0046057c0b081d300be00bc0f48207044e1b5410b81fd09260ed409381d1019a30ea017c1d909260024005816102be074c02f802f03b2096c24880d3008a0acc2bb8227024e085c0fe83e1076607dc33183ce804705840e98023009701b40ec402380462a5c01ec2270926043a011c1d30096057c0b0805f0012002c17a802302be058402f825b007a0814012807880470bd4005802f0046081c15481e9008a089c0fe83e1042e06141d8814301821aa4071404b9ee6025c14482f2804b3d5404f82f080470bd4005802f00461b540ce80e70ce629b405b8a668047096c24880d3008a0acc2bb822703fa0f8410b81850762050c35483ce801b00240e1800d03b100660ab849300450036004800d092601d2006c00d009600640128101020604ec0b0805f04b6045436a810c804b075c004800b001a0064012805301fe04ec02f825b040a055c78682ad1e0a01ea029c1d70032057c02f825b009b08140de4025809a0024012404d89160032025c4890019009634481fd07c2085c0578cec801b04140a58009004a1b54006402f85ce0d8c032400d953a38d40c98e77033e1a4c0d185b90b920c54090816904ca0bec00684cb175900960e981d700120bd403684910016008c0ab815f00be06f454e82f503d208140c18e35062a048415181fd05b1008e24881d303ae01b412d87e300be057c07f837d09c205241aa401f83a627a200cc1d3027e040200bc111003d002e1d4842305e50026005828103ae02041d08005020a0024223800b0502075c04083a1000a041400b800984c20024038805d0312158c155852b071a012c012816a802f002c1b08c4b01020e5414081bf00a22cc2005c0070016005c5698ccd17a2006420e81db067e09d46724019802e001c0058ce909823334569833f17a200bc0028ce4802f002c00b890104c2002420e81e903b6074c0c482ab00be057c0ab816500da39bc237804c802f002c00b80050032008c669404b81da0a040e9805e8047008c053830d19f1008e025830d19fa01f45ae4017800e005c00580230432029a025c4f1024a0eb417e86611d0a1c5c5ea40238046122400b800b0e2600146828a7b15b60d2c18781b08047122400b800b09e21c4c09283ad02f609a453c4017801629cc00b8cd1062a008c0058cdb09e213041908124802f002c00b4023800a335a00bc48909aa3352005c013000e002c0028017004638c458b84c101e5008e003802304de04bc616402386c22c6a00bc3611bdd002e005801392020984004841d03d2076c0e981890556017c0af802302ad002e0058013000a012c00b804b00a6065c000830d024a19ac2d58bb480a7032c593404b9736047c7094017819630fa009c013000a0062009c00b0026005c0258489000a31340d68a62809700145624017800a306a009c00b002612247b5866b0cf200140928017075a0cfc47180f11559005e52283111665004e7b5866b0cf206942ed81a70be212240d4801300b60eb435689811c162e7c122804a80272c3c0b68b08801713c4005801312020984004841d03a60624155805f02be04e40ab801700da024409640138016021c278801909e204941d680530026053419f834d021215ec6214053873a) (q (ReplayFast.packedGroup 6 0x13c00781f307be057461c401d800a01ba00bc005006e003c2448017048e013a00bc005028e0d846e540158922005c0028015003a008c6948df7001e37e426083a7085218140f980131b51008e00a8017000a12440118d33001e0d8470a4023802a005c249836100460014693800f1bdd008e00b8019002a005c00783b100860c9200ec015002e00142498491091237fc6f28d2b001e380466880eb1be1005600b8489003a008c007804f0046005c249801d002a2c7c0078025086a130470e40258236003c18c8199061a3a4407e8338803b005c0028037004a0074248848908ba11446204025803a005c2498491000a34fc00783611c65007600b8005003e124c00e822708a21304616401d802e00541d8801d061a0a444938661072a17f434980230ac2046c2b440238032005a00ec017000a007400fc00f006d007624483b106c20dd467e4019800a00da00bc017092a124c6c14017802e0064261801d0762055200ec01d00460e641c3867d1d0a271c00f4023892a2fe200fc489098603da00ec495195500662488495002e122400c8d7b07621adc33f8e7704fe2dea00ccd931b3e07542124017892a35c424a84931afe12246c4830d06e62df200ac4930922122424a8015000a053c00c801717fa2fd45f98bf717fe16741ed865a802f125424484910926005400c8005029e005c6cb8da51b1e10946c24017892a00540028d8b092a12242488493002a0064002814f098600745758017000a36046c38281037e078c04a401d800a12442448495003a2bbc6cc83b10d7d00762488495000a167432d8ea90f662bcc34e865f0bba007400281bf03920a046b64019800a053c6bc8d7b17e235bc6b88d730a6a26841d8867f0cfa080473b84f30d2a24b43728f211252041c27b8a8503d206fc6b1854913d206dc6be81030202097403140158926124424480150046007c6938de31bca304c00c8dea804700540118025005a0e74218402d804a0e742498489005e350c69b830d005a051c376402f873a124c2488489005e2c7405e8cea805f072c1ce82d707b2386a012c491091211446a48e4d1c720f7c08d820d1b8d008e24984910912008c61f8c2918a630d45f5830d001e04dc2608c548047124c2488489004630bc5f18c371842046c29a830d095a103435881bf060216e41a181b88047124c2488489072e008c5f080e917c9008e244800f00460a7c6214023872e124c248811b004630ac1ec83ed037e071c0f481b9181d008e08d800f072e124c207830d185a07045e8401f802a1224248801f17be305460e8c1b001e046c60f80c318061304055401f802a124400f8e111bea34c40078e1301d6335a00fc0150912007c6948df102360a1200fc491003e09ec699401f8922122400c827b1bfd00660e5800f0736046c16b8f2706b6385430085fd0d3a067c2a784fc802b124c2488489092a00546878cad1ade36046c38d8517e62bac0e581e2802b12540a78489092200645748d0d002a35e200cc01917fa2fd45fb824d17fd006600c830d05ca197c32d85dd1d521a7400f8da50f66363a00fc01f0dee0074579401f839632542e0808e803b1bdc31b8cb6803332c46c48d9715de344c6cc89a103961c0431b40179aca32b46b78d811b0e36145f98aeb0392078a00accab017a2fc2009c11b077a10a2005c3bf19f50016005800500260052005c0050026002c5608c17184a0cfc230801d1889002e0028013001630940508c3103363124248802e800b001460580138026123400b80190026008c24b801e804705fc3068013000e097c24b8e430492381c6808129092607fa00fc4171ca900660098005004200f200bc013000e001401080171b8637347b58013000e00141248dad0926026c06e4017800a2a3a009c013002e089c00c80f4802f004c0028db68027007c228801f002e004c0118e03018a334a011c17f0c1a18c4011401f802e004c00f817f0c1a18c40128df3067e118471f8ec30922390a012c01f02fe18c43068025067e118406c8039008e3b0c7304047867e11840bf860d0c62036401c848b1ca100e624884891d863952012c17f0c6218340118e0302f21322011c4911d86381a00fcb07003e116c596401f89120ddc59140178026005c0028dad01ca03642308dcd0912375200bc00515f9004e0098017003e03d40948ce0803f004c0028db70033124420b8e2a8027005c1c1800b003201a4009808502fe069c0d2860d0c6217c42ed801f191604ac20180a90f420c1c15280a3075a0e5434580bf05e207d403b8054803f02141c18491025601cc09a401383362cbc2488b2d00262b5a00cc005010a00fc6ea84911bb1005e00b80190016028470b4019882e021400c8e43092238fa00cc0a10015005e002800b0142370a009c34b016e19c433a8e771d520bec4aa8f388017002c0098019002b105c24b8c48801700540058025003e002c00280131816008c00b400b8016007e0098c248017002c00f8013068e311200fc013003e305c21a84891875007e0098ac08017007c00c800b0071005e62284bf03022d0a005c013000a30c400b8c3b0922312429a81f301da036c05684c102c2312c5ea8b43069a031c3678bc7075a07840a989e9001500e6009802f810a3112012c0130866305a011c19b0026124462440198026006200fc013003e) (ReplayFast.packedGroup 5 0x89c00080050082125424781dd093612fc5968e5109d203d424c8009062a000c1a6803b022e0d5c02287d10f92045425183270fa6040411e813c800b00145bf8009000a32cc578803b039a172c003800b01de00aa005c159001206942f98f491d6e00ec196832f004e00d408e80a4800f002457881cd0b9600ec0778028800300c40038005000205f2003c00b00c2001c01880051b0635a45bf8af100322fe2005c031000a34540bf8603001200140be84891b2617dc5fc400580160024007801502e6001411c811905ee00440df81c503d206e40fc4009801a005c2608da1000a00dc00486d5048e004a004c017001a07e426080091b4100660d281910449005e0068015892a1b52006c015002e001400c8a89001a12240028b7f000a00846c18af1196635a46c984351aea006c5fc81c9003a02846ce401b800a2bc45fc8d831b260dcc21a830b00a225446ba4019802e0054002817c802b005c05a80b102660104794874b02a2017c089820f0029005e00b801f006205f200bc01f004600640188d15002e00846b48bf91b0607145bf834d06e608fc2cd81cf05ee0c2c0ac82451d6e04540ab816501a9005e130803116fe06f40dd8231037e020c0128175031a01b4064814505061f34091849315e2005c00d804908e613bc1ca805117f1005e1858016804b098404c8036804700c454440198062122400f817c802f0dcc6c140158a320dfc04988728017001400f4009800a007c00486d50016049c26083770027122472b400b8012049c005800f03fa001401b84c106b2122c72b400f8982312a005c005006e3dac3358171098207140e38b4704fe30e460f80a118a9002636a84c105ea0064019850f0012395c007848d1c59002611383590982003c2488c56800312242488017003a0024009800100460d64271800f0049000600e8005006e005400e801700121244244800f000a0004343800b08060b44012ce5d055e2eda005c00b08a633f200ac01d002e002400a8491048e003c344803f09823782009c0170012004c00e8005006e003c1d8832906ea2f6a009c491003a00145f6800f06e2315a004c49300262f4400a801d0026124c00b8491000a2f840078c2d05be13040044013803a124c24884890046003c0128e231c66046c26081a300ae18140098dbc804b138c00784930912089c012811b001e13041068dbe804b130471240238032007624a84931b06005c24a84911b3e0ec465986b70cfe39dc13f8b7e801b00340ed841c802f12546c580050922122400b8e3b1a9630dc0078e4f098200740558dc8803b00141ac8d4a802f122400b801d001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21159 : (runProg 6 (evenMask 217) (s21159,get4 s21159 0) p21159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h54 h57 h69 h74 h85 h115 h117 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s21159 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z4998,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,⟨Z1390,Z6426,Z1390,Z1390⟩,⟨(R u37 Z2312 37),(R Z7226 u74 74),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3493,Z7758,Z3493,Z3493⟩⟩,⟨⟨Z579,Z5217,Z579,Z579⟩,⟨(R u96 Z1557 96),Z6799,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2485 112),Z7379,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3701⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5624,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1796,(R Z6989 u70 70),Z1796,Z1796⟩,⟨Z2985,(R (R (R Z7481 u54 54) u77 77) u118 118),Z2985,Z2985⟩,Z3977⟩,⟨⟨(R u32 Z1203 32),(R (R Z6112 u71 71) u77 77),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2076 112),(R Z7103 u71 71),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3235,Z7599,Z3235,Z3235⟩,Z4697⟩⟩,⟨⟨⟨Z261,Z5069,Z261,Z261⟩,⟨(R u32 Z1419 32),Z6586,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2361 48),(R Z7258 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3536,Z7783,Z3536,Z3536⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5259,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z6867,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2645,(R (R (R Z7406 u54 54) u77 77) u118 118),Z2645,Z2645⟩,Z3767⟩,⟨⟨Z999,Z5746,Z999,Z999⟩,⟨Z1859,(R Z7018 u70 70),Z1859,Z1859⟩,⟨Z3031,(R (R Z7517 u54 54) u118 118),Z3031,Z3031⟩,Z4145⟩,⟨⟨(R u96 Z1244 96),(R Z6164 u71 71),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2164,(R Z7138 u71 71),Z2164,Z2164⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7626 u54 54) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z4757⟩⟩,⟨⟨⟨Z378,Z5123,Z378,Z378⟩,⟨(R u96 Z1457 96),(R Z6721 u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2407 48),(R Z7281 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3591,(R (R Z7824 u54 54) u118 118),Z3591,Z3591⟩⟩,⟨⟨Z735,Z5293,Z735,Z735⟩,⟨(R u96 Z1644 96),(R (R (R (R Z6912 u54 54) u70 70) u74 74) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R Z7438 u77 77),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3831⟩,⟨⟨Z1031,(R Z5970 u77 77),Z1031,Z1031⟩,⟨(R u37 Z1933 37),(R (R Z7047 u71 71) u74 74),(R u37 Z1933 37),(R u37 Z1933 37)⟩,⟨Z3101,Z7538,Z3101,Z3101⟩,Z4245⟩,⟨⟨Z1309,(R Z6234 u77 77),Z1309,Z1309⟩,⟨Z2227,(R Z7174 u74 74),Z2227,Z2227⟩,⟨Z3337,Z7712,Z3337,Z3337⟩,Z4830⟩⟩,⟨⟨⟨Z519,Z5159,Z519,Z519⟩,⟨(R u85 Z1510 85),(R Z6760 u74 74),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2461 48),Z7309,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3642,(R (R Z7844 u54 54) u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5483,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1723,(R Z6950 u70 70),Z1723,Z1723⟩,⟨(R Z2837 u117 117),(R (R (R Z7456 u54 54) u77 77) u118 118),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3866⟩,⟨⟨(R u85 Z1126 85),(R (R Z6042 u70 70) u77 77),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2032 48),(R (R Z7079 u71 71) u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3155 u117 117),Z7566,(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4533⟩,⟨⟨(R Z1356 u74 74),(R Z6326 u77 77),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u48 Z2260 48),(R Z7206 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3427,Z7732,Z3427,Z3427⟩,Z4915⟩⟩⟩,⟨⟨⟨⟨Z160,Z5028,Z160,Z160⟩,⟨Z1400,Z6495,Z1400,Z1400⟩,⟨Z2327,(R Z7242 u74 74),Z2327,Z2327⟩,⟨Z3500,(R (R Z7762 u54 54) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z590,Z5229,Z590,Z590⟩,⟨(R u96 Z1561 96),(R (R Z6813 u54 54) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u115 (R u113 Z2602 113) 115),Z7386,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3708⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5681,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6997 u70 70),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7485 u77 77),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4001⟩,⟨⟨(R u32 Z1215 32),(R Z6126 u71 71),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7122 u71 71),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3259,Z7612,Z3259,Z3259⟩,Z4729⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5078,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1426 32),(R (R Z6656 u54 54) u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2376 112),(R Z7262 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3542,(R (R Z7788 u54 54) u118 118),Z3542,Z3542⟩⟩,⟨⟨Z676,Z5263,Z676,Z676⟩,⟨(R u96 Z1604 96),(R (R Z6874 u54 54) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7410 u77 77),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3774⟩,⟨⟨Z1012,Z5813,Z1012,Z1012⟩,⟨Z1868,(R Z7025 u70 70),Z1868,Z1868⟩,⟨(R u115 Z3042 115),Z7524,(R u115 Z3042 115),(R u115 Z3042 115)⟩,Z4173⟩,⟨⟨Z1254,(R (R Z6174 u74 74) u77 77),Z1254,Z1254⟩,⟨(R Z2185 u74 74),(R Z7143 u71 71),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3320,Z7690,Z3320,Z3320⟩,Z4767⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5129,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨Z1476,(R (R Z6731 u71 71) u74 74),Z1476,Z1476⟩,⟨(R u112 Z2428 112),(R (R (R Z7285 u54 54) u74 74) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3614,Z7828,Z3614,Z3614⟩⟩,⟨⟨Z739,Z5303,Z739,Z739⟩,⟨(R u96 Z1648 96),(R Z6918 u70 70),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2796,(R Z7442 u77 77),Z2796,Z2796⟩,Z3849⟩,⟨⟨Z1039,Z5990,Z1039,Z1039⟩,⟨Z1977,(R Z7054 u71 71),Z1977,Z1977⟩,⟨Z3107,Z7549,Z3107,Z3107⟩,Z4309⟩,⟨⟨Z1317,Z6271,Z1317,Z1317⟩,⟨Z2231,(R Z7184 u74 74),Z2231,Z2231⟩,⟨Z3359,Z7716,Z3359,Z3359⟩,Z4860⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z5173,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z6770,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2473 112),Z7319,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3649,Z7851,Z3649,Z3649⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5526,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,(R Z6961 u70 70),Z1749,Z1749⟩,⟨(R Z2888 u118 118),(R Z7460 u77 77),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z3874⟩,⟨⟨Z1167,(R Z6058 u70 70),Z1167,Z1167⟩,⟨(R u48 Z2047 48),(R Z7084 u71 71),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3165,(R (R Z7583 u54 54) u118 118),Z3165,Z3165⟩,Z4569⟩,⟨⟨Z1360,(R Z6336 u77 77),Z1360,Z1360⟩,⟨(R u112 Z2274 112),(R Z7211 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3436,Z7737,Z3436,Z3436⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨Z185,Z5058,Z185,Z185⟩,⟨Z1407,(R (R Z6516 u54 54) u118 118),Z1407,Z1407⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z7247 u74 74),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3508,Z7766,Z3508,Z3508⟩⟩,⟨⟨(R Z613 u74 74),Z5247,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1575 32),Z6835,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u115 (R u113 Z2612 113) 115),Z7393,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3758⟩,⟨⟨(R u115 Z980 115),Z5712,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1825,(R Z7003 u70 70),Z1825,Z1825⟩,⟨Z3005,Z7494,Z3005,Z3005⟩,Z4029⟩,⟨⟨(R u32 Z1221 32),(R Z6142 u71 71),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7126 u71 71),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3264,Z7617,Z3264,Z3264⟩,Z4744⟩⟩,⟨⟨⟨Z310,Z5104,Z310,Z310⟩,⟨(R u96 Z1440 96),(R (R Z6680 u54 54) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z7273 u54 54) u74 74) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3560,Z7795,Z3560,Z3560⟩⟩,⟨⟨Z680,Z5267,Z680,Z680⟩,⟨(R u96 Z1608 96),(R (R Z6887 u70 70) u71 71),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u115 Z2662 115),(R Z7417 u77 77),(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3800⟩,⟨⟨Z1017,Z5830,Z1017,Z1017⟩,⟨(R u37 Z1885 37),(R (R (R Z7030 u54 54) u70 70) u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z3048 u121 121),Z7528,(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z4197⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R Z6198 u74 74),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2203,(R Z7157 u71 71),Z2203,Z2203⟩,⟨Z3324,Z7694,Z3324,Z3324⟩,Z4778⟩⟩,⟨⟨⟨Z472,Z5141,Z472,Z472⟩,⟨(R Z1487 u21 21),(R Z6748 u74 74),(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2432 112),(R Z7289 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3618,(R (R Z7833 u54 54) u118 118),Z3618,Z3618⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5353,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1652 96),(R (R Z6935 u70 70) u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2813 u51 51),(R Z7447 u77 77),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3856⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),(R (R Z6012 u54 54) u118 118),(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1996,(R Z7066 u71 71),Z1996,Z1996⟩,⟨Z3115,Z7553,Z3115,Z3115⟩,Z4389⟩,⟨⟨Z1333,(R Z6295 u77 77),Z1333,Z1333⟩,⟨Z2238,(R (R Z7193 u74 74) u77 77),Z2238,Z2238⟩,⟨Z3394,Z7720,Z3394,Z3394⟩,Z4879⟩⟩,⟨⟨⟨Z557,Z5185,Z557,Z557⟩,⟨(R u32 Z1532 32),(R Z6782 u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2477 112),Z7349,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3663⟩,⟨⟨Z883,Z5551,Z883,Z883⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z6966 u54 54) u70 70) u118 118),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2946,(R Z7472 u77 77),Z2946,Z2946⟩,Z3879⟩,⟨⟨Z1173,(R (R (R Z6082 u54 54) u70 70) u118 118),Z1173,Z1173⟩,⟨(R u112 Z2061 112),(R (R (R Z7090 u54 54) u71 71) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3206 u118 118),Z7590,(R Z3206 u118 118),(R Z3206 u118 118)⟩,Z4629⟩,⟨⟨Z1374,Z6350,Z1374,Z1374⟩,⟨(R u112 Z2285 112),(R Z7217 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3445,Z7748,Z3445,Z3445⟩,Z4933⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5064,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1411,(R (R Z6552 u54 54) u118 118),Z1411,Z1411⟩,⟨(R u48 Z2350 48),(R Z7253 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3527,Z7779,Z3527,Z3527⟩⟩,⟨⟨Z621,Z5254,Z621,Z621⟩,⟨(R u32 Z1579 32),Z6854,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z7401 u77 77),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3762⟩,⟨⟨Z992,Z5738,Z992,Z992⟩,⟨Z1843,(R Z7007 u70 70),Z1843,Z1843⟩,⟨(R (R Z3020 u51 51) u57 57),Z7499,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4053⟩,⟨⟨(R u96 Z1236 96),(R Z6156 u71 71),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2145,(R Z7133 u71 71),Z2145,Z2145⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7621,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4751⟩⟩,⟨⟨⟨Z353,Z5115,Z353,Z353⟩,⟨(R u96 Z1450 96),Z6698,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2401,(R Z7277 u74 74),Z2401,Z2401⟩,⟨Z3572,Z7820,Z3572,Z3572⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5286,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1631 32),(R (R (R (R Z6896 u54 54) u70 70) u71 71) u118 118),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2674,(R Z7422 u77 77),Z2674,Z2674⟩,Z3825⟩,⟨⟨Z1027,(R Z5954 u70 70),Z1027,Z1027⟩,⟨(R u37 (R (R Z1896 u5 5) u33 33) 37),(R (R Z7039 u71 71) u74 74),(R u37 (R (R Z1896 u5 5) u33 33) 37),(R u37 (R (R Z1896 u5 5) u33 33) 37)⟩,⟨Z3075,(R (R Z7534 u54 54) u118 118),Z3075,Z3075⟩,Z4229⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z6216 u54 54) u74 74) u118 118),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2209,(R (R (R Z7163 u54 54) u71 71) u118 118),Z2209,Z2209⟩,⟨Z3328,Z7701,Z3328,Z3328⟩,Z4805⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5145,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1499,(R Z6755 u74 74),Z1499,Z1499⟩,⟨(R u112 Z2436 112),(R Z7293 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3633,Z7838,Z3633,Z3633⟩⟩,⟨⟨Z777,Z5389,Z777,Z777⟩,⟨(R u96 Z1656 96),(R (R Z6942 u70 70) u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2823,(R Z7451 u77 77),Z2823,Z2823⟩,Z3861⟩,⟨⟨Z1095,Z6026,Z1095,Z1095⟩,⟨(R (R Z2027 u71 71) u101 101),(R (R Z7073 u71 71) u77 77),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z3141,(R (R Z7560 u54 54) u118 118),Z3141,Z3141⟩,Z4417⟩,⟨⟨Z1340,(R Z6307 u77 77),Z1340,Z1340⟩,⟨(R u48 Z2249 48),(R (R Z7200 u74 74) u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3412,(R (R Z7725 u54 54) u118 118),Z3412,Z3412⟩,Z4905⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z5197,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1546 96),(R Z6789 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2481 112),Z7361,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3670⟩,⟨⟨Z920,Z5564,Z920,Z920⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6983 u70 70),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7476 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3884⟩,⟨⟨(R u85 Z1187 85),(R Z6098 u70 70),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u112 Z2070 112),(R Z7096 u71 71),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3222,Z7594,Z3222,Z3222⟩,Z4677⟩,⟨⟨Z1381,Z6406,Z1381,Z1381⟩,⟨(R u37 Z2304 37),(R (R (R Z7222 u54 54) u74 74) u118 118),(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3460,Z7753,Z3460,Z3460⟩,Z4973⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4999,Z141,Z141⟩,⟨Z1397,(R (R Z6432 u54 54) u118 118),Z1397,Z1397⟩,⟨(R u37 Z2313 37),(R Z7238 u74 74),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3495,(R (R Z7759 u54 54) u118 118),Z3495,Z3495⟩⟩,⟨⟨Z580,Z5223,Z580,Z580⟩,⟨(R u96 Z1558 96),Z6802,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2487 112),Z7380,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3703⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5640,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u115 Z1797 115),(R Z6992 u70 70),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨Z2988,(R (R (R Z7482 u54 54) u77 77) u118 118),Z2988,Z2988⟩,Z3981⟩,⟨⟨(R u32 Z1209 32),(R Z6114 u71 71),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,(R Z7106 u71 71),Z2083,Z2083⟩,⟨Z3236,(R (R Z7600 u54 54) u118 118),Z3236,Z3236⟩,Z4701⟩⟩,⟨⟨⟨Z262,Z5070,Z262,Z262⟩,⟨(R u32 Z1420 32),Z6588,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2363 48),(R Z7259 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3538,Z7785,Z3538,Z3538⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5260,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z6870,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2646,(R Z7407 u77 77),Z2646,Z2646⟩,Z3769⟩,⟨⟨Z1005,Z5760,Z1005,Z1005⟩,⟨Z1860,(R (R (R Z7022 u54 54) u70 70) u118 118),Z1860,Z1860⟩,⟨Z3032,Z7518,Z3032,Z3032⟩,Z4157⟩,⟨⟨(R u96 Z1245 96),(R Z6166 u71 71),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2167,(R Z7139 u71 71),Z2167,Z2167⟩,⟨Z3317,Z7629,Z3317,Z3317⟩,Z4758⟩⟩,⟨⟨⟨Z379,Z5124,Z379,Z379⟩,⟨(R u96 Z1458 96),(R Z6725 u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2408 48),(R Z7282 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3594,(R (R Z7825 u54 54) u118 118),Z3594,Z3594⟩⟩,⟨⟨Z736,Z5298,Z736,Z736⟩,⟨(R u96 Z1645 96),(R (R Z6913 u70 70) u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2787,(R (R (R Z7439 u54 54) u77 77) u118 118),Z2787,Z2787⟩,Z3832⟩,⟨⟨Z1036,Z5974,Z1036,Z1036⟩,⟨(R (R Z1972 u70 70) u101 101),(R (R (R (R Z7048 u54 54) u71 71) u74 74) u118 118),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z3103,Z7546,Z3103,Z3103⟩,Z4249⟩,⟨⟨Z1312,Z6238,Z1312,Z1312⟩,⟨Z2228,(R Z7179 u74 74),Z2228,Z2228⟩,⟨Z3339,(R (R Z7713 u54 54) u118 118),Z3339,Z3339⟩,Z4839⟩⟩,⟨⟨⟨Z522,Z5160,Z522,Z522⟩,⟨Z1519,(R Z6761 u74 74),Z1519,Z1519⟩,⟨(R u48 Z2466 48),(R (R Z7315 u54 54) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3644,(R (R Z7845 u54 54) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5501,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z6954 u54 54) u70 70) u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R Z2864 u54 54),(R Z7457 u77 77),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3868⟩,⟨⟨(R (R Z1147 u70 70) u118 118),(R Z6046 u70 70),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u48 Z2038 48),(R (R Z7080 u71 71) u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7578,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z4545⟩,⟨⟨(R Z1357 u74 74),(R (R (R Z6330 u54 54) u77 77) u118 118),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u48 Z2261 48),(R Z7208 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3430,Z7734,Z3430,Z3430⟩,Z4916⟩⟩⟩,⟨⟨⟨⟨Z161,Z5030,Z161,Z161⟩,⟨Z1401,Z6510,Z1401,Z1401⟩,⟨Z2333,(R (R (R Z7243 u54 54) u74 74) u118 118),Z2333,Z2333⟩,⟨Z3503,Z7763,Z3503,Z3503⟩⟩,⟨⟨Z591,Z5230,Z591,Z591⟩,⟨Z1570,Z6830,Z1570,Z1570⟩,⟨(R u115 (R u113 Z2603 113) 115),(R (R Z7388 u54 54) u118 118),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3715⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5694,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1818,(R Z6998 u70 70),Z1818,Z1818⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7488 u77 77),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4005⟩,⟨⟨(R u32 Z1216 32),(R Z6130 u71 71),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7123 u54 54) u71 71) u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3260,(R (R Z7613 u54 54) u118 118),Z3260,Z3260⟩,Z4733⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5083,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1430 32),Z6658,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2377 112),(R Z7263 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3553,(R (R Z7789 u54 54) u118 118),Z3553,Z3553⟩⟩,⟨⟨Z677,Z5264,Z677,Z677⟩,⟨(R u96 Z1605 96),Z6878,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7413 u77 77),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3793⟩,⟨⟨Z1014,Z5815,Z1014,Z1014⟩,⟨Z1869,(R Z7026 u70 70),Z1869,Z1869⟩,⟨(R u115 Z3043 115),Z7525,(R u115 Z3043 115),(R u115 Z3043 115)⟩,Z4177⟩,⟨⟨Z1255,(R Z6178 u74 74),Z1255,Z1255⟩,⟨(R Z2188 u74 74),(R (R (R Z7153 u54 54) u71 71) u118 118),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3321,Z7691,Z3321,Z3321⟩,Z4769⟩⟩,⟨⟨⟨(R Z404 u71 71),Z5133,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1478,(R Z6738 u71 71),Z1478,Z1478⟩,⟨(R u112 Z2429 112),(R (R (R Z7286 u54 54) u74 74) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3615,Z7829,Z3615,Z3615⟩⟩,⟨⟨Z740,Z5304,Z740,Z740⟩,⟨(R u96 Z1649 96),(R Z6926 u70 70),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2797,(R Z7443 u77 77),Z2797,Z2797⟩,Z3852⟩,⟨⟨Z1040,Z5994,Z1040,Z1040⟩,⟨(R u37 Z1989 37),(R Z7057 u71 71),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z3108,Z7550,Z3108,Z3108⟩,Z4337⟩,⟨⟨Z1327,(R (R Z6274 u54 54) u118 118),Z1327,Z1327⟩,⟨Z2235,(R Z7186 u74 74),Z2235,Z2235⟩,⟨Z3372,Z7717,Z3372,Z3372⟩,Z4868⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z5178,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z6772,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2474 112),Z7344,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5537,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6962 u70 70),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R Z2890 u118 118),(R Z7468 u77 77),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3875⟩,⟨⟨(R Z1169 u21 21),(R Z6066 u70 70),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u48 Z2048 48),(R Z7085 u71 71),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3181,Z7584,Z3181,Z3181⟩,Z4589⟩,⟨⟨Z1362,(R Z6338 u77 77),Z1362,Z1362⟩,⟨(R u112 Z2275 112),(R Z7212 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3437,Z7738,Z3437,Z3437⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨Z186,Z5059,Z186,Z186⟩,⟨Z1408,Z6534,Z1408,Z1408⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z7248 u74 74),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3509,Z7767,Z3509,Z3509⟩⟩,⟨⟨(R Z614 u74 74),Z5250,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1576 32),Z6847,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u115 (R u113 Z2613 113) 115),Z7394,(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,Z3759⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5720,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1827,(R (R (R Z7004 u54 54) u70 70) u118 118),Z1827,Z1827⟩,⟨Z3006,Z7495,Z3006,Z3006⟩,Z4033⟩,⟨⟨(R u96 Z1229 96),(R Z6146 u71 71),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7128 u71 71),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7618 u54 54) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4745⟩⟩,⟨⟨⟨Z320,Z5106,Z320,Z320⟩,⟨(R u96 Z1444 96),(R (R Z6686 u54 54) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2387 112),(R Z7274 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3561,Z7796,Z3561,Z3561⟩⟩,⟨⟨Z697,Z5272,Z697,Z697⟩,⟨Z1624,(R (R Z6890 u70 70) u71 71),Z1624,Z1624⟩,⟨Z2671,(R (R (R Z7418 u54 54) u77 77) u118 118),Z2671,Z2671⟩,Z3820⟩,⟨⟨Z1018,Z5831,Z1018,Z1018⟩,⟨(R u37 (R Z1892 u33 33) 37),(R Z7031 u70 70),(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨Z3052,Z7529,Z3052,Z3052⟩,Z4205⟩,⟨⟨Z1281,(R Z6206 u74 74),Z1281,Z1281⟩,⟨Z2204,(R (R (R Z7158 u54 54) u71 71) u118 118),Z2204,Z2204⟩,⟨Z3325,Z7695,Z3325,Z3325⟩,Z4779⟩⟩,⟨⟨⟨Z475,Z5142,Z475,Z475⟩,⟨(R Z1488 u21 21),(R Z6750 u74 74),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2433 112),(R Z7290 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3619,(R (R Z7834 u54 54) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5355,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u96 Z1653 96),(R (R Z6937 u70 70) u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u115 Z2818 115),(R (R (R Z7448 u54 54) u77 77) u118 118),(R u115 Z2818 115),(R u115 Z2818 115)⟩,Z3857⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z6014,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨Z2002,(R (R Z7068 u71 71) u77 77),Z2002,Z2002⟩,⟨Z3121,(R (R Z7557 u54 54) u118 118),Z3121,Z3121⟩,Z4397⟩,⟨⟨Z1335,(R Z6298 u77 77),Z1335,Z1335⟩,⟨Z2240,(R (R Z7196 u74 74) u77 77),Z2240,Z2240⟩,⟨Z3395,Z7721,Z3395,Z3395⟩,Z4880⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z5186,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),(R Z6783 u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2478 112),Z7356,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3665⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5561,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z6969 u70 70),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2958,(R Z7473 u77 77),Z2958,Z2958⟩,Z3880⟩,⟨⟨(R u85 Z1175 85),(R (R (R Z6084 u54 54) u70 70) u118 118),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2064 112),(R Z7091 u71 71),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3208 u118 118),Z7591,(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z4633⟩,⟨⟨Z1375,Z6358,Z1375,Z1375⟩,⟨(R u112 Z2286 112),(R Z7218 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3446,(R (R Z7749 u54 54) u118 118),Z3446,Z3446⟩,Z4940⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5065,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1412,Z6578,Z1412,Z1412⟩,⟨(R u48 Z2351 48),(R Z7254 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3528,Z7780,Z3528,Z3528⟩⟩,⟨⟨Z622,Z5255,Z622,Z622⟩,⟨(R u32 Z1580 32),Z6863,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u115 (R u113 Z2617 113) 115),(R Z7402 u77 77),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3763⟩,⟨⟨Z993,Z5743,Z993,Z993⟩,⟨Z1845,(R Z7008 u70 70),Z1845,Z1845⟩,⟨(R (R Z3021 u51 51) u57 57),Z7500,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4101⟩,⟨⟨(R u96 Z1238 96),(R Z6158 u71 71),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2146,(R Z7134 u71 71),Z2146,Z2146⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7623 u54 54) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4752⟩⟩,⟨⟨⟨Z354,Z5117,Z354,Z354⟩,⟨(R u96 Z1451 96),Z6700,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z7278 u54 54) u74 74) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3574,Z7821,Z3574,Z3574⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5287,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1636 32),(R (R Z6904 u70 70) u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2680 u114 114),(R Z7434 u77 77),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3826⟩,⟨⟨Z1028,(R Z5958 u71 71),Z1028,Z1028⟩,⟨(R u37 (R (R Z1897 u5 5) u33 33) 37),(R (R Z7042 u71 71) u74 74),(R u37 (R (R Z1897 u5 5) u33 33) 37),(R u37 (R (R Z1897 u5 5) u33 33) 37)⟩,⟨Z3077,Z7535,Z3077,Z3077⟩,Z4233⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R Z6218 u74 74),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2212,(R (R (R Z7165 u54 54) u71 71) u118 118),Z2212,Z2212⟩,⟨Z3331,Z7702,Z3331,Z3331⟩,Z4817⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5146,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u85 Z1503 85),(R Z6757 u74 74),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2437 112),(R Z7294 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3637,Z7839,Z3637,Z3637⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5422,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),(R (R Z6943 u70 70) u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u115 Z2830 115),(R Z7452 u77 77),(R u115 Z2830 115),(R u115 Z2830 115)⟩,Z3862⟩,⟨⟨(R Z1116 u21 21),(R (R Z6030 u70 70) u71 71),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z2028 u71 71),(R (R Z7075 u71 71) u77 77),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z3147,Z7561,Z3147,Z3147⟩,Z4449⟩,⟨⟨Z1342,(R Z6310 u77 77),Z1342,Z1342⟩,⟨(R u48 Z2253 48),(R (R Z7201 u74 74) u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3417,(R (R Z7726 u54 54) u118 118),Z3417,Z3417⟩,Z4910⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),Z5202,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1547 96),(R Z6790 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2482 112),Z7364,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3686⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5565,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6986 u70 70),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7477 u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3885⟩,⟨⟨(R u85 Z1189 85),(R (R Z6102 u71 71) u74 74),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2071 112),(R Z7097 u71 71),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3226,Z7595,Z3226,Z3226⟩,Z4685⟩,⟨⟨Z1382,Z6410,Z1382,Z1382⟩,⟨Z2305,(R Z7223 u74 74),Z2305,Z2305⟩,⟨Z3465,(R (R Z7754 u54 54) u118 118),Z3465,Z3465⟩,Z4992⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5001,Z158,Z158⟩,⟨Z1398,Z6436,Z1398,Z1398⟩,⟨Z2314,(R Z7239 u74 74),Z2314,Z2314⟩,⟨Z3496,(R (R Z7760 u54 54) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z586,Z5224,Z586,Z586⟩,⟨(R u96 Z1559 96),Z6808,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u49 Z2501 49),Z7381,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3704⟩,⟨⟨Z936,Z5651,Z936,Z936⟩,⟨(R u115 Z1799 115),(R Z6995 u70 70),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨Z2991,(R Z7483 u77 77),Z2991,Z2991⟩,Z3989⟩,⟨⟨(R u32 Z1210 32),(R Z6118 u71 71),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2084,(R Z7118 u71 71),Z2084,Z2084⟩,⟨Z3248,Z7602,Z3248,Z3248⟩,Z4705⟩⟩,⟨⟨⟨Z263,Z5071,Z263,Z263⟩,⟨(R u32 Z1424 32),Z6598,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7260 u54 54) u74 74) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3539,Z7786,Z3539,Z3539⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5261,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z6872,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2647,(R Z7408 u77 77),Z2647,Z2647⟩,Z3771⟩,⟨⟨Z1010,Z5791,Z1010,Z1010⟩,⟨Z1865,(R Z7023 u70 70),Z1865,Z1865⟩,⟨(R u115 Z3034 115),Z7520,(R u115 Z3034 115),(R u115 Z3034 115)⟩,Z4161⟩,⟨⟨(R u96 Z1247 96),(R Z6168 u71 71),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2170,(R (R (R Z7140 u54 54) u71 71) u118 118),Z2170,Z2170⟩,⟨Z3318,Z7630,Z3318,Z3318⟩,Z4760⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z5126,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨Z1466,(R Z6728 u70 70),Z1466,Z1466⟩,⟨(R u48 Z2409 48),(R (R (R Z7283 u54 54) u74 74) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3596,(R (R Z7826 u54 54) u118 118),Z3596,Z3596⟩⟩,⟨⟨Z737,Z5299,Z737,Z737⟩,⟨(R u96 Z1646 96),(R (R Z6914 u70 70) u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2790,(R Z7440 u77 77),Z2790,Z2790⟩,Z3842⟩,⟨⟨Z1037,Z5978,Z1037,Z1037⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R Z7050 u71 71) u74 74),(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R (R Z1974 u70 70) u101 101) u118 118)⟩,⟨Z3104,(R (R Z7547 u54 54) u118 118),Z3104,Z3104⟩,Z4281⟩,⟨⟨Z1315,Z6239,Z1315,Z1315⟩,⟨Z2229,(R Z7182 u74 74),Z2229,Z2229⟩,⟨Z3351,Z7714,Z3351,Z3351⟩,Z4843⟩⟩,⟨⟨⟨Z531,Z5164,Z531,Z531⟩,⟨(R u32 Z1520 32),(R Z6762 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2471 48),Z7316,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3645,(R (R Z7846 u54 54) u118 118),Z3645,Z3645⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5513,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6955 u70 70),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2865,(R Z7458 u77 77),Z2865,Z2865⟩,Z3869⟩,⟨⟨Z1148,(R Z6048 u70 70),Z1148,Z1148⟩,⟨(R u48 Z2039 48),(R (R Z7081 u71 71) u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7579,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z4549⟩,⟨⟨(R Z1358 u74 74),(R (R (R Z6332 u54 54) u77 77) u118 118),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u112 Z2269 112),(R Z7209 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3433,Z7735,Z3433,Z3433⟩,Z4921⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5043,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1402,(R (R Z6514 u54 54) u118 118),Z1402,Z1402⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z7244 u74 74),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3505,Z7764,Z3505,Z3505⟩⟩,⟨⟨Z600,Z5236,Z600,Z600⟩,⟨(R u32 Z1573 32),Z6833,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u115 (R u113 Z2604 113) 115),(R (R Z7391 u54 54) u118 118),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,Z3719⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5695,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1821,(R Z6999 u70 70),Z1821,Z1821⟩,⟨(R (R Z2997 u114 114) u121 121),Z7491,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4017⟩,⟨⟨(R u32 Z1218 32),(R Z6134 u71 71),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,(R Z7124 u71 71),Z2110,Z2110⟩,⟨Z3261,Z7614,Z3261,Z3261⟩,Z4734⟩⟩,⟨⟨⟨Z308,Z5097,Z308,Z308⟩,⟨(R u32 Z1431 32),Z6666,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2378 112),(R Z7264 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3555,(R (R Z7790 u54 54) u118 118),Z3555,Z3555⟩⟩,⟨⟨Z678,Z5265,Z678,Z678⟩,⟨(R u96 Z1606 96),Z6882,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7414 u77 77),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3794⟩,⟨⟨Z1015,Z5816,Z1015,Z1015⟩,⟨(R u37 Z1874 37),(R (R (R Z7027 u54 54) u70 70) u118 118),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z3044,(R (R Z7526 u54 54) u118 118),Z3044,Z3044⟩,Z4181⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R Z6182 u74 74),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2189,(R Z7154 u71 71),Z2189,Z2189⟩,⟨Z3322,(R (R Z7692 u54 54) u118 118),Z3322,Z3322⟩,Z4773⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5138,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1482,(R (R (R Z6743 u54 54) u71 71) u118 118),Z1482,Z1482⟩,⟨(R u112 Z2430 112),(R Z7287 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3616,Z7830,Z3616,Z3616⟩⟩,⟨⟨Z747,Z5305,Z747,Z747⟩,⟨(R u96 Z1650 96),(R Z6928 u70 70),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2807,(R Z7444 u77 77),Z2807,Z2807⟩,Z3854⟩,⟨⟨Z1041,Z6002,Z1041,Z1041⟩,⟨(R u37 Z1990 37),(R Z7059 u71 71),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z3109,Z7551,Z3109,Z3109⟩,Z4349⟩,⟨⟨Z1328,Z6290,Z1328,Z1328⟩,⟨Z2236,(R (R Z7188 u74 74) u77 77),Z2236,Z2236⟩,⟨Z3384,(R (R Z7718 u54 54) u118 118),Z3384,Z3384⟩,Z4875⟩⟩,⟨⟨⟨Z544,Z5183,Z544,Z544⟩,⟨(R u32 Z1530 32),Z6775,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2475 112),Z7346,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3656⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5540,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6964 u70 70),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2891,(R (R (R Z7469 u54 54) u77 77) u118 118),Z2891,Z2891⟩,Z3877⟩,⟨⟨(R Z1170 u21 21),(R Z6074 u70 70),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u48 Z2050 48),(R Z7086 u71 71),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3182 u54 54),Z7586,(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z4601⟩,⟨⟨Z1369,(R Z6342 u77 77),Z1369,Z1369⟩,⟨(R u112 Z2280 112),(R Z7213 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3439,Z7739,Z3439,Z3439⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨Z187,Z5061,Z187,Z187⟩,⟨Z1409,Z6546,Z1409,Z1409⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z7251 u74 74),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3510,Z7768,Z3510,Z3510⟩⟩,⟨⟨Z616,Z5252,Z616,Z616⟩,⟨(R u32 Z1577 32),Z6850,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z7398 u77 77),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3760⟩,⟨⟨Z989,Z5727,Z989,Z989⟩,⟨Z1828,(R Z7005 u70 70),Z1828,Z1828⟩,⟨Z3009,(R (R Z7496 u54 54) u118 118),Z3009,Z3009⟩,Z4045⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z6150 u54 54) u71 71) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,(R Z7131 u71 71),Z2136,Z2136⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7619,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4746⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5107,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),(R (R Z6688 u54 54) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2389 112),(R Z7275 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3564,(R (R Z7818 u54 54) u118 118),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u77 77),Z5277,(R (R (R Z718 u70 70) u74 74) u77 77),(R (R (R Z718 u70 70) u74 74) u77 77)⟩,⟨(R u32 Z1628 32),(R (R Z6894 u70 70) u71 71),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2672,(R Z7419 u77 77),Z2672,Z2672⟩,Z3821⟩,⟨⟨Z1021,(R Z5883 u71 71),Z1021,Z1021⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),(R Z7032 u70 70),(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨Z3054,Z7530,Z3054,Z3054⟩,Z4209⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z6210 u74 74),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2205,(R Z7160 u71 71),Z2205,Z2205⟩,⟨Z3326,Z7699,Z3326,Z3326⟩,Z4787⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5143,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1490 u21 21),(R Z6751 u74 74),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2434 112),(R Z7291 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3620,(R (R Z7835 u54 54) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R Z773 u77 77),Z5357,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1654 96),(R (R Z6939 u70 70) u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2821,(R Z7449 u77 77),Z2821,Z2821⟩,Z3858⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z6016,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R (R Z2025 u71 71) u101 101),(R (R Z7069 u71 71) u77 77),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R Z3126 u57 57),(R (R Z7558 u54 54) u118 118),(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4401⟩,⟨⟨Z1337,(R Z6305 u77 77),Z1337,Z1337⟩,⟨(R u48 Z2243 48),(R (R (R (R Z7197 u54 54) u74 74) u77 77) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3397,(R (R Z7723 u54 54) u118 118),Z3397,Z3397⟩,Z4900⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z5189,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1534 32),(R Z6784 u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2479 112),Z7358,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3666⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5562,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1765,(R Z6970 u70 70),Z1765,Z1765⟩,⟨Z2959,(R (R (R Z7474 u54 54) u77 77) u118 118),Z2959,Z2959⟩,Z3881⟩,⟨⟨(R u85 Z1178 85),(R Z6088 u70 70),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u112 Z2065 112),(R Z7093 u71 71),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3210 u118 118),(R (R Z7592 u54 54) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z4645⟩,⟨⟨Z1376,Z6378,Z1376,Z1376⟩,⟨Z2295,(R Z7220 u74 74),Z2295,Z2295⟩,⟨Z3452,Z7751,Z3452,Z3452⟩,Z4946⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5067,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1413,(R (R Z6582 u54 54) u118 118),Z1413,Z1413⟩,⟨(R u48 Z2352 48),(R Z7255 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3531,Z7781,Z3531,Z3531⟩⟩,⟨⟨Z628,Z5257,Z628,Z628⟩,⟨(R u32 Z1581 32),(R (R Z6864 u54 54) u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u115 Z2626 115),(R Z7404 u77 77),(R u115 Z2626 115),(R u115 Z2626 115)⟩,Z3764⟩,⟨⟨Z995,Z5744,Z995,Z995⟩,⟨Z1847,(R Z7016 u70 70),Z1847,Z1847⟩,⟨(R (R Z3023 u51 51) u57 57),Z7512,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4121⟩,⟨⟨(R u96 Z1241 96),(R Z6162 u71 71),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2156,(R Z7135 u71 71),Z2156,Z2156⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7624 u54 54) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4754⟩⟩,⟨⟨⟨Z375,Z5119,Z375,Z375⟩,⟨(R u96 Z1452 96),Z6710,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2404 48),(R Z7279 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3575,Z7822,Z3575,Z3575⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5288,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u32 Z1642 32),(R (R Z6907 u70 70) u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u49 Z2692 49),(R Z7435 u77 77),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3829⟩,⟨⟨Z1029,(R Z5962 u74 74),Z1029,Z1029⟩,⟨Z1924,(R (R Z7043 u71 71) u74 74),Z1924,Z1924⟩,⟨Z3078,Z7536,Z3078,Z3078⟩,Z4237⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z6226 u74 74),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2219,(R (R (R Z7166 u54 54) u71 71) u118 118),Z2219,Z2219⟩,⟨Z3333,Z7703,Z3333,Z3333⟩,Z4818⟩⟩,⟨⟨⟨Z512,Z5147,Z512,Z512⟩,⟨Z1505,(R Z6758 u74 74),Z1505,Z1505⟩,⟨(R u48 Z2457 48),(R Z7301 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3639,Z7842,Z3639,Z3639⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5459,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),(R Z6946 u70 70),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u115 Z2831 115),(R Z7454 u77 77),(R u115 Z2831 115),(R u115 Z2831 115)⟩,Z3863⟩,⟨⟨(R (R Z1117 u21 21) u54 54),(R (R Z6034 u70 70) u74 74),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R (R Z2029 u71 71) u101 101),(R (R Z7076 u71 71) u77 77),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7562,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z4493⟩,⟨⟨(R Z1354 u74 74),(R Z6314 u77 77),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u48 Z2255 48),(R Z7202 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3420,Z7727,Z3420,Z3420⟩,Z4911⟩⟩,⟨⟨⟨Z565,Z5203,Z565,Z565⟩,⟨(R u96 Z1549 96),(R Z6792 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2483 112),Z7366,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3697⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5580,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z6987 u54 54) u70 70) u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7478 u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3886⟩,⟨⟨(R Z1199 u71 71),(R Z6106 u71 71),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u112 Z2073 112),(R Z7100 u71 71),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3228,Z7596,Z3228,Z3228⟩,Z4689⟩,⟨⟨Z1388,Z6414,Z1388,Z1388⟩,⟨(R u37 Z2310 37),(R Z7224 u74 74),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3488,Z7755,Z3488,Z3488⟩,Z4994⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5007,Z159,Z159⟩,⟨Z1399,Z6442,Z1399,Z1399⟩,⟨(R u37 Z2315 37),(R Z7241 u74 74),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3498,(R (R Z7761 u54 54) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z588,Z5227,Z588,Z588⟩,⟨(R u96 Z1560 96),Z6811,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z7384,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3706⟩,⟨⟨Z941,Z5658,Z941,Z941⟩,⟨(R u115 Z1808 115),(R (R (R Z6996 u54 54) u70 70) u118 118),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7484 u77 77),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3993⟩,⟨⟨(R u32 Z1212 32),(R Z6119 u71 71),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7119 u71 71),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3252,Z7603,Z3252,Z3252⟩,Z4717⟩⟩,⟨⟨⟨Z267,Z5072,Z267,Z267⟩,⟨(R u32 Z1425 32),Z6638,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2375 112),(R Z7261 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3540,(R (R Z7787 u54 54) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5262,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),Z6873,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2648,(R Z7409 u77 77),Z2648,Z2648⟩,Z3773⟩,⟨⟨Z1011,Z5801,Z1011,Z1011⟩,⟨Z1867,(R Z7024 u70 70),Z1867,Z1867⟩,⟨Z3035,Z7522,Z3035,Z3035⟩,Z4169⟩,⟨⟨Z1250,(R Z6170 u74 74),Z1250,Z1250⟩,⟨(R Z2184 u74 74),(R Z7141 u71 71),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3319,Z7688,Z3319,Z3319⟩,Z4763⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z5127,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨Z1472,(R Z6730 u70 70),Z1472,Z1472⟩,⟨(R u48 Z2411 48),(R (R (R Z7284 u54 54) u74 74) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3613,Z7827,Z3613,Z3613⟩⟩,⟨⟨Z738,Z5302,Z738,Z738⟩,⟨(R u96 Z1647 96),(R (R Z6916 u70 70) u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2795,(R Z7441 u77 77),Z2795,Z2795⟩,Z3847⟩,⟨⟨Z1038,Z5986,Z1038,Z1038⟩,⟨(R (R Z1976 u70 70) u118 118),(R (R Z7052 u71 71) u74 74),(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨Z3105,Z7548,Z3105,Z3105⟩,Z4293⟩,⟨⟨Z1316,Z6242,Z1316,Z1316⟩,⟨Z2230,(R (R (R Z7183 u54 54) u74 74) u118 118),Z2230,Z2230⟩,⟨Z3352,Z7715,Z3352,Z3352⟩,Z4854⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),Z5167,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),(R Z6764 u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2472 112),Z7318,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3647,(R (R Z7848 u54 54) u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5524,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6958 u70 70),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R Z2866 u54 54),(R Z7459 u77 77),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3871⟩,⟨⟨Z1154,(R Z6050 u70 70),Z1154,Z1154⟩,⟨(R u48 Z2041 48),(R Z7082 u71 71),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3158,Z7581,Z3158,Z3158⟩,Z4557⟩,⟨⟨(R Z1359 u74 74),(R Z6334 u77 77),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2273 112),(R (R (R Z7210 u54 54) u74 74) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3434,(R (R Z7736 u54 54) u118 118),Z3434,Z3434⟩,Z4923⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5046,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1403,(R (R Z6515 u54 54) u118 118),Z1403,Z1403⟩,⟨(R Z2344 u77 77),(R Z7246 u74 74),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3506,Z7765,Z3506,Z3506⟩⟩,⟨⟨(R Z612 u74 74),Z5242,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1574 32),(R (R Z6834 u54 54) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z7392,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3756⟩,⟨⟨Z967,Z5697,Z967,Z967⟩,⟨Z1822,(R Z7000 u70 70),Z1822,Z1822⟩,⟨Z2999,Z7492,Z2999,Z2999⟩,Z4025⟩,⟨⟨(R u32 Z1219 32),(R Z6136 u71 71),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7125 u71 71),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3262,Z7615,Z3262,Z3262⟩,Z4740⟩⟩,⟨⟨⟨Z309,Z5102,Z309,Z309⟩,⟨(R u32 Z1432 32),(R (R Z6676 u54 54) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2385 112),(R Z7272 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3559,Z7792,Z3559,Z3559⟩⟩,⟨⟨Z679,Z5266,Z679,Z679⟩,⟨(R u96 Z1607 96),(R (R Z6885 u70 70) u71 71),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u115 Z2660 115),(R Z7416 u77 77),(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3799⟩,⟨⟨Z1016,Z5828,Z1016,Z1016⟩,⟨(R u37 Z1879 37),(R (R (R Z7029 u54 54) u70 70) u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u115 Z3045 115),Z7527,(R u115 Z3045 115),(R u115 Z3045 115)⟩,Z4185⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R Z6190 u74 74),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2200,(R Z7156 u71 71),Z2200,Z2200⟩,⟨Z3323,Z7693,Z3323,Z3323⟩,Z4775⟩⟩,⟨⟨⟨Z471,Z5140,Z471,Z471⟩,⟨Z1485,(R Z6747 u71 71),Z1485,Z1485⟩,⟨(R u112 Z2431 112),(R Z7288 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3617,Z7832,Z3617,Z3617⟩⟩,⟨⟨Z749,Z5306,Z749,Z749⟩,⟨(R u96 Z1651 96),(R (R Z6932 u70 70) u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2810 u51 51),(R Z7446 u77 77),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3855⟩,⟨⟨(R u85 Z1070 85),Z6006,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1993 37),(R (R (R Z7063 u54 54) u71 71) u118 118),(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z3113,(R (R Z7552 u54 54) u118 118),Z3113,Z3113⟩,Z4365⟩,⟨⟨Z1329,(R Z6294 u77 77),Z1329,Z1329⟩,⟨Z2237,(R (R Z7191 u74 74) u77 77),Z2237,Z2237⟩,⟨Z3385,Z7719,Z3385,Z3385⟩,Z4878⟩⟩,⟨⟨⟨Z548,Z5184,Z548,Z548⟩,⟨(R u32 Z1531 32),(R Z6779 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2476 112),Z7347,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5541,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6965 u70 70),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R Z2892 u118 118),(R Z7470 u77 77),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3878⟩,⟨⟨(R Z1172 u21 21),(R Z6076 u70 70),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u112 Z2058 112),(R Z7088 u71 71),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3184 u54 54),Z7588,(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z4625⟩,⟨⟨Z1371,(R Z6346 u77 77),Z1371,Z1371⟩,⟨(R u112 Z2281 112),(R Z7214 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3443,Z7740,Z3443,Z3443⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5062,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1410,(R (R Z6550 u54 54) u118 118),Z1410,Z1410⟩,⟨(R u48 Z2349 48),(R (R (R Z7252 u54 54) u74 74) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3512,(R (R Z7777 u54 54) u118 118),Z3512,Z3512⟩⟩,⟨⟨(R Z617 u74 74),Z5253,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1578 32),(R (R Z6851 u54 54) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R Z7400 u77 77),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3761⟩,⟨⟨Z990,Z5733,Z990,Z990⟩,⟨Z1834,(R Z7006 u70 70),Z1834,Z1834⟩,⟨Z3018,Z7497,Z3018,Z3018⟩,Z4049⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z6152 u54 54) u71 71) u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2144,(R (R (R Z7132 u54 54) u71 71) u118 118),Z2144,Z2144⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7620,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4750⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5110,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),Z6694,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2390 112),(R Z7276 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3566,Z7819,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),Z5280,(R (R (R Z719 u70 70) u74 74) u77 77),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨(R u32 Z1629 32),(R (R Z6895 u70 70) u71 71),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2673,(R Z7421 u77 77),Z2673,Z2673⟩,Z3823⟩,⟨⟨Z1023,(R Z5887 u74 74),Z1023,Z1023⟩,⟨(R u37 (R (R Z1894 u5 5) u33 33) 37),(R (R Z7037 u71 71) u74 74),(R u37 (R (R Z1894 u5 5) u33 33) 37),(R u37 (R (R Z1894 u5 5) u33 33) 37)⟩,⟨Z3067,Z7532,Z3067,Z3067⟩,Z4221⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R (R (R Z6214 u54 54) u74 74) u118 118),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2206,(R Z7161 u71 71),Z2206,Z2206⟩,⟨Z3327,(R (R Z7700 u54 54) u118 118),Z3327,Z3327⟩,Z4799⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z5144,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u85 Z1497 85),(R Z6754 u74 74),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2435 112),(R Z7292 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3632,(R (R Z7836 u54 54) u118 118),Z3632,Z3632⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5368,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1655 96),(R (R (R (R Z6941 u54 54) u70 70) u77 77) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2822,(R Z7450 u77 77),Z2822,Z2822⟩,Z3860⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z6022,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z2026 u71 71) u101 101),(R (R Z7071 u71 71) u77 77),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨(R Z3131 u57 57),(R (R Z7559 u54 54) u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4405⟩,⟨⟨Z1338,(R Z6306 u77 77),Z1338,Z1338⟩,⟨(R u48 Z2247 48),(R (R Z7198 u74 74) u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3399,(R (R Z7724 u54 54) u118 118),Z3399,Z3399⟩,Z4904⟩⟩,⟨⟨⟨(R Z561 u73 73),Z5196,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1535 32),(R Z6787 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2480 112),Z7360,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3668⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5563,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6982 u70 70),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7475 u77 77),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3882⟩,⟨⟨(R u85 Z1185 85),(R Z6094 u70 70),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2067 112),(R Z7094 u71 71),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3211,Z7593,Z3211,Z3211⟩,Z4673⟩,⟨⟨Z1380,(R (R Z6384 u54 54) u118 118),Z1380,Z1380⟩,⟨Z2302,(R Z7221 u74 74),Z2302,Z2302⟩,⟨Z3456,Z7752,Z3456,Z3456⟩,Z4971⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z5068,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1418 32),(R (R Z6584 u54 54) u118 118),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2360 48),(R Z7256 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3533,(R (R Z7782 u54 54) u118 118),Z3533,Z3533⟩⟩,⟨⟨Z634,Z5258,Z634,Z634⟩,⟨(R u32 Z1582 32),Z6866,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2628,(R Z7405 u77 77),Z2628,Z2628⟩,Z3765⟩,⟨⟨Z997,Z5745,Z997,Z997⟩,⟨Z1848,(R (R (R Z7017 u54 54) u70 70) u118 118),Z1848,Z1848⟩,⟨(R (R Z3025 u51 51) u57 57),Z7513,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4129⟩,⟨⟨(R u96 Z1242 96),(R Z6163 u71 71),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2162,(R Z7136 u71 71),Z2162,Z2162⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7625 u54 54) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z4755⟩⟩,⟨⟨⟨Z377,Z5122,Z377,Z377⟩,⟨(R u96 Z1456 96),(R (R Z6714 u70 70) u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2405 48),(R Z7280 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3577,(R (R Z7823 u54 54) u118 118),Z3577,Z3577⟩⟩,⟨⟨Z724,Z5291,Z724,Z724⟩,⟨(R u96 Z1643 96),(R (R Z6911 u70 70) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u49 (R u37 Z2693 37) 49),(R Z7437 u77 77),(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩,Z3830⟩,⟨⟨Z1030,Z5966,Z1030,Z1030⟩,⟨(R u37 Z1931 37),(R (R Z7044 u71 71) u74 74),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z3099,Z7537,Z3099,Z3099⟩,Z4241⟩,⟨⟨Z1307,(R Z6230 u74 74),Z1307,Z1307⟩,⟨Z2224,(R Z7169 u71 71),Z2224,Z2224⟩,⟨Z3335,Z7704,Z3335,Z3335⟩,Z4821⟩⟩,⟨⟨⟨Z518,Z5152,Z518,Z518⟩,⟨(R u85 Z1507 85),(R (R (R Z6759 u54 54) u74 74) u118 118),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2458 48),Z7307,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3641,(R (R Z7843 u54 54) u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5480,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1712,(R Z6948 u70 70),Z1712,Z1712⟩,⟨Z2833,(R Z7455 u77 77),Z2833,Z2833⟩,Z3864⟩,⟨⟨(R u85 Z1122 85),(R Z6038 u70 70),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2030,(R (R Z7078 u71 71) u77 77),Z2030,Z2030⟩,⟨(R (R Z3153 u117 117) u121 121),Z7563,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z4529⟩,⟨⟨Z1355,(R Z6322 u77 77),Z1355,Z1355⟩,⟨(R u48 Z2259 48),(R Z7205 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3424,Z7728,Z3424,Z3424⟩,Z4912⟩⟩,⟨⟨⟨Z567,Z5211,Z567,Z567⟩,⟨(R u96 Z1556 96),Z6793,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2484 112),Z7377,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3699⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5603,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6988 u70 70),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2984,(R (R (R Z7479 u54 54) u77 77) u118 118),Z2984,Z2984⟩,Z3973⟩,⟨⟨Z1201,(R (R Z6110 u71 71) u77 77),Z1201,Z1201⟩,⟨(R u112 Z2074 112),(R (R (R Z7102 u54 54) u71 71) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3234,Z7598,Z3234,Z3234⟩,Z4693⟩,⟨⟨Z1389,Z6422,Z1389,Z1389⟩,⟨Z2311,(R Z7225 u74 74),Z2311,Z2311⟩,⟨Z3489,Z7757,Z3489,Z3489⟩,Z4996⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21159 ok21159)
