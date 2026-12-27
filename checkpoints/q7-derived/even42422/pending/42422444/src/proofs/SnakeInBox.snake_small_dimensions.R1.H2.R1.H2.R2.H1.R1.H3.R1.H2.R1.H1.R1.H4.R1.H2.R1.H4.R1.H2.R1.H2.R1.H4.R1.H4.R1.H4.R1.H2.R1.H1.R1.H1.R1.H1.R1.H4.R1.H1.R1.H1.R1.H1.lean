import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s11907 : Store4 := (node (node (node (node (node (lf 1204363) (lf 130305886871693) (lf 135249326424076) (lf 1204363)) (node (lf 999887088878010510) (lf 9076798002144061571222) (lf 11140382756) (lf 999887088878010510)) (node (lf 131403384938639) (lf 1941613) (lf 131403384938639) (lf 131403384938639)) (node (lf 1126004373065261226) (lf 3514795) (lf 1126004373065261226) (lf 1126004373065261226))) (node (node (lf 13624254603) (lf 131406606491851) (lf 9076563774274997141518) (lf 13624254603)) (node (lf 11678318759) (lf 67626072629275) (lf 16778215460) (lf 11678318759)) (node (lf 102266662445202) (lf 62129856946281) (lf 102266662445202) (lf 102266662445202)) (node (lf 12819292319) (lf 10804822036) (lf 12819292319) (lf 12819292319))) (node (node (lf 1187857) (lf 5772050515) (lf 909818389160312852) (lf 1187857)) (node (lf 32438747504683) (lf 16980353237) (lf 137450362978346) (lf 32438747504683)) (node (lf 135802102669479) (lf 136905775308983) (lf 135802102669479) (lf 135802102669479)) (node (lf 1630279) (lf 9002686722688942260232) (lf 1630279) (lf 1630279))) (node (node (lf 87421443301523) (lf 134154915848402) (lf 10066542614) (lf 87421443301523)) (node (lf 1062952877965025450) (lf 1810641) (lf 137453047332946) (lf 1062952877965025450)) (node (lf 12416524441) (lf 138555311210682) (lf 12416524441) (lf 12416524441)) (node (lf 1044949476249747592) (lf 765688905285664780) (lf 1044949476249747592) (lf 1044949476249747592)))) (node (node (node (lf 303113) (lf 1695823) (lf 9529622542) (lf 303113)) (node (lf 1319069) (lf 14564384969) (lf 11945787428) (lf 1319069)) (node (lf 11879702697) (lf 16980484269) (lf 11879702697) (lf 11879702697)) (node (lf 16980091067) (lf 3391829) (lf 16980091067) (lf 16980091067))) (node (node (lf 112711552966797) (lf 131405532684431) (lf 82465788182548) (lf 112711552966797)) (node (lf 26940786663461) (lf 122610245066955) (lf 108862791794726) (lf 26940786663461)) (node (lf 64324987412501) (lf 9445818464106941382832) (lf 64324987412501) (lf 64324987412501)) (node (lf 96718788214909369626001440) (lf 2105364) (lf 96718788214909369626001440) (lf 96718788214909369626001440))) (node (node (lf 7674638256168252850312) (lf 120410953375891) (lf 909824986230177812) (lf 7674638256168252850312)) (node (lf 102266259734699) (lf 14967070927) (lf 130853829984306) (lf 102266259734699)) (node (lf 135802505322647) (lf 136356019486902) (lf 135802505322647) (lf 135802505322647)) (node (lf 5772001351) (lf 909801896485879816) (lf 5772001351) (lf 5772001351))) (node (node (lf 963870386419851410) (lf 48934106587207) (lf 97866601611286) (lf 963870386419851410)) (node (lf 61026049810471) (lf 1941737) (lf 61026049810471) (lf 61026049810471)) (node (lf 32439015923739) (lf 9445872510601273245884) (lf 32439015923739) (lf 32439015923739)) (node (lf 6040420427) (lf 945832893064839180) (lf 6040420427) (lf 6040420427)))) (node (node (node (lf 1122313) (lf 43435743043599) (lf 765690004797341710) (lf 1122313)) (node (lf 3557138469) (lf 16711885013) (lf 13288128548) (lf 3557138469)) (node (lf 16174686377) (lf 61580100878382) (lf 16174686377) (lf 16174686377)) (node (lf 12684992669) (lf 3490145) (lf 12684992669) (lf 12684992669))) (node (node (lf 918828892453732493) (lf 14027448525) (lf 91262015537172) (lf 918828892453732493)) (node (lf 128104984289447) (lf 1126021967399051466) (lf 8707773021182350671910) (lf 128104984289447)) (node (lf 134153036562613) (lf 68177573347380) (lf 134153036562613) (lf 134153036562613)) (node (lf 1564833) (lf 76974940848136) (lf 1564833) (lf 1564833))) (node (node (lf 115460667523219) (lf 119861130453138) (lf 14093533204) (lf 115460667523219)) (node (lf 1417261) (lf 17114587351) (lf 115462277578826) (lf 1417261)) (node (lf 9076653869361651826838) (lf 9445854497302812229816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14362984647) (lf 97865662087176) (lf 14362984647) (lf 14362984647))) (node (node (lf 972865490711134344) (lf 65426780905495) (lf 134150485868566) (lf 972865490711134344)) (node (lf 131403519221931) (lf 1908841) (lf 131403519221931) (lf 131403519221931)) (node (lf 103916399648939) (lf 140204578824415) (lf 103916399648939) (lf 103916399648939)) (node (lf 113263389532298) (lf 891789696731217932) (lf 113263389532298) (lf 113263389532298)))) (node (node (node (lf 109961364504713) (lf 131405666967751) (lf 9529753614) (lf 109961364504713)) (node (lf 3624206375) (lf 1794139) (lf 15838576676) (lf 3624206375)) (node (lf 3892756531) (lf 139654084813006) (lf 3892756531) (lf 3892756531)) (node (lf 12819325103) (lf 8855337967672552390696) (lf 12819325103) (lf 12819325103))) (node (node (lf 113811198828687) (lf 14027432137) (lf 111055640756244) (lf 113811198828687)) (node (lf 1044936280432255142) (lf 14832853197) (lf 111062083518506) (lf 1044936280432255142)) (node (lf 65424633258007) (lf 2023543) (lf 65424633258007) (lf 65424633258007)) (node (lf 1515697) (lf 945830694041583624) (lf 1515697) (lf 1515697))) (node (node (lf 1237015) (lf 12544200349672429731860) (lf 16375513108) (lf 1237015)) (node (lf 103915460059277) (lf 1827037) (lf 137452510462026) (lf 103915460059277)) (node (lf 12416639145) (lf 69277487677498) (lf 12416639145) (lf 12416639145)) (node (lf 114912455614601) (lf 135249057988616) (lf 114912455614601) (lf 114912455614601))) (node (node (lf 49481915793435) (lf 122609976631495) (lf 11408850970) (lf 49481915793435)) (node (lf 96218744414351) (lf 16712016041) (lf 96218744414351) (lf 96218744414351)) (node (lf 138001528610995) (lf 2105599) (lf 138001528610995) (lf 138001528610995)) (node (lf 59929625469003) (lf 111060070252556) (lf 59929625469003) (lf 59929625469003))))) (node (node (node (node (lf 1196170) (lf 130306960629901) (lf 78067741655054) (lf 1196170)) (node (lf 999903581619609750) (lf 9076798002144061472918) (lf 909818389160312868) (lf 999903581619609750)) (node (lf 131404458745999) (lf 61579966644268) (lf 131404458745999) (lf 131404458745999)) (node (lf 12685107381) (lf 3506497) (lf 12685107381) (lf 12685107381))) (node (node (lf 11476787339) (lf 122609439694991) (lf 111060204470286) (lf 11476787339)) (node (lf 12215189671) (lf 121510733439179) (lf 1044946171204288548) (lf 12215189671)) (node (lf 102266796662930) (lf 132507192107241) (lf 102266796662930) (lf 102266796662930)) (node (lf 17114325175) (lf 270356) (lf 17114325175) (lf 17114325175))) (node (node (lf 79724190736521) (lf 6040485971) (lf 11408850964) (lf 79724190736521)) (node (lf 3087368235) (lf 16980353229) (lf 108863597101106) (lf 3087368235)) (node (lf 105015642841255) (lf 140204310192311) (lf 105015642841255) (lf 105015642841255)) (node (lf 47834058006599) (lf 74769206820872) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 963857191877664914) (lf 134155184283858) (lf 10066624534) (lf 963857191877664914)) (node (lf 1062952877965025420) (lf 1810593) (lf 137454523727976) (lf 1062952877965025420)) (node (lf 16711622825) (lf 139654822838458) (lf 16711622825) (lf 16711622825)) (node (lf 1044953874296258696) (lf 801717702841499660) (lf 1044953874296258696) (lf 1044953874296258696)))) (node (node (node (lf 172045) (lf 44535523139655) (lf 675618011847245838) (lf 172045)) (node (lf 1319065) (lf 16711885015) (lf 891810587452260388) (lf 1319065)) (node (lf 16174686383) (lf 15906480301) (lf 16174686383) (lf 16174686383)) (node (lf 12685058221) (lf 3473749) (lf 12685058221) (lf 12685058221))) (node (node (lf 774704907479523466) (lf 8781650092566125297862) (lf 10066509844) (lf 774704907479523466)) (node (lf 57727112241189) (lf 138003676356819) (lf 111061815083046) (lf 57727112241189)) (node (lf 134702859460787) (lf 9445818463007429755056) (lf 134702859460787) (lf 134702859460787)) (node (lf 1564861) (lf 1318948) (lf 1564861) (lf 1564861))) (node (node (lf 12013723795) (lf 119861130461395) (lf 945853783786012692) (lf 12013723795)) (node (lf 95669055742090) (lf 17114587355) (lf 134152364916786) (lf 95669055742090)) (node (lf 135801968320663) (lf 139654554370230) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211393167559) (lf 945830694041714696) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 13745439023113) (lf 65426781003847) (lf 108861718052886) (lf 13745439023113)) (node (lf 61026049810447) (lf 2007273) (lf 61026049810447) (lf 61026049810447)) (node (lf 67623924949035) (lf 2089087) (lf 67623924949035) (lf 67623924949035)) (node (lf 6040436811) (lf 82472767504396) (lf 6040436811) (lf 6040436811)))) (node (node (node (lf 110512261177481) (lf 61028197556239) (lf 747675606019506190) (lf 110512261177481)) (node (lf 28590255439909) (lf 14564368537) (lf 13556596772) (lf 28590255439909)) (node (lf 1466419) (lf 69276682272814) (lf 1466419) (lf 1466419)) (node (lf 16980091053) (lf 3482023) (lf 16980091053) (lf 16980091053))) (node (node (lf 1171471) (lf 14027448521) (lf 97859890610196) (lf 1171471)) (node (lf 101716168335497) (lf 1126020867820241098) (lf 9002920926362240368678) (lf 101716168335497)) (node (lf 1499191) (lf 16712114389) (lf 1499191) (lf 1499191)) (node (lf 1548473) (lf 675614712372822024) (lf 1548473) (lf 1548473))) (node (node (lf 1946361877) (lf 64327403610195) (lf 15570108436) (lf 1946361877)) (node (lf 24741897609229) (lf 17114587343) (lf 129755928952906) (lf 24741897609229)) (node (lf 9076653868811560468630) (lf 9445854497302006923448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1646665) (lf 115457848393736) (lf 1646665) (lf 1646665))) (node (node (lf 972878685320454294) (lf 119311441748167) (lf 137449020801046) (lf 972878685320454294)) (node (lf 131403519221927) (lf 65978214719560) (lf 131403519221927) (lf 131403519221927)) (node (lf 138001394393267) (lf 9445881521099733975230) (lf 138001394393267) (lf 138001394393267)) (node (lf 119860459298954) (lf 91268860657676) (lf 119860459298954) (lf 119860459298954)))) (node (node (node (lf 109962438246537) (lf 122609439695047) (lf 1107963581577854990) (lf 109962438246537)) (node (lf 3624255527) (lf 67626072694859) (lf 15972810788) (lf 3624255527)) (node (lf 102816619585683) (lf 139654084812974) (lf 102816619585683) (lf 102816619585683)) (node (lf 12819325087) (lf 7379517383576880857140) (lf 12819325087) (lf 12819325087))) (node (node (lf 783713206245908618) (lf 16174948553) (lf 115454224138260) (lf 783713206245908618)) (node (lf 1044931881915957384) (lf 16980353243) (lf 115460130095146) (lf 1044931881915957384)) (node (lf 65424633159703) (lf 66528440148023) (lf 65424633159703) (lf 65424633159703)) (node (lf 1515681) (lf 675614712641273864) (lf 1515681) (lf 1515681))) (node (node (lf 29688827412503) (lf 12544308438262711230484) (lf 16509747220) (lf 29688827412503)) (node (lf 130303739125901) (lf 1827033) (lf 127557442535506) (lf 130303739125901)) (node (lf 12416639129) (lf 140204578660539) (lf 12416639129) (lf 12416639129)) (node (lf 128107668906183) (lf 137448081276936) (lf 128107668906183) (lf 128107668906183))) (node (node (lf 49481915809819) (lf 135804116164807) (lf 11945787418) (lf 49481915809819)) (node (lf 131403384971431) (lf 15638012073) (lf 131403384971431) (lf 131403384971431)) (node (lf 138001528610987) (lf 2105597) (lf 138001528610987) (lf 138001528610987)) (node (lf 12249124504285802504204) (lf 127552744914956) (lf 12249124504285802504204) (lf 12249124504285802504204))))) (node (node (node (node (lf 106505) (lf 1062970472298815690) (lf 765690004797292558) (lf 106505)) (node (lf 999903581619609742) (lf 5973385289) (lf 11408850980) (lf 999903581619609742)) (node (lf 8781505959783715651726) (lf 16980517101) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12685107373) (lf 3457353) (lf 12685107373) (lf 12685107373))) (node (node (lf 13624270987) (lf 131405532717199) (lf 127552879132686) (lf 13624270987)) (node (lf 12215238823) (lf 138003542139091) (lf 7453250308979743342630) (lf 12215238823)) (node (lf 29140480991253) (lf 9445818464107210014928) (lf 29140480991253) (lf 29140480991253)) (node (lf 12819226783) (lf 1318932) (lf 12819226783) (lf 12819226783))) (node (node (lf 97316510998665) (lf 6040502355) (lf 11945787412) (lf 97316510998665)) (node (lf 3892674603) (lf 14832738461) (lf 111062620389426) (lf 3892674603)) (node (lf 100617327796375) (lf 139654621749462) (lf 100617327796375) (lf 100617327796375)) (node (lf 5235081287) (lf 9127018504) (lf 5235081287) (lf 5235081287))) (node (node (lf 963870386017198226) (lf 134155184308437) (lf 91269531746326) (lf 963870386017198226)) (node (lf 1433647) (lf 1777873) (lf 135255768875116) (lf 1433647)) (node (lf 1531963) (lf 2072701) (lf 1531963) (lf 1531963)) (node (lf 1663051) (lf 9395404812) (lf 1663051) (lf 1663051)))) (node (node (node (lf 303117) (lf 52232104534087) (lf 78067741704206) (lf 303117)) (node (lf 1319057) (lf 14564384921) (lf 909824986230177828) (lf 1319057)) (node (lf 11879686313) (lf 1135039063399170220) (lf 11879686313) (lf 11879686313)) (node (lf 12685058205) (lf 3408225) (lf 12685058205) (lf 12685058205))) (node (node (lf 918820095555379338) (lf 8781650092566125297806) (lf 2416132116) (lf 918820095555379338)) (node (lf 57727112241161) (lf 138003676356811) (lf 115459861659686) (lf 57727112241161)) (node (lf 134152768102578) (lf 2007157) (lf 134152768102578) (lf 134152768102578)) (node (lf 1564857) (lf 2105380) (lf 1564857) (lf 1564857))) (node (node (lf 14161207443) (lf 117661972979858) (lf 13288128532) (lf 14161207443)) (node (lf 102266125508746) (lf 14967070879) (lf 137450899849266) (lf 102266125508746)) (node (lf 9076653869361651925142) (lf 2039929) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13826064583) (lf 91268592222216) (lf 13826064583) (lf 13826064583))) (node (node (lf 119307280507017) (lf 47834326425623) (lf 111060741341206) (lf 119307280507017)) (node (lf 61026049777679) (lf 2007277) (lf 61026049777679) (lf 61026049777679)) (node (lf 67623924949019) (lf 69827243729007) (lf 67623924949019) (lf 67623924949019)) (node (lf 120410416455883) (lf 9395453964) (lf 120410416455883) (lf 120410416455883)))) (node (node (node (lf 110512261243017) (lf 61028197523471) (lf 765690004797423630) (lf 110512261243017)) (node (lf 1368103) (lf 16711885001) (lf 14093533220) (lf 1368103)) (node (lf 3624304691) (lf 132507191861423) (lf 3624304691) (lf 3624304691)) (node (lf 4228341815) (lf 3416479) (lf 4228341815) (lf 4228341815))) (node (node (lf 42882966880271) (lf 16174948559) (lf 294932) (lf 42882966880271)) (node (lf 128105521160359) (lf 6241869909) (lf 97867943788586) (lf 128105521160359)) (node (lf 30239992635415) (lf 16980549813) (lf 30239992635415) (lf 30239992635415)) (node (lf 1548465) (lf 9126969352) (lf 1548465) (lf 1548465))) (node (node (lf 5704491029) (lf 64327672045651) (lf 15838576660) (lf 5704491029)) (node (lf 59926403964965) (lf 14966972575) (lf 130855440597066) (lf 59926403964965)) (node (lf 3825655849) (lf 9445854496202495295672) (lf 3825655849) (lf 3825655849)) (node (lf 57729259986953) (lf 129751499767816) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 972878685320454280) (lf 135804250415315) (lf 294938) (lf 972878685320454280)) (node (lf 131403519221903) (lf 61579698176040) (lf 131403519221903) (lf 131403519221903)) (node (lf 138001394393259) (lf 9445881521099197104318) (lf 138001394393259) (lf 138001394393259)) (node (lf 119860593516682) (lf 93467883945996) (lf 119860593516682) (lf 119860593516682)))) (node (node (node (lf 9597722763) (lf 131405532717255) (lf 6272640660667535507470) (lf 9597722763)) (node (lf 100617059377319) (lf 50033349713947) (lf 16375513124) (lf 100617059377319)) (node (lf 102266796671155) (lf 131957436039342) (lf 102266796671155) (lf 102266796671155)) (node (lf 17114325179) (lf 7822239241346715402292) (lf 17114325179) (lf 17114325179))) (node (node (lf 927828394321764490) (lf 14027399313) (lf 137447141048340) (lf 927828394321764490)) (node (lf 1044936279962468488) (lf 14832853149) (lf 134151828045866) (lf 1044936279962468488)) (node (lf 101717107957927) (lf 65978684325942) (lf 101717107957927) (lf 101717107957927)) (node (lf 1450145) (lf 82472499068936) (lf 1450145) (lf 1450145))) (node (node (lf 47281013456919) (lf 134704738771155) (lf 16778215444) (lf 47281013456919)) (node (lf 130304007577741) (lf 1827025) (lf 129756465823826) (lf 130304007577741)) (node (lf 16711622839) (lf 139654890217690) (lf 16711622839) (lf 16711622839)) (node (lf 128106595147913) (lf 6124958620587021942796) (lf 128106595147913) (lf 128106595147913))) (node (node (lf 120958896832669) (lf 118211661586583) (lf 14093533210) (lf 120958896832669)) (node (lf 131403384971407) (lf 132506789159081) (lf 131403384971407) (lf 131403384971407)) (node (lf 138001260109995) (lf 2105593) (lf 138001260109995) (lf 138001260109995)) (node (lf 114912724082829) (lf 130851279847436) (lf 114912724082829) (lf 114912724082829))))) (node (node (node (node (lf 172041) (lf 1062970472298815628) (lf 801718802353127438) (lf 172041)) (node (lf 1319071) (lf 14564384981) (lf 909820588183601188) (lf 1319071)) (node (lf 11879702701) (lf 16980484301) (lf 11879702701) (lf 11879702701)) (node (lf 12685107357) (lf 3457357) (lf 12685107357) (lf 12685107357))) (node (node (lf 13624500363) (lf 131406606491847) (lf 137448483930126) (lf 13624500363)) (node (lf 1384489) (lf 138003542139083) (lf 97867675353126) (lf 1384489)) (node (lf 64324987412517) (lf 9445818464107209818288) (lf 64324987412517) (lf 64324987412517)) (node (lf 17114325167) (lf 1056788) (lf 17114325167) (lf 17114325167))) (node (node (lf 114908697043081) (lf 118211795902611) (lf 891810587452260372) (lf 114908697043081)) (node (lf 3892690987) (lf 14967070935) (lf 115460666966066) (lf 3892690987)) (node (lf 135801968418983) (lf 139654621749430) (lf 135801968418983) (lf 135801968418983)) (node (lf 5771952199) (lf 9127100424) (lf 5771952199) (lf 5771952199))) (node (node (lf 963870386419859607) (lf 1761367) (lf 93468555034646) (lf 963870386419859607)) (node (lf 25841409253391) (lf 9445732885817342951584) (lf 137455463252086) (lf 25841409253391)) (node (lf 33539064487963) (lf 139105067245805) (lf 33539064487963) (lf 33539064487963)) (node (lf 5235114059) (lf 891789696731086860) (lf 5235114059) (lf 5235114059)))) (node (node (node (lf 303125) (lf 61028197556295) (lf 747675606019424270) (lf 303125)) (node (lf 3020234789) (lf 14564368585) (lf 1071954575231434788) (lf 3020234789)) (node (lf 11879653521) (lf 1957999) (lf 11879653521) (lf 11879653521)) (node (lf 16980091061) (lf 3473761) (lf 16980091061) (lf 16980091061))) (node (node (lf 918828891648401546) (lf 8781650092566125265038) (lf 213012) (lf 918828891648401546)) (node (lf 97318121824393) (lf 138003407855819) (lf 135251071254566) (lf 97318121824393)) (node (lf 134153036538034) (lf 65978550091828) (lf 134153036538034) (lf 134153036538034)) (node (lf 1564849) (lf 11409825834) (lf 1564849) (lf 1564849))) (node (node (lf 14161436819) (lf 119860996235410) (lf 13556596756) (lf 14161436819)) (node (lf 102266259726474) (lf 14967038159) (lf 115462009143366) (lf 102266259726474)) (node (lf 9076626847213796245654) (lf 66528440393833) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14362935495) (lf 93467615510536) (lf 14362935495) (lf 14362935495))) (node (node (lf 828750302635278472) (lf 65426781003799) (lf 115458787917846) (lf 828750302635278472)) (node (lf 97318524510375) (lf 16376496360) (lf 97318524510375) (lf 97318524510375)) (node (lf 67623924883483) (lf 140204578889967) (lf 67623924883483) (lf 67623924883483)) (node (lf 119860593524939) (lf 9395535884) (lf 119860593524939) (lf 119860593524939)))) (node (node (node (lf 92369178460297) (lf 131405666967755) (lf 801718802353258510) (lf 92369178460297)) (node (lf 3087335463) (lf 14564270233) (lf 15570108452) (lf 3087335463)) (node (lf 3892740147) (lf 140203773255855) (lf 3892740147) (lf 3892740147)) (node (lf 12819325111) (lf 7822230218754297856024) (lf 12819325111) (lf 12819325111))) (node (node (lf 42884040736783) (lf 14027448465) (lf 108856349065236) (lf 42884040736783)) (node (lf 128104447402121) (lf 14832853205) (lf 108863060230186) (lf 128104447402121)) (node (lf 65424633258023) (lf 1135043461982617780) (lf 65424633258023) (lf 65424633258023)) (node (lf 1548449) (lf 891787497707831304) (lf 1548449) (lf 1548449))) (node (node (lf 5704687637) (lf 64327135158293) (lf 15972810772) (lf 5704687637)) (node (lf 97318390292621) (lf 106390194915959185433296928) (lf 135253487173706) (lf 97318390292621)) (node (lf 12416639157) (lf 68727731871803) (lf 12416639157) (lf 12416639157)) (node (lf 12101532535098123534344) (lf 134149546344456) (lf 12101532535098123534344) (lf 12101532535098123534344))) (node (node (lf 31887850700827) (lf 135804250415303) (lf 11140382746) (lf 31887850700827)) (node (lf 105015105904807) (lf 65977744687144) (lf 105015105904807) (lf 105015105904807)) (node (lf 105015911276715) (lf 9445881518900173848766) (lf 105015911276715) (lf 105015911276715)) (node (lf 1679437) (lf 97865930522636) (lf 1679437) (lf 1679437)))) (node (node (node (lf 11476770955) (lf 113813078204559) (lf 93468018163726) (lf 11476770955)) (node (lf 100067236446375) (lf 67626072694811) (lf 16509747236) (lf 100067236446375)) (node (lf 100067639189650) (lf 139654017433774) (lf 100067639189650) (lf 100067639189650)) (node (lf 12819292335) (lf 8043600170231632674868) (lf 12819292335) (lf 12819292335))) (node (node (lf 927837190414786698) (lf 1728595) (lf 11140382740) (lf 927837190414786698)) (node (lf 1400875) (lf 14832804045) (lf 135251339690026) (lf 1400875)) (node (lf 101717107859607) (lf 69277219209270) (lf 101717107859607) (lf 101717107859607)) (node (lf 9445588753034933305504) (lf 7453160220494521352200) (lf 9445588753034933305504) (lf 9445588753034933305504))) (node (node (lf 47282624118807) (lf 134705007206611) (lf 1044946171204288532) (lf 47282624118807)) (node (lf 130304812884109) (lf 1810649) (lf 134154512400466) (lf 130304812884109)) (node (lf 12416622761) (lf 139654890217658) (lf 12416622761) (lf 12416622761)) (node (lf 1044953874766045382) (lf 78074720927756) (lf 1044953874766045382) (lf 1044953874766045382))) (node (node (lf 17044242358287) (lf 135804116066455) (lf 16778215450) (lf 17044242358287)) (node (lf 131404458746023) (lf 1117024664621220008) (lf 131404458746023) (lf 131404458746023)) (node (lf 1126004373065261234) (lf 2105585) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 121509793849485) (lf 134149814779916) (lf 121509793849485) (lf 121509793849485))))))
set_option maxRecDepth 524288 in
private def p11907 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3c40f945758b76154c2ba40d981b21782307c1ff037d18360b681168bd708e40fa436980420abc1a881b701e307fc1b440d781ae03c406545dd804e17aa05ec5dd014902ee05e81b90175174e01185d286b703ec18f428b833a0d6a043c025010d0a0614582808c17013c126460982c201ca2dbc14b014902760d981b501390d6e1ad82cb06e90db613f81ce867f00840f9432386460c6a0dec36d067d06de010820103e505460ab8150811b0004157835104960afc2fb81be811306f40db8089011a16da201c403085115b62b6849c8c0f012c16a8083035606b40d0819b02620472302c29300e907ee00681fa8c07073c11981d08c030a34149824a80b701fc02d45ff83e608c40fa45cf84620ae412885cf049d0bee1b78318810f0234043821f007902e60dd808d037a022c00b801905f602e22fec15f02ae028a2fdc1dd0399100e201807f085917e614f82428bef0a3c14381ce85670acc15882c904f207422f3c2d905c208b22d3c025043e07c2194c5e70b4e0ca2195c32b0b4e148a2fac26d048105760ae812e8be7067c0cb8558862f069c18b45f185a6068c1b945ef863e042c29145ed839a074411cc2c7047117ae2dd80cb0332042409745e9850e0a0a2f3c23b0651177e1698374862f0b4c18b429b853607aa00ac297002914e62ef85388bcb0abc1284185819e061406545e381de04440504289816e028211cc289047117860ba80cc8bbb02842ee80ce8bbf02842eec0cb032e05642ea45db842607aa2ecc01f01c5175e07280368bab04340c2812e8ba7023404380f90075174607d80a48b9f0a1c2e6c2cf037d167e1b783448ad70c6c18f856b01410d4615781f2803b00740218563068300b40c8807c85030d041a8418b831606140d981ab029a165c140434385a2068c1a18372875309fc0e842b985720afc1274393806e0e4c02f40b5816a050405141078752041a2c4c3a90b3d14ee1d4858884730ea411c4525875214ea1bec3a906f90b9e1d48524837f0ea4173412f875206fa096c12f036604b22e5c0d50125172618180d10196039429045c7826a13ea2e2c2570485170e02180188b8304d408a45bf853a090a122c26f048916f607580c68b77009c06645b9802e0bec00c45b781c200aa2dac32d05dd0eb6055809687530eb400783a88b6701fc01b45b1829a028a1bbc0ed012d036e06d801f01950c5e18b837686a705741a945af856e0ac229fc1a50109005600a816100e90c0e190830281830394060853e8b5b03a404b453f8a7e0292083c18b020e06fa2d5c137022916a6291831c838b07540e245a7846a073227cc29d09f116960e98267039d168e10781eb0532094413384ea8b4308442a1459f849e093413985888b3b067c082459b801e115a1b4c36306ba06241b4435182ba0d422ccc169085d165e027812082a7003c228414f82a606b40a744fd826e13f22cac02d020e0644070459382d213ca2c8c1390231163e09c84fc8b1b084428081c90b170a6413382508b130a9415582e68b0f058405c4585886a001c1e34583814e0bd21dbc00f00120eda17ac32105e9030e07580c28b0304ec04d457f81ce026a2bec4810af7003c21f457980120f322bbc127022915d60c9835e8ae707ac14e84748ae30d3c197456f825204522b5c2350ad515b612b84348ad70444291451b801e11321c7c38f092d13e61c181eb0727099c27c438f801e114a0c9c19306d10e3612b8240870f029c07280a087070a74122437f842207221bec15f0a350dee1c9838685af0e3c16b4379871a0b5a0d4c38303510b0e1bd82c2809302340244083810e020a194c37f06510c9e1bf8326864b0dfc1924075811601d2038c08b00e101ce045807286d30dec1b4435586fa0d521bbc37906ed0d4e1be835286a30df41a84081810e0202042c08701090dd61bc837486e70de41b94553803e154a2b4c48d001e11222b3c33f048a0dac14c83628acb03540614563803a010c017456186ca0d822afc22903a1157607280ce8ab702dc0514539804614e22acc027019d155e13681c88aab0a740f5455381b603322a8c2150391153e2a381f48a9b03e4052454b82da13ca049c1270125152610481c8867b0d3c19e4547853209122a2c2a103d5150e13881c88a8303a404d453f82660462172c1350231078e1b6831283c3078417281e2847308e415c82e68a7b013c128453b85120b3c11982e68a7303e40674537803e000a276c04d09d914d60b780c48a67009c0014531804a000a297c16d023114b60bf80ce870b0e4c1c2452b826a026a294c37905a60b9a293c0210005061e0c3807d811201f2292c089030e065c0df432b86fe08ec195452386fe0caa290c32106210e56003842e872305ac08c4389872a0e221c0c38107220b5a28fc16d0969147607b80ce82f305e40a181228a37062c08681be80df022c03742c385860da228cc1330a2f0394052450982661422002c00507c9145600384428a27013c21d451182fa033a287c36f0695143600484888a17039c061450982ca048a283c0e7012d141607380c68a0701fc03d4501842207aa27fc26b039113f60b4811889f703b404d44f98412074227bc137023113d6093811689e704a408b403f803a010c01f44f1809e048a277c01d000513b613e825089d7083c0e444e981d2031a04ec09d0171) (ReplayFast.packedGroup 6 0x15b42fc84a1093a00ac00080d700da0e3202bc02b0292012c000809908ea122402b848502d2046409980c5018e030424084fd0c2e03c424f82670a1e128202bc1490096026424484750056000406b81c701e21284036824100ae03d42d5849e81eb085c17682eb0a9217ba036c3ab04ce09ac036849e81e3183402b85f88133003c015408b842e08942d4406d81ea143a015c1490132012c222843501161164093842f074a070400083150c1a0634221845d09ea045401580f1054e059409982ad046e06fc30b80cf00da099c29f80668133022c04c843482bb0c5422140998292012c2228459024e10bc1d28001062a1834221845d01ae069421f80990b56116a04cc61d06de0584153857504ce05ec0ae408b829210d40258445085e070400082ed0206115406a84430132115c0e2843f0156022c30b83770386188c00e41c58292012c1768435013210bc222845501aa110c08183a5000200bc14b81c50c2e039413585b708b502660a4804b085e1114176845501aa110c08182eb074a000410b80d7034a148c21f80ab040a08ac22d8137013108ae291836f063603941d64205812e03940678185063606740bf40d581aa04020c8c4c108fe05a4266414982920644101c00f08c50806007848483db003c24c41df85d612720e3c3ab034a12020e2c45708aa085429041b38266017a07cc0ab01f1069618280fb033702940ac80a0832309b4000854f0aad063621a80090769061e1b5831282c30cb42a3861c829300042fb412588b2040e1758452820305a406240f9826a026207ac14902b9022e05582f480df174c017c0f90a72153200ec297003600040f8820900de03d4175808b003a04041a8800907a20f141da802f07b504061e981c509b5022e00081f10412007404540f580de006c01e80f50012000424e849509120d4423a84350a96128207ac3c700020f4c1e883d706a213d41e2816d07b501be14b800103e2082403782eb003a183c04540e180120f52045c3c7038a125a037c03d067e0a64307856d048500be092860c80530004017802d032200a2030c1290b81010e131843e807b006c14b802b8002010c00e802b040201442dc808b007607d41118601057d00ee0f685fa80570004021801d040216e4045806100da00f411182be803b010c000833f0c42007200dc2970076006c1db85848037071c025806f00560bac176801a8077012c14b81c7007601bc06ec60f0b0901be0d282d905ba0b6c00e806f03be0ba4102406f8086037201dc1c70096013c01d80e105d60bb400d806f0107002404140e1807600ac0378009009e020e00783b880e705f4066406f809e144c00383ca8057181c0e3804b005601ca01dc209009600ec03782ed0c0e00ac041406f807608240e3804b00de0bac00d80838012155c1de406f807608240e3804b0c0e01cc004855707820ecc1df85bf077500ee0e3804b00de0bac1768585003700040218103003600ec16a8083035606bc07082808037010c2ca8231040a0b7c11581df020203d42e185870035040e00085cd05aa020c0cd8039019d01be303806f0c0e08240e3804b00e6040c003842d0aaa10e2081c3c90aaa0f0a039c5cd00e60bba06ec5c3013b182400d406f8b0a00ae17481c700960004021803b01ba0c2c1018281005606cc0c68187023a027403740dd8086158c00e82df05c20b8c11581df0206170c00d816101b901ce000804300761654118820505be08ac16280f5005603840d980730b71165602180010b2a158a2e6c001008600ec07e822b0b9a0072115c2d905c208aa037c06f002d17ee000861e838f17ec0e3804f02a5188e0fb85c88c430af4016461f80860694166803c8a4b14942e1460f8012003c1da41a5800206922ffc2ed05d617be1b785ef05f516a617682eb01fa035c2d4420184020bba2fdc5fb0a36071a2fdc1c70096000400785f7885609b430b41c7838e17d60278494838f071c24841a5808600fc0d2803c838f17d4175804b092e118c1368001038e07240ea8209078e07d401f8043007a0b340d2c1a5010517d6248804b0ada17d423145bf84ae16fa0e3c26d038d0a5e20c807d801e1022014c07d00520af419f406f80de01cc14b801a850300ac01782c500f9042e16485ae816f17ec05b80a101460a0408545cd84620812098c12d026205f40ab84f08b63013c09641b9833e041a058c1af037202c42d843058002037c07d80d7014a033c0cb812e857f07f43074237804207f40f88237057d09d6010824904ea07cc0ff8304872f076400c435d832e0664052432784e617dc126431582d213d2182c02103ea17fc2e64141825e050417fc0b3014508d618c830506b9072e0ad807280e301c41cb410b8396042c0e582ff046a0c541934375804217b206cc01f01b1069e0d383748217042c17f40df81f6061206ec0df01ba04ba117c237045d0d0607d80a081e300840fa85ff068203c22f6c21d03ea17b40f8461d86de03c230dc04f023d18660108369055e07d42ff834185a608ba15fc341005d0ade15b82bf03e5085e010821703fa07c230bc1c90a9f08242a7461582fa165a2e7c2af06a2173c0fa459f856e06fa0aec01f0a1e03640ae859e8c2707740e74263824e1702130c26305be0982308c1190abb026c0b2855c8bc30d341a241b786de0da2078c1b70042)) (q (ReplayFast.packedGroup 6 0x5942ac4015802a16dc01c83a905aa14fa0b3c2b7049505860b684f6827f09fc13d805080730ea400a80390b6d019e09f82fe802b052c13f836d01460054033415d81da00da0aac27b03a102360e886030436023208ac0ef0229050625982ed0961045607b8140821b0004043410181da148207ec2090a4102de05b861281a3082401b408b82d213a2043c087011503060b481010182031a05dc3490346177a054c1db04ee073a045c5a7043e07342f581d080db01b4027808a81271114025842a806b11140278450803b0e0c227401b803600d400e80798096118a00dc035003617d400e406d88d20134263401b806a007403681c104da0dfc00d81b680db00d4054401d806a0074244403f801e117a01ac03f006a012c02ac00f085500fe00e8029006a07fc0e0826d06fe006c0c34035803a0582015c00f089d007601a802b005a00ac23a81c50056024c0158035003a00b624a804d08c500760158475038a0c040158475003a124c05c8481005a01b201ac03f006a00ac23a8485053a05a421a824300aa01e2054c01d0925024e24c81e1086a04a408b81650016154c1f7403f806a024c015829d03d614040db85850412083c20c803f01fa126a049c02b08e900d600e8493005700d40158041801e010a015c00f005610bc086801d089e0e9c1d1829d048607ac0f4825504a6082c10681fb06f60b5a015c00f005600d4021402b801e00ac0ae8127003a0004227842f053a010427a811502ca06540b380cd01a2024c0aa843f074e0e8c05481eb03d2090c0d4820b041a07e41298380805700ac05d800f008100ae04a80bb001e0074227829d03d60844015415d801e00d4021801d089e10bc14e81eb03d2090c105820d03f20e0c134825b07120e9c1d1837881b711f40268460808710ac0268450806b003c01a815d01b6010c086415d821a057421740db812a07fc01a8455001a10bc01583e5042201fc2eb80da821b11541768458819709b41bf4035801e00d4217804181aa110a01ac0b9087e10bc0ff80b9060200ac016c001042201fc0f38035006e07dc02080e50196033c0c280a501420434071815905ce00b20ffc00f003a113a0fec385071507b6108855483c31264176849c815b01fc05641d5801e0fa20e3c4dd05da137a0e1c4df05d6136a0ddc1b7030f00340c341b781ea0fba0d8c00d07ed03d600680f4834b0fbc0c3c00f07c905260c3834a81eb002c21a401d803a002c07a8434803b007407a83ee80db1204036841881eb0034007801d07c900ae204806d087d0076015801d005300a402780988077031c06280c1087d007600e803b01e205a427984f5086903c623a80bb801e10ba00ec01d01ad00ee01d801d0056070400084bd075e12ec026847908ce110c0038129079e1834260836906a20abc0ff81fd03ea08242948543097e09d40db824b0c320a3c14985c280bf09c409c805e807b039c295403b8076013c01e809982c2122201ec01d0382026401e80dc8133007401d80d7038200cc04c8129001e11d405d86190c1a128205dc03b0132003c0268463003a035c09485c1038d0266019801d0076035c0e08435085e049c04c86190c1a117204cc03b009a10ac00e80d7086a026413180ba81af1164007849c817715ec0e340b9826a0222056c27100bd0266027804d034a03ec06b81b1037602940db814c8117012c23740898002184200ec01d009e00ee015802982a6125200ec2ed0002022c01480ad0112026400e848908ea121424d81690b7a0a5c01d8584815b00a404582ed05d6070404c801d03fa0c9424b83ab0932126c19080b900da00ec24081e101760f1c0ea80ad073102e6045802909360bb424c82eb092e026400e800103860a5a04cc1ed0053058404580f1003a02640a4401d8382000419f81f1003a00a41548033045d026607880f501160bb417581c103fa0c9410b806d017202ec0f0859b040a0c84007843f076a02ac04c421781ea022c14b800105da166c0e18205801e11520e1c2150c4503c60158152807707fc0268001007607d411180f08173013401d800103ea088c0ff80b901e30afc12e824b051a1492045c00101e20a5c11281f50116070c0f6c02b0929070e02685fb0b09022e0b080f1052e0004045814881e3070c078802b092a0134244847508c607162428169023204d424080c7018203120e1c0f102920586007844482930bb4007844308aa035421740f5801e040a078c0f1091200ac000849508ea071c1d5804d08c601fc09a852f01ea1282078c00f006600ac00080f108660e84216843b034a01342188429080604d4297843d01eb0d4415781f50442017c15f826704ba092a078c02b08a2040c22283a5009a069421580f9087d035e00081a501f6037c0d8852c813307541cc405786c20d24273402b80ae00ac0a4804b01ae02642b68489093a17e409484f30b8a12840b282990ac20cc206bc02b00df003c23a405780560bb40f682eb00ae052402581c10002026423a849b0912125c06b801d00de07dc242830302d2031c06084e90901035e10a86170a4209ac07280ed093e16dc240406f80ae126c19081c1000200740fb83030b9203441048617019a07d4133826b03860a2c24f85e105e501b6000806e80af015c01581490096026423a8489093a01b42c9848480db02640a4847500ae) (ReplayFast.packedGroup 6 0xbac174801b00c201ac2484061801e007201ac4c3009e133a00ec01b0002113400e845b00761114049804f085e00d422781f104a604341048457081201fc0ae843f032a175c052405189f2113201ac01b089a00ec21784f9006900ee00e845b00361134028845700c2110c033804308a209ec217855f02d2102401e803a80cf006c226800100a2115c129844f00ce07441048555085d019e00d844d003a116c089813e80c3006c226801d08b6014422b8221087e018413f806680c3018400d844d0002014422b8253089e0744104808905361172044c05108ae088421f801d08b6143c099808880c3014422b8221087e02e4021405180c210fc187801d08b6006c226805108a2055413d8603016a110c011808d04ba179c116824b05b60b4c1328333068902d603080b5087d014600d844d003a116c030843f002a044c11f805080c301842174067817210aa030c061088600040338043026a15741724067803a116c089801b089a04fc00d844d03a2082400e845b09f2113c086840909f603b4099814880c3022c217401d803a019c21f80610086002407c843480c30074033843f026e018422b801b089a13ec204810d0153113c27c842e80cf10bc05480430856006c22680b70886000405e80e501ee03bc0308457067213e422781f104120c5c0f1831108ba031c0ba812f00ce0632063c0cd06c60d7c15d83090326115419081028153006c22680b70886008c2048001017a039400e813900e10186054843f00c2110c05bc01d016b030421740a980c2110c00e859909ed0186000801d044210fc02cc13703b5007600e8445085e00d4049801b089a000427c8245089e0a6414f81f308ba016408e8361066a063c18382c2803b00d4049826f088a04cc08d801d08ae06f42b3845c803b10bc01a809304de006c226800104a6007202cc165088a10bc01a809300361134000817d0886016422b825309f2113a02cc0e9018e145c21f4009871e0184004801b0a3500261c78061001207743074011801e116a004c38f00c2183c00481cf048e092413d838f00c20bac2d8823f00b2044c17480b7029e020c15380110036049c1ce839f0736003c14282b504b207f40eb4083826a08ca030c2eb093a10d404180610901020e175801b09220ba4035c0b70b09012620c810d092500261c782eb00121274024812908690126004838f024a04d4240801b092204e424f80a905d20bac05b83c70106044c24e843504ae04b4130806a8013049409a8133071e00242ad857c80130e3c17480e1024a04e409a8133071e0a8c00483cd07b2028c0528109044202d417c80f7068e012409781a701b200341d842a3824a04d4099838f05d60a8c00483d6854715e405180a70b9600241e74083824a04d41c782eb05d2006c2678495095a02dc0414125824a0a8a153c2eb001e1162092c00f0aee0492151c38f092a1614175849d003612443098267071a10d214ac49b04a6124a068c0d103e10a4e29084dc8523132c02784de80db01b42798042847311d4242800100361244129810d03e2082424d841901d608e4231804b09120a3e0b480c68473126c20c81f581d616ca0f8c1cd000207440fa823903e10a36007845c843b003c22141998332048a046c21d01190a0e11481cc847b0134128404986920b441a34013847a004c0244233827212ba110c0010309086e16782d1063d059e00781b681770b1c14182df056101ce11080730c290236013827b011a02ec10d82a302cd086e13d821b0466073a145c17d0a22000409040ff81fe0c7a140c04d028a047c0cc84f0844f0e1c2904199821202942fe81988433089c10c42778a32031a0a5c14b0a1d001613b8005076909de0058007076109d6109852084db09ec0b1425b8042096a083c121020e048a134c34f05ed041e0ab85590b7617cc0834263804e096a128c27d02c5021e07d80870ba1058e0b18250849f0abc127411182220564097425d859208b2042c2cd010906660c18199025d08ce14a8233037d086610c81be80cb019404240758ada1252034c06300d20a4c03a40b3815e02cc097410b849a042c128423b846608ec17d42178246047c1ae8183025d020610b808080e7085c0394185842e061208ac2170229023610b808c84b7085c2e74255842e0dd2129c2170bd908e610b82388487085c2ee4237842e175205ec2170179041e10b81068463085c2c4422f842e14ea115c21706f906fe10b81be825f085c0974163842e07441648603049a0c9c2cf415b82c60ccc148835480eb056c03a422582d216f2111c17d024508860be84f0843f084c2aa42178756003c1d2419d833a0602106c53d03ee0a1c16782828213028c08480a4841703cc05081110639081618d822706e50686150850281030a1c16081be80cb0684032808083ff006c00141b984be093a039c15700e606e428841fb83f60a7414f84d883f7138415084d083f3009c0bb851c83ef013c127415189e205442cb408d811a17920f4c1110655021e1a1856a8073046401c809a8047174c011402f85d60ba405b4023804600ba012c025010d079e13684ea821f083c2aa4049821e01220edc55d09ed071609b84fa838304dc2bf407180fe0e4a035c059002201ac03841a9826a15020cac14b028e014205dc0bb068903a60748580830b03ec05e403981ca))) (q (q (ReplayFast.packedGroup 6 0x19c03581b502560cac2cb8189066e097c022406b84da01aa022c21906310006000804480a7013c0294075844203ec2e8826d00ce0c8c06640738162156c2ce828880d30a7407840238012008c006800f09de0f92031c0e7011d008e078800900450146276827d0556093403180690c0a06b40424023801e1024011800f001a0144073828e80a303e4221402380460144012800f0b1a113a011c051001a003c01180730006007c1f180950c2a05f4111806f047a05440d581af033e068c064835f01c60d9c0984073888e01cc00f83e68047008c007845300ea110a011c2e9001e110c0118454808b0c9c0b18279008901e60b4807880a301f4028815280bf01fc02f408f811e025a028c02500a207b401540f98006007c1f240f78a6e0fda028c0f7001e014207bc00f004a113a07ac00904b503ce05981ba81df09ac30b4025816606dc0c38025004207fa075c00904c503a600683de804b0384059851b01a20094045800d07be0ff42d6808f811e142a072c00d07f50386004853281b700340ea40d1801a0fd2038c00d00e1033607d80b10ba2066c0a681ab032e033c2ec80c880ef178c03b40c7803e0172062c16b04ee0e4203cc0790189026e10885510b1607aa043c0870682174407d81cf0136019c18d40bd808e0e5a05cc22b019102be0a38056813b013c1284065854a06e2022c1bf043207640e64017808a02bc00b4019813a0062031c06500c502de0048162816b013c0b1409f81f6027a059c0090a4d014e083805302e205dc11b8242815704ec2bf4007800e116a051c3bd000e10aa04dc2fd03d1024e0918183023d02460c8809102de05ac23d40918a3e11e2046c1bf040e0b1c0f7400b8802002c22d408b84aa06ea044c16701ea0f82041c2690b4a0cf203cc091022d01de18d831d05a60dca03ac0ab0a0d01c600783e680df00241364037809e06ac0da8173006d01b628285090afd019e1a1806680d704bc10580f30142044410240678be20742030c21109fd0176004800280b7051401d40578332047a029c15902be186a025c0b3014101060a3803b8212002410b85fd023d00de09183610242063c0ab812e806700cc21b403582de16f2019c00b07e100b600784468047039c2b2401d801e110200ac00f080d0026016801d009e01ac0268023016a002402b8015040215fc09a8202802b0074004857d0402008c05a802d00ce0bc400e804f00d601340b4806108c601fc00a80770532014c02d805d026604e413380a3093e092c0ad834880130074019800f0012126c1108480806700b4027806b017200b400e804d040500b600d80b7005a007401984f900dd00ce004800f011900b60308494802b05a42814009804602d40008015005a031c004806b009e070c0e380350066010201ac023016a00240358015009e00b40e1829105da031c03684ad01da0a4a004c0c7005a005401180b5006a01b400484ad038604040e34009805a013401b838f00120bac2384037804602d40168035003a00ec02680c700da00dc0808464806f008c05a80350b8e15f201ac01d00ce003c0168023016a00040f080350a42039407580bd090900d60638023009602d2016c015004602d400d8037005a00d426784a9009a171c235402d80c200540688037002a008c05a802d01b6171c23b402d806e018401180b5005a03b4240402d80c200540168023016a00dc2d9806d802a008c05a8209042607440f884ab09a203b4027804d04f601ac2368083013500de030801501a2018400a8023016a006c000801d092211d4016859300fe121405e80e5006e012e104821303e2124a020c0fd03e209d4268403381ca03ac05e84ba802b0074037803300ce00cc063800100c200540f882090096010417885b4802b00540208033018e008c05a800109f211b4269806d01ca03ac05e84b8802b018406384f9092600cc03080c7000207c410480150097078429080e5017a08e200ac0c70066012c035801d002a01040948257011215c4272404180c200cc063823f06020bb40f0807108c6010400a801d00ea127c094857080e3000401980c700c213e42498239017a03940f88209004616cc05a406d8a4201c41048133039a028c0e98582806715f401180b500ae03b4019806b003a012c063800f0126118a02bc06108e9010603c806a80670074019803b0afa031c01180b501da171c0e2800f08ea118c27c81df071e148410481f10752135a01dc00f03c100ce2b7813304ae04a42e282410532099c08b8331065e05941b28357069a0cec02b402380360184248803b0046018423a803300d6030424240338066018423a804f09f2125201dc06109020104066803b0051010602082f1019a006c07080e9009a03bc036847508c607840b4808b026a0c0429784f709220bbc250849b093e0a0c114823b0bfd03be074804d01c2118c05c848481d3033424a406d80da04d42b7801c80db036c0b4806c81c30334068c5f500d501060668041092a00b402780d08083033401480cd00120102068c00900d5033603084750066006c27c84908093030425c4033818e00cc00e800f0091031e00d80b780c2124205ac061083100ee007803a812701fc068801d001e124c14e85db09f2023600082948113090413381cf03a2074c104822705e901ae0308488806b006c01a4067871e) (ReplayFast.packedGroup 6 0x146a00ec0fb004e037c0fc813d00ee04ba007c15300fa003c00dc0410029003e007801b006600aa00dc0150226006c014852701b5006e00a8041001e00440dd802101dd003e007844d02a6003400d800f0151006e00480198a4e069200bc00902f203ec0be834101720a2a00ac017002a122200bc297002a006400b84a1018a121200bc019002e005400d84a10926084401a401b802e005400180fb0032009c2ac80df02fe17cc05240198032007400b801500361634249401d802e006400d825b037500660798017002a000c24a84930422032c0e484ff08c6099c0a5849e802b007400c8014803b00740788019001e01e40638404803b03a400cc01d0032003c00b8023016600f4224401d802e003c00c801d0072112a011c0190361007600c800f001a0f8c05984488033005c307802d003a00ac11f81bb01e20064007845d00460a840b6853700f601fc0214019801e0064011c07900b1006611f80190a6e008c008403d8012163200ec02d002e00740a9802b04220a6c1464039842200f200ec60f002e00b40c380390032007402c40398056054c019c061002100b605981868047017c02140178072005c24580050116008a00bc017007200b200bc0170116001200bc03900a2001401980390992005c05983f6807300fc01c8490807f146c01cc0090066001401c808b006d00e6293800d01820fb2019c0090072121401980e1000900e601c803f000a12da01fc0390166034201cc533000a14dc03840238046123a01bc49b00470c3c001801f004500ce29b80328047125401b80f30046124a01bc009006d007e0008490800f09c40084003893600240018007003e03ac2d18492803f000c250801f0926083c01ac54501e1007e00d85328033007c06c8115019e05ec02540078936002400380190929008e20c821f01e100660118492800f14cc001c01b09360064001800701361062017c1f70bd214f2001c0030925006624d8495090a006401781e7006900be00c849308c611d401f85310831006600c84948047043c07840198032083c2b94019892600bc00c8023028a048c0b285bd0071006600c8487005f149c0444019805e12340788169003213a4241403f842a07d201ec06903d500e620c803789de06da018c06d090900be29381b6804b124c011c0250901007603c80f0802f034c06140138012001a002c0f1000a004c2624005800a004c2498001004607ec26c816d09ee135c172811906b211b4099836b002d00160028013092500660608486800b0024009800500260124252816909ea03540a040058a6e001200bc27f0695004e27c8001092a00040a9400b801a0faa000c0090002001e27781ba80030004005804f0007149c0dd40018002000c003808b0925001e0018001011600aa001c0030912000c00b800a8007004c00580030936001c209801908160134299826d082a103427e841a803304d40d480390829001e24080ed0032013400340198a6609b424281c1093d000e2cd80090005001e29580348007004c0058003000e109c299852704da0064033841102c2108200cc41d081e0f740698534800f004c00585330a4e001c03180888027002c0098489002f08fc01485270361004e009800b000600242998017018a08f42334017847a11ca009c2970016000c009849b001214cc04885bd0909004e001800b001209b429985270122003408c81390801002e0008493000200aa001c003037500161fc800d0925000e004826d04a2000407a8003000a008c2494005803a120a001c00101ea108c0b1800304ce09cc13c80f1003e0014039800b0022035c01a8013027215a2009c33d007e128a005c065037e07640238018800b0154035822509a900060dd80dd00020274000804f0a6e016401a80050afa002c14b40058002013c29b8059006a09b400880f1000a02d402b826704e609e40998143027a072c00b812f031602f4009802f008a035c19e84e302de068421240138002013c05a827904e606fc15c80570286001429b810505120284194801303ee02040dc830d05dd004e000804f03ca0acc15c82bd0bce00c400981cc800b00040278537000a0004027857d0046106402c800b047a00d2005c26d01560042002c04f016a015c02d817904e604f40e58017025e00dc05e822e800301bc04c81bb000a002c01e823d0012017405b800104f20b84152823101020d840b280110b2200d201ec0f1018e00f402c81690b7a166c24d4059843a1212028c015082d00f602c8418800f120400683f2800b002c002805500a2028c01e80c700d6163c0034051809a0142005c06f047a002a035c515079d002e0058419001601f202cc079083d015628683d0800f001c1ec403d872a0f12005c00b006b0154231400b801600f4244823f001a00a426484cd01ee12d401a80f0807b016401e84a080b3003c22e803d81e201fc0b68074801708fc005803d00521224006806301ee12d201ec05900d600f4242406b807a087202cc13500b2128429780f080b3003c0c3845b003e0162005c06b094e133400580f10122068203ac2a100f501ae2be800b00d604e4008c011093d01ae0488118801701d42e88341030a021c09980a7003e0bb4005806b092e020c24e406b801a039404183fe80cf05ac274404585da013c1368057016a09cc1a9813d0286)) (q (ReplayFast.packedGroup 3 0x540018495001e002c242400f80060a04231804f093e02fc23a80110926008c007401188c6168424f400b802e002a007c543015a082409981230126067407f8180801b005402080070832004400a800700b6118c078826f00fe06cc01d4007800e0a5a005c01d002e009a003c015001e013c0578015001e0a04010804f000e002c2c6846c80170a0402785270015001e00a800f00420034003837f00550036027800d0031009e140804f000203ec01380bb0c16042c2d782cb06b5009e000853d043600ba00ec053003a027a011c281009e0004157824f04b61794017820d050e0b6416e8371046a0232010c00f0002) (ReplayFast.packedGroup 2 0x140018059000215f2002c0c703750006009800100c60a5a001c0130005000614b80030afa00042488037000a002429b81b6800b022c00280090061000600084950072000c012400180021244001803d0049000e14b8007001a12540018007003d000e00d800d000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11907 : (runProg 5 (evenMask 217) (s11907,get4 s11907 0) p11907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h50 h51 h53 h57 h67 h74 h77 h82 h98 h114
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s11907 := ⟨⟨⟨⟨⟨(R u65 Z28 65),Z1960,(R (R Z6999 u34 34) u98 98),(R u65 Z28 65)⟩,⟨(R Z772 u77 77),Z2238,(R (R (R Z7491 u34 34) u82 82) u98 98),(R Z772 u77 77)⟩,⟨Z1193,Z2734,Z1193,Z1193⟩,⟨(R Z1516 u77 77),Z3337,(R Z1516 u77 77),(R Z1516 u77 77)⟩⟩,⟨⟨(R u65 Z227 65),Z2017,Z7116,(R u65 Z227 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2315,(R (R (R Z7530 u34 34) u82 82) u98 98),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1305 u81 81) u121 121),Z2841,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u96 Z1604 96),(R (R Z6178 u74 74) u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩⟩,⟨⟨Z353,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7219 u74 74),Z353⟩,⟨Z1044,(R u112 Z2386 112),(R (R Z7651 u34 34) u98 98),Z1044⟩,⟨Z1395,Z3035,Z1395,Z1395⟩,⟨Z1765,Z6776,Z1765,Z1765⟩⟩,⟨⟨Z539,(R (R Z2186 u74 74) u98 98),(R (R (R Z7297 u34 34) u77 77) u98 98),Z539⟩,⟨(R Z1143 u82 82),(R u112 Z2478 112),(R (R Z7753 u34 34) u98 98),(R Z1143 u82 82)⟩,⟨(R u96 Z1456 96),(R (R Z3156 u117 117) u121 121),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z1867 u98 98),(R Z6905 u74 74),(R Z1867 u98 98),(R Z1867 u98 98)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z1977,(R (R (R Z7043 u34 34) u74 74) u98 98),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2273 112),(R (R (R Z7512 u34 34) u82 82) u98 98),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1232 96),(R u114 Z2778 114),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u96 Z1549 96),Z3708,(R u96 Z1549 96),(R u96 Z1549 96)⟩⟩,⟨⟨Z293,Z2022,(R (R Z7174 u74 74) u82 82),Z293⟩,⟨Z990,Z2332,(R (R Z7588 u34 34) u98 98),Z990⟩,⟨Z1317,Z2891,Z1317,Z1317⟩,⟨(R u32 Z1642 32),(R (R (R Z6196 u34 34) u74 74) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩⟩,⟨⟨Z404,Z2122,(R Z7240 u74 74),Z404⟩,⟨(R (R Z1090 u81 81) u117 117),(R u112 Z2429 112),(R (R Z7693 u34 34) u98 98),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1405,(R (R Z3049 u115 115) u121 121),Z1405,Z1405⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6798 u82 82),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩⟩,⟨⟨(R Z564 u67 67),Z2191,(R (R Z7343 u34 34) u98 98),(R Z564 u67 67)⟩,⟨Z1161,(R u114 (R u113 Z2549 113) 114),Z1161,Z1161⟩,⟨Z1483,Z3210,Z1483,Z1483⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6910 u74 74),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩⟩⟩,⟨⟨⟨Z141,Z1990,(R Z7070 u77 77),Z141⟩,⟨(R u2 Z900 2),(R u112 Z2280 112),(R (R (R Z7522 u34 34) u82 82) u98 98),(R u2 Z900 2)⟩,⟨(R u96 Z1245 96),(R (R (R Z2810 u51 51) u53 53) u183 183),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u96 Z1559 96),Z3762,(R u96 Z1559 96),(R u96 Z1559 96)⟩⟩,⟨⟨(R Z299 u66 66),(R u112 Z2058 112),(R (R Z7202 u74 74) u82 82),(R Z299 u66 66)⟩,⟨Z1022,(R Z2345 u77 77),Z7607,Z1022⟩,⟨(R (R Z1359 u74 74) u82 82),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u96 Z1646 96),(R (R Z6721 u34 34) u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R Z2135 u97 97) u121 121),(R (R (R Z7250 u34 34) u74 74) u98 98),(R (R Z455 u74 74) u77 77)⟩,⟨Z1095,(R u112 Z2433 112),(R (R Z7741 u34 34) u98 98),Z1095⟩,⟨Z1411,Z3101,Z1411,Z1411⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6829 u34 34) u98 98),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R Z613 u74 74),Z2209,(R (R Z7359 u34 34) u98 98),(R Z613 u74 74)⟩,⟨Z1178,Z2628,Z1178,Z1178⟩,⟨Z1497,Z3251,Z1497,Z1497⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6950 u82 82),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z2009,(R (R (R Z7085 u34 34) u82 82) u98 98),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z2295,(R (R (R Z7526 u34 34) u82 82) u98 98),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z2834 u115 115) u117 117),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u96 Z1600 96),Z5378,(R u96 Z1600 96),(R u96 Z1600 96)⟩⟩,⟨⟨Z346,(R u112 Z2067 112),(R (R Z7207 u74 74) u82 82),Z346⟩,⟨(R Z1037 u82 82),(R u112 Z2376 112),(R (R Z7644 u34 34) u98 98),(R Z1037 u82 82)⟩,⟨Z1376,Z2999,Z1376,Z1376⟩,⟨(R u96 Z1652 96),(R Z6757 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨Z512,(R Z2158 u34 34),(R (R (R Z7254 u34 34) u74 74) u98 98),Z512⟩,⟨Z1129,(R u112 Z2472 112),(R (R Z7747 u34 34) u98 98),Z1129⟩,⟨(R u96 Z1444 96),(R (R (R Z3131 u53 53) u57 57) u189 189),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z1851,(R (R Z6846 u34 34) u98 98),Z1851,Z1851⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z2226,(R (R (R Z7424 u34 34) u77 77) u98 98),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1186,(R u114 Z2669 114),Z1186,Z1186⟩,⟨Z1505,(R u112 (R u96 Z3300 96) 112),Z1505,Z1505⟩,⟨Z1932,(R (R Z6993 u34 34) u98 98),Z1932,Z1932⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z1970,(R (R Z7039 u74 74) u82 82),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R Z773 u77 77),Z2240,(R Z7493 u82 82),(R Z773 u77 77)⟩,⟨Z1194,(R (R (R Z2757 u50 50) u53 53) u182 182),Z1194,Z1194⟩,⟨(R u96 Z1546 96),Z3618,(R u96 Z1546 96),(R u96 Z1546 96)⟩⟩,⟨⟨(R u65 Z232 65),Z2018,(R (R Z7129 u34 34) u98 98),(R u65 Z232 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z2326,(R Z7540 u82 82),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1306 u81 81) u121 121),Z2867,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u96 Z1605 96),(R (R (R Z6193 u34 34) u74 74) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩⟩,⟨⟨Z380,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R Z7228 u34 34) u74 74) u98 98),Z380⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R u112 Z2388 112),(R (R Z7688 u34 34) u98 98),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1397,Z3044,Z1397,Z1397⟩,⟨Z1770,(R (R Z6779 u77 77) u82 82),Z1770,Z1770⟩⟩,⟨⟨(R Z560 u67 67),(R (R Z2187 u74 74) u98 98),(R (R (R Z7310 u34 34) u82 82) u98 98),(R Z560 u67 67)⟩,⟨(R Z1147 u82 82),(R u112 Z2480 112),(R (R Z7758 u34 34) u98 98),(R Z1147 u82 82)⟩,⟨(R u96 Z1457 96),(R (R Z3157 u117 117) u121 121),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z1868 u98 98),(R Z6906 u74 74),(R Z1868 u98 98),(R Z1868 u98 98)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z1978,(R Z7054 u82 82),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2274 112),(R Z7513 u82 82),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1236 96),(R u114 Z2779 114),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u96 Z1556 96),Z3712,(R u96 Z1556 96),(R u96 Z1556 96)⟩⟩,⟨⟨(R Z294 u66 66),Z2024,(R (R (R Z7178 u34 34) u74 74) u98 98),(R Z294 u66 66)⟩,⟨Z993,Z2333,(R (R Z7589 u34 34) u98 98),Z993⟩,⟨Z1340,Z2892,Z1340,Z1340⟩,⟨(R u96 Z1643 96),(R (R (R Z6362 u34 34) u82 82) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2130 u97 97) u121 121),(R Z7241 u74 74),(R u65 Z446 65)⟩,⟨(R (R Z1091 u81 81) u117 117),(R u112 Z2430 112),(R (R Z7694 u34 34) u98 98),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1406,(R (R Z3051 u115 115) u121 121),Z1406,Z1406⟩,⟨Z1796,(R Z6799 u82 82),Z1796,Z1796⟩⟩,⟨⟨Z567,Z2203,(R (R Z7353 u34 34) u98 98),Z567⟩,⟨Z1164,(R u114 (R u113 Z2550 113) 114),Z1164,Z1164⟩,⟨Z1484,Z3211,Z1484,Z1484⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z6922 u34 34) u98 98),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩⟩⟩,⟨⟨⟨Z186,Z1993,(R Z7082 u82 82),Z186⟩,⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R u112 Z2281 112),(R (R (R Z7523 u34 34) u82 82) u98 98),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1254,(R (R (R Z2813 u51 51) u53 53) u183 183),Z1254,Z1254⟩,⟨(R u96 Z1560 96),Z3830,(R u96 Z1560 96),(R u96 Z1560 96)⟩⟩,⟨⟨Z300,(R u112 Z2061 112),(R (R Z7204 u74 74) u82 82),Z300⟩,⟨Z1023,(R Z2346 u77 77),Z7609,Z1023⟩,⟨Z1360,(R u114 Z2986 114),Z1360,Z1360⟩,⟨(R u96 Z1648 96),(R Z6748 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩,⟨⟨(R u2 Z470 2),Z2139,(R (R (R Z7251 u34 34) u74 74) u98 98),(R u2 Z470 2)⟩,⟨Z1101,(R u112 Z2435 112),(R (R Z7743 u34 34) u98 98),Z1101⟩,⟨Z1412,Z3103,Z1412,Z1412⟩,⟨Z1818,(R (R Z6841 u34 34) u98 98),Z1818,Z1818⟩⟩,⟨⟨(R Z614 u74 74),Z2217,(R (R Z7361 u34 34) u98 98),(R Z614 u74 74)⟩,⟨Z1181,(R (R (R Z2649 u50 50) u51 51) u180 180),Z1181,Z1181⟩,⟨Z1499,Z3260,Z1499,Z1499⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z6961 u34 34) u98 98),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z2014,(R Z7093 u82 82),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z2312,(R (R (R Z7527 u34 34) u82 82) u98 98),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1292,(R (R Z2835 u115 115) u117 117),Z1292,Z1292⟩,⟨(R u96 Z1601 96),Z5588,(R u96 Z1601 96),(R u96 Z1601 96)⟩⟩,⟨⟨(R Z347 u67 67),(R u112 Z2073 112),(R (R Z7208 u74 74) u82 82),(R Z347 u67 67)⟩,⟨(R Z1038 u82 82),(R u112 Z2377 112),(R (R Z7645 u34 34) u98 98),(R Z1038 u82 82)⟩,⟨Z1380,Z3009,Z1380,Z1380⟩,⟨(R u96 Z1653 96),(R Z6764 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R Z2162 u34 34),(R (R (R Z7255 u34 34) u74 74) u98 98),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1131,(R u112 Z2473 112),(R (R Z7748 u34 34) u98 98),Z1131⟩,⟨(R u96 Z1445 96),Z3147,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z1852,(R (R Z6847 u34 34) u98 98),Z1852,Z1852⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z2229,(R (R (R Z7434 u34 34) u77 77) u98 98),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1187,(R u114 Z2670 114),Z1187,Z1187⟩,⟨Z1507,(R u112 (R u96 Z3306 96) 112),Z1507,Z1507⟩,⟨(R Z1950 u34 34),(R (R Z6995 u34 34) u98 98),(R Z1950 u34 34),(R Z1950 u34 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z1971 u98 98),(R Z7041 u74 74),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z774 u77 77),(R u48 Z2253 48),(R (R (R Z7502 u34 34) u82 82) u98 98),(R Z774 u77 77)⟩,⟨Z1198,(R u114 Z2771 114),Z1198,Z1198⟩,⟨(R u96 Z1547 96),Z3656,(R u96 Z1547 96),(R u96 Z1547 96)⟩⟩,⟨⟨(R u65 Z233 65),Z2019,(R (R Z7131 u34 34) u98 98),(R u65 Z233 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z2327,Z7570,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1315,Z2887,Z1315,Z1315⟩,⟨(R u96 Z1606 96),(R (R (R Z6194 u34 34) u74 74) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩⟩,⟨⟨Z391,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R Z7238 u34 34) u74 74) u98 98),Z391⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R u112 Z2389 112),(R (R Z7689 u34 34) u98 98),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1400,(R (R Z3046 u115 115) u121 121),Z1400,Z1400⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R Z6783 u34 34) u77 77) u98 98),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩⟩,⟨⟨(R Z562 u67 67),(R (R Z2188 u74 74) u98 98),(R (R Z7322 u34 34) u98 98),(R Z562 u67 67)⟩,⟨Z1148,(R u112 Z2481 112),(R (R Z7761 u34 34) u98 98),Z1148⟩,⟨Z1466,Z3158,Z1466,Z1466⟩,⟨Z1871,(R (R (R Z6907 u34 34) u74 74) u98 98),Z1871,Z1871⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z1988,(R (R Z7068 u77 77) u82 82),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2275 112),(R Z7514 u82 82),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1238 96),(R Z2784 u117 117),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u96 Z1557 96),Z3759,(R u96 Z1557 96),(R u96 Z1557 96)⟩⟩,⟨⟨(R Z295 u66 66),Z2027,(R (R (R Z7188 u74 74) u77 77) u82 82),(R Z295 u66 66)⟩,⟨Z999,Z2335,(R (R Z7590 u34 34) u98 98),Z999⟩,⟨(R (R Z1357 u74 74) u82 82),Z2946,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u96 Z1644 96),(R (R (R Z6364 u34 34) u82 82) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2133 u97 97) u121 121),(R (R (R Z7248 u34 34) u74 74) u98 98),(R u65 Z447 65)⟩,⟨(R (R Z1093 u81 81) u117 117),(R u112 Z2431 112),(R (R Z7696 u34 34) u98 98),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1409,Z3052,Z1409,Z1409⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6808 u34 34) u98 98),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩⟩,⟨⟨Z600,Z2204,(R (R Z7354 u34 34) u98 98),Z600⟩,⟨Z1167,(R u114 (R u113 Z2553 113) 114),Z1167,Z1167⟩,⟨Z1485,Z3222,Z1485,Z1485⟩,⟨Z1899,(R (R (R Z6936 u34 34) u77 77) u98 98),Z1899,Z1899⟩⟩⟩,⟨⟨⟨Z187,Z1996,(R Z7083 u82 82),Z187⟩,⟨Z936,(R u112 Z2285 112),(R (R (R Z7524 u34 34) u82 82) u98 98),Z936⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z2823,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u32 Z1573 32),Z3875,(R u32 Z1573 32),(R u32 Z1573 32)⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),(R u112 Z2064 112),(R (R (R (R Z7205 u34 34) u74 74) u82 82) u98 98),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1024,(R u48 Z2349 48),(R (R Z7633 u34 34) u98 98),Z1024⟩,⟨Z1374,(R u114 Z2990 114),Z1374,Z1374⟩,⟨(R u96 Z1649 96),(R (R (R Z6754 u34 34) u74 74) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨(R u2 Z477 2),Z2142,(R (R (R Z7252 u34 34) u74 74) u98 98),(R u2 Z477 2)⟩,⟨Z1102,(R u112 Z2436 112),(R (R Z7744 u34 34) u98 98),Z1102⟩,⟨(R u32 Z1418 32),Z3104,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z1828,(R (R Z6843 u34 34) u98 98),Z1828,Z1828⟩⟩,⟨⟨(R Z617 u74 74),Z2218,(R (R (R (R Z7401 u34 34) u77 77) u82 82) u98 98),(R Z617 u74 74)⟩,⟨Z1184,(R (R (R Z2651 u50 50) u51 51) u180 180),Z1184,Z1184⟩,⟨Z1501,Z3261,Z1501,Z1501⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z6972 u34 34) u98 98),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z2015,Z7095,(R u65 Z221 65)⟩,⟨Z967,Z2313,(R (R (R Z7528 u34 34) u82 82) u98 98),Z967⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R Z2836 u115 115) u117 117),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u96 Z1602 96),Z5591,(R u96 Z1602 96),(R u96 Z1602 96)⟩⟩,⟨⟨(R Z348 u67 67),(R u112 Z2074 112),(R (R Z7214 u74 74) u82 82),(R Z348 u67 67)⟩,⟨(R Z1039 u82 82),(R u112 Z2378 112),(R (R Z7649 u34 34) u98 98),(R Z1039 u82 82)⟩,⟨Z1388,(R (R (R Z3023 u51 51) u57 57) u187 187),Z1388,Z1388⟩,⟨(R u96 Z1655 96),(R (R Z6769 u34 34) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z2165,(R (R (R Z7256 u34 34) u74 74) u98 98),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1137,(R u112 Z2474 112),(R (R Z7749 u34 34) u98 98),Z1137⟩,⟨(R u96 Z1446 96),(R (R Z3152 u117 117) u121 121),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z1854,Z6888,Z1854,Z1854⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z2230,(R (R (R Z7446 u34 34) u77 77) u98 98),(R (R Z720 u74 74) u77 77)⟩,⟨Z1190,Z2673,Z1190,Z1190⟩,⟨Z1510,(R u112 (R u96 Z3309 96) 112),Z1510,Z1510⟩,⟨Z1954,(R (R Z6997 u34 34) u98 98),Z1954,Z1954⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R Z1976 u98 98),(R Z7042 u74 74),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2269 112),(R Z7504 u82 82),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1229 96),(R u114 Z2777 114),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u96 Z1548 96),Z3675,(R u96 Z1548 96),(R u96 Z1548 96)⟩⟩,⟨⟨(R u65 Z239 65),Z2020,(R (R Z7136 u34 34) u98 98),(R u65 Z239 65)⟩,⟨Z989,Z2329,(R (R Z7578 u34 34) u98 98),Z989⟩,⟨Z1316,Z2890,Z1316,Z1316⟩,⟨(R u96 Z1607 96),(R (R (R Z6195 u34 34) u74 74) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩⟩,⟨⟨Z392,Z2113,(R Z7239 u74 74),Z392⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R u112 Z2428 112),(R (R Z7690 u34 34) u98 98),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1401,(R (R Z3047 u115 115) u121 121),Z1401,Z1401⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R Z6796 u34 34) u82 82) u98 98),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩⟩,⟨⟨(R Z563 u67 67),Z2189,(R (R Z7333 u34 34) u98 98),(R Z563 u67 67)⟩,⟨Z1160,(R u112 Z2487 112),(R (R Z7768 u34 34) u98 98),Z1160⟩,⟨Z1472,Z3189,Z1472,Z1472⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6908 u74 74),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z1989,(R Z7069 u77 77),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u2 Z895 2),(R u112 Z2279 112),(R Z7518 u82 82),(R u2 Z895 2)⟩,⟨(R u96 Z1244 96),Z2787,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u96 Z1558 96),Z3761,(R u96 Z1558 96),(R u96 Z1558 96)⟩⟩,⟨⟨(R Z296 u66 66),Z2028,(R (R (R (R Z7192 u34 34) u74 74) u77 77) u98 98),(R Z296 u66 66)⟩,⟨Z1021,Z2338,(R (R Z7595 u34 34) u98 98),Z1021⟩,⟨(R (R Z1358 u74 74) u82 82),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u96 Z1645 96),(R (R Z6454 u34 34) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2134 u97 97) u121 121),(R (R (R Z7249 u34 34) u74 74) u98 98),(R u65 Z452 65)⟩,⟨(R (R Z1094 u81 81) u117 117),(R u112 Z2432 112),(R (R Z7734 u34 34) u98 98),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1410,Z3054,Z1410,Z1410⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6819 u34 34) u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R Z612 u74 74),Z2205,(R (R Z7355 u34 34) u98 98),(R Z612 u74 74)⟩,⟨Z1175,(R u114 (R (R Z2574 u82 82) u98 98) 114),Z1175,Z1175⟩,⟨Z1486,Z3248,Z1486,Z1486⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R (R Z6949 u34 34) u82 82) u98 98),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z2006,(R Z7084 u82 82),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R u112 Z2286 112),(R (R (R Z7525 u34 34) u82 82) u98 98),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z2833,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u96 Z1599 96),Z4984,(R u96 Z1599 96),(R u96 Z1599 96)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R u112 Z2065 112),(R (R Z7206 u74 74) u82 82),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1025,(R u112 Z2375 112),(R (R Z7643 u34 34) u98 98),Z1025⟩,⟨Z1375,(R Z2995 u121 121),Z1375,Z1375⟩,⟨(R u96 Z1650 96),(R Z6755 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩⟩,⟨⟨(R u2 Z479 2),Z2146,(R (R (R Z7253 u34 34) u74 74) u98 98),(R u2 Z479 2)⟩,⟨Z1124,(R u48 Z2471 48),(R (R Z7746 u34 34) u98 98),Z1124⟩,⟨(R u96 Z1440 96),Z3115,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z1842 u34 34),(R (R Z6845 u34 34) u98 98),(R Z1842 u34 34),(R Z1842 u34 34)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z2223,(R (R (R Z7413 u34 34) u77 77) u98 98),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1185,(R (R (R Z2652 u50 50) u51 51) u180 180),Z1185,Z1185⟩,⟨Z1503,Z3262,Z1503,Z1503⟩,⟨Z1924,(R (R Z6982 u34 34) u98 98),Z1924,Z1924⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z2016,(R (R Z7108 u34 34) u98 98),(R u65 Z226 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z2314,(R (R (R Z7529 u34 34) u82 82) u98 98),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z2839 u115 115) u117 117),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u96 Z1603 96),Z5593,(R u96 Z1603 96),(R u96 Z1603 96)⟩⟩,⟨⟨(R Z349 u67 67),Z2083,(R (R (R Z7217 u34 34) u74 74) u98 98),(R Z349 u67 67)⟩,⟨Z1042,(R u112 Z2385 112),(R (R Z7650 u34 34) u98 98),Z1042⟩,⟨Z1394,(R (R (R Z3025 u51 51) u57 57) u187 187),Z1394,Z1394⟩,⟨(R u96 Z1658 96),Z6771,(R u96 Z1658 96),(R u96 Z1658 96)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z2168,(R Z7266 u74 74),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1141,(R u112 Z2477 112),(R (R Z7751 u34 34) u98 98),Z1141⟩,⟨(R u96 Z1450 96),(R (R Z3153 u117 117) u121 121),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z1865 u98 98),(R (R Z6891 u34 34) u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩⟩,⟨⟨Z735,Z2235,(R (R (R Z7452 u34 34) u77 77) u98 98),Z735⟩,⟨Z1192,(R Z2679 u115 115),Z1192,Z1192⟩,⟨(R Z1515 u77 77),(R u112 (R u96 Z3310 96) 112),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z1959,(R (R Z6998 u34 34) u98 98),Z1959,Z1959⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11907 ok11907)
