import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s14113 : Store4 := (node (node (node (node (node (lf 90117) (lf 128106595147973) (lf 1144050661371592886) (lf 90169483231246)) (node (lf 14295670941) (lf 131405532717199) (lf 3277079) (lf 135255768875116)) (node (lf 90673421238059478307602444) (lf 14832853149) (lf 3187075) (lf 90673421238059478307602444)) (node (lf 16711622837) (lf 139104396091597) (lf 1080983764853276739) (lf 16711622837))) (node (node (lf 110512261243017) (lf 58829174317131) (lf 139105067229403) (lf 137448483930126)) (node (lf 1279072875734867980) (lf 16174948557) (lf 3506477) (lf 130855440597066)) (node (lf 131403519221927) (lf 17114587295) (lf 783709902542848024) (lf 131403519221927)) (node (lf 12685058205) (lf 69826438094895) (lf 8855364989270316662824) (lf 12685058205))) (node (node (lf 80999653353768227677749252) (lf 100344827939109294114947084) (lf 1139548161054572732) (lf 111063828348996)) (node (lf 161631296618535) (lf 135804250415303) (lf 3342663) (lf 161631296618535)) (node (lf 16174686383) (lf 66528037642281) (lf 1134999473396146216) (lf 16174686383)) (node (lf 1564849) (lf 16577896691) (lf 127552476479496) (lf 1564849))) (node (node (lf 113260302041231) (lf 1695823) (lf 3162371) (lf 129755928952906)) (node (lf 128104984289447) (lf 16711884953) (lf 3260771) (lf 128104984289447)) (node (lf 16443154597) (lf 7315742795) (lf 1135006070465912884) (lf 16443154597)) (node (lf 1630279) (lf 1135043461982863540) (lf 107761535320076) (lf 1630279)))) (node (node (node (lf 4630585349) (lf 128107132035269) (lf 66528306077785) (lf 1163278)) (node (lf 152837888065560) (lf 131406606491791) (lf 3490077) (lf 135256305746036)) (node (lf 103915460010125) (lf 16980353229) (lf 3342715) (lf 103915460010125)) (node (lf 1531963) (lf 1080994218401956012) (lf 1144046255204073539) (lf 1531963))) (node (node (lf 109962438312073) (lf 99740291233316286277107722) (lf 9372081034555501134010) (lf 129753378816036)) (node (lf 14899470478) (lf 16174948497) (lf 3277107) (lf 130857453863016)) (node (lf 131403384938639) (lf 1827033) (lf 810734798842003486) (lf 131403384938639)) (node (lf 16980091037) (lf 1144046262788374702) (lf 9150548930943806783542) (lf 16980091037))) (node (node (lf 94568470151309) (lf 121509793849541) (lf 69827243729007) (lf 130855037943876)) (node (lf 11678318759) (lf 135254830153943) (lf 3342667) (lf 11678318759)) (node (lf 11879653521) (lf 1621361844068098088) (lf 1080958476085649452) (lf 11879653521)) (node (lf 104466222612656) (lf 2007157) (lf 137448081276936) (lf 104466222612656))) (node (node (lf 79724190736521) (lf 61028197523471) (lf 3227907) (lf 137452510462026)) (node (lf 101716168319113) (lf 138003676356811) (lf 3211625) (lf 101716168319113)) (node (lf 974903) (lf 16040960235) (lf 954873077803057219) (lf 974903)) (node (lf 118211393167559) (lf 2023543) (lf 129751768203276) (lf 118211393167559)))) (node (node (node (lf 1122313) (lf 128106595131529) (lf 1121531563521802424) (lf 135249460641806)) (node (lf 118759605084296) (lf 5436465169) (lf 3309861) (lf 127556503011396)) (node (lf 846773498580074636) (lf 6376087631) (lf 783705504496336912) (lf 846773498580074636)) (node (lf 16778772667) (lf 69826572574827) (lf 9371657643955939688476) (lf 16778772667))) (node (node (lf 106507) (lf 1053962173398221003) (lf 9372076526007534436538) (lf 135250937036836)) (node (lf 1315075283132653572) (lf 14564368581) (lf 3547567) (lf 134156257230956)) (node (lf 1071953480082833550) (lf 1777873) (lf 1134993975838007326) (lf 1071953480082833550)) (node (lf 12819292335) (lf 62129856946281) (lf 8707493781512778776584) (lf 12819292335))) (node (node (lf 918828892453732493) (lf 130305886871693) (lf 140204578824415) (lf 111063962566726)) (node (lf 22542605918217) (lf 14564384981) (lf 3391829) (lf 22542605918217)) (node (lf 20535787572) (lf 136904835670185) (lf 900815587818102830) (lf 20535787572)) (node (lf 1613893) (lf 1675405039931916340) (lf 127552476479496) (lf 1613893))) (node (node (lf 936845489248239752) (lf 114912858300559) (lf 3326211) (lf 1998964)) (node (lf 8560118009301034123428) (lf 1810525) (lf 3244399) (lf 8560118009301034123428)) (node (lf 135252682408119) (lf 16040943819) (lf 1080976068271767619) (lf 135252682408119)) (node (lf 14362984647) (lf 1684412239320891446) (lf 107761535320076) (lf 14362984647)))) (node (node (node (lf 40134926082057) (lf 7969930299079227113608) (lf 69827243499579) (lf 127552879132686)) (node (lf 3959676939) (lf 14027448521) (lf 3227943) (lf 135253084520516)) (node (lf 1062952877763625100) (lf 17114587351) (lf 1080943082922860560) (lf 1062952877763625100)) (node (lf 12685107381) (lf 62129856700463) (lf 9371783745845017919518) (lf 12685107381))) (node (node (lf 614411) (lf 128657491869899) (lf 139105067245757) (lf 111061815083046)) (node (lf 11544101029) (lf 16443416773) (lf 3162439) (lf 135255903092846)) (node (lf 7583703085) (lf 1990891) (lf 900812289283219496) (lf 7583703085)) (node (lf 17114325167) (lf 1085498367919587536) (lf 91268592222216) (lf 17114325167))) (node (node (lf 43432789811215) (lf 121509793800333) (lf 140204310257855) (lf 135253218738246)) (node (lf 97318121824421) (lf 14564368585) (lf 3514795) (lf 97318121824421)) (node (lf 12416622757) (lf 136355079848104) (lf 1116988373153112110) (lf 12416622757)) (node (lf 116561924391109) (lf 139104664576181) (lf 137448081276936) (lf 116561924391109))) (node (node (lf 1745053) (lf 131405532717255) (lf 3244301) (lf 130857453863016)) (node (lf 8560118009301034107016) (lf 8389369885) (lf 3211639) (lf 8560118009301034107016)) (node (lf 12416639145) (lf 68726792233005) (lf 1117005965339246659) (lf 12416639145)) (node (lf 57729259986953) (lf 140204310192311) (lf 130851279847436) (lf 57729259986953))))) (node (node (node (node (lf 141841429250052) (lf 110514274869385) (lf 1144050111280234678) (lf 91268994875406)) (node (lf 116560313417880) (lf 131406606491847) (lf 3244315) (lf 137454792163436)) (node (lf 97318390243469) (lf 14832804045) (lf 3219847) (lf 97318390243469)) (node (lf 12416524441) (lf 139104127393965) (lf 1135026961187029059) (lf 12416524441))) (node (node (lf 92369178460297) (lf 58829040082955) (lf 139105067229371) (lf 9224434964440348983310)) (node (lf 120958896808076) (lf 14027432081) (lf 3522861) (lf 134153975529546)) (node (lf 131403519221903) (lf 9371950412022486253726) (lf 1080947480969371672) (lf 131403519221903)) (node (lf 16980091061) (lf 13503521126143666798638) (lf 9372026945722454507560) (lf 16980091061))) (node (node (lf 81000834017446539126980612) (lf 100344827939109294114897932) (lf 1139548160517701820) (lf 1605700)) (node (lf 161631833489447) (lf 135804653068487) (lf 3195211) (lf 161631833489447)) (node (lf 11879686313) (lf 62129453998121) (lf 1144006672785104936) (lf 11879686313)) (node (lf 1548473) (lf 16846332147) (lf 129751499767816) (lf 1548473))) (node (node (lf 113261375783055) (lf 61028197556295) (lf 3187075) (lf 130855440597066)) (node (lf 128105521160359) (lf 1794139) (lf 3309923) (lf 128105521160359)) (node (lf 1499191) (lf 8255299691) (lf 927843783054745658) (lf 1499191)) (node (lf 1468216364308684866) (lf 1117027414004367540) (lf 108861046964236) (lf 1468216364308684866)))) (node (node (node (lf 2483134469) (lf 114912455598217) (lf 136905775554793) (lf 127552879132686)) (node (lf 152837888065566) (lf 8191291231262545068174) (lf 3178789) (lf 137455329034356)) (node (lf 130304812884133) (lf 14832738461) (lf 3416479) (lf 130304812884133)) (node (lf 1007675) (lf 1135037413930401964) (lf 1135043453861691459) (lf 1007675))) (node (node (lf 900812294652559497) (lf 99740291233317385788735498) (lf 9372081034555501002938) (lf 108862657576996)) (node (lf 14899724447) (lf 1744981) (lf 3309875) (lf 134155988795496)) (node (lf 131404458745999) (lf 1827025) (lf 954849988058832926) (lf 131404458745999)) (node (lf 12819325111) (lf 1080995317913600174) (lf 9371927876426256826426) (lf 12819325111))) (node (node (lf 112160656195725) (lf 130305886871749) (lf 140204578889967) (lf 134153572876356)) (node (lf 12215189671) (lf 135254427492550) (lf 3490125) (lf 12215189671)) (node (lf 16174686377) (lf 1621357445551554600) (lf 1116987273641484332) (lf 16174686377)) (node (lf 565315) (lf 68727597867093) (lf 107761266884616) (lf 565315))) (node (node (lf 936828446616682632) (lf 100948774286038799349235726) (lf 3260675) (lf 1900648)) (node (lf 128105521160357) (lf 137453853442267) (lf 3309929) (lf 128105521160357)) (node (lf 7986405415) (lf 16846266603) (lf 1080973869248479299) (lf 7986405415)) (node (lf 117661570236615) (lf 69827109511255) (lf 130851279847436) (lf 117661570236615)))) (node (node (node (lf 40134925950981) (lf 128107132035209) (lf 1121531562716496056) (lf 137448483930126)) (node (lf 3959676957) (lf 7583965261) (lf 3326245) (lf 129755526299716)) (node (lf 1062952877965025444) (lf 14967070935) (lf 810727102260609040) (lf 1062952877965025444)) (node (lf 4094074925) (lf 62129856929839) (lf 9371783744745506291740) (lf 4094074925))) (node (node (lf 5033271307) (lf 119860593524939) (lf 2072701) (lf 137449960325156)) (node (lf 1315079681179164676) (lf 16443449557) (lf 3178821) (lf 135255768875116)) (node (lf 1071961176731410574) (lf 122060556402896) (lf 1144001175226966046) (lf 1071961176731410574)) (node (lf 12819292319) (lf 62129722695761) (lf 78074452492296) (lf 12819292319))) (node (node (lf 1171471) (lf 130306155323589) (lf 140204578824383) (lf 1622086)) (node (lf 57727112241189) (lf 14564384969) (lf 3318163) (lf 57727112241189)) (node (lf 20535787574) (lf 136355549880520) (lf 918829986596020270) (lf 20535787574)) (node (lf 11953832472922519257092) (lf 1675407238955171892) (lf 129751499767816) (lf 11953832472922519257092))) (node (node (lf 1482905) (lf 131405666967751) (lf 3350935) (lf 2015350)) (node (lf 8560081976655523119240) (lf 6241869909) (lf 3285391) (lf 8560081976655523119240)) (node (lf 135252279746726) (lf 16846250187) (lf 1117004865827602499) (lf 135252279746726)) (node (lf 1646665) (lf 1684415537855774774) (lf 111060070252556) (lf 1646665)))) (node (node (node (lf 9740205152083120300036) (lf 8560262142083443769480) (lf 13946306041455445884986) (lf 130851414065166)) (node (lf 6107389983) (lf 16174948559) (lf 3260711) (lf 111063962566726)) (node (lf 1433647) (lf 14967038111) (lf 1116971880478695440) (lf 1433647)) (node (lf 12685107373) (lf 69826438324303) (lf 9371927861033094037534) (lf 12685107373))) (node (node (lf 42332338626571) (lf 1679437) (lf 139105067180221) (lf 135251071254566)) (node (lf 12080971941) (lf 1098999269854716100) (lf 3211591) (lf 137454926381166)) (node (lf 11879702701) (lf 1982698) (lf 918826688061136936) (lf 11879702701)) (node (lf 9371806279240076607646) (lf 1085498367919390896) (lf 107761266884616) (lf 9371806279240076607646))) (node (node (lf 9961448981879765196810) (lf 130305886822541) (lf 1148555360443678942) (lf 137452242026566)) (node (lf 101716168335525) (lf 16711885013) (lf 3162467) (lf 101716168335525)) (node (lf 134702591025317) (lf 1925227) (lf 1135002771931029550) (lf 134702591025317)) (node (lf 13691846853) (lf 136905641074869) (lf 78074720927756) (lf 13691846853))) (node (node (lf 1745077) (lf 113813078204559) (lf 3211535) (lf 135255500439656)) (node (lf 1417261) (lf 14832853205) (lf 3252619) (lf 1417261)) (node (lf 12416639129) (lf 13429788193594314408012) (lf 1135020364117164099) (lf 12416639129)) (node (lf 57729259970569) (lf 1144050661371822294) (lf 135249326424076) (lf 57729259970569))))) (node (node (node (node (lf 872488965) (lf 128107668906183) (lf 2039929) (lf 107761669537806)) (node (lf 5838725145) (lf 122609439662223) (lf 3277083) (lf 135255903092846)) (node (lf 130304007577765) (lf 16980353237) (lf 3277179) (lf 130304007577765)) (node (lf 16711622825) (lf 1135039063399416012) (lf 1117024657037197379) (lf 16711622825))) (node (node (lf 109961364504713) (lf 99739700883462732043010058) (lf 140204578857179) (lf 91270471270436)) (node (lf 1302559) (lf 16174948553) (lf 3162419) (lf 135253487173706)) (node (lf 105015105872015) (lf 1585318752055656528) (lf 1116976278525206552) (lf 105015105872015)) (node (lf 12684992669) (lf 132507191861423) (lf 7896026213243641315372) (lf 12684992669))) (node (node (lf 112711552868493) (lf 114912724082885) (lf 1139544861982818492) (lf 127556503011396)) (node (lf 161631833538599) (lf 1108007568621101254) (lf 3244363) (lf 161631833538599)) (node (lf 11879686289) (lf 66527500509225) (lf 783720897659125804) (lf 11879686289)) (node (lf 1548465) (lf 16846348531) (lf 130851011411976) (lf 1548465))) (node (node (lf 113261375897743) (lf 43435743043599) (lf 3195139) (lf 134153975529546)) (node (lf 128104447402121) (lf 8255135819) (lf 3342691) (lf 128104447402121)) (node (lf 450599) (lf 7449960523) (lf 1080966172667043898) (lf 450599)) (node (lf 1468220762355195970) (lf 1135041812513849524) (lf 111060070252556) (lf 1468220762355195970)))) (node (node (node (lf 4630618117) (lf 128107668906181) (lf 1121531563521933528) (lf 129751902421006)) (node (lf 12416393353) (lf 8781650092566125297806) (lf 3195173) (lf 137455463252086)) (node (lf 130303739076749) (lf 16980353181) (lf 3506557) (lf 130303739076749)) (node (lf 12752224443) (lf 1135039063399170220) (lf 1144050653250650179) (lf 12752224443))) (node (node (lf 900812294652559497) (lf 120410416455883) (lf 9372081034554964132026) (lf 111061680865316)) (node (lf 122058542669966) (lf 1531274456747122756) (lf 3326259) (lf 135255500439656)) (node (lf 855780697969049742) (lf 1810649) (lf 1080950779504255006) (lf 855780697969049742)) (node (lf 12819325103) (lf 1144046262788145326) (lf 76974940848136) (lf 12819325103))) (node (node (lf 112161729937549) (lf 112713566560397) (lf 140204578889951) (lf 135253084520516)) (node (lf 12215238823) (lf 135254830145734) (lf 3539277) (lf 12215238823)) (node (lf 16174686353) (lf 1621361843598065704) (lf 1135001672419401772) (lf 16174686353)) (node (lf 581699) (lf 68727597867061) (lf 108860778528776) (lf 581699))) (node (node (lf 936845489248256140) (lf 114912858300615) (lf 3293443) (lf 1933420)) (node (lf 128104447385737) (lf 137453719216330) (lf 3342697) (lf 128104447385737)) (node (lf 135802102669479) (lf 15906726091) (lf 1117002666804314179) (lf 135802102669479)) (node (lf 13826064583) (lf 1684415537923154006) (lf 135249326424076) (lf 13826064583)))) (node (node (node (lf 22541666230281) (lf 128107668906121) (lf 1121530463204868280) (lf 107761669537806)) (node (lf 6107160605) (lf 5436448785) (lf 3162407) (lf 130855037943876)) (node (lf 1062946280693858444) (lf 14967070927) (lf 954842291477438480) (lf 1062946280693858444)) (node (lf 8389107757) (lf 69826572574799) (lf 9371927859933582409756) (lf 8389107757))) (node (node (lf 122891) (lf 128656686547147) (lf 68727732084845) (lf 1359910)) (node (lf 1315079681447600132) (lf 134705007206597) (lf 3293509) (lf 137454792163436)) (node (lf 1071961176664227982) (lf 876611) (lf 774711499381112872) (lf 1071961176664227982)) (node (lf 17114325175) (lf 132507192107241) (lf 78074452492296) (lf 17114325175))) (node (node (lf 43431850270731) (lf 114912724033677) (lf 140204578693311) (lf 129755660517446)) (node (lf 57727112241161) (lf 16711885015) (lf 3408225) (lf 57727112241161)) (node (lf 1482805) (lf 136355549880488) (lf 963865983540813870) (lf 1482805)) (node (lf 11953868501719538221060) (lf 139104933028083) (lf 130851011411976) (lf 11953868501719538221060))) (node (node (lf 1745049) (lf 114912858267791) (lf 3178761) (lf 2048122)) (node (lf 8560118005452542083208) (lf 6241820749) (lf 3482023) (lf 8560118005452542083208)) (node (lf 135252682399910) (lf 1941613) (lf 1135019264605519939) (lf 135252682399910)) (node (lf 57729259987013) (lf 136905775308983) (lf 127552744914956) (lf 57729259987013)))) (node (node (node (lf 9740205152083657170948) (lf 8560262142083443753096) (lf 13946297033705294348346) (lf 134149948997646)) (node (lf 1270064576834273290) (lf 14027448465) (lf 3309863) (lf 127556905664586)) (node (lf 61026049777679) (lf 17114587343) (lf 1134986279256612880) (lf 61026049777679)) (node (lf 16980091067) (lf 69826438324271) (lf 8043618178033072422952) (lf 16980091067))) (node (node (lf 42334217674763) (lf 59928551710789) (lf 1139548161054703836) (lf 137450094542886)) (node (lf 12081004709) (lf 1761367) (lf 3260743) (lf 12081004709)) (node (lf 11879702697) (lf 1908841) (lf 1080956277062393896) (lf 11879702697)) (node (lf 1564861) (lf 1085498367650955440) (lf 111059801817096) (lf 1564861))) (node (node (lf 9961593105864873598986) (lf 8707854109071898132620) (lf 1148555360443547838) (lf 1654858)) (node (lf 92919941079177) (lf 16711885001) (lf 3195235) (lf 92919941079177)) (node (lf 12685058213) (lf 7449976939) (lf 1144009971319988270) (lf 12685058213)) (node (lf 14228717765) (lf 139104664330421) (lf 90169349013516) (lf 14228717765))) (node (node (lf 14295474329) (lf 131406606491851) (lf 3244303) (lf 137454523727976)) (node (lf 59926403915789) (lf 14832853197) (lf 3277175) (lf 59926403915789)) (node (lf 16711622839) (lf 13429734148749316948012) (lf 1080980466318344259) (lf 16711622839)) (node (lf 114912455614661) (lf 1144050661371822262) (lf 137448349712396) (lf 114912455614661))))) (node (node (node (node (lf 2483101701) (lf 128106595147913) (lf 66528440393833) (lf 111060204470286)) (node (lf 5838921753) (lf 131405532684431) (lf 3293467) (lf 137454926381166)) (node (lf 130304007577741) (lf 14832803997) (lf 3309947) (lf 130304007577741)) (node (lf 16711622809) (lf 1135039063399415980) (lf 1135039055815114819) (lf 16711622809))) (node (node (lf 109962438246537) (lf 99740291179273090748661770) (lf 9372081034555501134042) (lf 1343524)) (node (lf 253967) (lf 14027399313) (lf 3195187) (lf 137452510462026)) (node (lf 131404458746023) (lf 1827037) (lf 783713201077731358) (lf 131404458746023)) (node (lf 16980091053) (lf 1144046262788374734) (lf 7896044233139708969014) (lf 16980091053))) (node (node (lf 112711552966797) (lf 114912724082829) (lf 2089087) (lf 129755526299716)) (node (lf 100617059377319) (lf 122060287959238) (lf 3293515) (lf 100617059377319)) (node (lf 16174686381) (lf 1621361844068098120) (lf 927836086473351212) (lf 16174686381)) (node (lf 1515697) (lf 137455464251635) (lf 135249057988616) (lf 1515697))) (node (node (lf 9346855575561) (lf 61028197556239) (lf 3219847) (lf 135253487173706)) (node (lf 128104984289445) (lf 138003542139083) (lf 3178857) (lf 128104984289445)) (node (lf 7986405415) (lf 8255266891) (lf 1144016568389754938) (lf 7986405415)) (node (lf 1468220762757849154) (lf 1135043461982617780) (lf 1146892) (lf 1468220762757849154)))) (node (node (node (lf 4630814725) (lf 119310502109321) (lf 1121531563521933496) (lf 130851414065166)) (node (lf 14563877001) (lf 8781650092566125265038) (lf 3260709) (lf 111063828348996)) (node (lf 130304812884109) (lf 1826911) (lf 756683906732064784) (lf 130304812884109)) (node (lf 16778756283) (lf 1957999) (lf 6862900443329807499280) (lf 16778756283))) (node (node (lf 1006739467) (lf 129207314800843) (lf 9298289549712696230074) (lf 130852890460196)) (node (lf 1351717) (lf 134704738771141) (lf 3350935) (lf 137454523727976)) (node (lf 1071961176731410598) (lf 1810641) (lf 1116979577060089886) (lf 1071961176731410598)) (node (lf 12819325087) (lf 1144045712696787118) (lf 76974940848136) (lf 12819325087))) (node (node (lf 112161730035853) (lf 121509793849485) (lf 140204578889919) (lf 137452107808836)) (node (lf 1384489) (lf 8120901717) (lf 3457359) (lf 1384489)) (node (lf 20535754804) (lf 132506789159081) (lf 1144008871808360492) (lf 20535754804)) (node (lf 614467) (lf 66528305913909) (lf 111059801817096) (lf 614467))) (node (node (lf 936845489248256136) (lf 131405666967755) (lf 3318163) (lf 1949806)) (node (lf 6789194545579406164104) (lf 137453853434058) (lf 3178861) (lf 6789194545579406164104)) (node (lf 135802505322663) (lf 16846282987) (lf 1135017065582231619) (lf 135802505322663)) (node (lf 14362935495) (lf 1684415537923153974) (lf 137448349712396) (lf 14362935495)))) (node (node (node (lf 40134926016521) (lf 8560262142083443769540) (lf 68727731871803) (lf 111060204470286)) (node (lf 6107389981) (lf 14027448525) (lf 3211559) (lf 134153572876356)) (node (lf 1062952877965025420) (lf 14967038159) (lf 963849490866397200) (lf 1062952877965025420)) (node (lf 8389107741) (lf 69826572574767) (lf 6715398556030482104350) (lf 8389107741))) (node (node (lf 5033287691) (lf 128657491853515) (lf 14020088509751603462204) (lf 129753513033766)) (node (lf 99517413531813) (lf 14832804037) (lf 3342661) (lf 134156391448686)) (node (lf 1450033) (lf 23757406274) (lf 783718698635870248) (lf 1450033)) (node (lf 12819226783) (lf 132507192074449) (lf 90169080578056) (lf 12819226783))) (node (node (lf 25840603766799) (lf 130306960629957) (lf 140204310388959) (lf 130855172161606)) (node (lf 57727112224777) (lf 14564384921) (lf 3473761) (lf 57727112224777)) (node (lf 7852171301) (lf 131957033337000) (lf 1080959575597277230) (lf 7852171301)) (node (lf 117111747322053) (lf 139104664576213) (lf 135249057988616) (lf 117111747322053))) (node (node (lf 1482909) (lf 122609439695047) (lf 3293449) (lf 129757942218856)) (node (lf 8560118009301034123400) (lf 8389369933) (lf 3178869) (lf 8560118009301034123400)) (node (lf 12416639157) (lf 62129722466349) (lf 1080977167783411779) (lf 12416639157)) (node (lf 40136939708425) (lf 140204310421719) (lf 129751768203276) (lf 40136939708425)))) (node (node (node (lf 110512261177481) (lf 1663051) (lf 140204713140467) (lf 135249460641806)) (node (lf 1270064576834289674) (lf 14027432137) (lf 3326247) (lf 129755928952906)) (node (lf 97318524477583) (lf 14966972575) (lf 1143993478645571600) (lf 97318524477583)) (node (lf 12685058221) (lf 61030076637231) (lf 8855337967672552390696) (lf 12685058221))) (node (node (lf 42334217707533) (lf 42336231399437) (lf 1139548161054703804) (lf 108864805060676)) (node (lf 1368103) (lf 7986667591) (lf 3293511) (lf 1368103)) (node (lf 11879702673) (lf 66528037642313) (lf 1116985074618228776) (lf 11879702673)) (node (lf 1564857) (lf 1085497268139327664) (lf 1114120) (lf 1564857))) (node (node (lf 113811198713999) (lf 8707854109071898083468) (lf 1148555359906676926) (lf 127556905664586)) (node (lf 128104447402149) (lf 14564270233) (lf 3228003) (lf 128104447402149)) (node (lf 134702859460773) (lf 8255283307) (lf 1080962874132160564) (lf 134702859460773)) (node (lf 14228750533) (lf 1135043461982863572) (lf 91268860657676) (lf 14228750533))) (node (node (lf 14295670937) (lf 122609439694991) (lf 3211543) (lf 130857722298476)) (node (lf 11068532865974057410572) (lf 16980353243) (lf 3309943) (lf 11068532865974057410572)) (node (lf 12416622761) (lf 139104127639757) (lf 1135023662652096579) (lf 12416622761)) (node (lf 119310502125765) (lf 1117028513516011702) (lf 90169483231246) (lf 119310502125765))))))
set_option maxRecDepth 524288 in
private def p14113 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f2e067834c8f9303540604489857e05ac24447c782ca053a3dac3c50f691f1620383b10b091eae01a87aa8f87003c0e947c189c21efe254814e8f7b122c05a47bb876215223dcc24d04691ede1b084de8f6b0dbc19d43f182d20fc23d9c0d301811ec606e80b88f5f11cc2764771819e1dc23d6c36906750fb620383ec8f57029c02e47a9897e078a3d3c11d01811e9601a846e8f470594368448d801e02c2021c02f0085119e233848c8f43138c1a644bb88da030a113c2270976130a3cfc0dd01911e761b584a089a313440f1479b86da08d23ccc17d082506960d281168f2f05041dd4795826204cc09e80ca8e9b0b6416881ea86fb0ec43a6837c8d9f1b3c0f14349880e0d223c9c1f306ad1e46032806100e304fc038478f843a1e3619582c88f17098c113478982ee05c23c3c0df0ec6032c05d8177036205c23c2c16301951e0e1a883e28f0305ac061477f82d2054a3bec19f02760722262c1cf09891dee218842905fe139a3bcc40706991dde0b3814e8eeb1d7c0a581db0ee70a841df477182aa02ea3b7c0c30ed7033c3b5476d89fa126a3b5c74b01751da627e83f28ecf0a6c0f6476586360b223b1c0df01911d860fd87268ebf0e8c0a5814701711d7615187108eb707cc15e81ee8eb310141ef44e984220772262c46908c613142744757895211aa3aac2730e7d1d4e2188427033a1112273c1a30889044e089804a82eb0994273417382ea06fc0b944e789ce078a089c1a502251d4606a80c28e9f08040ed44e983e613a23a6c4ef09b5118e23181d28e9705540a744df844e131426f474985360eea3a3c4bf03c91d161d8834a81c30384064474382d21cda3a0c20303b91cfe0fe81ec885b08040f6442b885a0ce4215450181a2140239ec00708dd1cee0b580c48e7308040f746c58d8a0792285c1cf047a142a39bc157029d1cd60fa81e4804f01a401343d1880e0f42399c00908dd1cc623784ab029d1bd60bc8170885f0f0c1b78431085e114c21c81c882b7056c37a472f82ba02f2396c451074d1cae09080d901911ca612c81de8e4f08f400481d28e4b05540a8472383ee0792274c4e903d9140e06b8501800e02c227dc2bd04c207c227cc129019113de0d384448087019c002846908f2010a252c157029e129405a43f189ba13e41f844f586de1282279c19b022d13a6130822689cf089c269c1f30476076a258c6c303c912be17e82ea83ab072c0ea41d38396074a0f2c1cd03c9089e0e782268453073c1144225839e0892115c1cf0455128e25884a2800712bc00144ad895e12b2243c4d3090d11de2698476899f13d4267448589e6121223cc4fb08f1138e28184e889af140427b44d58a02139a19bc4e3066d0c9626b832488e31354192400388e2000a232c465000504d61b1813485170c54145424385b2090a023c1a5008d1c8614381f08e3f0d9c1af8660826b0d7434141318262070409a447d806a11f238ec1cd0911079e15f81e68e37101c1f84719839a079c38bc3f1097a13f627984fc8a0b13cc28244bb8a0612ec0f1c1cd03c5025622480948dcf073437380c489e313ec278446d800611b424e4715866e000c23684e28d9f000c25d850308c91b2624b80c289cb139419b44df89be1b2223ec0a700ba000c367847c8e270f5c19d4711828a01b2387c1a908850a2e14b828a8e1b0a7c17e83328b570a9c03643dd87ba166618284408b2b0f1437c4593864e0cac12e459185a60c5c286c2990665127e1b483ae8913127c0614437849a012a17cc2b903b9028617c80a1091210da26cc20303b5122628684d90911026e1e0833a812f080c0144095812a16542c9809b0b21025604b8599012a16aa2cdc203004d025e04b80930b3500b603f802c8e170da41d340a1832e028227cc50309f11c260c586d08e0f037405d446b88d6000a382c33907bd1c0e15c81de8dcb08440ed46c58d8a0cda35fc081009d136e26d83368a170cdc35f822689a31b2c25c44b589a612d2259c3370966140426d44758a0211d224fc49f0dca0792265c31d0665090e14f824289430f0c19d424383ae0862116c299062a0de41218333045a0b640ef43a3854a0efa1bcc2fb05fa077a145c22d05150c2e1d883a284870a64121833285ef02dc07c424383fe0a2a023c30b008e028a0cac50b09a104060ca82f706f2040412184a109b2132a23fc50308fd1c0616e8412890713ec24146ff86a2105237ec36b07111bee1e2833a8df30dac19d46f78356063237ac0db01751bce16f80908de30174377c4990ddb13ec23e44038896100a277c50109dd1bae0b080bc8dd3125c06044dd89ba0cda240c4f3090112fe26984be88d311a400145a9857e16a2237c00308db11bc236447388e6127a373c49f03ce1b9623984c088f7140c23d46e3897e134c24e44c589f61312231c4b308c611862308002892711cc24946e1849a077a363c0030d8e02d224bc337092e140c26e46df823a031236ec1670da30cdc36881528db71af425346d9829e129c233c467092e030a36bc16702a513862708336894b1294245c50109151b5636986d1066d1b4e0ab81508d7f1afc26246d189c212a627984a88d9f13ec23446cd80d2018a263c4d3098d1b2e28084b28d93073c19b46c78916140423046c589ba1b0e28184ba8d83137c19b46bf89f6137a35ec503092d) (q (ReplayFast.packedGroup 6 0xd842d5423d807208f23e1c23b0f85017606580c902c60172456c28504ea0cca455c2c3050a07c2454c6090e2e1972453c31b00c1121e2438152914b0d9433f48a38586228614181f0913f0d9419b489d893a030a3f8c1a708511b4e0e587148c27184c17482e70da51216143812909f212143f88062890b0a1c09484f900c6007c0f6409f890a027a02ec11b00b9184e11c8613046d226e0b181550f810f6e39081290fe60a1c1ed80648fdb059436f41b5836a1fb2412c2c103dd1d3607e80428e2f209413d81ed0e9a07c22d5c35d0cc510c638b88588053112c2184023804616ac014489986ba19e244bc147077d2256018846e91271f1c36d8888890f027c24384aa8e33101c15f81690e31224608e847c911f0d7438a488d88ce02ca012c08f0049222e01a871485df07d426084b703c61f44177470986be1c222cfc1f90b3d1e960e687a49113034c4424887819a05e406447f182921fc2034c069004522160b280c28b8307dc0fa85c08fe30324066817901f102663f881e281170264045488185622202441c18b06be1b52440c20f03b113460fa84d105dd21fe1ae866c90fb034c06b85b890f719541ae86568d9b01a43668061036f06dc055487983ea122c36584d5091a0bbc1bb834a8da7091c199826d046912ce1b084b2847b08f426244af847208d418984ae8c2709dc12341a1830210520cfc6130c0d013e25586d2809306840cf804f038a06840cf806f009121de11d807690eb049c066424f83720ff2027c04f05460122123c247049d1bd606686f5019121ce07280ca8f7f06ac3df43f1880e0fc23dfc1ad0199188e1ae83630c45123e05987bf091d043e0dc845e820f043c08381c890e3055c3c2486f892212ac3c2c0b3019e1e140a7486d81ca00a2435c185082921a617d8303046d219e01c80028eef055c3bb427984f2219611c87fd0469218e13782470469218626881d490bf046c0604845880a1bfa23fc20703dd022623f80888f8f055c3e34841905a1392309c3670c251fa63ab86d2849f093c199474d8e1a08e215dc74d057505d601b81748d830d7436044638396118a1ecc3d909cd1f361ae87cc8a170d84285405f853a017a286c1fd0fd1065e28682348143065c050482d839a000a3eac24b10590cd6017833483cf07340f340f586da2102079c0f5038e03ca0a2c369028911ee1b4847a845700e41154403878a100a37fc3c50fa90f6e0d9884485b70b6c1ed42e185ba1bfa0c3c18705c10e0e18483828e1f0c34387485d8496136242dc3b506a90bbe0fa87c285db0bbc19382ec90b30afc0f24857827604b242ac10d017104be063812e87530da41da83a8905f0a04417485388920fca428c0ed0171213e2058354909b09343dc8237104a212e11681da909310841994811907e2042423c313058d1b160e681f50d89211618d80aa87b706041ed8414908700d400142af855e0ad41994841849608da41fc1ef053207c241ec1a7022304ec088483b878a0dac2184381821a110412d838907020e2a41cc20303dd200e17e81dd053e200a41bc33907be06041f24835849a08ca3a9c3730ea51f9e0d580bd0fce02ea419c1ff03b920c61ae84da905f0dc411c482d8f360c5411b46c18d8213c4185482b84020d5a1bec35d06f91b8e37181e2905309ec030482788160f823c5c40b06b105de0bf81768883043405e4119840e07b208ac115038a0462166c3650f150b2e16683290595108616c82d103dd0a36193832f05190c0611b826d04ee012c18082ea8213042c08281c880bf01ac02f879e8207040c08481c887bb068c1ee43d784960db40ed81df06760e141c481ff03fa0c141eb810b0666110413b8421046101de03b804e904b09ec11a482383d21ffe3ff81db060607721d6c1f107560eb41b783f88ecf0a943b383bc87470e8c3b383be843b07b40f882d3043920860a083a5054a07b20bbc1770195207e1b986fa903b0dc4140823490370b54206447588ea006a40cc29b0771205e2028718902b032c0d881770ef9204e0bd80ca902308740f7480f81be05f4065405f827e017c036480d85ba0b6c0ee480b885610c41e1844490130c740da845c900f0e9c1d7880582820efa401c3130666200616982d103b91ffe2c8831703ba0b44199450d83be08dc0ed82d9062a0bec28647fd83da07c4386c3130e191fee11f81d28ff302f40bf80b881d3056407480ba8fef07ec0e942a5854a0ef23fac0dd0fdd1fce09480cc8fe312e426a87448fdf02e40cf80ba8fdb0c7422f47db8fb60d323f5c0e501911c36169870c8fd309240ff83328fcf05e40cd47e583660c7c05647e3863e0c841d7419b8286066c0e44489839a12221c0c1a307020f740ef47e1870e0e240d187df861211021d2c29b074a05041de47dd83ea0d2c0f187db897e13aa19ac335000a11923ecc2a507711f5e18d80a88fab112c1fd422b86ce0b9411544bb82ca12ea3e9c2d508251bfe0c286fe87f30c640da83f908b91e6e125879a8707069c1c184428f5f03541a687af01850b86170841487b30f640d1833b06de110a27dc25b03b511ee1da814503720e9a0a2c3b50755012e027804b028a01ba0c8c3b50711017623d847f00ba13ec04540e381c605b4065418f831e06f40c847d18476098411a47cf805e11ba3e6c4dd09c61d12012c0690049) (ReplayFast.packedGroup 6 0x20cc19942c985620adc19942a9830a050c07b41a1901a0b8410081a101750a4e18b82c884832034209419b8176066c05e4223819604f4066421781be02ea0d2c1df042d04fe09f813280db0aa403641938f9e227209cc143034903fe0bd8828807b0734069800f03ea13443ee885303c6218425c86c305ea122c05981930d9e00f407f822309b903fe14981390482133425180fe90a713441bb87dc90530b5c048428f90920a3a413c2cb05920b4c0f6414d82960322051c30d014501b60a6806c9007053c25386c310b105060d8814103911cb6141872c8fd30ed42ccc389070a069c2cc47d585f60b4418983328b231c341248591047112ce25987268f8709340ed46df805e1b7a3d8c16101751e7e0e7889e8f2707342374787839e219a367c1cd0d9d1dae3b586608edf200c0ef476b86c222923b0c36d0fa91d661b88862860302f418080b88e6700342f146dd82960e8a36cc143034e045a369c1f30f85119e06984668cb70d743064207840e0d621c9c1650725046608c847f040e039418b835905aa0b2232bc0ed0175165e13d81f089070f044134481876a0d4a054c6c30d7a078c05480c088fb08e421283a6888f111c200446586b61bea1bdc3b106f60d1a1ffc1650edd0eee1ea8386875b02ec05e80db020504960b7812501990a861508350821f0c64087435786b20d460a583ba8117120404542eb86e2026a128c3c108160f7a0a4c65b06c6195a037c14900dd08f618c845a843b0ed41ab40a9819e1e4a03bc1cb06a10176086844104a201da027c05d009e08f41d680bf02ca05cc339866d043a0d6c17582790e2e02a433742eb801e072c050865d0f3a00e4175421d83961b743e0818b02ae08721d6c05d001e013c11e81cb0ce619b431a846506b60eb425783db0f3a22a41ff8670875b08f4336804f0ce6003c05781cb04f20eb4050822909ea0bae175867088cb013c02e867302d218d411e866d001e072c27286d1115e062c10ec6710f3a19d202ec73300ba05a4313804f017e05cc0e5849706b608741ed866f0cba1c5c054c0a90262165c304421d847a09e4336865d0072087400685e70727110442a830182aa033c36c421d8396120c235405d8e66017431384650cba0c0431a835b095e128402781d1039603743c3821d04c219bc33585bf115219c40fd8009108611f420384ed07260d1a180c23d060200d4336836d1151119601c83db06030c0436943db86ca19ba02ec7330c4e09e432e805d06030024180863480bb09e401c823d0eb2072c36980a10c6a1ec433584a101ba0f6c33885bf0c12101c0fd809d08ca13ac3e5805c8eb30da43364733809e19ca183c363060d0eb624283b507591b7e23686de8b2f029c08e859681531f5c054827703e11a0e0b386de8b1f0dcc38b450786e61282241c4a90ed612ea027c04f06b60cec1e28483098b09e4257c67506c619ba241c04f06b60cec1e280a0845300e401a86168143197402fc3670ce9013e027881f0d060db413c84af00be22f40e58627001e18d4448866e80bf0db438b809b103e017c30480350396189c33a8671001e062c3f4405f86da1c5c257827701520374050805f0cea179c304818f0316029c2c780670b7d02760e58732809f013c000800d001e002404e85950906189c3b0863502ca054c25584c70cba19d42f382e5021a110443b82288907189c180c0dd0b7d0276180804f8d0616543b0879f0d061d642ca81cb0c4e197433a846f009e0b9411e81cb08de11a42628507090602723acc5950ec21d643cfc0390cb91d860c586748eb3072c23784ab02a20554220865d0bce08fc2624683847a19b231bc66906c6198a314c71f0d050c060048301001e08f40e5862901ba125c31b4629847a18a2180c23d0b8502861288300813b107411f80a10139119e23380b08eaf05f43e9437b8eb20dea22fc31908bd1b2e00a85ae8c7705940b4863a87ff00d4175c7570e8508f617586cb001e072c11e82790cde0d7410f888b115108f63b0823d0cb90bae1ff82eb02d20d6c0e5823d0cba0dcc384867487ff1b2c00781cb0f3e19741b983ff0ce90bae19c835b0d96003c0e881cb0ce618d411e865d06e20dcc33a84e50e12210c0b182eb0c1108f6365800f0479027e01a80a7013e11aa3c2c4930f090d460068894860f138427e885285d70334065827b115604940f680ab08be20a41fe801f06a2087214fc307009508760f6821d065e0cac14f886504660dcc17547f58782102c1f144af895e07c21fdc40b07f51b2e31387f50d961ec433547f58fea189c13c88b906ba19ba3fac7611172189a3d8c7630c691e7e1b0823c81bb1fd43cf80dd0f62032c05d813b036205de0bb81c89173072c24b47638ec6037c40ac0bb102a02e244dc1770ef90ffe0b28708836b0ffc1fd81b503e11b2e365835d113622d613c866e91371b2c3b0c3610cb91b2e31388bd0396226c06e80cf0d9609e433781cb116a1f32365c1cb09b61b2c44d80dd0cba1d842df4497892e22e245ec1cb09ca11cc45c863480bb029c02e48bb806e18221d6c28702520eb43f9475988661d6245cc1650f821dc406148b787ca0f7c0c0c1810fa5184e1b98612916b07ec2df427986e209e244dc0bb1136032a448c26104f6224430448b382ca1cc2185c35d061522c600786d2915f124c25688708b57))) (q (ReplayFast.packedGroup 6 0xc94267826a8a271aac30c85f50ba2019c289452989ce14a41d884070d6114a635b84070d51029e3ae86ef0eda0aec16a840d04f20aa41e583b90b0a1474199831706320c6c2bc858d0a5e0e54053861a8a3b200415d4515858622fa273c6b30d720ec435643cb84020d5a16ac2a905aa0ccc18b82c3085a206a15dc1cb0576207c34c42bb8dde0dcc38b82bb07d2072c28a876d06e61bbc20686150fae029c29782d50c261e342cf42bb839614543ae86970eda0dcc37787170576185420680a70fae14ac1e783cb0a52139c29845158eba072c34b86ef04f210343b6831704da07a419982d505821a641ab86928a2714541e783cb0a26139c28e469383961a5434988190f8a1a423b6c2e7049218aa105c20b06651d7628387448eb70924452440d8eb618aa19ec449067a101c206858c830b073c34e81f3080a1c043cc8185019618e40b587ae8eb71bbc39d8745839e197239dc83305521f5407a46ef839a194a36ec313062e08c2318c1f309f518ae0e586428c530d8431446258fce09a43d445ff808e02f2102c83f040a07ba2d1c20305f10d3e1a786dc88bb03f42f343ab8cea10d433841c18cda0d7c33a41b9900e06e422e83ab03821dca1f9c16b07e61cea2d0c16b0f020fce3b683f28b3f0ccc12f831304610d2e06a834a875b176c46185fe840b08141994049839201241d644cd81b2036c0e44485890a080442044398f421d6c26643e1878610e41f044fd839e1a3a16cc86905b20cca278c16b057e13f439a44d9839e00dc237449986ce17921d0c3f9101207c218ac11d0fda1bbc3d5430b82fe2052022c0450eb906461b48190853f09a40f3421b84c6079a0f5c5b70c4a035419e80f30c5e0cac1ba835d07620ee410d829f03d60c2c318421b8b6e189406a833d01e60ca4195862b0436167a185c0d5062907ae06a88ab0c0204743d38495093213542788745061607cc13081ea862b14f444d429f8a7a0c5c18c85a10b460e84374422f849a1b843e1822f0466136421081fd04f609dc14f8332845f21341178314914f1b843e187b910d20b64378c27f06650de640981ed0de214341998379046521b613e8332902707fc41241838306204a3cfc1cf0e7a1e7a1a9c7d9103207b2031c1f1114e018a023c04701050a861ac82a106a51e9e06a87a686af0d5c1a941b3806a1822055c1b3015502ce06b8007016512ce0e784b280a3224402844ff806a13fa17ac00905e91fa61b487e885470a8c05e480d840621b23f3c1cd10190d26174834885ef05fc17b43fb87820fea3c4c1610fcd075600781d4835706ac3c4472d86de1cb2420c28703d911f61b8847c90430734420438588160f041ef81a30fe90a9e27d825b021a215422082a50dfa0a8a089c33b07aa0e12037c1150286044a00fc2a7003e01ba1c6c82101910a8e05c81df03b60f741c6838b06d20a92030c06500c21e441518070913b0a9c0354791913a1e42463c12900c9140607e8500918b0c5c18c83ae918703f430648c1862e0c641d348bf85820cca151c2a303b506360d6812d03191df60d6877c85ef050c17b43bd828e0ef23a3c7470f7d00b610884e90cae03b401648bd82de05b40e444ff823a13fa3b0c24b0f361d8404042998ffe07ba0d2c339100e0ebc32b88510276057408b408183be076c14c82c880a313ec12d8441021a2154105820f034a007c040805091731ea43df412f827a06c409748af84ee09b41648297036f14340ef406380c206dc03140f1829603c21bfc30906fe110a240c2d305aa1202163c32b06620b1a454c3730461229612283328d83047436047bf839a0cda154c26d0e7d06660b086eb0f620aa41f1417783321efc1118176913f0ce41f1489d85320a9c030489b82d61b22149c27104690a0e0f7829303d909ce141827290db21b441c489583de21b643681ec909305740e4480382d2200a38fc0090b7d10c620382bf02d210c20bac4bf098e05d218ac1f10e7e1c7a17dc1f1107e0c5417d884885bb0b742084075842201d4274489184b61b92096c1bd038a04b2445c739085a21de100886d862e0a5a077c13d01de06fc09647a1880e1e8426e475182ce1d421c1c1610dd60f041c183e490cf060c07b429783b6077414b82c889a3059c26841d3897e12d40f187d103a5218e0f8883f09950b9e1b982e690c306f40e2813290b3080c0f641b98372117241ec385107a0e22152c14b069e0a92429c20d03b920d60e181c50346069c05e80ee902b06640d681c88f97205406447598362226a385c3b50e1508b63cd80f5045a1f3a38fc6e10faa20d238dc371032f09340cb46f1858607c2334c2c903b909ce13983328c53073c38a42e785ce08da27fc73b014e1bc2014c3c506de00a21f7c29707db08240ed43918e3e18a41b0866886931d641738332868f13fc275840707da0e441a48347019e07cc06581ef02c60af438d43ed880e13fc27583ed07de0af40b181ef019607cc3e548338496077a3b5c27b0f3501d603a886c820b04140a580b88b5716ac3b5482984960db41c2480d86ba0cda236c49309c903060e6846d018113f625e84fd0e351f7611d8462896312c425347cf8496076a394c00701a2104e20980b286f70d741bd46c384020772268c4070f5d133638d84fd09c1128e13281e2882711bc24842f583ee118a170c2c90e52) (q (ReplayFast.packedGroup 6 0x6ae0678059080a0d0405385190ae2148c0d1c03f0d9506160c28059033b077c3154187822a19bc33686270cd611743dd418584f201641b9823510d209b413b828e83030dc4118826f10d905fe14d879a82ef062c0a8409786da1662040c2710de1015e377862b02ee046c02b80c90102061c3a240818236015c06481770102061402c862b012e0952087c8591072025e13b810e810318ac0c080571056073c040869d0406025c2d1817e821f09b40f482c903b10206315818100ae20ac0bb81cf01021a742e7810f0a79065630185b501aa1862040c1cf0d3a0ec434f40578c5603c40f888af01e207c43158057050a01640404057832a046c06680f103de07c441f862b03fe015c0e7861680af05dc1c780530fca007c14684cb033a0e5c28f80570a6506760c0851900ae14b20cac0f102ee1d140c2c59703090606315805903b606043158177071e1bbc10087d90e8a18ac0bb81878ed6061631a811d0c11060608d80c90c5601640bb838f054a076a0bbc1770ddd05fe0c3826a82ef22d43a2414d807e179a02cc0590e8902561d886ae80b3016404a81f10ddd045e30d86210892187a059c20d052d0256377827700b207bc286862a80b318ac122811700b208043774059839a194c08b81d70e820b4c0f980f100b210340e78095058614543ad83090b9e1a74353869f021e150405984350d45043e06b80d50c5a1f2c31c40958cd60534206810f04f2045c169875b06360c64124870d00b202540bb866f0cea19cc19e8670812b1c3c221819d012905de0eb87050b2102563378675012a19ca0a6c11705a6043c3ad827902ee075c3a080f1081a06043cc80bb01960454335866d03d6117443e8534821f05dc08b81e903ae03c402c840d039e09742c9869d0d4e1a7c3528309021e05fc0dc8339029a22dc40d414d839e1c140ca86a2821f05343af810e82ef045c0f481d70e820b4c02c840d039e093412c85cf0d3a1a940bb8333063206140d183b90ee6201c0e284430e09068e206817f038e0e9a08bc117049a1d120bbc1cf0d4a103434f80590d4e1a7421e86a31036065208bc6ef03ba0c0c206825d022e14542068279077203c4335826b05f2206a08bc7ff085a1bba087c1cf0c5a1a7c34e86390be6034c07e81150a6903c631580f10dde08bc07886ef04f218ac02c840d021e19b4337867502ee0abc1548351104606ac33583b10b02045c20c841701f616242c380bd0632116c1fb81a304660dfc19d41ab8c56222c3774177881a19b4377862b01e20454313845d04f219bc336824111161eec33541178a92160436c84170b0d043e02c867501e21bbc315810f04da208a087c0f10dde09e4337840d0cda045c08a862708ba151c08782410a91043e02c83950732153c0878544822f03c437782790cde18ac02c840d05520d440bb8143022e0ab40de85650ac6117c1ca856682ef03c431586ef05520abc13c866f019e016415e80bd0466092428a823d0ce611242d085670c6a06ac0bb42af86261dbc16887d50eb607f40ed42ad828613ca12ac73f04661f540ef424182960a943a481ec838722b439f8332834f09540ed4195886a101c2c540f1839e072c27e81cd0d3603c421681cb09fa073c0e6869b10ee03c60e584fd034e0ae40e7869d01e210340e6869b032a0d3c0bf81a7039613f410185cf03fa07a416986a500b2070c19988c1030a071e44f83d90e09070e0e584fd064e077c18481b90e0a20dc120417f839e1a94206869f00b205fc35341a7839e072c27e80f10d4a1a74206869f00b21a9c351881b086a101c2c5843d060a0ab20cac1cf01e21a9434e81cb09fa103434f80590d4e0654351881b086a101c2c5843d060a071a0cac1cb05f213f20bfc6a1047a0ec4224858881e3072c27e81cf039a1a6c07885a3039e03c434e81cb09fa033c2e782f9039613f40e781cd0d360b0c02c81f303fa0abc28a81df01670f0418483df07ca10140aa834d09da124c05983830c5903c62068059039e073434d82c3058221ac0bf869f0d4e1a8c21a869d01e21a841a983b10b0a161c21e843f065e068c0e1855e81e3103402c81cf039a1a6c16182c110d605fc0e584fd0eaa06540a6877501e106560e781cd0d36072c27e87550a2a0b04435840d0d3e016435386a3086a06542c2858b061210fc2b981a706ee152a0cac1cf039a1a6c0e584fd0eaa1454206805905860b04435817f0d3e1a9c35184350d3a10240e182bb03d2080c16482f1032a0ab618481de832b072c2c3857f0af615841d982f70a9a0ab41bb81950aea11c43fe83110b050aee0e781cd0d36072c27e8755104607b20e3c30903b1070e0e781cd0d361454206869f00b21a9c21a8155079e070c0e3833f0b0e0c142be41c78ade0c142b441c3839e073434d85150586072c27e82030de60b24041830d0afd05fe0e7869f0d4e1a8c21a869d039613f40e6869b038e070c0bf843f0ac2162c1e7857f0746161c1d886a10eaa0b220a6c3bf100a053202cc1cf00b21972148c755066509ae13585850ada0d0c29f426b84d614e419f853c84d70d141a0856a814f15242a583410a6901663b686ef04f20dcc3ae840d05760aa416a83cb077214542c780a70a3a184c199830f06260c5c18d86dd0506073c0e68203113a075c28985290afa14642c085770a5a0b3c179829100b2) (ReplayFast.packedGroup 6 0x18a43364025804a189a047c00500ce07e406a808188ea071203ec39b073e0fca01ec7d10d9d00ae0fb81d2804b045403e8081040a0dcc0158331046a06cc01285bf03ee074c24e82da804b0ca404780250d9a01a40f98261019e074c248848d007a19aa0d9c1b30c860ac442941b3836616fc06881f7053b074c13fc49d110908d6453864283670854012408186e6020411a823905d2091a040c27f0102091c173407d80fa0452015c00f000e190c01585be80fb0dcc16882d506e606cc3048185093a12ac03e809b0f8e19c203ec1d909ea01f2015c373049a1ee43b0823705ce2204174808506660a7401542f3908a0d32178c37305a10a4e1ae85ea822b081414983730df6078405f8761022a19b43398173059611740b382bf0b490a4e2f382050526190a16dc8890cd50a4e018800b06e60614416849d0956130414986fb0ce50a4e1f481d902ce13d406288b10cde0e7c0f3425d84d209720ecc6730eee19c203ec6730d0619ba037c031006a176a026c24d0526229a015c24d03b210dc026807d00de00aa0a6c15702990b4612687b9109608da167c3b5050211f2107c0310bc5081616182cf0ca6207c2c7888b041e184c1968329040a209c02782610c2a13fc34c420f809e18542f886990016059c10742cf8586194c2c78609103e0dcc19d83c3006a047416787b3093a0b44426818505ab003c32142d1806a06140e3800f001616bc40685f0859f1ab435581670d061b6c39b42c3916a194a160c15707a10aee0b480a6844f0ae417c81df03e608ec113411f800e05e2070c11f01c10abe0ab8007038e21ba14bc157052d06d628a81b485370614255422183ea003c45886cf0442118a14bc1a3035612a43c2429582ae1364437420781ca081a147c0cf027d09be13787be851b05a4120428584b6077a138c49303550266131809884a3026c38182b9070a0dfc128426f806e1e4a136c1850939005600a843884d70054209425d802a1b0212cc01507e1095600a8882849f00543d04241802a1cc20c9c0150325027e00a809e847b00544594233802a1e8a107c0150dbd083600a83068417005424b4203802a1d320f8c015111d07ae00a870883d3005436341d7802a210a0eac0151061073e00a84ba839b00543e641cb802a0df20e3c0150e79071600a8460837f005423441b9802a11aa0d5c01509c9068e00a84e0833b005426d4195802a0cda0c3c01509b9061600a846e800700540014043802a010a0bdc0150da105e600a871482db0554241401d88ee00720a6c0150e51050607d813f843a1b4c0c8413b83ee12ca09bc0150da904be0688088822f04243f080bc82030a9c1b48380808f011c05e40ff917a072412780cc8043058437582f90042011a07cc457075103c61e0816105721fd40cc40478572011c0ef40c7802a11b42804089802a1b2200cc00702ae05a415f87431006123c2538019011102b60fb81d4814f00543e040a381921e5c4274095802a0d842704085841e082a03fc0150dd101b60fc86e30f9101ae00a837d09a61f3202cc10d0321005600a874480af1bf4151401f86da0e2a00bc1a9014500560e68653002a072c13d81ed002e07f43214017802a09ec02c859704661f540ce40158c560aa400b8015045e01aa00ac01f002a03c40f84015803e005c00a862b04f2015c065807f0262144429b806d085a029a036c22f0c5500fe07c81bf0f29007e315827700b20aa416481de802f18ac41c80f100da166a00ac62b045e0164315810f030a00542ec86210552015c2fe806b00ce144400b80c7007d005e02c862b021e061400a85d90c4217f403382a900d609e400b850f081a1ce435780d501ae18f43e58632802f176431085fd00ce1ad435d805700d614443cb882b012a146200ac01f0c56061413c8017055208bc1d0806b002a031c3e580ff081a1e5c41580ad0eae0212056c0ad0a32147c28784e708921aa406b862e81ff031c3e583a103de07c439c81ff074a1e6404280ad0a2e146c28c851f0a1e0d041f586ac810b02142e885430b120d042c640ad81fe019c30c8117015a180207fc5fb0bf217d42ee8449015b035c2a140158c56005c154822f00d6007c0c283a104f2015c44380150aba14440f787390aaa045c04280670e0217ec1f58558814f065405380670bbe03542fa4015803e18ac0c2827900ae03c411783f901fe14dc2ae8521010a005400c8511113a1542042c5d50892175a00fc085002f09e4098801f00ae144401f853700fe18ac2cd80590e9e029c00b80150aa214840bd86f2814f16e42e880d30b6d01fe315859b04f2015c02c81df01720aa405d874f02620ef416d807f0a6e14442ab85590a420d0400a85d0807f18ac0c281cb04f2015c02c80f1025e05e441c85530a220a543a780f701e604dc0a180af03be02f42a283dd007e04042ad401f8c560164036801f03b501b6315822f0c560aa413c806d014e1c44415840d0172061a053c1ef10722272042c27902de0214053813f0191029e078801f03dd0216315822f02da05bc13c8057014e04ec078812f03de20e40f885550de609dc29080ad010a149a09dc059019214ec28781330276053429a40a78c56204c117816d02de09e406780c90b3621840998091028204ec415866b014e0fd445781f0814f06ac0678059014e14942b981a30a35)))) (q (q (ReplayFast.packedGroup 6 0xfc03085bf0c8607dc0a6866f06e200d401e40618b7e018415c86e103be08ec12585e7040619b2030c035055e19c202dc68b103e1a22029c265045500fe01f862680830dc4168403f8ca603cc01f804100a6181a020c04f008100ee0fd8477096a006c01d8234808309e4307805b0c0a222c117827904320104311860b075a038202dc06100b616ca030c60504f2086411780410c1616cc1d6860d039608ec087405b840e046201fc03f0611012e0178078807f222c01f833d01e6016c02980610cc2019c33187550102179412d804b03bd020601782af01ad019e003831903ae06aa030c0530b79016e01f833d01e60dd41c880530b7a00d408f403f911603cc01f880d04f20864020822f00b6002c00385b080b709e410c8041045e17a4030831480830db4125883310521c4c04b403f81e6203401f800b000e010201fc22f04f200fc2f5803503e1010611785ac807f00bc07e803f00ce071c0df8491095611e437680b10082033c06580c902c6046c0a9809300b500fe13c85c9007e058c0f5407980ce0202025c079009500fe01f80cc822b0d1c0ca40f38ca6013c32182fb06e60aa4432827705320b640db40d7801616f4332865f00ce0be406b80f281c309c428140ad83ea200a030c1350425005634c80150d21006600c80610b1e0bea026c4eb0ef1009e18286408033194c03080190f6a13d427c80cf0fe6058c03286270ce619743388157014e123c197800f0016200c32186310bcd0066313865300c200642ca881f0b5619bc336865d0fce12fc263803911620b34321401980c219bc33980190cba0f6c013804d0ce2055c15d404d8cda1e7403040278cba1f9c25f821a80330dcc283867102ae0134321800f02d2200c00c8241091e07cc2df8031019e009c2f3404d8ec2013433685e708ba075400587bc803f007c1de8828814b0a4c2f4403d83ee00f417a40a38b860d742e240618146078403083088147018405187f300ca058c31386430cba003c33a818b00720a6a051c0610c4e190c00786530cea12bc0ca81ab033a12d4106829703161e1c0bd865d02c6074c065866d019e21e433580a301c216fc15580ac80c3029403082fa814b045431381370fe6058c33a865d031602940a94137814219d4329866f0cba062c01c8263026e0bfa0f6c25b0e05029611e84ab014a131c13a88c6822b01943b08627015712bc33a866f0cda08340c5813703d619c40b1825105f2032c0e6866a80c3045413d859700c207b41bc82d30ec9019609487f305020dc403287e30155050601c814085f7014c32e420d8cde194c1068672852f0a5c33840e3860618da070c12501c2038c1c281c885db07e43a342138cfe0d7c34340a381ca1e2c10980a285cb04241c4406184f62034117806084330e340a5876681eb1cec07a82fb1065083615f820c83a70db404d41b984320d5a0b6c1f70012074a0a6c269006a1b3a060c031000a030206ac00502f101b6134811d00d9030606a81f9105a1b3c06084ed07320d2a079c1f30101027e325879d0c8d014e3138053067a00e410f86350b7e053400080d1000e19c41768675031e028400181b905ca062c28484a9083a167436b8177086603cc0b6867280a7189c1838039067a16fc1a18341067a16fc003803900a60abc338879d0cea0b9404f4343867a16fc01c832f023d0d0630484850f3e19ba19fc0a102f1081601b820484cf22f443a420788fe21cc1fa82068327064c3b8824083b30a1c0ec420584ce081219ec80d060d0cde00687fa866302240b38672865f0d84336409f8316027c304423d807208f2192c4990bdd0c6e41e87df070d073606781f303990c661c783650c6d02460c18090862f00140e74315805e05e214dc29b02a5088e1b188b0807f088c01f80ca834f07f40d34311861a0c42189c167011302243b880a6862316b400685ba861f0024186c0050bc108f60c582e5090d073e0e78771047904e605d8139017905660ac80ba86170d9c327430386ca0d9c34342e7909202f213ac2610455023e017808e81e303c4010c0210f61007e125801e846b00243fb413d827a0c2a000c0af000108360b4820c83b30dbc39083af118a112c413411584ea1cfa04ac6270003045411a8007001e0254012800101a61a3c173889311121a8c24a83c305720be426a84ef0f3a077c0f9869f047612241bd81d8800308d4003800f000216fc3218893111219c424e85a3097e131c32982cd05ef13d43374235846a0452135c6710f3a19b211ac0250cba034c01c81ce83b30c0c35041158cd602560ec8115000e002c11a826b0bce0bdc2df80950cdd0bde00585e704c60bda0ecc2d5022b08d41358115007220b426084c9059a061425581d8822b09ac08a86428613194c183c04f0c850c161b28648859b098c16684d303c50c0e3da86a484d7009432e41d98cde13d43da81d8828300c42f241158072045401c81e90282055c3ce867083d30f6c4584141800612dc0f4814104d50bfe113867085ef001c2df80010dca224411d87b70cd906ce1b783c508961fc40d942e78d3a1a6c34785cf0b46224c35142b184d20c5211ac2350ca6222c3214235809e194a102c36509bd02561b7833b09ea22441e2866d012a12a40ec41c5912619c20d9c44b078a0dbc014842905fe11120bac175032905060678140822b) (q (ReplayFast.packedGroup 6 0x108c20f831f02e606ec17281050391015604282e906520cac193802104fa11440c0824b034a1d4a021c0430c1100de005802d06e6009c0008627017e0f14078803701d2021419482e9089a015420a883b084e092c21d86dd0dee100202ac3c5064e0ba42268752806f002c3da802700aa002c01387b50cd600dc15885c480ab182c2d9860f0182176a01bc06d011e17aa016c02d0cba00dc3048265001600043138021004e19ac33987190ce100de32e803700161ed41ed402d804e00dc00580010c4e02fc09a802d008601543da85b50c3e1864066861c80ab0d9430d4043804e19ac2df808f0bcd00b601386170cbe179404785bc804f019c016820903e6015400580010c4e03ac02184f505ba00dc304865d094613042398093020e216c06b80cf10be009a021c0550136015401bc0370c1100b60ee807b0016000431381db017a03ec11d802d0c1216fc02185e680cf002c02a80010c4e1ed41e280750415015611680bf00160004313806700aa0ba41938373094200b407581e1016a02f405d80c709ee0ab4121842b063a22a205ac0bf00160004313806703e60dcc25080eb0df60154194841105d20c9c0aa815d016a11544058189035e038425e84a902a103860f281e3057a098419140c782721bcc041406786e6128407586fb00aa0ca420882e9005a1f3c0ed806705d20c9c1b980b508aa202c0c682a104fa0eba05ac1c901ce02e40a3835480cf06f40ae87ef106a043c21584510541018640988a30521009e0a2831d0751002e0138761001600ce050820a8017009c3b08627004e00cc0f680a1001500ce0198627038a19aa019c0270ec2009c05f8067057207b4361806101c619bc32e85e70ca6098c019822680c30ae427481ed05f2038408380d700c20a2438583210f21019e3138027017e02d407180670017179c17d865d001600cc4108652816b038408380d70f5a01841e3828908ae1c2a030c0e1020e035c1b487ad076a018415c81ed09d202d418e83a9025a03bc42d83d502220e1a05ac3b506d211ec0a2885701de03ca030c3b50f5a0da403083c701f204b4088831a815f22ac40981c280cf009c27d806103e60804329865d0cde098c45c4027804e02bc08c866c804f19b40338627018e02d41af80270cfa002c07e816508cd031e0978067027e0d6c0cb40b5835611cc16d40678c4e04bc0a181c10bce019c0ce800b018e122c2df80b50422055c17c867082870934381867504aa19c2097c12f072204fe0d5847305b6189a097c627025e084417c84e905560e440ce84d70cda0eac338815707a504be1c886270b7e059409740e184a60fb202ac0e103b6077c10482c8807300e402a8606826f00140c940b3820e05141d4828907de02cc26541358dd61ec4023814310cd046608c86268243197c328825d0cc5021609081db03be0adc04241218492091404286688233046433a411f893a12ac1ff411986be082a022c361041500b63728851008a00b2025c0050095044e154837881df000c077410f81d6066a023c161008d03ae075815880330064001410784ae0adc0ef40f38776216a072c00900790386122824901af0b244298332819b07e426840b18c920d8c327409b87b6197203ac0e30df216aa020c68106ba1a1201fc8990ced007e414817f003d001e15f84b10efd000e31386090006003c3218007008200fc32e80a102e900de0ba865c800f000c16a8041000e00fc03a8037013613d4058825b09f616540ef81f30556197425184b909ae19cc33582c10ce102c601f80410157197404981748137010401f865d07b605d2040c65d0b5605d202dc5e506ca17aa01bc0370005010600182d5000600fc01b822d049a01040ed81f30cda189433740378016179a013c5e906be17ba011c373069208dc11c827d048d000e304805b0102008c003803f004e190c01a8003096e1974110866b01ca21cc3f5821d10b604fc0be81b103e6041c19b85e6804f009c02d803503d21972013c05b0046009c0bc80370c81016e055800700b6020401f80350f261244255887100060db40588671013619aa058c36d05dd026e07283b5043a216c0f987dd0225016e01a803f010202ac337836d00061304058822302ae0a7c02d850701361a32058c79310dd02ae0118642812f00dc32e4093865e1972040c035010200fc3c98179092212ac0e0887109ea19c2046c65b0c1d008e3048023007e023410f8175014213d414a8670811b00fc01183db04dd008e3048023007e023411684fb006a07cc3c9814d092212ac350817910e2028427a86a2811b008c04680410cb9023601f802303c2023434f86a1045207c2046c2d106e602aa011c03f004600d43c984910956023443880930d4613d419f409384961c0c338408d807e008c01a87930956124404686a1029a07cc17c88710d45023601a87cf03e61b3c134866e80470204003803f006a1e4c2488067016202d40678157019603240d88121004602340b8867105d61972040c03502f201e643f866e80cf1174336406184b61fa40ef4055805e1792029c5ef06c617aa00dc01b00aa078a003c053000e16fa029c60900ce00fc03081d70992014c03c83c903ae12dc32e85bf03ee1c9c135407983ae132403c80538cba014c33a407985ee05340f982f90c85019e01f87a509561244438867080c3) (ReplayFast.packedGroup 6 0xd6c0728311004900ae009876100ba083c01580248053194c002801300320174014800f06b61d840728033004900a60378065005100ce186800e800b18d4002803500020282002c037006a00040028033029100160028643001e00d4068835b02da09fa01bc03500021312012c00f06b60094321402d861e003a012c03d0ca5004e00980930382009431a401380f2004c04980650ec6000a009c02d006e004c43d4037812600b4019c38f058500b60e0866b001e07e41ad8093094219c4218881f0ce5009e0fc8430804b0024012400f807200dc0138039014212bc0048627038200b40e98671001e224c335402d814219d41b182c3095e09e40e080bf0ce600b4019818b057e05ac0c781730b4d00b6004862703a219ac069802c801f074c33880090c4e003c3e3816502ae1294255888d01f612d41474027804e00e601c8634803f0cec1e2801e807f1334084872e807316fc06e8018806304a40ec401f8676037c1e1885b101e007a010c02102b60da444a875503fe1cac19988a1118a049c0848031039100de00080358012189a019c3b506d2120446082c48063057c05e401b83f212fc23b801a805f00c42f6402d8ce60b0c335864303ea1222015c7330c7d00a60188052804700c42f0402184ae0ad40ef400b86161902004c0050c86013c004800b0cea00840b2818b02a6129c25586bd00ee030c2f380cf004602ea010c6090042002c10581c100ba179c01a8165006d0026010800b0ca616fc004802906e200ac08f4029895e082a011c07300d100860058032803f087416e885a8017002c02780268027024c13c8078801b178401786048017194c009800b001a1e74010400d804e004c006815502ca0e4c0a785e700ee12aa006c027078a082c009836b001602ec22080cf0cd6179c0fa8023001a0f6c14e865c8027194c002801f0016082c32187b1019e004c33581f5091219ca009c3c3002601e4011c1f50896008c0b1840307fa0af420287db0e69008e061871d092a0af426a82f2802700fc1758012803f194c005801f0043009c339866b09e219c200fc4650415004e32f83610ced002e009879d002600140108507003e1ec40768005001500863d880e701da05841e180eb0fea102c01082b30dfe112c1fe8789108e10ba005c00b0cb900863fa840b05660f840e4844f07f60b1c0dc40138ca6004c1b780eb000a02fc0118021103a0a04417881f06760bf423e8425059e18ec1db83af0602097c095810280430014014867302ce03ac18080890126008422981088053112c010865d012600e400581ab0312195c25687248047004c0138609005219cc016816706de00d4011811b018a039424d85bf09521d2c32b402382ce0c041b780eb006e179c011810308a60ebc13080e50b7e03b410a8359057e205a016c013004e00a433981670c12025c32e82650a1619b4180810d006e179a014c6090896207c32e809704ca142c33683b507521c2c08d802d015200a426182e3051608940c8823f021a179a010c021075100e622583c506de1dec0d980bc806f00340c9402d81d606b4087813d0efa02e2013c0050c850086075812b0246042417340138ca6004c337867302ce082c15f807d03ce1b9c25e839d0ed1004e2ca881f0041002e321866d027616fa002c00b012a004c005802d0b1e0cf44458027017e00140d3804305c10016009802d1116002c2c7833d028200dc01c8005050e1d540ec807100c5001602d804106ca19e400285c4808316f4002865e80730c4c01bc013001600b42c78141067a009c01b402d8016004c01c880d115e01440138279005a01bc0208167008a0152028c2a906e620cc12582c905d208c2022c0a5011a04dc0514041801600e4016801300de014401382790d0a011442e8041041501162f686110cf601542e383350d7a1e9a01cc00b004e004c028833d0072069c17080bf0087010c0d3804502ce022418085ab112e1cb2022c667008a1a0201cc03900260cf4013803702ce179c30481370b7d015618985c701aa17b2028c88b002500163a8800504d9010e12d810d10aa1fe437e810501ed007e021801e8027004c32940438caa0d84328401f86261962009c00b012a004c005801f005b0dcc0cb401f8026010c05f801f012600b2021c28504b6043435f8440803f002c00987b5054e0082009c00b000202fc009801f0c4d00de2f683170b8d004e00580010026189a016c63b0111004e00987610016179c018820b039e01e400280550b7d004e0168037004e004c0f080bf0cba0f6c339867102ce0c04021866b080e03342df80e9081e0b2c0b985a8808703ac059812b021100de049802d8662009e005881f00161ed40108595001500862d5820a803f0f0c01682b900420662009c01f00160004313801303c2014410580430e36024a009c00b0002189c00f8027006e004c3044043854e01e2009c0bf00260dbc38d865d02ea024c12d810d10aa1fe41c4814b01ed004e15380790626004a01bc0010c4e1ed4153881f0c1216ac0f0817502421982016c2b905f21ec40b08782804f002c00f82f10002189c30480270156096c02c4027854e0202009c6850b8e1a0408e80350c4a07c4009807e803f002c01683730002189c01b8027017e010c02a833b0262007c03c820a803f021417480e906e6092c00f82310876))) (q (ReplayFast.packedGroup 5 0x374321871f0ec6170433585bf02aa00e405c80cf0015005640f866f0cda026432e400b8016009c00680870039004e00186530026006400a870702aa190c0568672802b19cc00982bf001600142e5401380321d8c3354003860e004c0178013102600643e580db0ec6005420a80d9019e22540fe81f301ba078400b80030062007c057851510c610040b788bd0092057401b8609017a012c07d85f700d617e200fc0190f9603740098021003e00ac09284cc80570adc0ae8032803f0c9c00c80130f9622540fe8017019e07cc17082b70c12077c025823b0bf208142f9401780321f2c06c80dd0042018415b803302ba099c2664015806a0062009c0190026013c0158698802700643b1803d0026013c34b8169002a1dc401340138032037401e8763003e0cb4210815b002600fc0b086eb01060f8c1f381a9002e0f0c0868442807f1bcc16b81ee807b0064015c03500321d8c335867100321f2c067889503e600ac33940318b9a17442ea80310ba500e605b80cb0eb2032201bc6190bea012c2e8403581ba011c17c82df012100ce2ff81de8007204c3b18219112a16540d0803504ae02bc199803308b2000a01ac895034216540ef82a30b32042c19c80fe806702bc28a800302de1002018c895039a1f2a017c8af022500b615f802c800b00141764015800a0052016c00504b100ae002824e805300141194027800a029a012c0050345008e002841a8043060c04886f31049007e408878f0505004e3e9870103dd000e00187cb01b2036c44a82a5034207f408b81090672015c0998257036a1bd2008c0cf0f95003e0028186801b00140ca400b800a1b12003c179000b001c0068653000a0d9c33a800f07b60d6c00c8013003e00c445d866b0b2a19cc3ce86710016190c3e581fb013a033c026400d800a00640028011001a004c1ad801f09ea1ed4007866b0ce2009c339401187b6001a006c05f000d002e44a81ff03fa00643e580db020e00fc1998455024e09cc24f40078cba0014003800b001a004c00c805d06b61c5c0f0806f0586004c00c805d01ea00b43ce8595001e02743398671051a04540aa82170cd50036002800b000e00643b1801301ea0d6c38b801900ba003413c802d0b2a0dd43268649013e19140c283468017001400380190026002c13c804f01621f2c3e782a507ad002e003835b0026001400c833b01c600441e3802100150046008800b809e002a008c89503e6038c00c8013001e1f2c0808061019e036c192825700960a8c0cf81250211001e32e800500520064007802b00261d842ca805d002200bc01182bf03ee1c8c0038169011612f2008c00f0022) (q (ReplayFast.packedGroup 2 0x7e40ee85bf00f61c1a002c0070032037401a85bf0ce20094007802d000a12a428284e30ce60af41a68015080a19d40c5817702a60f340b184470045001e00180190ec6004c06e86430ca616fc335871f001602f405d80cf01b6001c006801b007618242f38125020500562ca87b50029002e00180190ca6) (ReplayFast.packedGroup 1 0xc31a80090c4e000433a818b0051000e00c87630cd6000c32980190022001c00c800503e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14113 : (runProg 6 (evenMask 217) (s14113,get4 s14113 0) p14113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h41 h50 h51 h57 h67 h73 h74 h85 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6465 u21 21) u41 41) u85 85) u105 105)
  have u80 := (R (R (R (R Z6466 u21 21) u41 41) u85 85) u105 105)
  have u64 := (R (R (R (R Z6467 u21 21) u41 41) u85 85) u105 105)
  have u128 := (R (R (R (R Z6468 u21 21) u41 41) u85 85) u105 105)
  have u11 := (R (R (R (R (R Z7336 u21 21) u41 41) u75 75) u85 85) u105 105)
  have u13 := (R (R (R (R (R Z7427 u21 21) u41 41) u77 77) u85 85) u105 105)
  have u25 := (R (R (R (R (R Z7636 u21 21) u41 41) u85 85) u89 89) u105 105)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have good : Claims4 f s14113 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z1847,(R Z3050 u115 115),(R (R Z7088 u41 41) u105 105)⟩,⟨(R u74 Z504 74),Z2019,Z3427,(R (R Z7680 u21 21) u85 85)⟩,⟨Z1121,(R u112 Z2378 112),Z3866,Z1121⟩,⟨(R u96 Z1452 96),Z2774,Z4695,(R u96 Z1452 96)⟩⟩,⟨⟨Z187,Z1874,Z3137,(R (R Z7157 u41 41) u105 105)⟩,⟨(R (R Z697 u10 10) u16 16),(R u112 Z2070 112),Z3533,(R (R Z7799 u41 41) u105 105)⟩,⟨Z1181,(R u112 Z2437 112),Z4067,Z1181⟩,⟨(R u96 Z1557 96),Z2807,Z5393,(R u96 Z1557 96)⟩⟩,⟨⟨Z268,Z1948,(R Z3207 u128 128),(R (R Z7644 u21 21) u85 85)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2223,Z3651,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1236 96),Z2646,Z4307,(R u96 Z1236 96)⟩,⟨(R u96 Z1645 96),(R u113 Z2921 113),(R (R Z6823 u21 21) u85 85),(R u96 Z1645 96)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1977,Z3317,(R (R Z7662 u21 21) u85 85)⟩,⟨Z1022,(R u112 Z2287 112),Z3771,Z1022⟩,⟨(R u74 Z1353 74),(R u49 Z2687 49),Z4463,(R u74 Z1353 74)⟩,⟨Z1765,(R Z2994 u114 114),(R (R Z6972 u21 21) u85 85),Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1856,Z3066,(R (R (R (R Z7111 u21 21) u41 41) u85 85) u105 105)⟩,⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z2023,Z3456,(R (R Z7685 u21 21) u85 85)⟩,⟨Z1138,(R u112 Z2388 112),Z3872,Z1138⟩,⟨Z1466,(R Z2783 u114 114),Z4719,Z1466⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1896,Z3153,(R (R Z7507 u21 21) u85 85)⟩,⟨(R (R (R Z772 u75 75) u77 77) u80 80),(R u112 Z2076 112),Z3559,(R (R Z7819 u41 41) u105 105)⟩,⟨Z1193,(R u112 Z2473 112),Z4203,Z1193⟩,⟨(R u96 Z1561 96),(R Z2835 u115 115),Z5695,(R u96 Z1561 96)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1955,Z3222,(R (R Z7648 u21 21) u85 85)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z2238 u75 75) u105 105),Z3670,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1244 96),(R (R Z2650 u50 50) u51 51),Z4355,(R u96 Z1244 96)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2946,(R (R Z6828 u21 21) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨Z380,Z1996,Z3321,(R (R Z7666 u21 21) u85 85)⟩,⟨Z1029,Z2335,Z3794,Z1029⟩,⟨(R u25 (R u11 Z1376 11) 25),(R u113 Z2708 113),Z4563,(R u25 (R u11 Z1376 11) 25)⟩,⟨Z1796,Z2999,(R (R Z6977 u21 21) u85 85),Z1796⟩⟩⟩,⟨⟨⟨Z141,Z1860,(R Z3101 u128 128),(R (R Z7116 u21 21) u85 85)⟩,⟨(R (R Z616 u75 75) u80 80),(R u48 Z2039 48),Z3495,(R (R Z7748 u41 41) u105 105)⟩,⟨(R Z1142 u85 85),(R u48 Z2403 48),Z3995,(R Z1142 u85 85)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z2789,Z5072,(R (R (R Z1518 u77 77) u85 85) u89 89)⟩⟩,⟨⟨(R u13 (R u1 Z199 1) 13),(R Z1918 u97 97),Z3157,(R (R Z7550 u41 41) u105 105)⟩,⟨(R (R Z906 u17 17) u50 50),(R u74 Z2177 74),Z3620,(R (R Z7824 u41 41) u105 105)⟩,⟨(R Z1197 u85 85),(R u112 Z2481 112),Z4247,(R Z1197 u85 85)⟩,⟨(R u96 Z1603 96),Z2841,Z6726,(R u96 Z1603 96)⟩⟩,⟨⟨(R Z299 u66 66),Z1960,Z3251,(R (R Z7652 u21 21) u85 85)⟩,⟨Z992,(R u112 Z2269 112),Z3708,Z992⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z2674,Z4383,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z1712,(R (R Z2970 u50 50) u57 57),(R (R Z6863 u41 41) u105 105),Z1712⟩⟩,⟨⟨(R Z405 u80 80),Z2007,Z3327,(R (R (R (R Z7670 u21 21) u41 41) u85 85) u105 105)⟩,⟨Z1037,Z2348,Z3821,Z1037⟩,⟨(R (R Z1409 u75 75) u89 89),(R u113 Z2719 113),Z4607,(R (R Z1409 u75 75) u89 89)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z3023 u51 51) u57 57),(R (R Z6994 u41 41) u105 105),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩⟩⟩,⟨⟨⟨Z161,Z1866,Z3121,(R (R Z7152 u41 41) u105 105)⟩,⟨(R u13 Z632 13),(R u112 Z2061 112),Z3501,(R (R Z7752 u41 41) u105 105)⟩,⟨(R Z1146 u85 85),(R u112 Z2433 112),Z4035,(R Z1146 u85 85)⟩,⟨(R u96 Z1546 96),Z2797,Z5267,(R u96 Z1546 96)⟩⟩,⟨⟨(R u13 (R u1 Z212 1) 13),(R (R Z1923 u69 69) u97 97),Z3191,(R (R Z7605 u41 41) u105 105)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u74 Z2182 74),Z3642,(R (R Z7828 u41 41) u105 105)⟩,⟨(R u32 Z1216 32),(R u113 Z2515 113),Z4275,(R u32 Z1216 32)⟩,⟨(R u96 Z1607 96),(R Z2887 u128 128),(R (R Z6811 u41 41) u105 105),(R u96 Z1607 96)⟩⟩,⟨⟨Z309,Z1968,Z3256,(R (R Z7658 u21 21) u85 85)⟩,⟨Z1016,(R u112 Z2279 112),Z3763,Z1016⟩,⟨(R u74 Z1347 74),(R (R Z2678 u114 114) u115 115),Z4411,(R u74 Z1347 74)⟩,⟨(R (R Z1760 u66 66) u97 97),Z2979,(R (R Z6868 u41 41) u105 105),(R (R Z1760 u66 66) u97 97)⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z2015,Z3375,(R (R Z7674 u21 21) u85 85)⟩,⟨Z1041,(R u48 Z2364 48),Z3852,Z1041⟩,⟨(R u96 Z1444 96),Z2754,Z4639,(R u96 Z1444 96)⟩,⟨Z1828,Z3044,(R (R Z7018 u41 41) u105 105),Z1828⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z1848,(R Z3051 u115 115),(R (R Z7100 u41 41) u105 105)⟩,⟨(R u74 (R Z511 u66 66) 74),Z2020,Z3445,(R (R Z7681 u21 21) u85 85)⟩,⟨Z1133,(R u112 Z2385 112),Z3868,Z1133⟩,⟨(R u96 Z1456 96),Z2780,Z4703,(R u96 Z1456 96)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1881,Z3138,Z7166⟩,⟨(R (R Z721 u77 77) u80 80),(R u112 Z2071 112),Z3534,(R (R Z7800 u41 41) u105 105)⟩,⟨Z1184,Z2453,Z4107,Z1184⟩,⟨(R u96 Z1558 96),(R Z2810 u51 51),Z5414,(R u96 Z1558 96)⟩⟩,⟨⟨Z270,Z1950,(R Z3208 u128 128),(R (R (R (R Z7645 u21 21) u41 41) u85 85) u105 105)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2232,Z3663,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1238 96),Z2647,Z4311,(R u96 Z1238 96)⟩,⟨(R u96 Z1648 96),(R u113 Z2924 113),(R (R Z6824 u21 21) u85 85),(R u96 Z1648 96)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1989,Z3318,(R (R Z7663 u21 21) u85 85)⟩,⟨Z1024,Z2295,Z3773,Z1024⟩,⟨Z1360,(R u49 Z2692 49),Z4523,Z1360⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z2996 u114 114),(R (R Z6973 u21 21) u85 85),(R (R Z1788 u3 3) u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1857,Z3080,(R (R Z7112 u21 21) u85 85)⟩,⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z2025,Z3488,(R (R Z7686 u21 21) u85 85)⟩,⟨Z1139,(R u112 Z2389 112),Z3875,Z1139⟩,⟨(R u25 (R u13 Z1485 13) 25),(R Z2785 u114 114),Z4723,(R u25 (R u13 Z1485 13) 25)⟩⟩,⟨⟨(R Z192 u67 67),Z1897,Z3154,(R (R Z7532 u41 41) u105 105)⟩,⟨(R (R (R Z773 u75 75) u77 77) u80 80),Z2136,Z3560,(R (R Z7820 u41 41) u105 105)⟩,⟨Z1194,(R u112 Z2474 112),Z4227,Z1194⟩,⟨(R u96 Z1599 96),(R Z2836 u115 115),Z5746,(R u96 Z1599 96)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1956,Z3248,(R (R Z7649 u21 21) u85 85)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z2239 u75 75) u105 105),Z3677,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1245 96),(R (R Z2651 u50 50) u51 51),Z4359,(R u96 Z1245 96)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z2958,(R (R Z6841 u41 41) u105 105),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R Z401 u80 80),Z1999,Z3323,(R (R (R (R Z7667 u21 21) u41 41) u85 85) u105 105)⟩,⟨Z1030,(R (R Z2344 u77 77) u105 105),Z3799,Z1030⟩,⟨(R u11 Z1380 11),(R u113 Z2712 113),Z4575,(R u11 Z1380 11)⟩,⟨(R (R Z1812 u97 97) u115 115),Z3005,(R (R Z6978 u21 21) u85 85),(R (R Z1812 u97 97) u115 115)⟩⟩⟩,⟨⟨⟨Z157,Z1863,(R Z3103 u128 128),(R (R Z7117 u21 21) u85 85)⟩,⟨(R u13 Z621 13),(R u48 Z2044 48),Z3496,(R (R Z7749 u41 41) u105 105)⟩,⟨(R Z1143 u85 85),(R u112 Z2428 112),Z3999,(R Z1143 u85 85)⟩,⟨(R u32 Z1530 32),Z2791,Z5147,(R u32 Z1530 32)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1919 u69 69) u97 97),Z3158,(R (R Z7551 u41 41) u105 105)⟩,⟨(R (R Z907 u17 17) u50 50),(R u74 Z2178 74),Z3632,(R (R Z7825 u41 41) u105 105)⟩,⟨(R Z1198 u85 85),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4251,(R Z1198 u85 85)⟩,⟨(R u96 Z1604 96),Z2852,(R (R Z6736 u21 21) u85 85),(R u96 Z1604 96)⟩⟩,⟨⟨Z300,Z1962,Z3252,(R (R (R (R Z7653 u21 21) u41 41) u85 85) u105 105)⟩,⟨Z993,(R u112 Z2273 112),Z3756,Z993⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R Z2675 u114 114) u115 115),Z4387,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z1735 u50 50),(R (R Z2971 u50 50) u57 57),(R (R Z6864 u41 41) u105 105),(R Z1735 u50 50)⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z2009,Z3328,(R (R (R (R Z7671 u21 21) u41 41) u85 85) u105 105)⟩,⟨Z1038,(R u48 Z2349 48),Z3823,Z1038⟩,⟨(R (R Z1410 u75 75) u89 89),(R u113 Z2724 113),Z4611,(R (R Z1410 u75 75) u89 89)⟩,⟨Z1818,(R (R Z3025 u51 51) u57 57),(R (R Z7009 u41 41) u105 105),Z1818⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z1869,(R Z3127 u57 57),(R (R Z7154 u41 41) u105 105)⟩,⟨(R u13 Z634 13),(R u112 Z2064 112),Z3503,(R (R Z7769 u41 41) u105 105)⟩,⟨Z1148,(R u112 Z2434 112),Z4039,Z1148⟩,⟨(R u96 Z1547 96),Z2801,Z5306,(R u96 Z1547 96)⟩⟩,⟨⟨Z251,Z1924,Z3193,(R (R Z7616 u41 41) u105 105)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z2183 u105 105),Z3644,(R (R Z7829 u41 41) u105 105)⟩,⟨(R u96 Z1229 96),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z4279,(R u96 Z1229 96)⟩,⟨Z1624,(R Z2890 u128 128),(R (R Z6819 u21 21) u85 85),Z1624⟩⟩,⟨⟨(R Z321 u3 3),Z1969,(R Z3258 u128 128),(R (R Z7659 u21 21) u85 85)⟩,⟨Z1017,(R u112 Z2280 112),Z3765,Z1017⟩,⟨Z1348,Z2681,Z4415,Z1348⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z2988,(R (R Z6889 u21 21) u85 85),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z2016,Z3384,(R (R Z7676 u21 21) u85 85)⟩,⟨Z1095,(R u112 Z2375 112),Z3854,Z1095⟩,⟨(R u96 Z1445 96),(R Z2755 u50 50),Z4643,(R u96 Z1445 96)⟩,⟨Z1834,(R Z3046 u115 115),(R (R Z7020 u41 41) u105 105),Z1834⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1852,Z3052,(R (R Z7108 u21 21) u85 85)⟩,⟨(R u11 Z519 11),Z2021,Z3446,(R (R Z7683 u21 21) u85 85)⟩,⟨Z1134,(R u112 Z2386 112),Z3870,Z1134⟩,⟨(R u96 Z1457 96),(R Z2781 u114 114),Z4711,(R u96 Z1457 96)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1893,Z3143,(R (R Z7494 u41 41) u105 105)⟩,⟨Z724,(R u112 Z2073 112),Z3553,(R (R Z7801 u41 41) u105 105)⟩,⟨Z1191,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4111,Z1191⟩,⟨(R u96 Z1559 96),Z2823,Z5448,(R u96 Z1559 96)⟩⟩,⟨⟨Z289,Z1951,(R Z3210 u128 128),(R (R Z7646 u21 21) u85 85)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z2236 u105 105),Z3665,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1241 96),Z2648,Z4315,(R u96 Z1241 96)⟩,⟨(R u96 Z1649 96),(R u113 Z2930 113),(R (R Z6825 u21 21) u85 85),(R u96 Z1649 96)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1990,Z3319,(R (R Z7664 u21 21) u85 85)⟩,⟨Z1025,(R u13 Z2315 13),Z3774,Z1025⟩,⟨(R u25 (R u11 Z1374 11) 25),(R u49 Z2693 49),Z4539,(R u25 (R u11 Z1374 11) 25)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z2997 u114 114),(R (R Z6974 u21 21) u85 85),(R (R Z1789 u3 3) u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1858,(R Z3099 u128 128),(R (R Z7113 u21 21) u85 85)⟩,⟨(R u74 Z605 74),Z2027,Z3489,(R (R Z7687 u21 21) u85 85)⟩,⟨Z1140,(R u112 Z2390 112),Z3878,Z1140⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z2786 u114 114),Z4727,(R (R (R Z1513 u77 77) u85 85) u89 89)⟩⟩,⟨⟨(R Z193 u66 66),Z1899,Z3155,(R (R Z7539 u41 41) u105 105)⟩,⟨(R (R Z774 u77 77) u80 80),(R (R Z2158 u10 10) u41 41),Z3561,(R (R Z7821 u41 41) u105 105)⟩,⟨(R Z1195 u85 85),(R u112 Z2477 112),Z4239,(R Z1195 u85 85)⟩,⟨(R u96 Z1600 96),(R Z2838 u115 115),(R (R Z6719 u21 21) u85 85),(R u96 Z1600 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1957,Z3249,(R (R Z7650 u21 21) u85 85)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z2241 u75 75) u105 105),Z3679,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1247 96),(R (R Z2652 u50 50) u51 51),Z4363,(R u96 Z1247 96)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z2959,(R (R Z6849 u41 41) u105 105),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R Z403 u80 80),Z2004,Z3325,(R (R (R (R Z7668 u21 21) u41 41) u85 85) u105 105)⟩,⟨Z1031,(R (R Z2346 u77 77) u105 105),Z3800,Z1031⟩,⟨Z1395,(R u113 Z2713 113),Z4579,Z1395⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z3020 u51 51) u57 57),(R (R Z6980 u21 21) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩⟩⟩,⟨⟨⟨Z158,Z1864,(R Z3104 u128 128),(R (R Z7130 u41 41) u105 105)⟩,⟨(R u13 Z622 13),(R u48 Z2045 48),Z3498,(R (R Z7750 u41 41) u105 105)⟩,⟨(R Z1144 u85 85),(R u112 Z2429 112),Z4023,(R Z1144 u85 85)⟩,⟨(R u32 Z1534 32),Z2795,Z5186,(R u32 Z1534 32)⟩⟩,⟨⟨(R u13 (R u1 Z205 1) 13),(R (R Z1920 u69 69) u97 97),Z3163,(R (R (R (R Z7571 u21 21) u41 41) u85 85) u105 105)⟩,⟨(R (R Z908 u17 17) u50 50),Z2179,Z3639,(R (R Z7826 u41 41) u105 105)⟩,⟨(R Z1200 u85 85),(R u49 Z2500 49),Z4255,(R Z1200 u85 85)⟩,⟨(R u96 Z1605 96),Z2867,(R (R Z6741 u41 41) u105 105),(R u96 Z1605 96)⟩⟩,⟨⟨Z304,Z1963,Z3253,(R (R Z7655 u21 21) u85 85)⟩,⟨Z999,(R u112 Z2274 112),Z3759,Z999⟩,⟨Z1307,(R (R Z2676 u114 114) u115 115),Z4399,Z1307⟩,⟨(R Z1736 u50 50),Z2973,(R (R Z6865 u41 41) u105 105),(R Z1736 u50 50)⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z2010,Z3351,(R (R (R (R Z7672 u21 21) u41 41) u85 85) u105 105)⟩,⟨Z1039,(R u48 Z2359 48),Z3830,Z1039⟩,⟨(R (R Z1412 u75 75) u89 89),Z2734,Z4615,(R (R Z1412 u75 75) u89 89)⟩,⟨Z1821,Z3035,(R (R Z7016 u41 41) u105 105),Z1821⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z1870,(R Z3130 u57 57),(R (R Z7155 u41 41) u105 105)⟩,⟨(R u13 (R Z643 u9 9) 13),(R u112 Z2065 112),Z3505,(R (R Z7797 u41 41) u105 105)⟩,⟨Z1167,(R u112 Z2435 112),Z4043,Z1167⟩,⟨(R u96 Z1549 96),Z2802,Z5368,(R u96 Z1549 96)⟩⟩,⟨⟨Z257,Z1930,(R Z3205 u128 128),(R (R Z7617 u41 41) u105 105)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z2189,Z3647,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1232 96),Z2628,Z4299,(R u96 Z1232 96)⟩,⟨(R u96 Z1643 96),(R Z2891 u128 128),(R (R Z6821 u21 21) u85 85),(R u96 Z1643 96)⟩⟩,⟨⟨(R Z326 u3 3),Z1974,(R Z3260 u128 128),(R (R (R (R Z7660 u21 21) u41 41) u85 85) u105 105)⟩,⟨Z1018,(R u112 Z2285 112),Z3767,Z1018⟩,⟨(R u74 Z1350 74),(R u49 Z2682 49),Z4419,(R u74 Z1350 74)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z2991,(R (R Z6952 u41 41) u105 105),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R u74 Z498 74),Z2017,Z3385,(R (R Z7677 u21 21) u85 85)⟩,⟨Z1114,(R u112 Z2376 112),Z3855,Z1114⟩,⟨(R u96 Z1446 96),(R Z2757 u50 50),Z4659,(R u96 Z1446 96)⟩,⟨Z1845,(R Z3047 u115 115),(R (R Z7021 u41 41) u105 105),Z1845⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1854,Z3054,(R (R Z7110 u21 21) u85 85)⟩,⟨(R u11 Z522 11),Z2022,Z3447,(R (R Z7684 u21 21) u85 85)⟩,⟨Z1137,(R u112 Z2387 112),Z3871,Z1137⟩,⟨(R u96 Z1458 96),(R Z2782 u114 114),Z4715,(R u96 Z1458 96)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1894,Z3152,(R (R (R (R Z7505 u21 21) u41 41) u85 85) u105 105)⟩,⟨(R u13 (R u11 Z735 11) 13),(R u112 Z2074 112),Z3555,(R (R Z7802 u41 41) u105 105)⟩,⟨Z1192,(R u112 Z2472 112),Z4199,Z1192⟩,⟨(R u96 Z1560 96),(R Z2834 u115 115),Z5657,(R u96 Z1560 96)⟩⟩,⟨⟨Z293,Z1954,Z3211,(R (R Z7647 u21 21) u85 85)⟩,⟨Z967,(R (R Z2237 u75 75) u105 105),Z3668,Z967⟩,⟨(R u96 Z1242 96),(R (R Z2649 u50 50) u51 51),Z4339,(R u96 Z1242 96)⟩,⟨(R u96 Z1652 96),(R (R Z2942 u89 89) u105 105),(R (R Z6827 u21 21) u85 85),(R u96 Z1652 96)⟩⟩,⟨⟨Z354,Z1993,Z3320,(R (R Z7665 u21 21) u85 85)⟩,⟨Z1028,Z2329,Z3793,Z1028⟩,⟨(R u25 Z1375 25),(R u49 Z2698 49),Z4551,(R u25 Z1375 25)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z2998 u114 114),(R (R (R (R Z6975 u21 21) u41 41) u85 85) u105 105),(R (R Z1791 u3 3) u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1859,(R Z3100 u128 128),(R (R Z7114 u21 21) u85 85)⟩,⟨(R u74 Z606 74),Z2028,Z3493,(R (R Z7741 u41 41) u105 105)⟩,⟨Z1141,Z2401,Z3987,Z1141⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z2787,Z4773,(R (R (R Z1517 u77 77) u85 85) u89 89)⟩⟩,⟨⟨(R u1 Z195 1),Z1911,Z3156,(R (R Z7548 u41 41) u105 105)⟩,⟨Z883,Z2176,Z3613,(R (R Z7822 u41 41) u105 105)⟩,⟨(R Z1196 u85 85),(R u112 Z2478 112),Z4243,(R Z1196 u85 85)⟩,⟨(R u96 Z1601 96),(R Z2839 u115 115),(R (R Z6724 u41 41) u105 105),(R u96 Z1601 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1959,Z3250,(R (R Z7651 u21 21) u85 85)⟩,⟨Z989,(R u48 Z2254 48),Z3684,Z989⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z2673,Z4367,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z2962,(R (R Z6856 u41 41) u105 105),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R Z404 u80 80),Z2006,Z3326,(R (R (R (R Z7669 u21 21) u41 41) u85 85) u105 105)⟩,⟨Z1036,(R (R Z2347 u77 77) u105 105),Z3810,Z1036⟩,⟨Z1404,(R u113 Z2718 113),Z4583,Z1404⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z3021 u51 51) u57 57),(R (R Z6981 u21 21) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩⟩⟩,⟨⟨⟨Z160,Z1865,Z3115,(R (R Z7145 u41 41) u105 105)⟩,⟨(R u13 Z628 13),(R u112 Z2058 112),Z3500,(R (R Z7751 u41 41) u105 105)⟩,⟨(R Z1145 u85 85),(R u112 Z2432 112),Z4027,(R Z1145 u85 85)⟩,⟨(R u32 Z1535 32),Z2796,Z5223,(R u32 Z1535 32)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1922 u69 69) u97 97),(R Z3184 u64 64),(R (R Z7573 u21 21) u85 85)⟩,⟨Z920,(R u74 Z2180 74),Z3641,(R (R Z7827 u41 41) u105 105)⟩,⟨Z1201,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z4259,Z1201⟩,⟨(R u96 Z1606 96),Z2872,(R (R Z6799 u41 41) u105 105),(R u96 Z1606 96)⟩⟩,⟨⟨Z308,Z1967,Z3254,(R (R Z7656 u21 21) u85 85)⟩,⟨Z1005,(R u112 Z2275 112),Z3761,Z1005⟩,⟨(R u25 Z1316 25),(R (R Z2677 u114 114) u115 115),Z4407,(R u25 Z1316 25)⟩,⟨Z1749,Z2978,(R (R Z6867 u41 41) u105 105),Z1749⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z2014,Z3357,(R (R Z7673 u21 21) u85 85)⟩,⟨Z1040,(R u48 Z2362 48),Z3842,Z1040⟩,⟨(R u96 Z1440 96),Z2750,Z4635,(R u96 Z1440 96)⟩,⟨Z1822,Z3037,(R (R Z7017 u41 41) u105 105),Z1822⟩⟩⟩,⟨⟨⟨Z186,Z1871,Z3132,(R (R Z7156 u41 41) u105 105)⟩,⟨(R u13 (R Z644 u9 9) 13),(R u112 Z2067 112),Z3506,(R (R Z7798 u41 41) u105 105)⟩,⟨Z1180,(R u112 Z2436 112),Z4047,Z1180⟩,⟨(R u96 Z1556 96),Z2803,Z5378,(R u96 Z1556 96)⟩⟩,⟨⟨Z263,Z1931,(R Z3206 u128 128),(R (R Z7643 u21 21) u85 85)⟩,⟨Z936,(R u11 Z2209 11),Z3649,Z936⟩,⟨(R u96 Z1235 96),Z2645,Z4303,(R u96 Z1235 96)⟩,⟨(R u96 Z1644 96),(R Z2892 u128 128),(R (R (R (R Z6822 u21 21) u41 41) u85 85) u105 105),(R u96 Z1644 96)⟩⟩,⟨⟨Z336,Z1976,(R Z3261 u128 128),(R (R Z7661 u21 21) u85 85)⟩,⟨Z1019,(R u112 Z2286 112),Z3769,Z1019⟩,⟨Z1351,(R u49 Z2686 49),Z4455,Z1351⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z2993 u114 114),(R (R Z6964 u41 41) u105 105),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R u74 Z501 74),Z2018,Z3424,(R (R Z7678 u21 21) u85 85)⟩,⟨(R Z1119 u21 21),(R u112 Z2377 112),Z3856,(R Z1119 u21 21)⟩,⟨(R u96 Z1450 96),Z2768,Z4667,(R u96 Z1450 96)⟩,⟨Z1846,(R Z3049 u115 115),(R (R Z7083 u21 21) u85 85),Z1846⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14113 ok14113)
