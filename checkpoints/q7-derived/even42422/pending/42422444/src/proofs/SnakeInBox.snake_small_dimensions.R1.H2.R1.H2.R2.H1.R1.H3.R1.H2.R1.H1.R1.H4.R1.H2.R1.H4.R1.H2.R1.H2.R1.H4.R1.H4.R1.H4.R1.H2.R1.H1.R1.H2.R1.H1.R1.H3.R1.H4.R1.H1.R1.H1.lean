import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s38300 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3441021) (lf 107763280936998) (lf 1204363)) (node (lf 61026049810471) (lf 9372080975723843518480) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965261) (lf 9372026965513663807564) (lf 7583965261) (lf 7583965261)) (node (lf 1675407238955171892) (lf 1098956383531728910) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 79724190736521) (lf 981874339434151964) (lf 909834888009039910) (lf 79724190736521)) (node (lf 135252279746710) (lf 8043618171436002656284) (lf 135252279746710) (lf 135252279746710)) (node (lf 135804116066455) (lf 111061480079434) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067163835) (lf 13154680972) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 102814874558611) (lf 819754099167117364) (lf 108864805388358) (lf 102814874558611)) (node (lf 16980091037) (lf 8855419026968287068190) (lf 16980091037) (lf 16980091037)) (node (lf 8523604059) (lf 1157560354500165658) (lf 8523604059) (lf 8523604059)) (node (lf 3408145) (lf 909817294212382734) (lf 3408145) (lf 3408145))) (node (node (lf 100617059377319) (lf 1080980469741125716) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455598217) (lf 9297996781644673400884) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 115461875572818) (lf 15906726091) (lf 15906726091)) (node (lf 3162443) (lf 9224137731262988501014) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10403029131) (lf 783715955024183312) (lf 13154680882) (lf 10403029131)) (node (lf 7583703085) (lf 9297978751853001097240) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 9150666042126304673878) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 111061681373258) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 927831144039825438) (lf 945847188595556390) (lf 14161207443)) (node (lf 16711622839) (lf 9371927859933582409756) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 141296774037518) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419804) (lf 1107976777194455078) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 927848737836482614) (lf 1126008766681956422) (lf 1286173)) (node (lf 499761) (lf 6862999537914772619308) (lf 499761) (lf 499761)) (node (lf 1056849) (lf 141303754293366) (lf 1056849) (lf 1056849)) (node (lf 3326235) (lf 7748398200965493506062) (lf 3326235) (lf 3326235))) (node (node (lf 101716168319113) (lf 1144046259834699888) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634058124478226456770) (lf 9150503894947532996662) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104396091621) (lf 1157554859894734918) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277139) (lf 9224317875248083648534) (lf 3277139) (lf 3277139)))) (node (node (node (lf 112711552868493) (lf 774708756306296856) (lf 909835987386449990) (lf 112711552868493)) (node (lf 168228903354419) (lf 6862900449926877265948) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 141304022384673) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 93467616067626) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 87421443301523) (lf 918826693899681832) (lf 1098986072627380266) (lf 87421443301523)) (node (lf 67623924949019) (lf 9371729702649489375262) (lf 67623924949019) (lf 67623924949019)) (node (lf 51133398212635) (lf 141300398735382) (lf 51133398212635) (lf 51133398212635)) (node (lf 69827243663423) (lf 1107994369380499526) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 86440483642843358226989070) (lf 1080966176089964602) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1153024871049330848) (lf 9298140892434703007788) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 1990819) (lf 141298385141798) (lf 1990819) (lf 1990819)) (node (lf 3244331) (lf 1107963581578461198) (lf 3244331) (lf 3244331))) (node (node (lf 8633913991695816810658) (lf 7895909104260166680592) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 130305886871693) (lf 9371864826031473524794) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574799) (lf 141301337931858) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539297) (lf 747682203894595610) (lf 3539297) (lf 3539297)))) (node (node (node (lf 113809185431691) (lf 1144003925751349272) (lf 1126035157779693686) (lf 113809185431691)) (node (lf 1499191) (lf 6862972507520915324956) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 134151224230004) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114361) (lf 137448081277038) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330573028833030774806) (lf 1080958479508570156) (lf 135253084520498) (lf 10330573028833030774806)) (node (lf 8389107771) (lf 8855274911780210950174) (lf 8389107771) (lf 8389107771)) (node (lf 120410617757850) (lf 1157518573057687578) (lf 120410617757850) (lf 120410617757850)) (node (lf 2105597) (lf 675618016813301774) (lf 2105597) (lf 2105597))) (node (node (lf 1319065) (lf 963882481382768716) (lf 1319065) (lf 1319065)) (node (lf 117661167575234) (lf 9298086850338686091310) (lf 117661167575234) (lf 117661167575234)) (node (lf 974919) (lf 13154656306) (lf 974919) (lf 974919)) (node (lf 3359035) (lf 891802896239738902) (lf 3359035) (lf 3359035))) (node (node (lf 130304007577741) (lf 7600896307069098344464) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929432590) (lf 9298276008120105762874) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177905) (lf 1157562559563251828) (lf 16175177905) (lf 16175177905)) (node (lf 3375481) (lf 891797393312727066) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 1098969579550310438) (lf 1597587)) (node (lf 792729753094504590) (lf 7895909108658213191704) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 7583965201) (lf 9298140911126400680014) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 107762206965782) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697059465) (lf 1134996726765027356) (lf 1107993271613702182) (lf 114908697059465)) (node (lf 3825655861) (lf 9371783744745506291740) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270018969750) (lf 17248125038) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 138005018534075) (lf 129753379078252) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 120409073885339) (lf 927840490224205876) (lf 129755526316140) (lf 120409073885339)) (node (lf 8523341883) (lf 9150666011339979096094) (lf 8523341883) (lf 8523341883)) (node (lf 6376054815) (lf 11007172658) (lf 6376054815) (lf 6376054815)) (node (lf 3522833) (lf 1107975677817045006) (lf 3522833) (lf 3522833))) (node (node (lf 1384489) (lf 981902377450422358) (lf 1384489) (lf 1384489)) (node (lf 14027399305) (lf 9298113875234985246772) (lf 14027399305) (lf 14027399305)) (node (lf 15772246187) (lf 13154656366) (lf 15772246187) (lf 15772246187)) (node (lf 3293515) (lf 1098960780235522070) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11476787339) (lf 900809545336029200) (lf 129753378816050) (lf 11476787339)) (node (lf 11879702701) (lf 9371864807339775852568) (lf 11879702701) (lf 11879702701)) (node (lf 185823505596499) (lf 9298239996915272777818) (lf 185823505596499) (lf 185823505596499)) (node (lf 8121147447) (lf 135250937184374) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704491033) (lf 981891931754414110) (lf 1098969576329035814) (lf 5704491033)) (node (lf 12416524441) (lf 8043537107742221467678) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 1157554856136638478) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792886373586534460) (lf 93467884503082) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386186381) (lf 1080963977066709046) (lf 1108000964973805650) (lf 103914386186381)) (node (lf 401441) (lf 8043618180232095678508) (lf 401441) (lf 401441)) (node (lf 2105561) (lf 1157518573862993958) (lf 2105561) (lf 2105561)) (node (lf 3473693) (lf 891790796242960398) (lf 3473693) (lf 3473693))) (node (node (lf 12416524425) (lf 1144052856904466556) (lf 12416524425) (lf 12416524425)) (node (lf 8634058124478159274122) (lf 9298122883533751631926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127590605) (lf 1157559257941311558) (lf 139104127590605) (lf 139104127590605)) (node (lf 3424599) (lf 747687708432056346) (lf 3424599) (lf 3424599)))) (node (node (node (lf 918828891648401546) (lf 810737553325326360) (lf 1107994370991112262) (lf 918828891648401546)) (node (lf 64325255864371) (lf 7822131141761518780444) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319301) (lf 88520216608782) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144050661371592886) (lf 108860778528818) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 118208171548823) (lf 1080956280485314600) (lf 9224263843047671382058) (lf 118208171548823)) (node (lf 94905178124558541550600218) (lf 7896017198347805163550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626341195803) (lf 1062938032812687382) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634616894) (lf 129751768219756) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 87421577519247) (lf 918844286085726280) (lf 87421577519247) (lf 87421577519247)) (node (lf 1728707) (lf 9372080991117006307372) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 93469293297706) (lf 2007269) (lf 2007269)) (node (lf 3391789) (lf 693636809342795798) (lf 3391789) (lf 3391789))) (node (node (lf 1417261) (lf 9371648630159615164432) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 9371873833230728282170) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 1157562557281550418) (lf 8523735087) (lf 8523735087)) (node (lf 3309935) (lf 7748380193164053757978) (lf 3309935) (lf 3309935)))) (node (node (node (lf 113811198697611) (lf 774708756574732316) (lf 7453250308979743342630) (lf 113811198697611)) (node (lf 30239992635415) (lf 7822230220953321111580) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 141304022499450) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 765690011374141454) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161576584) (lf 819750800632234030) (lf 108859033698354) (lf 7969822190145161576584)) (node (lf 4094009373) (lf 8043681222930297585694) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 891801247240732698) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 6272586617472006963214) (lf 3285391) (lf 3285391))) (node (node (lf 1400995) (lf 1135019267223158860) (lf 1400995) (lf 1400995)) (node (lf 180325813133382) (lf 9298140893534214635566) (lf 180325813133382) (lf 180325813133382)) (node (lf 16711983273) (lf 141300800766002) (lf 16711983273) (lf 16711983273)) (node (lf 3350935) (lf 747680004871340054) (lf 3350935) (lf 3350935))) (node (node (lf 6936768500368374268044) (lf 9371783738148436525072) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 9372081006510169096264) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 91268861460518) (lf 16577896691) (lf 16577896691)) (node (lf 3473785) (lf 107762475188250) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 110512261177481) (lf 3473791) (lf 107763549372458) (lf 110512261177481)) (node (lf 96218677297294) (lf 6862900447727854010392) (lf 96218677297294) (lf 96218677297294)) (node (lf 14027448465) (lf 9372062995410194464846) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461493) (lf 1107967980832997398) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 114910844559501) (lf 783715955963707422) (lf 891803993067012134) (lf 114910844559501)) (node (lf 3825639449) (lf 9371864809538799108124) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 137449759146106) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034554964132026) (lf 137449960472698) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120409073868947) (lf 1080962877555081268) (lf 1126035159927177334) (lf 120409073868947)) (node (lf 4228243487) (lf 9372080983420424912926) (lf 4228243487) (lf 4228243487)) (node (lf 778333) (lf 141300533067846) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 7453232281387094294542) (lf 3424537) (lf 3424537))) (node (node (lf 101716168335525) (lf 1144031964036055126) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 9372026952319524274228) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722466349) (lf 141303620337780) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440973) (lf 1098986071285202966) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13624500363) (lf 963859940119330832) (lf 137449960325170) (lf 13624500363)) (node (lf 11879686313) (lf 9372026936926361485336) (lf 11879686313) (lf 11879686313)) (node (lf 133604958691475) (lf 9298276037806919712880) (lf 133604958691475) (lf 133604958691475)) (node (lf 69826975031351) (lf 107763280707622) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 696349) (lf 1134996726899245086) (lf 9224471006431507546150) (lf 696349)) (node (lf 1531963) (lf 8855211861385427648542) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 90170759233558) (lf 16711885001) (lf 16711885001)) (node (lf 139104664527037) (lf 137448349712434) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103364831715468) (lf 1144021519950659638) (lf 1126035154961088622) (lf 103364831715468)) (node (lf 1548449) (lf 9371783753541599313964) (lf 1548449) (lf 1548449)) (node (lf 140751985574048) (lf 891803996489564198) (lf 140751985574048) (lf 140751985574048)) (node (lf 3440927) (lf 107761669881870) (lf 3440927) (lf 3440927))) (node (node (lf 1342104577880981547) (lf 8043465042451602014224) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 12249124504285802504266) (lf 9372026953419035902006) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9298240007368016167084) (lf 111058056986657) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3539291) (lf 891802896508174362) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1171471) (lf 900809545872900120) (lf 115459727671378) (lf 1171471)) (node (lf 134702591025317) (lf 9150296715071022415900) (lf 134702591025317) (lf 134702591025317)) (node (lf 134154915848402) (lf 11007172744) (lf 134154915848402) (lf 134154915848402)) (node (lf 113643749955258445950812216) (lf 108864805601350) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118209782145171) (lf 819749701120606252) (lf 9224281857446180896810) (lf 118209782145171)) (node (lf 137451571470506) (lf 9297978755151535980574) (lf 137451571470506) (lf 137451571470506)) (node (lf 67626072629275) (lf 1098966829831716886) (lf 67626072629275) (lf 67626072629275)) (node (lf 17181958394) (lf 5682272792713718054926) (lf 17181958394) (lf 17181958394))) (node (node (lf 87971601760398) (lf 963880282359513160) (lf 87971601760398) (lf 87971601760398)) (node (lf 1026932878649893058) (lf 8855274920576303972398) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906676933) (lf 1157540564364312618) (lf 15906676933) (lf 15906676933)) (node (lf 3162419) (lf 7748326147769501958166) (lf 3162419) (lf 3162419))) (node (node (lf 97318390292645) (lf 9371657637358869921808) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027648652) (lf 9150548933142830039098) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1974385) (lf 1126029660020228204) (lf 1974385) (lf 1974385)) (node (lf 3441009) (lf 765696602404110362) (lf 3441009) (lf 3441009)))) (node (node (node (lf 927837190414786698) (lf 837759151358033948) (lf 107763280003110) (lf 927837190414786698)) (node (lf 65424633159703) (lf 7896026204447548293148) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 88521021947930) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827243499579) (lf 747680010911137814) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50029859676187) (lf 927837191689322542) (lf 111058056986674) (lf 50029859676187)) (node (lf 12685107373) (lf 9371864810638310735902) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 1157540563290570778) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 7748326143371455447054) (lf 3449251) (lf 3449251))) (node (node (lf 810742502202319010) (lf 963883580894396494) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 119310502125765) (lf 9298276001523035996206) (lf 119310502125765) (lf 119310502125765)) (node (lf 16711753897) (lf 141303619682354) (lf 16711753897) (lf 16711753897)) (node (lf 3473729) (lf 7748380190965030502422) (lf 3473729) (lf 3473729))) (node (node (lf 8707709974640019669132) (lf 8855364976076177129488) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114363102445710) (lf 9371873843126332932172) (lf 114363102445710) (lf 114363102445710)) (node (lf 16577880275) (lf 9396355182) (lf 16577880275) (lf 16577880275)) (node (lf 3219847) (lf 9224263834251578359834) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 109962438246537) (lf 734172510832263184) (lf 93469495115818) (lf 109962438246537)) (node (lf 3288719377) (lf 6715425574329711493144) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 9298239993616737894484) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618382004) (lf 93469495328810) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7674638256168252850316) (lf 878304192522305566) (lf 7748542329347709157414) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 8043744272225569259548) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 725164211931660302) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084845) (lf 891803995080278054) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8043618172539944263826) (lf 837769597188259894) (lf 945864780781600838) (lf 8043618172539944263826)) (node (lf 516153) (lf 7600842279266732589100) (lf 516153) (lf 516153)) (node (lf 761945) (lf 11007172718) (lf 761945) (lf 761945)) (node (lf 3195163) (lf 9224119712466432475150) (lf 3195163) (lf 3195163))) (node (node (lf 12416524455) (lf 1144034163059310682) (lf 12416524455) (lf 12416524455)) (node (lf 120410416455883) (lf 9150422830154240180278) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057873101) (lf 137452108128378) (lf 132507057873101) (lf 132507057873101)) (node (lf 3359055) (lf 9224263832052555104278) (lf 3359055) (lf 3359055)))) (node (node (node (lf 112710479093899) (lf 1134996725959720976) (lf 13154680942) (lf 112710479093899)) (node (lf 16174686377) (lf 6346391615862070296604) (lf 16174686377) (lf 16174686377)) (node (lf 8043744303020015894674) (lf 88521021857818) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204444672183) (lf 1098969577671262246) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47830836387863) (lf 810740302842593320) (lf 93465870745642) (lf 47830836387863)) (node (lf 67624193450035) (lf 7600842271570151194654) (lf 67624193450035) (lf 67624193450035)) (node (lf 1794139) (lf 1157518572789252118) (lf 1794139) (lf 1794139)) (node (lf 1153060609204256956) (lf 137452107956346) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 52228882915351) (lf 954865386523361338) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 9371864818334892130348) (lf 2105529) (lf 2105529)) (node (lf 1876131) (lf 945847192018108454) (lf 1876131) (lf 1876131)) (node (lf 3424553) (lf 7748542316153569624078) (lf 3424553) (lf 3424553))) (node (node (lf 102816082665643) (lf 6862891436130552741904) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082885) (lf 8043681238323460374586) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007367613317292) (lf 1107996569813041226) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3440993) (lf 1098968479367594010) (lf 3440993) (lf 3440993)))) (node (node (node (lf 43433863667727) (lf 963859940656201752) (lf 1099008062457282668) (lf 43433863667727)) (node (lf 134153036562613) (lf 8043537106642709839900) (lf 134153036562613) (lf 134153036562613)) (node (lf 48934106587207) (lf 141301338144850) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 1062958372838277190) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 963870386017198226) (lf 927836092177694764) (lf 1125993373519167530) (lf 963870386017198226)) (node (lf 1548349) (lf 7600896314765679738910) (lf 1548349) (lf 1548349)) (node (lf 120410684874907) (lf 90170759266330) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056893) (lf 675618012786769934) (lf 1056893) (lf 1056893))) (node (node (lf 270361) (lf 1135017068199903304) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 9371864819434403758126) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 1098971778372239402) (lf 15369543845) (lf 15369543845)) (node (lf 3326259) (lf 9224065673668950442006) (lf 3326259) (lf 3326259))) (node (node (lf 130303739125925) (lf 6862999522521609830416) (lf 130303739125925) (lf 130303739125925)) (node (lf 43435743043599) (lf 9371927876426256826426) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991998988336) (lf 137449758998638) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3539313) (lf 7748398207562563272730) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1225005489071464462) (lf 927831143905607708) (lf 1098969576328544294) (lf 1225005489071464462)) (node (lf 135802102669463) (lf 7527109337371195686940) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 141298653823018) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204713140459) (lf 765696608443908122) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1270064576834289691) (lf 1080959579020197934) (lf 137447141654578) (lf 1270064576834289691)) (node (lf 12685058205) (lf 8043735266125826129950) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 141297579835418) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 765702106136264718) (lf 3383707) (lf 3383707))) (node (node (lf 1026919682631049378) (lf 1135020366734786638) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564270279) (lf 7896026217641687826484) (lf 14564270279) (lf 14564270279)) (node (lf 136354744303784) (lf 141304022384690) (lf 136354744303784) (lf 136354744303784)) (node (lf 3424585) (lf 7305676347593705472022) (lf 3424585) (lf 3424585))) (node (node (lf 26941189349391) (lf 9371927853336512643088) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465225) (lf 8855419052257054507084) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 747675612596191246) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342715) (lf 1107970178648227866) (lf 3342715) (lf 3342715)))))) (node (node (node (node (node (lf 1335435) (lf 3473789) (lf 891803996690890790) (lf 1335435)) (node (lf 61026049810447) (lf 5829873772398985314328) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436448785) (lf 9298276018015710412876) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576213) (lf 90170020921366) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 97316511015053) (lf 981891931620196380) (lf 945863685028069414) (lf 97316511015053)) (node (lf 1107986675685179542) (lf 8855274910680699322396) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1108004270019068102) (lf 115459526590546) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139105067032763) (lf 108862658150470) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120407060603027) (lf 837768497676632116) (lf 111063828643914) (lf 120407060603027)) (node (lf 4228341815) (lf 9150566932148176764958) (lf 4228341815) (lf 4228341815)) (node (lf 6376087583) (lf 1125988427864424474) (lf 6376087583) (lf 6376087583)) (node (lf 3440913) (lf 1062939681543258126) (lf 3440913) (lf 3440913))) (node (node (lf 95668787273890) (lf 1117009266760155220) (lf 95668787273890) (lf 95668787273890)) (node (lf 14564270277) (lf 9371783757939645825076) (lf 14564270277) (lf 14564270277)) (node (lf 15906726059) (lf 141301338636370) (lf 15906726059) (lf 15906726059)) (node (lf 3195211) (lf 891795194289471510) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11476770955) (lf 810737552788455440) (lf 108862657577010) (lf 11476770955)) (node (lf 3288670225) (lf 9371765728147973521432) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 9372026971011221946454) (lf 50033618231379) (lf 50033618231379)) (node (lf 8523817079) (lf 115459727884370) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 954852741804097566) (lf 9076743931454231822374) (lf 14161240211)) (node (lf 12416622761) (lf 9372026939125384740892) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 107762945212430) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658419772) (lf 1125991175703969830) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4093878299) (lf 954863187500105782) (lf 9076897071433748742214) (lf 4093878299)) (node (lf 499745) (lf 9297969755648862617644) (lf 499745) (lf 499745)) (node (lf 663585) (lf 137449960644730) (lf 663585) (lf 663585)) (node (lf 3375389) (lf 765690009360875534) (lf 3375389) (lf 3375389))) (node (node (lf 12416524453) (lf 1135043456478969976) (lf 12416524453) (lf 12416524453)) (node (lf 8043708269824413548682) (lf 9371864823832450269238) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104396091597) (lf 108862456578118) (lf 139104396091597) (lf 139104396091597)) (node (lf 3293523) (lf 1107967979624972310) (lf 3293523) (lf 3293523)))) (node (node (node (lf 112711552966797) (lf 878296495538143256) (lf 945864784405479494) (lf 112711552966797)) (node (lf 168229171789875) (lf 7379409283991684235292) (lf 168229171789875) (lf 168229171789875)) (node (lf 7852433491) (lf 137449759055994) (lf 7852433491) (lf 7852433491)) (node (lf 1144050661371822294) (lf 1107978975949275178) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 100615582834835) (lf 927833893154439208) (lf 1107993271882137642) (lf 100615582834835)) (node (lf 67623924883483) (lf 6715425577628246376478) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626206978075) (lf 1157533965952270358) (lf 67626206978075) (lf 67626206978075)) (node (lf 69826975227999) (lf 1062960572129968202) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 86441664369572614550798358) (lf 1116994973108994106) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1614019) (lf 9150666019036560490540) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 1098969579348983846) (lf 1597603) (lf 1597603)) (node (lf 3260715) (lf 1125977980356378638) (lf 3260715) (lf 3260715))) (node (node (lf 8633859947400709554314) (lf 8043483056850111528976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323589) (lf 8043708259921224646714) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574767) (lf 1157559258746617938) (lf 69826572574767) (lf 69826572574767)) (node (lf 3178861) (lf 882796796764799002) (lf 3178861) (lf 3178861)))) (node (node (node (lf 96217938927759) (lf 734173611149213724) (lf 765703199473877030) (lf 96217938927759)) (node (lf 31339772698647) (lf 7600842270470639566876) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 141303619846260) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641107641) (lf 1126035155900645494) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 119307280507017) (lf 1135001675037114412) (lf 137452107808818) (lf 119307280507017)) (node (lf 4094074925) (lf 9150422816960100646942) (lf 4094074925) (lf 4094074925)) (node (lf 137453652033690) (lf 88521021210650) (lf 137453652033690) (lf 137453652033690)) (node (lf 2105593) (lf 9076473702282449567758) (lf 2105593) (lf 2105593))) (node (node (lf 1319057) (lf 981896879892283468) (lf 1319057) (lf 1319057)) (node (lf 117661570228418) (lf 9371873826633658515502) (lf 117661570228418) (lf 117661570228418)) (node (lf 974887) (lf 108862456250418) (lf 974887) (lf 974887)) (node (lf 3391803) (lf 90170020708374) (lf 3391803) (lf 3391803))) (node (node (lf 103915460010125) (lf 7822257235954015617040) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300615) (lf 9372062984415078187066) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057660081) (lf 1126035157578367094) (lf 132507057660081) (lf 132507057660081)) (node (lf 3408249) (lf 945840589646479386) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 106663500726410) (lf 3383707) (lf 1107976778805067814) (lf 106663500726410)) (node (lf 96768768688294) (lf 8043483061248158040088) (lf 96768768688294) (lf 96768768688294)) (node (lf 14027448525) (lf 9371927887421373104206) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 891795198718820374) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114910844559503) (lf 1144003926019784732) (lf 1126007670123216934) (lf 114910844559503)) (node (lf 3825655833) (lf 7822338307344378200092) (lf 3825655833) (lf 3825655833)) (node (lf 1108003719927611542) (lf 134151224262772) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372081034555501134042) (lf 11007000686) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 102815008776339) (lf 954862087988478004) (lf 134153572876398) (lf 102815008776339)) (node (lf 4228309039) (lf 9298239963929923944478) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 17248321586) (lf 8523604047) (lf 8523604047)) (node (lf 3211543) (lf 747675606824828942) (lf 3211543) (lf 3211543))) (node (node (lf 1333096279248805926) (lf 1080981569252753494) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 14564270217) (lf 9371900851529957670964) (lf 14564270217) (lf 14564270217)) (node (lf 1941613) (lf 17248583790) (lf 1941613) (lf 1941613)) (node (lf 3342667) (lf 1107967979624480790) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13624270987) (lf 918823943845543952) (lf 11006754866) (lf 13624270987)) (node (lf 11879702697) (lf 9298113859841822457880) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 9372026973210245202010) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 137449960439930) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 434201) (lf 1080953531370700830) (lf 1107976775717994534) (lf 434201)) (node (lf 16711622825) (lf 6862963501421172195358) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 141296774529038) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245805) (lf 1125993374727225386) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 87971467575436) (lf 1116992774085738550) (lf 9076897078030818508882) (lf 87971467575436)) (node (lf 96718788214909369626001440) (lf 8855274919476792344620) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 141298384650278) (lf 1777825) (lf 1777825)) (node (lf 3490077) (lf 909805195020877838) (lf 3490077) (lf 3490077))) (node (node (lf 6789194545579406164104) (lf 5756068777307456864272) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 9371909859828724056118) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 1107994370789785670) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359067) (lf 765702106941571098) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7527046286980976582794) (lf 819744752580083736) (lf 1126008769500627014) (lf 7527046286980976582794)) (node (lf 64325524299827) (lf 7895918118056491204636) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704738771141) (lf 88520753479702) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050111280234678) (lf 111059801817138) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118209782161559) (lf 1144006675268616232) (lf 7748542331546732412970) (lf 118209782161559)) (node (lf 138001394393243) (lf 8043591150937750011934) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694859) (lf 1157554856673509398) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186097745982) (lf 1108015260101427308) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 720663361889681550) (lf 918844288233209928) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 117111747322053) (lf 7822230230848925761582) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876165) (lf 93467145814058) (lf 1876165) (lf 1876165)) (node (lf 3457325) (lf 882790199426498582) (lf 3457325) (lf 3457325))) (node (node (lf 59926672416811) (lf 6862900443329807499280) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062963875027697860) (lf 8043735281518988918842) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449731119) (lf 141303082762348) (lf 7449731119) (lf 7449731119)) (node (lf 3342703) (lf 747682207921127450) (lf 3342703) (lf 3342703)))) (node (node (node (lf 113811198828687) (lf 783715955829489692) (lf 7748398214159633039398) (lf 113811198828687)) (node (lf 65424633258023) (lf 8043591149838238384156) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511405016791359471638) (lf 141296774774798) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69827377979483) (lf 891790800940744718) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 972878685320454280) (lf 837765199141748782) (lf 1098987168514752562) (lf 972878685320454280)) (node (lf 8389107757) (lf 8043699237328807100446) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 891797397272313882) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 882790198889627662) (lf 3318163) (lf 3318163))) (node (node (lf 99517413531813) (lf 1144026466477916236) (lf 99517413531813) (lf 99517413531813)) (node (lf 1477229061658452038) (lf 9150666020136072118318) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16712081609) (lf 141301337702450) (lf 16712081609) (lf 16712081609)) (node (lf 3375425) (lf 882796796496363542) (lf 3375425) (lf 3375425))) (node (node (lf 8707709976289488486564) (lf 8043699229632225706000) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114363102478534) (lf 8855365009061525962828) (lf 114363102478534) (lf 114363102478534)) (node (lf 16846332147) (lf 13154484360) (lf 16846332147) (lf 16846332147)) (node (lf 3506553) (lf 1107993270808395802) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 110512261243017) (lf 3506559) (lf 891806195714146346) (lf 110512261243017)) (node (lf 1450033) (lf 8043492068447412797464) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 9372081009808703979598) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 90170289356826) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114910844559497) (lf 810737553727979550) (lf 9002902911963730853926) (lf 114910844559497)) (node (lf 8120639541) (lf 8043708243428550230044) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 141304022532218) (lf 8120901719) (lf 8120901719)) (node (lf 9298289549712696230074) (lf 765703205513674790) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 120409073868939) (lf 1116991674574110772) (lf 8707773038774536716358) (lf 120409073868939)) (node (lf 8523341871) (lf 9371765736944066543656) (lf 8523341871) (lf 8523341871)) (node (lf 778329) (lf 141300801503306) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 7748380186566983991310) (lf 3473689) (lf 3473689))) (node (node (lf 92919941079177) (lf 1080983768276009050) (lf 92919941079177) (lf 92919941079177)) (node (lf 181424653697099) (lf 9372080995515052818484) (lf 181424653697099) (lf 181424653697099)) (node (lf 68726792233005) (lf 135253084520481) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457357) (lf 1107993270539960342) (lf 3457357) (lf 3457357)))) (node (node (node (lf 95117487743115) (lf 981874338628845584) (lf 108864805830726) (lf 95117487743115)) (node (lf 11879686289) (lf 9298275989428408090648) (lf 11879686289) (lf 11879686289)) (node (lf 120410953375891) (lf 9372063014101892137072) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204444672243) (lf 891803994811842598) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5704687645) (lf 1144003926154002462) (lf 9224480013630762303526) (lf 5704687645)) (node (lf 33539064487979) (lf 9371720695450234617886) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 141298251251734) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606975724) (lf 108864805634118) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1302559) (lf 900822190994817082) (lf 9224480056511715786868) (lf 1302559)) (node (lf 2105533) (lf 7600977387255553949740) (lf 2105533) (lf 2105533)) (node (lf 1925349) (lf 1157533967026012198) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 1107993270003089422) (lf 3473695) (lf 3473695))) (node (node (lf 163830319906859) (lf 5829873768000938803216) (lf 163830319906859) (lf 163830319906859)) (node (lf 1495245659191222346) (lf 9298276005921082507318) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 8855504637150434525356) (lf 111061479833674) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3318163) (lf 909817295017689114) (lf 3318163) (lf 3318163)))) (node (node (node (lf 25840603766799) (lf 927831143637172248) (lf 1098993768806121554) (lf 25840603766799)) (node (lf 134702859460773) (lf 9297870667660967264284) (lf 134702859460773) (lf 134702859460773)) (node (lf 134154714497220) (lf 13154656392) (lf 134154714497220) (lf 134154714497220)) (node (lf 13872528070710259286072) (lf 13154451566) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 118209782210711) (lf 837764099630121004) (lf 945849387618811946) (lf 118209782210711)) (node (lf 137451571470490) (lf 9371765731446508404766) (lf 137451571470490) (lf 137451571470490)) (node (lf 104576584825608357357961242) (lf 1157559254720086038) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17181958390) (lf 738672811790483470) (lf 17181958390) (lf 17181958390))) (node (node (lf 1318945) (lf 981894680869027912) (lf 1318945) (lf 1318945)) (node (lf 1026937276696404162) (lf 9297996778346138517550) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676901) (lf 1157554858015686698) (lf 15906676901) (lf 15906676901)) (node (lf 3227955) (lf 8707556839604143472662) (lf 3227955) (lf 3227955))) (node (node (lf 130304007577771) (lf 6862963493724590800912) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 8855419042361449857082) (lf 1695823) (lf 1695823)) (node (lf 62129856946257) (lf 141303619682414) (lf 62129856946257) (lf 62129856946257)) (node (lf 3457393) (lf 882798995788087322) (lf 3457393) (lf 3457393)))) (node (node (node (lf 927837191354318991) (lf 878304192388087836) (lf 891803990382493734) (lf 927837191354318991)) (node (lf 93696104730989123407855638) (lf 8043600157037493141532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 11007172748) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702428837122097210) (lf 891795198987255830) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 50031738724379) (lf 954858789453594670) (lf 1107996566926999602) (lf 50031738724379)) (node (lf 12685107357) (lf 8855364983772758523934) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 1062938033081122842) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 693632415322816526) (lf 3482023) (lf 3482023))) (node (node (lf 8412526040113757855906) (lf 981897979403911246) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512069) (lf 9372062977818008420398) (lf 13490512069) (lf 13490512069)) (node (lf 136355549839560) (lf 135247849472033) (lf 136355549839560) (lf 136355549839560)) (node (lf 3506497) (lf 747680008897871894) (lf 3506497) (lf 3506497))) (node (node (lf 8707709976289488437388) (lf 8043735258429244735504) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113813011087502) (lf 9298113888429124780108) (lf 113813011087502) (lf 113813011087502)) (node (lf 16846315731) (lf 135249326571638) (lf 16846315731) (lf 16846315731)) (node (lf 3244411) (lf 909811794506760218) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 109962438312073) (lf 734173610343907344) (lf 1098971778573565994) (lf 109962438312073)) (node (lf 7583703087) (lf 7822230218754297856024) (lf 7583703087) (lf 7583703087)) (node (lf 14027399313) (lf 9372026969911710318676) (lf 14027399313) (lf 14027399313)) (node (lf 9150688575524852891828) (lf 11006967858) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7674638256168252850312) (lf 900809546275553310) (lf 909818391576526886) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 8855419025868775440412) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 90169483993102) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084797) (lf 1062940780920668198) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8043618172539944263818) (lf 900819991971561526) (lf 1062958371093446726) (lf 8043618172539944263818)) (node (lf 516145) (lf 8855220876281263800364) (lf 516145) (lf 516145)) (node (lf 761937) (lf 17248321646) (lf 761937) (lf 761937)) (node (lf 3244315) (lf 765690005334343694) (lf 3244315) (lf 3244315))) (node (node (lf 11342766217) (lf 1117024659922944112) (lf 11342766217) (lf 11342766217)) (node (lf 129206509478091) (lf 9297996782744185028662) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057873069) (lf 141304022990970) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457359) (lf 7748542320551616135190) (lf 3457359) (lf 3457359)))) (node (node (node (lf 112711552835723) (lf 734172511369134104) (lf 134153573269620) (lf 112711552835723)) (node (lf 16174686353) (lf 6420178592157042720796) (lf 16174686353) (lf 16174686353)) (node (lf 8929188018558074372242) (lf 17247879201) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775308983) (lf 1107976776926019622) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447000599) (lf 819747502097350696) (lf 1107978974740758570) (lf 47832447000599)) (node (lf 34638576050203) (lf 8043564129339985739806) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398278219) (lf 141297310908438) (lf 51133398278219) (lf 51133398278219)) (node (lf 2089087) (lf 1062958373106712646) (lf 2089087) (lf 2089087))) (node (node (lf 34636696870927) (lf 963872585778118714) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 8855364991469339918380) (lf 1450145) (lf 1450145)) (node (lf 1990891) (lf 1157540564095877158) (lf 1990891) (lf 1990891)) (node (lf 3506473) (lf 909805197436993550) (lf 3506473) (lf 3506473))) (node (node (lf 102815948431499) (lf 7526974222785304559632) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912724082829) (lf 8043699252721969889338) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523751535) (lf 1126010968322555978) (lf 8523751535) (lf 8523751535)) (node (lf 3473761) (lf 1107975678622351386) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1216014783430656015) (lf 981874339165716504) (lf 134151425392750) (lf 1216014783430656015)) (node (lf 134152768102564) (lf 6862963500321660567580) (lf 134152768102564) (lf 134152768102564)) (node (lf 48934106587159) (lf 141303082975340) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130777) (lf 108860778856518) (lf 16712130777) (lf 16712130777))) (node (node (lf 963870386419859607) (lf 954857689941966892) (lf 9076897056040585953322) (lf 963870386419859607)) (node (lf 4094124085) (lf 7822257243650597011486) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855771) (lf 747686059164614682) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056889) (lf 882787999866339342) (lf 1056889) (lf 1056889))) (node (node (lf 270353) (lf 1144024267454660680) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 8043708253324154880046) (lf 118211393167559) (lf 118211393167559)) (node (lf 974959) (lf 1157559256062263338) (lf 974959) (lf 974959)) (node (lf 3391797) (lf 747687708163620886) (lf 3391797) (lf 3391797))) (node (node (lf 103915460059277) (lf 8043591143241168617488) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028197556239) (lf 9150666026733141884986) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161132323012656) (lf 141304022384750) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3178869) (lf 765696606430642202) (lf 3178869) (lf 3178869)))) (node (node (node (lf 10035389090458612408334) (lf 954852741669879836) (lf 1107976775717503014) (lf 10035389090458612408334)) (node (lf 135801968320663) (lf 7600896313666168111132) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 10805674034) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204713140443) (lf 84671790989338) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 87421711769747) (lf 1116988376039227438) (lf 1108019656671526962) (lf 87421711769747)) (node (lf 16980091061) (lf 8043744273325080887326) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 1098966830100152346) (lf 8389369885) (lf 8389369885)) (node (lf 3211535) (lf 90169483345934) (lf 3211535) (lf 3211535))) (node (node (lf 1368103) (lf 1144027565989544014) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 9371765743541136310324) (lf 119310502125705) (lf 119310502125705)) (node (lf 136355549610152) (lf 108864805806150) (lf 136355549610152) (lf 136355549610152)) (node (lf 3457353) (lf 8707628897198181531670) (lf 3457353) (lf 3457353))) (node (node (lf 26941189316623) (lf 9150666003643397701648) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965263) (lf 9298140910026889052236) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 765690011105705998) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375485) (lf 1125984577426145306) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 1597579) (lf 3506557) (lf 1062940782531280934) (lf 1597579)) (node (lf 61026049777679) (lf 6715317487938654404632) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965257) (lf 9372062994310682837068) (lf 7583965257) (lf 7583965257)) (node (lf 134706483601589) (lf 747680010642702358) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114908697059469) (lf 1080953531236483100) (lf 107763280494630) (lf 114908697059469)) (node (lf 135252212498582) (lf 9150422815860589019164) (lf 135252212498582) (lf 135252212498582)) (node (lf 972895731106496662) (lf 141301338177618) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140204578791643) (lf 111061681406026) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 102814874558603) (lf 900818892459933748) (lf 115461875155026) (lf 102814874558603)) (node (lf 4228341807) (lf 9298140884738121613342) (lf 4228341807) (lf 4228341807)) (node (lf 6376054863) (lf 1157562553523453978) (lf 6376054863) (lf 6376054863)) (node (lf 3457297) (lf 90169483837454) (lf 3457297) (lf 3457297))) (node (node (lf 100066833784994) (lf 1135023665269669972) (lf 100066833784994) (lf 100066833784994)) (node (lf 119310502109321) (lf 9371864822732938641460) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250187) (lf 129755526733932) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 945838390623223830) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13624254603) (lf 819744752043212816) (lf 111061680865330) (lf 13624254603)) (node (lf 7583703081) (lf 8043618169236979400728) (lf 7583703081) (lf 7583703081)) (node (lf 185823237144659) (lf 9298276023513268551766) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511255) (lf 11006967918) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 237593) (lf 963859941058854942) (lf 9224317884044176670758) (lf 237593)) (node (lf 12416622745) (lf 9372080982320913285148) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 891801246435426318) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 93467884011562) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6241361947) (lf 963870386754863158) (lf 1062960570116702282) (lf 6241361947)) (node (lf 466993) (lf 9371765739143089799212) (lf 466993) (lf 466993)) (node (lf 106390194915959185433296928) (lf 141304022728826) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391773) (lf 9076563774274997141518) (lf 3391773) (lf 3391773))) (node (node (lf 11342749833) (lf 1144050655733727352) (lf 11342749833) (lf 11342749833)) (node (lf 8634004080183119200394) (lf 9371873831031705026614) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091565) (lf 141300532625478) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342675) (lf 9076897045045469675542) (lf 3342675) (lf 3342675)))) (node (node (node (lf 774704907479523466) (lf 783715955561054232) (lf 108862657904710) (lf 774704907479523466)) (node (lf 168229171806259) (lf 7526983236581629083676) (lf 168229171806259) (lf 168229171806259)) (node (lf 119311307530437) (lf 10805674120) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050661371822262) (lf 1125993374458789930) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 118207768879251) (lf 963862690173468712) (lf 1126007670391652394) (lf 118207768879251)) (node (lf 94905178124558541550665770) (lf 6862999530218191224862) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909905947) (lf 909815645481811990) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711704186634747998) (lf 111060070547530) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 86441664369572614550798350) (lf 1135009371618508858) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630403) (lf 9372026947921477763116) (lf 1630403) (lf 1630403)) (node (lf 1089999767986520226) (lf 1157559255793827878) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3309867) (lf 6125012669280108625942) (lf 3309867) (lf 3309867))) (node (node (lf 8633913990596238000266) (lf 8855139796094808195088) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 8855364999165921312826) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856700463) (lf 1108000967859552338) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342701) (lf 7305658335394219212826) (lf 3342701) (lf 3342701)))) (node (node (node (lf 113810124972175) (lf 878288799225069596) (lf 882798996593393702) (lf 113810124972175)) (node (lf 65424767508519) (lf 8043564128240474112028) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232641372183) (lf 135250735857782) (lf 52232641372183) (lf 52232641372183)) (node (lf 16711884985) (lf 90169484083214) (lf 16711884985) (lf 16711884985))) (node (node (lf 828750302635278472) (lf 1144008874291871788) (lf 909835981346619442) (lf 828750302635278472)) (node (lf 4094074909) (lf 9297996769550045495326) (lf 4094074909) (lf 4094074909)) (node (lf 137453651968154) (lf 141297579343898) (lf 137453651968154) (lf 137453651968154)) (node (lf 2105585) (lf 738675010813771790) (lf 2105585) (lf 2105585))) (node (node (lf 1351843) (lf 1080976071694614604) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 9150539919346505515054) (lf 1646665) (lf 1646665)) (node (lf 581671) (lf 141300532297778) (lf 581671) (lf 581671)) (node (lf 3506491) (lf 1098968479099158550) (lf 3506491) (lf 3506491))) (node (node (lf 130303739076749) (lf 8043618164838932889616) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 9372080998813587701818) (lf 114912858300559) (lf 114912858300559)) (node (lf 16174948529) (lf 1157562559697469558) (lf 16174948529) (lf 16174948529)) (node (lf 3424633) (lf 1098962979258777626) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 92919001391241) (lf 3408255) (lf 1125991177314582566) (lf 92919001391241)) (node (lf 96768768688270) (lf 6420178589958019465240) (lf 96768768688270) (lf 96768768688270)) (node (lf 14027448521) (lf 9150666037728258162766) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 909809597228335126) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 97316510998665) (lf 756694358199435294) (lf 7453376409769309945894) (lf 97316510998665)) (node (lf 8120639543) (lf 8043699236229295472668) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 141303619879028) (lf 1777753) (lf 1777753)) (node (lf 9372081034555501134010) (lf 134151425589364) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 120407194820755) (lf 963869287243235380) (lf 135253084520558) (lf 120407194820755)) (node (lf 4228309023) (lf 9372026940224896368670) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 13154680993) (lf 6375989279) (lf 6375989279)) (node (lf 3375385) (lf 882796795959492622) (lf 3375385) (lf 3375385))) (node (node (lf 162731479400489) (lf 1117010366271782998) (lf 162731479400489) (lf 162731479400489)) (node (lf 7969930299079227113608) (lf 9298122882434240004148) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930637) (lf 134153572876321) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375437) (lf 945863683954327574) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11476885643) (lf 927831143100301328) (lf 134151425392690) (lf 11476885643)) (node (lf 11879702673) (lf 9298122867041077215256) (lf 11879702673) (lf 11879702673)) (node (lf 118211795902611) (lf 9298276025712291807322) (lf 118211795902611) (lf 118211795902611)) (node (lf 8523800663) (lf 765703205245239334) (lf 8523800663) (lf 8523800663))) (node (node (lf 5704687641) (lf 1080971123556745246) (lf 1125991174495911974) (lf 5704687641)) (node (lf 16711622809) (lf 7527046288075924013086) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 1157562552718147598) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245757) (lf 129751768203314) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103364831715482) (lf 1135007172595253302) (lf 9224480037820018114642) (lf 103364831715482)) (node (lf 1548473) (lf 9150422824656682041388) (lf 1548473) (lf 1548473)) (node (lf 2105553) (lf 107763280912422) (lf 2105553) (lf 2105553)) (node (lf 3359007) (lf 78072707956750) (lf 3359007) (lf 3359007))) (node (node (lf 1400875) (lf 6862873421732043227152) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 9298140897932261146678) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127393965) (lf 1157560357452955718) (lf 139104127393965) (lf 139104127393965)) (node (lf 3391835) (lf 90170288652314) (lf 3391835) (lf 3391835)))) (node (node (node (lf 918828892453707914) (lf 837759151089598488) (lf 945866983428735050) (lf 918828892453707914)) (node (lf 7852171315) (lf 8043492070646436053020) (lf 7852171315) (lf 7852171315)) (node (lf 1098997070630109380) (lf 141297311612950) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2039929) (lf 9127706674) (lf 2039929) (lf 2039929))) (node (node (lf 100615985488019) (lf 783720904101576748) (lf 909820590599782442) (lf 100615985488019)) (node (lf 138001260044443) (lf 8043600158137004769310) (lf 138001260044443) (lf 138001260044443)) (node (lf 50033349713947) (lf 88520753266710) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711701987074490430) (lf 1126029658610942060) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 87971601793174) (lf 927851485340483656) (lf 87971601793174) (lf 87971601793174)) (node (lf 8412670172896167502018) (lf 7600896323561772761134) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876133) (lf 141298653085738) (lf 1876133) (lf 1876133)) (node (lf 3506477) (lf 7305604289999667413014) (lf 3506477) (lf 3506477))) (node (node (lf 11068532865974057410602) (lf 8043492064049366286352) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 936861435992506508) (lf 9298113878533520130106) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438094895) (lf 1157559260491448428) (lf 69826438094895) (lf 69826438094895)) (node (lf 3375473) (lf 9076545766473557393434) (lf 3375473) (lf 3375473)))) (node (node (node (lf 783713206245908618) (lf 810737553593761820) (lf 765703203500408870) (lf 783713206245908618)) (node (lf 65424633258007) (lf 9371756723147742019612) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215052822) (lf 88520753512470) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979451) (lf 1062927586781134862) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1269787) (lf 900815593925050414) (lf 1107994367903711282) (lf 1269787)) (node (lf 8389107741) (lf 8855355976573503766558) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 909815645750247450) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 7305604285601620901902) (lf 3350935) (lf 3350935))) (node (node (lf 125905692598437) (lf 1144026468625399884) (lf 125905692598437) (lf 125905692598437)) (node (lf 180325813190729) (lf 9298239972726016966702) (lf 180325813190729) (lf 180325813190729)) (node (lf 16712081577) (lf 141303082745906) (lf 16712081577) (lf 16712081577)) (node (lf 3408193) (lf 7305658333195195957270) (lf 3408193) (lf 3408193))) (node (node (lf 8707655931444491223180) (lf 9371864802941729341456) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936862535504150670) (lf 9150512914241415659596) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16443662547) (lf 108861047504966) (lf 16443662547) (lf 16443662547)) (node (lf 3539321) (lf 1126007669317910554) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 92369178460297) (lf 3539327) (lf 909820594223661098) (lf 92369178460297)) (node (lf 3288719405) (lf 9297870665461944008728) (lf 3288719405) (lf 3288719405)) (node (lf 16174948557) (lf 9150566961834990714964) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618513108) (lf 107762475401242) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6493974569610265067656) (lf 819744752982736926) (lf 9076689888258703278118) (lf 6493974569610265067656)) (node (lf 3825541145) (lf 8043735265026314502172) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 725162012908371982) (lf 5973401625) (lf 5973401625)) (node (lf 9372076526007534436538) (lf 91268860756006) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 6862900449933387776138) (lf 1135006073083625524) (lf 909835983762571334) (lf 6862900449933387776138)) (node (lf 8523341855) (lf 8043618178033072422952) (lf 8523341855) (lf 8523341855)) (node (lf 778321) (lf 141301338374226) (lf 778321) (lf 778321)) (node (lf 3490073) (lf 747675610851360782) (lf 3490073) (lf 3490073))) (node (node (lf 11342766245) (lf 1117012565295038554) (lf 11342766245) (lf 11342766245)) (node (lf 181425459003467) (lf 8043618185729653817398) (lf 181425459003467) (lf 181425459003467)) (node (lf 1639378441600868428) (lf 135253084872822) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3490125) (lf 891795196973989910) (lf 3490125) (lf 3490125)))) (node (node (node (lf 112709673787531) (lf 981891930814890000) (lf 111063829086282) (lf 112709673787531)) (node (lf 16174686381) (lf 9372080980121890029592) (lf 16174686381) (lf 16174686381)) (node (lf 133605361344659) (lf 9372081028500401651824) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775538391) (lf 1062940780652232742) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1237015) (lf 774711505823563816) (lf 107763548438570) (lf 1237015)) (node (lf 67624059232283) (lf 6715398556030482104350) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711884953) (lf 1157516373765963798) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606975676) (lf 129755526561900) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 17044242358287) (lf 918836589504331834) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 8043699245025388494892) (lf 1515697) (lf 1515697)) (node (lf 1990885) (lf 909818394999078950) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 891790798927478798) (lf 3490079) (lf 3490079))) (node (node (lf 163831125213227) (lf 6346382602065745772560) (lf 163831125213227) (lf 163831125213227)) (node (lf 12249124504285802504266) (lf 9372062982216054931510) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9298240007368015970476) (lf 141300801060938) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3375457) (lf 945846092036718618) (lf 3375457) (lf 3375457)))) (node (node (node (lf 43432789811215) (lf 954852741401444376) (lf 1108000968060878930) (lf 43432789811215)) (node (lf 103366442524836) (lf 9371657643955939688476) (lf 103366442524836) (lf 103366442524836)) (node (lf 134154915848388) (lf 17248583816) (lf 134154915848388) (lf 134154915848388)) (node (lf 13872528070710125068344) (lf 135253084668022) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 819742003801809042) (lf 900814494413422636) (lf 9224317886243199926314) (lf 819742003801809042)) (node (lf 1126003273486385306) (lf 7379535385880762466334) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 104576584825608357357895706) (lf 1157560354231730198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 6124994650483552600078) (lf 2105473) (lf 2105473))) (node (node (lf 270367) (lf 1080973872671359048) (lf 270367) (lf 270367)) (node (lf 1026937276964839618) (lf 9371783754641110941742) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443547845) (lf 93469293789226) (lf 16443547845) (lf 16443547845)) (node (lf 3277107) (lf 693636813369327638) (lf 3277107) (lf 3277107))) (node (node (lf 103915460059301) (lf 8043555114444149587984) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523139655) (lf 9150566947541339553850) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946225) (lf 135250735710318) (lf 62129856946225) (lf 62129856946225)) (node (lf 3482023) (lf 7305676349792728727578) (lf 3482023) (lf 3482023)))) (node (node (node (lf 927837191354310794) (lf 900809546141335580) (lf 945847186716246054) (lf 927837191354310794)) (node (lf 93696104730989123407757334) (lf 9371765730346996776988) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 17248321676) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702429936633724986) (lf 1107967981101432854) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 50031738740763) (lf 963865988708352046) (lf 1108000964973576242) (lf 50031738740763)) (node (lf 16980091067) (lf 9298086841542593069086) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 1157554856941944858) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 9224065669270903930894) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284316102818) (lf 1080977171206242382) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 110514274869385) (lf 9372080992216517935150) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355549839528) (lf 135250735710258) (lf 136355549839528) (lf 136355549839528)) (node (lf 3522881) (lf 9076545764274534137878) (lf 3522881) (lf 3522881))) (node (node (lf 1433647) (lf 8855419019271705673744) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 9150548943038434689100) (lf 1712209) (lf 1712209)) (node (lf 1126035163149394130) (lf 675618018558132238) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3277179) (lf 9224281848650087874586) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 900812294652559497) (lf 756694357259911184) (lf 1107978977828323370) (lf 900812294652559497)) (node (lf 3288703017) (lf 7896017195049270280216) (lf 3288703017) (lf 3288703017)) (node (lf 16174948497) (lf 9298276022413756923988) (lf 16174948497) (lf 16174948497)) (node (lf 9298262528114529304756) (lf 13154680968) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7674638256168252833928) (lf 918823944785068062) (lf 9076707902657212792870) (lf 7674638256168252833928)) (node (lf 12416639145) (lf 9150566931048665137180) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 747686058359308302) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366109) (lf 91268861247526) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 918834390481076278) (lf 1098987168515080262) (lf 8043618171440365453450)) (node (lf 516129) (lf 9297942734051098345516) (lf 516129) (lf 516129)) (node (lf 1056857) (lf 134151425761396) (lf 1056857) (lf 1056857)) (node (lf 3277083) (lf 882798994982780942) (lf 3277083) (lf 3277083))) (node (node (lf 97318121808009) (lf 1135039058432458864) (lf 97318121808009) (lf 97318121808009)) (node (lf 129207314784459) (lf 9371783759039157452854) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104127639757) (lf 909835987185123398) (lf 139104127639757) (lf 139104127639757)) (node (lf 3162451) (lf 9224281846451064619030) (lf 3162451) (lf 3162451)))) (node (node (node (lf 95118293082253) (lf 734173610880778264) (lf 135253084897398) (lf 95118293082253)) (node (lf 8855234388183685070992) (lf 6641539521041959993372) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8929206032956583854226) (lf 134151224172660) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204310421719) (lf 1125991175435534374) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47832447049751) (lf 837761900606865448) (lf 945863685296504874) (lf 47832447049751)) (node (lf 32439015923739) (lf 8855220868584682405918) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626206978131) (lf 107762945277974) (lf 67626206978131) (lf 67626206978131)) (node (lf 69827243729007) (lf 108861047291974) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 52228882915343) (lf 981886984287633466) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 9371873825534146887724) (lf 2105521) (lf 2105521)) (node (lf 1925315) (lf 1157554857747251238) (lf 1925315) (lf 1925315)) (node (lf 3522857) (lf 9224281842053018107918) (lf 3522857) (lf 3522857))) (node (node (lf 102816082649227) (lf 7600761199080276983824) (lf 102816082649227) (lf 102816082649227)) (node (lf 130305886871749) (lf 8855355991966666555450) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211023) (lf 1157554860700041298) (lf 7584211023) (lf 7584211023)) (node (lf 3490145) (lf 1125990077131866138) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1216014783430770703) (lf 1116982327987077144) (lf 135250937036910) (lf 1216014783430770703)) (node (lf 134153036538020) (lf 8043555121041219354652) (lf 134153036538020) (lf 134153036538020)) (node (lf 48934106488855) (lf 10805641326) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130745) (lf 1107994369112064070) (lf 16712130745) (lf 16712130745))) (node (node (lf 963870386419851410) (lf 963864889196724268) (lf 108864805060658) (lf 963870386419851410)) (node (lf 4094124077) (lf 7896044219945569435678) (lf 4094124077) (lf 4094124077)) (node (lf 138003407790235) (lf 1157516374034399258) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056881) (lf 7305586271203111387150) (lf 1056881) (lf 1056881))) (node (node (lf 1319071) (lf 927853684363739212) (lf 1319071) (lf 1319071)) (node (lf 963883583378350274) (lf 8855364992568851546158) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 909383) (lf 1157560355573907498) (lf 909383) (lf 909383)) (node (lf 3359031) (lf 90170020216854) (lf 3359031) (lf 3359031))) (node (node (lf 130303739125901) (lf 9371765723749927010320) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197523471) (lf 9298239979323086733370) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577380161132188794928) (lf 1108019659557224564) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3309941) (lf 9224137733462011756570) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10035389090458612408334) (lf 954870333855924252) (lf 1125991174495420454) (lf 10035389090458612408334)) (node (lf 101167352037526) (lf 7822257242551085383708) (lf 101167352037526) (lf 101167352037526)) (node (lf 118211661586583) (lf 13154656396) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204713140411) (lf 1125984578634203162) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 102815008792731) (lf 1135002774548742190) (lf 1126035154961088562) (lf 102815008792731)) (node (lf 12684992669) (lf 8855401012569777553438) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 1157559254988521498) (lf 6376087639) (lf 6376087639)) (node (lf 3293455) (lf 107763146539022) (lf 3293455) (lf 3293455))) (node (node (lf 30239724216359) (lf 963886879429279828) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512009) (lf 7822257255745224917044) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664285675688) (lf 111063829061706) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3490121) (lf 765694407407386646) (lf 3490121) (lf 3490121))) (node (node (lf 61026184060967) (lf 9372026932528314974224) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436465169) (lf 9371927886321861476428) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 107761670094862) (lf 66528305913909) (lf 66528305913909)) (node (lf 3391869) (lf 765703207124287526) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 1335443) (lf 3539325) (lf 91270471860262) (lf 1335443)) (node (lf 96218744414351) (lf 6862891440528599253016) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436416017) (lf 9372081008709192351820) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028069) (lf 82472499298326) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 97316511015049) (lf 1116982328255512604) (lf 1098986072358944806) (lf 97316511015049)) (node (lf 1515577) (lf 9297996768450533867548) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068054) (lf 141303083008108) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204578660539) (lf 115459727917138) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120407060603019) (lf 918833290969448500) (lf 1108000970208362578) (lf 120407060603019)) (node (lf 4228341791) (lf 9371927861033094037534) (lf 4228341791) (lf 4228341791)) (node (lf 8523604055) (lf 93469495533610) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 1098968478562287630) (lf 3490065) (lf 3490065))) (node (node (lf 100067236438178) (lf 1144030864524427348) (lf 100067236438178) (lf 100067236438178)) (node (lf 13490495625) (lf 9150539922645040398388) (lf 13490495625) (lf 13490495625)) (node (lf 16846250155) (lf 141303083466860) (lf 16846250155) (lf 16846250155)) (node (lf 3260747) (lf 1062931982679687190) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10403045515) (lf 837759150552727568) (lf 115459727441970) (lf 10403045515)) (node (lf 7583703057) (lf 9150503878454858579992) (lf 7583703057) (lf 7583703057)) (node (lf 185823505580115) (lf 9372081014206750490710) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511223) (lf 134151425556596) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3557007385) (lf 981874339568369694) (lf 1062940778907402278) (lf 3557007385)) (node (lf 16711622837) (lf 6862945487022662680606) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 1157540562485264398) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 1062942979943923754) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478164998020239958042) (lf 981884785264377910) (lf 1107996566927294538) (lf 10478164998020239958042)) (node (lf 1056825) (lf 7527109346167288709164) (lf 1056825) (lf 1056825)) (node (lf 1777873) (lf 765703206922960934) (lf 1777873) (lf 1777873)) (node (lf 3440925) (lf 9224137726864941989902) (lf 3440925) (lf 3440925))) (node (node (lf 11879653513) (lf 1144052854756982908) (lf 11879653513) (lf 11879653513)) (node (lf 8634058123378647646346) (lf 9371900852629469298742) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507057627309) (lf 1098987171535028294) (lf 132507057627309) (lf 132507057627309)) (node (lf 3359063) (lf 9224480004834669281302) (lf 3359063) (lf 3359063)))) (node (node (node (lf 918820095555379338) (lf 878297595049787416) (lf 1098987171736354886) (lf 918820095555379338)) (node (lf 1482805) (lf 7600770212876601507868) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 17248125064) (lf 134704738771155) (lf 134704738771155)) (node (lf 1117028513516011702) (lf 13154451506) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 100615985504407) (lf 981877088682983464) (lf 891806192090267690) (lf 100615985504407)) (node (lf 94905178124558541550665754) (lf 7822230222052832739358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909840411) (lf 1157540563022135318) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711704186634747966) (lf 1062964970176479314) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572614550765582) (lf 1144016570873266234) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1663171) (lf 9298276000423524368428) (lf 1663171) (lf 1663171)) (node (lf 1941733) (lf 1157560355305472038) (lf 1941733) (lf 1941733)) (node (lf 3326251) (lf 6272586621870053474326) (lf 3326251) (lf 3326251))) (node (node (lf 8633913991695749628042) (lf 9297861653864642740240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306155323533) (lf 9298086856935755857978) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 1157560358258262098) (lf 8523735119) (lf 8523735119)) (node (lf 3285391) (lf 7453232287984164061210) (lf 3285391) (lf 3285391)))) (node (node (node (lf 113811198713999) (lf 756694358065217564) (lf 7305676356389798494246) (lf 113811198713999)) (node (lf 34638307680295) (lf 6862999529118679597084) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426780905495) (lf 137449759113338) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812229816) (lf 747675612864626702) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320454294) (lf 810743601377476654) (lf 945864778902454322) (lf 972878685320454294)) (node (lf 8389107765) (lf 9371783745845017919518) (lf 8389107765) (lf 8389107765)) (node (lf 1126020317460381850) (lf 107762945310746) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3187075) (lf 6125012664882062114830) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 1117004868713644108) (lf 1368227) (lf 1368227)) (node (lf 1477229061658452038) (lf 9298113871936450363438) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16711983305) (lf 111061479538738) (lf 16711983305) (lf 16711983305)) (node (lf 3522875) (lf 1107975678353915926) (lf 3522875) (lf 3522875))) (node (node (lf 130304812884109) (lf 9297996761853464100880) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858267791) (lf 9371864833728054919240) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011597390000) (lf 11007000712) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3449251) (lf 1107970178647736346) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 110511187435657) (lf 3441023) (lf 93469494624298) (lf 110511187435657)) (node (lf 96768768655502) (lf 6641539518842936737816) (lf 96768768655502) (lf 96768768655502)) (node (lf 16174948559) (lf 9298239990318203011150) (lf 16174948559) (lf 16174948559)) (node (lf 139104664461525) (lf 82472499789846) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 114908697043081) (lf 774708756708950046) (lf 7748524314949199642662) (lf 114908697043081)) (node (lf 3825639465) (lf 9298077833243826683932) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 141303754096758) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501002938) (lf 135250937217142) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 120409073901723) (lf 981883685752750132) (lf 137452107808878) (lf 120409073901723)) (node (lf 8523341879) (lf 9298275992726942973982) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 17248583844) (lf 8523603999) (lf 8523603999)) (node (lf 3408153) (lf 7305658328797149446158) (lf 3408153) (lf 3408153))) (node (node (lf 97318121824421) (lf 1135024764781297750) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 9150566944242804670516) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 134153573245044) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391821) (lf 107762206752790) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13624369291) (lf 954852740864573456) (lf 135250937036850) (lf 13624369291)) (node (lf 16174686383) (lf 9150666008041444212760) (lf 16174686383) (lf 16174686383)) (node (lf 120410819158163) (lf 9372081016405773746266) (lf 120410819158163) (lf 120410819158163)) (node (lf 8523800631) (lf 91268592320550) (lf 8523800631) (lf 8523800631))) (node (node (lf 434205) (lf 1116982328389730334) (lf 9076897053841562697766) (lf 434205)) (node (lf 9150418326558640242840) (lf 8043555122140730982430) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368537) (lf 1157509776696098838) (lf 14564368537) (lf 14564368537)) (node (lf 139105067180221) (lf 135249326424114) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 846764701413228684) (lf 1144014371850010678) (lf 1126034055449444462) (lf 846764701413228684)) (node (lf 1548465) (lf 9297996777246626889772) (lf 1548465) (lf 1548465)) (node (lf 1712289) (lf 141300398866470) (lf 1712289) (lf 1712289)) (node (lf 3408159) (lf 1098956382189010958) (lf 3408159) (lf 3408159))) (node (node (lf 32438747504683) (lf 7600743184681767469072) (lf 32438747504683) (lf 32438747504683)) (node (lf 59929625469003) (lf 9150666024534118629430) (lf 59929625469003) (lf 59929625469003)) (node (lf 9298240007368016167116) (lf 945866983227408458) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3440987) (lf 107763146637338) (lf 3440987) (lf 3440987)))) (node (node (node (lf 918828892453732493) (lf 878304192119652376) (lf 1126010968523882570) (lf 918828892453732493)) (node (lf 11363716799950966136882) (lf 8855148809891132719132) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 118761551708356) (lf 88521021915162) (lf 118761551708356) (lf 118761551708356)) (node (lf 13872528070710259515480) (lf 135249057988658) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 118208171532435) (lf 810742501865848876) (lf 9076707904856236048426) (lf 118208171532435)) (node (lf 103366643761306) (lf 8855256897381701435422) (lf 103366643761306) (lf 103366643761306)) (node (lf 67626072694811) (lf 141297311399958) (lf 67626072694811) (lf 67626072694811)) (node (lf 140754603163894) (lf 135249326424174) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 87971601793166) (lf 954873083104755784) (lf 87971601793166) (lf 87971601793166)) (node (lf 954875284611965122) (lf 8043618181331607306286) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16443613413) (lf 107763549347882) (lf 16443613413) (lf 16443613413)) (node (lf 3522861) (lf 7453178242589612261398) (lf 3522861) (lf 3522861))) (node (node (lf 1351139265865973805) (lf 9297870661063897497616) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 1062963875027697804) (lf 9371900854828492554298) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13503584177088541343790) (lf 1157560360003092588) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3408241) (lf 9224119719063502241818) (lf 3408241) (lf 3408241)))) (node (node (node (lf 927828394321764490) (lf 819744752848519196) (lf 9076563787469136674854) (lf 927828394321764490)) (node (lf 65425170161703) (lf 6863008536317934354460) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748167) (lf 141297311645718) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727731871803) (lf 78074721714190) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 32437673631771) (lf 918829992434565166) (lf 1126008766681628722) (lf 32437673631771)) (node (lf 12685107381) (lf 9150503881753393463326) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 945844442769276954) (lf 6241869853) (lf 6241869853)) (node (lf 3416479) (lf 7453178238191565750286) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 954876381639639118) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 9372026949020989390894) (lf 114912455614661) (lf 114912455614661)) (node (lf 16174882985) (lf 17247879218) (lf 16174882985) (lf 16174882985)) (node (lf 3440961) (lf 7453232285785140805654) (lf 3440961) (lf 3440961))) (node (node (lf 8707709976289488486540) (lf 8043708236831480463376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114363102478478) (lf 9298086866831360507980) (lf 114363102478478) (lf 114363102478478)) (node (lf 16846348531) (lf 129751768432748) (lf 16846348531) (lf 16846348531)) (node (lf 3187075) (lf 891797395997245466) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 109961364504713) (lf 734170311808974864) (lf 945849391242690602) (lf 109961364504713)) (node (lf 3288719401) (lf 7600842268271616311320) (lf 3288719401) (lf 3288719401)) (node (lf 14027432081) (lf 9298140914424935563348) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513076) (lf 91270472073254) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7674566190327676371080) (lf 837759151492251678) (lf 9224263840848648126502) (lf 7674566190327676371080)) (node (lf 8120639529) (lf 9298113862040845713436) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 1157507577135939598) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 107763280740390) (lf 2072701) (lf 2072701))) (node (node (lf 8043492070650799079562) (lf 1144013272338382900) (lf 9076707920249398837318) (lf 8043492070650799079562)) (node (lf 516157) (lf 9372080988917983051816) (lf 516157) (lf 516157)) (node (lf 778273) (lf 141303083204716) (lf 778273) (lf 778273)) (node (lf 3522841) (lf 9076545759876487626766) (lf 3522841) (lf 3522841))) (node (node (lf 11879653543) (lf 1135026963804553306) (lf 11879653543) (lf 11879653543)) (node (lf 181425459019851) (lf 8855274924974350483510) (lf 181425459019851) (lf 181425459019851)) (node (lf 1639378441399271468) (lf 141303754555510) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3539277) (lf 9076689879462610255894) (lf 3539277) (lf 3539277)))) (node (node (node (lf 95118293049483) (lf 1080953530431176720) (lf 115461875597394) (lf 95118293049483)) (node (lf 11879653521) (lf 6198817663272125448220) (lf 11879653521) (lf 11879653521)) (node (lf 8929206034056162730178) (lf 9372081032898448162936) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204444672215) (lf 91268592812070) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30238650343447) (lf 783718705078321192) (lf 891806189405749290) (lf 30238650343447)) (node (lf 34638576115755) (lf 6862972508620426952734) (lf 34638576115755) (lf 34638576115755)) (node (lf 9150562459341049888920) (lf 765700457405693974) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153060609606910140) (lf 135253084700790) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 34636696870935) (lf 927843788759089210) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 9150503889449974857772) (lf 1515681) (lf 1515681)) (node (lf 1876163) (lf 1157536166049300518) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 9076689875064563744782) (lf 3522847) (lf 3522847))) (node (node (lf 163831125229611) (lf 6715317483540607893520) (lf 163831125229611) (lf 163831125229611)) (node (lf 1495254456089575501) (lf 9372080996614564446262) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 9298226494919463764140) (lf 1098989370558283850) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3408225) (lf 90170289143834) (lf 3408225) (lf 3408225)))) (node (node (node (lf 43433863553039) (lf 954870333587488792) (lf 1126015366570393682) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 6862945485923151052828) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1761367) (lf 115459526557778) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 137452107923578) (lf 16712130805) (lf 16712130805))) (node (node (lf 963857191877664914) (lf 918828892922937388) (lf 1107978974741250090) (lf 963857191877664914)) (node (lf 137451504222362) (lf 7527109338470707314718) (lf 137451504222362) (lf 137451504222362)) (node (lf 138003407855819) (lf 1125988427595989014) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056895) (lf 6272568603073497448462) (lf 1056895) (lf 1056895))) (node (node (lf 270365) (lf 1117002669690388552) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 8855355985369596788782) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 141298653577258) (lf 16443547813) (lf 16443547813)) (node (lf 3309875) (lf 9076491721079005593622) (lf 3309875) (lf 3309875))) (node (node (lf 95119232770189) (lf 9297933711458680799248) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556295) (lf 9298140900131284402234) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242032) (lf 141303753916526) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3506545) (lf 7453250302382673575962) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1187857) (lf 918823944650850332) (lf 91266847490086) (lf 1187857)) (node (lf 101717107859607) (lf 7379535384781250838556) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 93469294034986) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204713140467) (lf 90170289389594) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1270064576834273307) (lf 981880387217866798) (lf 135247849963570) (lf 1270064576834273307)) (node (lf 12685058221) (lf 9371873817837565493278) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 88521021702170) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 747687707626749966) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682362613922) (lf 1117005968225271886) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14027399367) (lf 7822239241346715402292) (lf 14027399367) (lf 14027399367)) (node (lf 131956697792680) (lf 141303753916466) (lf 131956697792680) (lf 131956697792680)) (node (lf 3547567) (lf 882798995519651862) (lf 3547567) (lf 3547567))) (node (node (lf 26941189349415) (lf 9298140877041540218896) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465229) (lf 9371909871923351961676) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 90169484050446) (lf 2007157) (lf 2007157)) (node (lf 3309947) (lf 9224317877447106904090) (lf 3309947) (lf 3309947))))) (node (node (node (node (lf 9597722763) (lf 774708755769425936) (lf 1125993376337838122) (lf 9597722763)) (node (lf 3288702993) (lf 7896026202248525037592) (lf 3288702993) (lf 3288702993)) (node (lf 8855378520966094717072) (lf 9372081013107238862932) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9298276040562678857908) (lf 108862658117702) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10403111059) (lf 918841536971112478) (lf 9224281855247157641254) (lf 10403111059)) (node (lf 12416639129) (lf 9298140883638609985564) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 1157516373229092878) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366077) (lf 1098969577939697702) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618172539877081226) (lf 927841589735833654) (lf 1107994367904038982) (lf 8043618172539877081226)) (node (lf 499769) (lf 9371729710346070769708) (lf 499769) (lf 499769)) (node (lf 729121) (lf 141303620075636) (lf 729121) (lf 729121)) (node (lf 3293467) (lf 7453250295785603809294) (lf 3293467) (lf 3293467))) (node (node (lf 11879653541) (lf 1144046257687216240) (lf 11879653541) (lf 11879653541)) (node (lf 129207314800843) (lf 9371846809433940754486) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104127639725) (lf 945864784204152902) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227987) (lf 9076743922658138800150) (lf 3227987) (lf 3227987)))) (node (node (node (lf 112710479126669) (lf 756694357796782104) (lf 137452108152954) (lf 112710479126669)) (node (lf 32439284441139) (lf 6715326497336932417564) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 141303753916449) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 135805995245751) (lf 107763549143082) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1252047979033116695) (lf 900812295390167080) (lf 107763548930090) (lf 1252047979033116695)) (node (lf 67623924949035) (lf 9297942726354516951070) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398278171) (lf 107762206908438) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243728991) (lf 1098987170125742150) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 52231030431771) (lf 981891933633462330) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105505) (lf 8855419034664868462636) (lf 2105505) (lf 2105505)) (node (lf 1925283) (lf 91270270533670) (lf 1925283) (lf 1925283)) (node (lf 3195179) (lf 9224317870850037137422) (lf 3195179) (lf 3195179))) (node (node (lf 6862972516324592599178) (lf 7822122127965194256400) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 9298077849736501100602) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 115459526344786) (lf 7584210991) (lf 7584210991)) (node (lf 3514795) (lf 6272640667264605274138) (lf 3514795) (lf 3514795)))) (node (node (node (lf 96216999387275) (lf 1134996726496591896) (lf 1126034058268065908) (lf 96216999387275)) (node (lf 1098981675520925860) (lf 9297933718055750565916) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426781003847) (lf 17248092270) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114393) (lf 135249057988718) (lf 16712114393) (lf 16712114393))) (node (node (lf 5972893719) (lf 981879287706239020) (lf 13154238514) (lf 5972893719)) (node (lf 4094124061) (lf 8043618172535514284062) (lf 4094124061) (lf 4094124061)) (node (lf 137453652033738) (lf 765700457674129434) (lf 137453652033738) (lf 137453652033738)) (node (lf 2105599) (lf 7453160223793056235534) (lf 2105599) (lf 2105599))) (node (node (lf 1319069) (lf 954875282128011340) (lf 1319069) (lf 1319069)) (node (lf 113263121064130) (lf 9150512897748741242926) (lf 113263121064130) (lf 113263121064130)) (node (lf 909351) (lf 1157562554597195818) (lf 909351) (lf 909351)) (node (lf 3522871) (lf 107763146604566) (lf 3522871) (lf 3522871))) (node (node (lf 97318390243469) (lf 7527109330774125920272) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 9372026955618059157562) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177937) (lf 1157560360539963508) (lf 16175177937) (lf 16175177937)) (node (lf 3252619) (lf 107762474696730) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1225023082331373585) (lf 963859940924637212) (lf 891820489499525158) (lf 1225023082331373585)) (node (lf 135252279746726) (lf 7896044218846057807900) (lf 135252279746726) (lf 135252279746726)) (node (lf 135804116164759) (lf 17248583820) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067163867) (lf 11007000626) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 120407194837147) (lf 1144009973803499566) (lf 945864786552963142) (lf 120407194837147)) (node (lf 16980091053) (lf 9298122870339612098590) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 1107974029354909722) (lf 6376087631) (lf 6376087631)) (node (lf 3375377) (lf 891802895702867982) (lf 3375377) (lf 3375377))) (node (node (lf 3691372583) (lf 981901277938794580) (lf 3691372583) (lf 3691372583)) (node (lf 14027399365) (lf 8043618184630142189620) (lf 14027399365) (lf 14027399365)) (node (lf 16846266603) (lf 115461874925601) (lf 16846266603) (lf 16846266603)) (node (lf 3539273) (lf 9076563778673043652630) (lf 3539273) (lf 3539273))) (node (node (lf 25841409253391) (lf 9298275985030361579536) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448841) (lf 9150666036628746534988) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 78074453278734) (lf 68727329169461) (lf 68727329169461)) (node (lf 3416479) (lf 91270471368742) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p38300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c4c2b2818aa4530a5c14c8b130026288a913c74b18b60df41c386df0dca2ec49128ba50fa21bc43f286e3176a1b5429486550bee11525d2c74b0dbe1b945d886d50a5a177420083fb08122e8c5d289dd07a202041f85225844a089c589801113b9488e3a586df0dca2ec43708bb706962e8c2c6838718b54886076874b0dbe1b8c5da86e517621b845db86d50a5a14a419f833308aa04b42fb8a750caa486c3f2858f0b1a1bc45928ba30e060f4402089dd241b089c3e7c40900fd1d2e2a3874b0dbe1b8c5da86e50dc214a42d7920d0f9e126424e8ba7173e0d2c227521f844e10242ee521d85ce1aa23e7d20d0dca1b843a585af0b621b7c19f8333243a1f3c53a804302611f3e2c586df0dc62ed43728bb10dc22edc36a8529067e0ce427d82ed0d52486c3fe8325052e0a643778b1314461f3c07585dd002610145cf521d8dbe1b8c5da86e1176e14a42fb85f908a22e9a90dc2ed09f6195435492198fc6485e3ff87fca42314b419f833d00820272906d20d241f1b8c3728574a41b1b94370874b0b621b7c3718bb5176e24bc4988339066648342a285f3232a2dec2fd920f1bc24842907c74b0dca1b842d881dd191948362f68544a397010c902474b86661d2c19c85330dc614ec370920d04aa185a3a5c6df0dc62ed43708bb7242e1d2c2fb85f9241e2e9c2c085330dca1b8c370852d0aea15cc0b591cb0b711d2e90c858b0dbe1b945d886e1176e1b540f28b2504420bac0e787490e961bbc37987cf10061aa428d85dca433485c2c0853b0a66162c36f86e30dca2ec43708bb70daa14b419f8333026229d427d82ed0d521ff437787cf191a185490991cb0b722e8c0b58401162608942ee52178a7614cc36f86e3176a1b845db8b7b0c2e17ec9078c8ca42b05ac2ba52138dc61b942b9521185a22e726f0cde11ab60afc6b8520f8a66162c36f86e3176a1b945d886e1176e1b54294920d03ca2c942dc822105d6073c1e4874b08aa1bcc5d388030bf213cc354520d8dbe1b8c5da86e1176e0ce4199825f16f6482e2fd8d1ea41345b43f152079bbe156c6e95205867e0ccc0985203866644f41695201857e45728ffc027023d47f623e8362a3f7028c013800aa3f3132c21351f78dca1b842c185aea3eb1b7c29851f3846205ac0d54a5fa3e60b8416e8a5ea3e7296c1758a86a3e346c43b751ef82be04b28f6c15f025a47ae0828101001547a62a68174a3cf008402451e588ea0fc28ebc52523ae1ee28f1c6d709d219c48efc52523be1b228f0c52522de477e3f887b4a3bb0be48edc15f020604b28ecc32b0ede475e37887e50ca52026404880b0ff547560af82f3068147168e284e0a26f0cd489b51d38a9a05da8e8c0210015046e25584508233046c0008118a39f0d0c20691bb0a620e642558354a39b09b41388e9498ff31f463f8340a3970d2c1e651c987320fb28e3c76d065546ee20691bb0a61471621c843b0be613928e1c399079d47061a18352a35746ac19551bf82ca059c0d551bd8bd219128ddc37107d946e60108044a36f17bc32151b58dee1f028d9c18104f946c637887e4a35f149439287ff0f6d46b63ff87488f7b1bd43de8524a0ab412423090548e9b0bac27b8593039e0edc3a687958f7e1e528d5c76b0fe3202c404470b8fe21c2a82bc1ab209f059c0c347dfa0ae1334827471b8fbe1c6a8d4c0230015469e6878d0d0681469616090b4a347152c1a951a18afe16da8cfc57f0b65467663a8c730681466e11882f702d607a2691cd231a4a0d028ccc5ef0a89465e01d800aa32b05ac8c9c2f704ad46462bf918f8a8e15128c6c2f704620d028c5c5530ab20f2a072c16101c9052e0ae814aa31335346a48340a30f080c83b51859a4e34a41a05183873615128c0c345001545fe3e38742a2fb0eac1c9517b8726454e8a981b481d3058407451798686002a3c2c7850f3d1fde3d987f6a2ef161c2a251758b1215123b0c80b0ec145ce37285a7082a08d42f3517187220eca1aec34506b91b3636b850b0d9945be36b86cca2db1ffc392516b8dba176c8b4c32b0fa61f543b846e981f21c743748787072d459e3ff87ce8fe71f7c3f947c38046075c02247a78aae15123d1c80b0f4d1e663e686eb90161e621b1c34506c51b9e21387a30c021bac3ee45958dce1f0c2ca5159867a162410547478a5a0cfc19e804101311bb63768746a28f0e5c8a981b68e3304d407c805d0e321bee3f886faa28711f406e47858fbe1e1289ec6e10dbe450c8a3913d0d1535a66b484cd19c9451e8a39158a2cb0d1c1df8354a2c717ec2fc91618486456c213515f8f661e8a3d0c7c70f41451e8a3913d8bde44f28a7c3730ae5451e8a784b922861b8c37086df0d1a0ac48af8261228d457e89e86e30dbe190c22b915d0abe37028aec429048a456e3d187b30ead453e2f9914ea2b3157c6b7515784d233528aac7c70ea9452600f8070963b1b9437091491639454e3a291518f661e228a1c6e10dbe14ec2c291430d1e13848a7c55f0aca44f46d2914d8dc61b7c23d8642a2970d2c1e551498dca1b842c8859316d92c7658e858d1635450e2c39142a28f191489e5145803e002a8a1c333059d45062b983731b151d063ef8740a27f33e46da84cd1b8144f62b1855f1bad44ee2c88593185144e62b2855f1b4944de0b38169041144d620282250bb5) (ReplayFast.packedGroup 6 0x2b4a548c1650aae05da536c6e30dc21b7c61b862b184d27b62c88b488b731b9436f85b892db1b94371857a8edb35dc8ab8d468b7316342c98b4482df27b42a486e50dc615d40b785b90dbe1b9460086e1180e1db42c78b3914ea25b44b5800b13da15240b785b90dbe1b9460086e1180e1db42c78b3914ea0ccc19e81eb12da25ac3718c050a520ce412a8617057214ec2f485eb0bda0d441b98387090606ac5fb8a290afa18ac6904a2986720ccc1408181013e0b4c0e349ed8dbe1b84603816f0dc6301419c833304ae482c5c2476d8b7205bc68b4749870e0d42314c6e50dc6066c2ba424f84d215f20e7c6f70e1105be36f896b039e47a412781cf0dc61b940b7424f8dbe073c4b591d2839f1b7c37186e1180e1b9460086d5049e2f9c20281cf167205b42b942b98dc61b8429486170c3217b422741cf8442163c17581cf0bba459c3a4424f8dbe1b8460386e518020ae400889ed02b6089c204807f0e021bbc3a4824f170a05ac59c858f05d6073a127c6df0572004c514801113da1b8c60286e1180e17ec12742b98dbe1b8c60286e1180e0ce419982b90bee17ec12c8b84857318a436f852d0a520cfc19e8339057227b404d801f0eda2a44026816b170a029c536476d8c5216e436f86e1180e1b94600803d1672163c62d42b98c520cfc1998077057205ac02780490eb7008409642b98dbe14a419f8339170a29b4127c6e30dbe301414986e1180e0b9c3728c01044e056c314896d12d61b5419f8339066612840538a91025a00843b686ef0eb61ff412782b906561dbc37887e50ca218848f5800b1782027c11f82810af90ae636f86e1180e1b545928af101fa03fc5e08bfd057213b43524b258dbe25b44b5830716491db637186df180a0a4c3708c0705ce1b94600822702b625b44b586d50eda0cac8f5800b178203ec1838af08c531b7c2a686e30dca0cfc1998131152218a42ba4a6d81d628a2314c6df0c522e142dc86e1180e1b94600852d067e0cf40b581a5167202745364b138a9a1b9437181950ae92b4e5898d3c8c531b8c36f8c0505261b8460382e7048e15343728c010a5a0cfc19e833915a6185c2f48575034a065404e827f13da15f40ad8227081218a46bb8d470abe099c8b54ad38dbe1b8460386e3180a17ec5694b1384fe09ac2be4ad38a9a1b943718575032a35142af8dd28b732c4c2dc86e10dca16d43718ad302d605be0b78574962716e437086e50b6a1b7c4b586e3180a301c5c28b130bf62b4c0ec855302ee06546e98d5b0dbe0cf41058d4504022d62569c6e10dca2b4c2da4b25a3d62f02589c6e50dc61b842a786170a7616ba2dcc6e30dbe30143708c07162617ec2dc8b8496271b8437285b503ba162c36f8c010daa14b419e85470b5e15fc2c08b13152200f44f6815b044e10242ee87d70dea1c1c03d8051041a0fbc5ac805717e12c4e36f86e1180e1b54199815709f60bb435488050dea1cac09380ed05aa13945e080f317f91f4e37987d28b731b8419c86e50b6a079419985f704bd16d62dc85330b692b4e19e833303d2151c8fb4a75867a0ccc0f9802303d529b609081c90b1e013c6434a238dca1b8c2ba80130ae51fa637186df0c891dee051800a8c3f1fa43ea877a8c33187c29a861893bb02b40548a6c8f9f00cc005474b8ef21f9c3e8457d8dca1b8c37086df0daa2edc5d88bb50f9e2e7c202849d0afa2c94110858f0bba1f44378877906d915f636f8a750dc62ed43e786e1176e0ce4199874b0bf62dec12f86e50dc605bc0b5857c8e7b1bdc39e474b8dbe1b8c5da874b14460a643728bb10f9e2e7c24e84050daa1954498c7e90de61dec1b6474b8dbe1b945d886e1176e29d43a58b131b9a16345d18ad313ba24bc4988529067e0ce422880e70142002c01d8c8c962729d436f86e3176a1b845db8339066617ec12c8b7a95a729d44ee86df0dca2ec43718bb50e961b845db892f0a520cfc19c8333164a163c6e685fb16f6115412f80eb0a9606940ba4a758dca1b8c3e7922293bb1b7c3e7893123461b8436f8bb70dc62ed45d385f90dca2ec43e7874b0a5a0ce4199922117460f449128dcd0b1e2c94020804313ba29d456982970526484458952258dca1b8c911c5490ae548862c68d86a4232dec6d0c16b04bd2eae04f800a95a71b8436f8bb705da13ec3728bb10812089c0ad86e3176a1b5419f85f9093219543f187e50dde1bc439287030f72049c03d852501da04f4028814f15a52e96017800a8f9f1d2c36f86e3176a1b945d886e1176e24bc498852d0a522e942c7858d164a2e8c9088da124460f2c1e880250082010c4ee8a7502b6089c27d82ed0f9e1c043778725024e48842278493175610b400552118dbe1b8c5da8529067e0ce414c922901d6288a6d0c6df0dc62ed45d384990dc22edc2fc86e517622e942c68ba30b1e2c943a586d5067a0ccc32a87e50de21c0c6d0921118c627742a482270c3e1f3c90a81f29b431b7c3718bb5174e12643708bb70bf21b5432a87e50de21c0c3728bb1174a16345d1858f164a1d2c29692250f9e0e1c1e847cf808227740ad87ce974b1d2c36f86e3176a1b945d886e1176e1b5462d837d070e48945d287d10de21f949148da1174e17e424c86549b431b7c3718bb50e96316c914837d070e1b945d89225174a1f4437887391b42489c2508a230026)) (q (ReplayFast.packedGroup 6 0x15242a24c35840e01d2619c47d01ad2d161a2837506a11ff62aa87fc94db1b8436f8a6d168a309a615c5e9170a110430a4c23900a1cae3df872a98370dd400d4b4581763352550c5550a892a265a28aa1151203d452a4b45968a2b9c0788bd897bf0d142a240c1879e07bc0604bab97562f7c16082c31a992f7e6af82bd1af11cde07a8d048def1bdc39b4bab99c2341415f8ce4973f45a42ee4b9186ea00625a2c0f301de2c1a551c2c3036928c61a2837306a526861ba801692db015465447e985da13ec35292190ca1030637286e102de16d43f44079818201e419e8339066646723f4c5b9190d030606087e8849f00c400540c181820e1c12747e980f21d6e19e8339066631fa37cc55906a518fe0138baa849f03040d2896c8183311c03cc6df0dca030451880791722313431f86df0dca093c58680c1146205644cf89a1067e0ccc09680ed004247ac3ad800b17be1fec08183070df230ac396850302851d6e37086df0dca30d43718c3300f22e442fd82e7133e268436a802123d6002c5ef8103185613b433786a48c7f1b8436f86e50dc601e45c8824f161a0304518899f13420ce405a80b9016e308c2be82810c7e029c5518b450042002c051875b0fd2155430b4b45867e0ccc096407980f227f619c8333162609524eec6e30dbe46f23fec6e30dc211242f686148edf027c8e8475d865603843b787118fce1c42127c6ef0dca1b7c4cf89a10672093c3ae8281019a002a3aec6ef0dbe1b944cf89a10eba002a3f4c6e30dc214a43ad844f0c311d7636f86e5067e093c03c827b029a03b431086e3186603045188299094205643708c350daa09d40518aa30eb613ec17685f7024e4824328424f8dbe1b940608a310dc6093c32285e90be21d6e36f86e50a520ce4199825908a246ba127c57d0dde1b7c372899f1342093c00547258ede0caa127c6df0dc61b946198529067e093c3158c23019e121c051814c8ddf0cfc00f8b44849f1b7c37280c1146214a4127809f0146335424391f0849f0cfc127814c84eb0cfc19980fb0259093e05a807902f61b7c37186e518660304518829909421b8461a86d5067e0ccc127812d0bee2a8c32884fb05da1f843f186f90dde1d743fe82750d4a0c0c33482d317bd01e637286df133e26843718c3300f21d6c005809f0e4a2c3406680cf0afa308c324862b1a02351c6bb913d240637941608bde8e4b1b7c37280791342267c3ad800b018228c412785f70dc630cc14c84a10daa1c9437787e30ca91c9637086df0dca30d419980791342267c3ad800b013e0cfc0968aa305da13ec0608a31049e17dc05081590daa1c943fe81270d4a03c433484e318551d6e37286e10dbe0cfc19e8023003e00848ad8209029e2dbc586805313fa00d4019816f0b6a16e46a991571a79093e36f86e50a520cfc19c83330142027c12c8451025a277460d40798dbe1b940608a31133e268419c833300f2330c8ad800b173e093c12c86e50dc61b8436f85290672155c3ad827d0c2a15f405d8c23085a1fa4243424f8dca1b8c37086df1722093c2ab875b0c2d093e37086df0dca30d43718c330bf6093a5cfc6df0dca1b8461a86e31866474c5c885fb049e030403c86df0dca28c48e986e30dc22e7c3adc6e50dbe14a419c85e90bda0a0c243875aa3e302ec61151d386720ccc12a51af983602b45c8515b8dc21b7c3728c350666008c00f8021004a327c89e82d509ca32b45ef866f1855330e03c86df0dca0304518833f067201440a88b0d016e09f42be4c4d814e2a8a03cc33d00f231341074c978a9615ca626ccc301823134040837d002d01e665a86df0dca2dbc6678205192e01e462651578dca1b7c19e805103fe08245b74cc3996a159466146f1a3e20caa03cc0510dbe1b8c3728c33018228c414c84a102b2020407089fd0e220864378870300f11d7e38887e70e051d6e61180bb0af91bd62a685728183323437a80b50dca1b7c3708c350dc630cc36a80c122ae031406180a1013e2c345518c230afa1924249862b051a0c346808dc71aee03c4077916317be194490187ed04ea1bdc3af46f5991a02d437286df133e268419f83330016008c00f8021004a1d6c0a78aa3161a456c8e9857d0196308c28491af0de947a61018d408deb1b8436f86e5186a0bb427d81570daa0ccc09387230e561be437a872d100a050c35283070cd20b545ef51d38dc21b7c3728c3505da13ec0ab86d5061a474c09387230e561be437a872d100a050c35285030cd2139461551d38dbe1b9419991af81de0b3c5ef516790161d728adc6df0dca1b8461a86e318660ce419985f70bf609645c85157867e0ccc646809f02591d6e19f83330eb5323619f83390a52039a62dc15701e2140c602d1af024d30063f58bfd8f7e1c525fbc21b0bb92fc606580e897cf17ec90e4bc185261952127cd711a8a0ce4669827d049d2ed6292807b0de61eea5d8cba30f691c1629287110fce1ee2379c6f30e092e9e3e68ba390161cb25cfc5490c2d2e1637186e10dbe17a432186450c2e115c130824716f710948ad824095e31b8c36f8af096b3332c6b683390502373c136857c968b00840a74b39867a0ccc53a81eb02d2002a592c6e30dbe0ce413e827f0bd22bc6240864293db0cf419981f314ea011a2dcc6e50dc21b7c2dc89ed18692b4e6b68dcf0672) (q (ReplayFast.packedGroup 6 0x1b9459d8b190b86322239bc33d00a208341c7833305aa139439b8af7169a2f0c1018b3295ef0e3c272833f00a2053c1ed8b3315be01645a74737871e139419f8051029e1b8436f8af704060f6c4f88b6316c22d6c336873697f319ac5974bef965219b45a04beb8b9a171403c4b3399f213446ed4af799f20b0c6ed49f18dca1b7c57b8af30b862ae23bfcbfb17f2163c59a46ef82de1b943708beb0b822ccc2c78bee80671bbc37286e116ba2bcc607805313e200d40198beb0b262cea38bc77f0e2d180e301860f0a89301e119809897d3107411d809a97cb0c0435b472d8816472203dc1450e5a202c37f872300f60c840934bc1882614c22edc6dd0bb52ec60b080c902a12e4e20d80989693184c35a4b178dc20a9c30586668263057c0984aa5846607ba536c2ed0d4d28d65d1870c8e93152c3a44a2381960a7c09649a98aa20d424b6c55106a91bd6252840d0a6116e62b5856d003110c61ff83b686cf14945d8814684eb125c1b3412d8952039a060c00d00d900de4b68037003e014437086df134e26a403c833f06660304040800b14021bd40ad8227081201f455286ff025a47ac13a8103101603b45f28b11185e1cb41838503028903062dc833906661b7c37085290182115460f86e3186e288c2fe8430944716e4631496d8dc21b7c90286f515491c1e2f7868c8deb03042dc86e10dbe14a419c833308aa307c059843184b22e4a060c03700a21b8436f80790dca1b8c36a833f0a5a0cf41998431003e009c014802b025e2a940ab86f5013a280411384090182162c90f87d70f7e1c1c03e40c18a5a0cf419980c08deb152c1c3857288631b8436f89a71352002c37086df067e14a419c83330dea0e1c0758a350862307c0548aa5191a04c2218c5b90a521144218842d0142330c53646f58a96484a1a9c34f06a615441e744058dca1b8c1b98c96806f1bd401b840506fa0dcc2dc86e10dbe0cfc29483390666097c0758455172628d40568c1e880b01e437086df17d210143718c37093a00dc1ab836b0efa1efc3f586f50b721b9436a8339066615cc2a5825f14462f045c947fd852e063237ac0370dc21b7c37186e5067e14b419e87fd1402026c1be86f48ffb00dc3fe837d0ffa01dc0d280188ffb1ff462349318be245323fec6e10dbe1ff45f4833f067214a40758a35006e16e46468aa50152307c1b984548ffb1b7c370833f067214a40758a350dc630dc4b68078806f1b8436f833f0a5a14a419e83391262026c500803701d628d458b8b130ff927761df8039804a011a01bc9310dbe1b84296833d067e026c5008037154a00e429480790dc630dc19c80eb146a25b45f4854b0dca321c2ba496d89421024113815b00fe0db4384c7090eff1ddc3bf40398dbe1b8419f83390a5203ac51a85b913b900de37086df134e26a401c896d162200dc005496d8dc21b7c4d389a9067e05443b7814e807324c42dc86e10dbe269c4d4833f0a520ccc096876f0146040c2288485185e316460f8423184d00de36f86e10a5a0cf419f89310136280403c86e5004a00dc01c83ed169216d46038c130b2225b2646c5b90dc21b7c4d389a9067e14a419c833301d604b451a80210016028c08d8259183e02b45c94c878b721b8436f833906662a9405480a7183e2e4c1a5825f02d6013a58bc5b90dc21b7c19f8339066604c412f8aa5014e2e4a498c931190e0e1c65486df0dc23234500815b162e1efc383807e962f1b7c3708c8d140224c464386e3186e1cec3fe817b03362c5c14b818a991b24c41c386e10dbe0cfc296833d0132003c51a8c8d1966307c6728b49007a02a45524ce58dbe1b8460380790dca07242c885b51b0d32ce2dc852908a9323637086df0b7214a401f8c8c995316e437086df00f20cfc2968529067a10242008a01180e0264007803f146a323655289dd81522772643c0790dc21b7c1128227162e004450049318dbe1b844988a350dc61b942bd819b001a28043fec52d067a1ff2498c931016a1b8436f86e3186e2fa424e8079080a056414c80e10e2e1ddc3bf836c944716e437086df0dc630dc29483390666097c22a8b930bfa307a498c6e50dc615ec0d286df0dc2323451a833f02a22c445f48cb30dc21b7c3718c37093a01e420286d50a520a6405c8c2709121884498865293bb115460f47fd87e2083c37086df182601e45ba85c50dc21b7c6098b7500ae32aa3f2c7d70fa31efc3834715844e102403d45b98b72152437086df0e2a288c51a47158bee1b8436f86e3186e01e436a81590532128432a87e50fce1c0c38a920d14011c5637185b9244a152437280110ae916e637086df0dc630dc19f83390a5203ac51a84a1053217dc36a86550fd61efc38a81590b7202d407045b9a44a1b8436f86e3186e17dc19f83390a5203ac51a82990daa128432a87e50fce1f442a487fd06e6483c643835b182601e41fd854905721b8436f89a713521b54296852906720ccc12a819502d609f45a489dd0442121c2ee85db0bda162c2dc85c50a8a301c5ba91590795321e36f86e1067e0ce429480eb146a1b8c64347fda44a1b8436f833f067214a40758a350a5a0e343fe8ca899871b8c36f8642995314a424286e30dbe321e53685e90c8529b637086df067229b25dbc4eb22e129b61408a6c8ef700843bd4a6d94da2eda63fc5e9189b) (ReplayFast.packedGroup 6 0x68c128c2511521490e20b8c06a37b46f4920c7450eae44e291fc54d034a0df42bb523d832a060a919c40b07dd486e1d58354a0a3486c3c54d19857a32320ccc55b20a248cc3108561208a066405180a11f6e3d8c815826d057a32340fa8183033638920cccd1b1a32066481c523b88fa47f41b0840d247906662a591f106e611bc1af923b089214c420785770ae60664333523ba476102c1a6523d86c20de4298523b8be610ec2378530a4731a5434582f50d7148de1508666a46b48d4023515b86ee0d7a828d15b20a145f62a5837322fa0d7a3aac1b50eaa090a91ac2fd03d548ce2b19006a45b15549164e0784d6381a901c563240548c62b190a0a2fb0f4c8be8350a45f15541a8522d88920d52915c5f3087d020e0418044a45306640c14277833209dc0c2515b8ab640e42ad915aa44f10542f35225881e179a911c397240b1e14213515ba40a1884911816708420dcc20291f122b634647db8e8b18b647ac2938486a44715848225221822e057c2984c4d8bd63132536c4cd14d9487e3c283968dfb1bf43a2521d870e3392902c5632409486e37681b2a4270dbc1af469186e60d7a347c6910a761a3a908c41107d5483622087a1084948262ad8f72a40b156c80352038ac2156c84851f784d632328f9c735065509be8d8880e84cb09bc1328774a3e30dcc1b051eb99ca128c29851e9894e199a8f1c763238d474e1a1854b0a89474613f91c9853e035a8ded15f22a246d62668395084e46ce1d584411a7946be1658340a3470934120519d8ab205e28cac6770a8946361808130a2ff1f8c90b86a48ea31eec3a8517988ae45c61e98362a2b713341af836107a6115c536c3970f0a29b28abc4cd14da1e141ca4b7b888609345bd514d804245e2550c3430bd62a8289cc2bd048606d412381c902f144d63de88129a7b15641aa476f868a05943b747a782ca17ac3d34c5b868a1dba608c4cd057a0e5c5fbc24517cf1d643c54a6d899a10a2514d151072d202e2ec87ff8fa61ee23f7c167145101ee0ab807a8fd30c248f14737835a1cda1a9c34306a51f9e36c87e88fb71b6490d47d589de316a3e3c02f182109d61ff8274886313c421847c18db229b23dfc6db17cd1ece36e8bf68efb0a8c8c64777853a46ca32ac6db0ca9194e36d86528c9f1b6c327412782ae049a364c6d70d911b2e36b86ca8d8b1b5c36246c78dae1b1a328c6db0ca11a8e36c86a280ff056c03f45d78dba175a2eec6dd0bb903860ac80e08d4b1b6435246a98db21aa2350c6d90d411a9e36c86a68bb31b742ec47678eee1d9a3a7c7770e9d1da63df877c8e6b1efc39a47598ed21d62390c7690e411c7e3d9871e8f371f543cd47938faa1e4a3d4c7e70f511de63f387788f5b1ffc3d6478f8ffe1e3a3b1c7ff0ec51eae40587aa8e3b1f1c38e47bb8fde1f6a292c7c10a491ee63dd85248f6f1ee429247b58f6e14923b9c7b50a490cae3b9832a8ee31dc41954d33868645120a1c155028505160aa8144828305540a0407d82b601f20a3c155028d309e2c28c2696931b845a44be58dc22f92603c163180d2e4e0b18b92825b058409649a9868626a24b6c34312d91c560ad87149a531b7490f4d11854647ca672c3432345330e1519194813b058c04e409782c6025a04ac1630129026e0b1809a86a30d0c1a8409982c60262095c15f025504be0af812e874b0d1c1d2415182ba05420a6c15d029907060b481c0837f05a40df45e78dca179a1a7c343069d0d561a1835488770d2421d4439869210e221bc349086d32ce36e9134869b0d0c1a64361868a0d821afc34506bd10f61a4843c887f0d2421f43a1868e0e821d4c347075103ae0b080ea81cf0584073418382ce060a1d1c34707450e9e1a383a68d731b8435c418582ce0612369c6df0da5199e371866682eb05940ba417782ca05da0b8c16502e105ce0b2817282f305940bc414f82ba053a0e2c1690389071e0b481c6838705a40e146d18dbe1b42367c6df0d9d1ade37086b68d6b1b8435a46b38dc21aca599c02316652fa60b18be88e930d0c3a44a2382c2288a39cc7e70e7132a6122875503691dd61958525236a1dd23b5c76b0655325e19587770ee9323612281b70eab45fc3aa4c87829201ba631c01f010201225b1c02716c53166102820320cd30a66148d40986f06042ba4c35877e07ca3fbc7f7186a2c4c6884c358fee36942af8d328fef1fdc589855d1a3530be0148c348fef44e42ae8d408f1319d43fb8788966705a42c181dd0389061e0b48207030d1c1e37086df0e0d2c6e58d8b4d16652f1603c86e50dc22f12599c6e10dbe2cca5e2cbc50cda303a614cd6f04d6375a613c6e10dbe13742f7868a983f12e4158915c8dfb1ecc37e4c1388ae09843244c1189b20ea23fac7c70fe90cfe19f814f013e0542606cdd71ade09b46674c0b8dca1b84604cb5d0b1e2d825fdcbfb03fe08146ab4bfba3d234a25adc4e50146137a2becb5b169a15f25d6c4cf17b115f6370857d16b619b45d64bc98dca1b8403c8c290cda2f4a5e1cdc108c2333a5b6c4d1072d2d7e6088b5f0b8630323b6cb6d196a1db41368d2a96db1db4135827119752d465a8866d16d92d8e0a4807496b71b842be8b950cd62e6a5a6c6710cde00da599cb1b181619b46044b1b8dc21b7c5e18bc90cd62f1a58ccb1b0b822c6257bc6df167a)))) (q (q (ReplayFast.packedGroup 6 0x2abe59f8c9294eb28e455780f31555041e2f989f08067008c00f80211a262d043fb810714ea00cc8ed4a75820e1b8436f8333084227c62708737859e1a3a083c52d07de2cfc39b8d128067008489e8032820b10ac2704033803e0cf4011820d0a5a0fbc01080fb1a1e2d046898629020a072453a85c713e2041c09a803319c2170c5ae41079626327a082c33d041a14b41f78b410fee18a458c810516be2c72082c33d041a14b41f78c0b1681040619992a10202041408391ee963b2fac58e8b1e820b1b8436f83330d1e04148f751dba55610b46ab4b1f8dca2fac58f4101a5421fdc1a286e10dbe476c34792d90202002a96cc6e10dbe14fc2a0868a82030ccc08091eea3b71fdc1a2833325ae476c00552d78dc21b7c19981690a7e15043468109059d4a863fb86290a5a2d7c95052d5967e1fdc6018c69a54631a2950cb3f0fee300c9508c68a59f015402990509a472cfc3fb83451a4503ee05a8b3f0fee0d1437086df02a2053401392cf01f603f407f868f1a47002c0b28d22a59f1fdc20292cea5a714fc2a0868b021e1a32968c081002d4b3e05a814d02a2009c59f86290a5a0f2c59c810b1b354b362c382cd03892ce63fb834500162ce40b2804d18e94b2e3118de4821b2d043fb83450dca1b8c36f833900162ce40b3854104fa19143b688d10b1e24a2085c6e10dbe0434085868e96731fdc1a286290016059459c5285824e1c543798728a277118c5364d97853212843f34d0f8fee14b43148b4102de2d7e20283ca968318a43fb84051b0d2cfe3fb84050c52361c942852d0c521fdc20283cb18061b94371857306fa0cf419c85750cd2344c0b786bd167e06ac6cb875b1262137c6c184cb166a075c1058d2f16bd2cfe3fb84051a1d05be960816e966b1b94370877f166a2d042c68b3e8eff072437286e122761dfa69bc4051b1530ae60186e30dc230aa5b0c2c3036d2d7637286e116c241442c68b5c9a2734dc5898d12990f009c6434db5890209fa69bcdb51a6d4b265eb80ef153d36d62af8db4a34f11f421f477f8dca1b843bf47098e120daa601c54d0a960cf419c8333234d2cde37186e11806163c59b52c7899a109a962d1b10f6d4b0e31480a116b1454e8a98394a4e349c42ed4bf983ea01d216ac6690c521b8419e8333074e00bc012803105aa07bc5f78b4d17f14b0603c858d006d4afe2ad8dcea57b00bc26c83a68dfb1bf402e52bb8cd62b9a95cc03103894ade01881c6a56b00941df83a4a56716442c78bbea56307ac0224c0b8b7e302a957c52d0c5249fc1e54af78c520cf419981ef15ee302c644820318f14ab61ed8c88a557375c4988dc0a553164c0d952a783ae05d2952c1670a894a8e1d592a1968a366a691c33d06720ccc691529f8c421b2294ec5ef090d4a6e296820707dd4a660988114a2ef05a48bb52978d7a374a602c15705d2301294ad16d024d4a4e0a186f70a4949be335866d0c521b8c370926f0486373412385e90c2d4a460c981748c5349fc314527383ba0f326c8cd910886360a6a6c18104152e1637186e10bd218542208d51170a3532828d051072547b63fb834502d20ccc8f64c2d8dc61b84616866d17a934be19982d0984f49cc6ab470786661c1c61382ce8c53362c2af8d2f0a8e18a462a528f85020612946c3e904192d2e37186e11695463e0b48583231d4a2e2c181dd0046070a944c5bb16b94a1e47f85c111f14a1693f8d8aa50705942a9854496a31b943708b5096bf1b845e485c316be2d3a008c01101354a0690b87b496d334a43f2c7e50e292d7e2e18b68945328a43a24b3d967a1b9437186df16bd172626584288b7f17242df80789a1f2c4c687527f880a1fda93ec02d059a071a93dc55f1a5d2da63368b68a4f310146cb52778732137a5b3c66b0fcd2d962ad8dc696972d945b385fb169549d66e386bd1b9149ce6af86bd1ab90ae619c833304aa0ae2938c7cd0fe245ba937c66d22c532b63718b7386b615ca39bcd5f0e6e32b258cc6e50dbe2c625b5c7d310212d5e0c98182876f1e3c1db4b3d97d61b9437186df16d617045b94b3b8afe1e9a58fc5c116ad2c6659d8b19163d2cee5f586e50dbe2cec2e18b3ca4db160401283c1074949ae2c083a4a4d31f5c2ee5267842208341158184a4cb004c15480eaa4c717cc26d80a30879498614f827ea4bf06540c2817705360a0292ec17502ee496e0e482470ea947de15e91f6a4b3156c21652578d4a485c8e35255832a0612929c195247a0614642c1f504c23232216c199190a162c1c785610ac64954216854d1b1642140ca9252885b15341a481650d2247c41b986f906a210b420583cf246334cc1f7520f8a9a1512906c4db014648aa8fdc2ef059d1dee1a4877aa2fb0d248fd4c85833245f4642923099e30bdc1148340990b37046df81ad0ac24464882923d032a1534906817504520832641cc8519060d02677ccf119de0d023ccc7990bb545f62b1819922fa483c0ca9084a41f45f42a6920f24a705d40bb82f71b12421491e81850452494a8bed17d0ac249562a68da31b4a42440ca923d02ea05dc0c2822905ee494e14d8340a4a3120c06b524f895e039a926c2350bcd492e8d88654a4931a7c2768774a41b1a448f8837307ce47aa8bec34523e245f41b984570f0e483437c51aba3561b2a923c23b00e149162b090909523) (ReplayFast.packedGroup 6 0xce41998cbb02161cdc65782cf14420af466a828117c62f443188b98821700cc6898b410dc61b7c3bd8cc724b233542f78645144230ac130845716f6334a080c0330fee0d14601833922ee17bc0808a0519aa0a041b18bbb0ac632d2080cc030fee0d148bb85eb0bde311c29483390666027c27091ef08a20964080810b1b8e156c89f410b86720ccc12c8d130dc613346b48cfd088609345c341018dc6305454e80b3171d03ee37086df0666028404f89f080672d0459f87f7068a344c31486e50dc61b8436a8529067a0ce419980b502021dfc96083ad075e0a0c4ff810b184a30c44d18a050b222d1c0f780fb161e0554019810d0e6e1dec24380e70c42116c06f8a26821727fc1418b410efe040405a87f7068a18a437286e3067a0ccc2c6859318422d0c50281eb247e1fdc1a280b513fe1b8c08082830dca1dfc5a0858d1842281419e83330c52164c5a181ef1806266c1d58529067203a422d8c5518be0d440858a0906b62c2400f8b3d016e082c50f8bae944f143c18a91de93ff4b543bf445b8dca1b8c370845a85071dfc59f87f718060a0c634445b945e1634519428388b6118c3fb8283080a360a4fdc3150d950a0e5a0877f2582116c31886210fee040405a83450dc61b8419c8c47050616341408bb285072d043bf92c108b618c43108101016a18a437286e30dc20cf419c833318622ebc2c9828316862c4c0f5445b88ae2cfc3fb89fb08b627fc498927893ff37245108dc693f72cfc22b8a270fee0d8c5a0877f2582141c68983af075a040437186e10daa14b43de87b910261bcc364831b062a0c4c1f7805100fa27ec2c68b7100ce27fa4fdc6e50dc62c2403289fa944f310461f8a218dc61b7c8db477f8fee14b43148b5f0efd1cde3fb83450dc21b7c1998a0513e210cc39b4a05980614a45024a09820202d43fb8345180614b4294833d07de0d8c59e820d140b311c94e9176821705440a6810b1a651dfe0808b410dca1b8c0b78bff0efe2fb42e087f7180628b45a28c5e8eff1b8c08080b50a520ce43fb8c03145a2d140748a27140a0d445a086e517fe2cdc19e83330c5228843bf81ef02ca28241ad8bf501722bbc085814c94e317042e19050945b040437286e317fe2d040b785bb1b1528860808b41167e18a437286e30a5a49fc1e5816f17fe16ec6ed4a158dca1b8c3708be10b1e2f6a502c7f70c5214b45af8a04941314b49184a0582022d0459f86290dca1b8c19e833317fe2cdc0f58d250eff040405a87f7068a300c37185290672311c8bb85ef0502121c5d0836317761db2080c0fb1a1e02d43fb8c030c521b8c370852d067204040198aaf16721dfc0868a0512622d742f982810e6e44f421784330c2a0d8c1f78b5b06720ccc12c82811a8e1db46958d450c4a31aa086c7f7068a1b8c37086df0672043400581670a8209f449686450ed9281605a8d0f01f604040198aaf16721dfc6898b410fee1b9437186df067a0ce45cb80ed170a496450285ef0c8a190c130827d08ae282450a835f143e083451083db04064a22510c7f7194e32846158b7b06fa380250fcc030dca1b8c61b8074942b1fdc60186e5195928266e08d6f18562dec6e94a058a520ce405a80e71a1e03ec0808033155e2ce43bf8b3f0dc2121c58f8281187e35dc502830f051a28545048a1f145a02dc57f4a09949602dc5044a1f96822cfc37286d505da13ec09387230e561fc419586c90d8e143c2ea8afc942b0c3c28380bd01761b2450a8a03101a0bb427d9294940b040407d8d0f167e1b8450f84930a0e28145388ad101722882502ca3f01722812538cb41167e1b9436a82ed09f6049c391916d0fe21ed436486c5062a174c5674a1f975229c450f8b7b1b2d2e165c286231ab92e161998339067a46246a88c030dc61b7c2f78b850c8a190c6ad8bab84c2115c5bd4b97816a343c07d810100662abc59c8c0b0efd2d6e827806716be011a3bfcb3f0dc61b7c6af8d231a5e2d6c08c8d05172e37245d5877f18262cfc6e48d2316b6344c3fb877f08ae0d8c1e98c111af11dfe68984cd16822cfc3fb8c030a5a0cf42148a6d22ae1e7c1e983ab25461d04023877f01362fe40d94bab967e372468987f70a52121c6f283630c4a0f4c5364b979a5e2cfc3fb89311bca189c3fb8931167e357c5a086e50dc20ce40518bab050235e45cd8b970b1e32a259ccd0f167e1fdc1a28b391262311c9654c6b849a2de2623cc030be645da59cc7f7068a300c59c92a117d717bc8bb4b39816a0ce41408d0f167e4b2c3fb80b50a52121c1b18bbb00660d145578d0f18061b8419c833322ee161c3b685eb17d60b3412c81c503ae34843128ba924162de2557c7f7068a300c314852d0a520f3c59c8aaf22ee17ac2f9875b88a21d6a5f5c7f7016a14a4243836307a6344c89e8cdd1a7644ec6a34bbba536413a575ca8d15d603bc5dd4b39955e0cf4199862903de300c19c8b3918ea17ac12c81789673300c3fb8101006618a429683cf167203ec5f5833d066607bc37186e10a520ce463a817904b21854202844e98170ccc37086df13e12fae5ae87370c5214b41e78c03085e1d6e1aa875a8e6f1b8436f83330e6d2d7605184db022d00ce0198b5c95ef0cf429683ef041a31ac5a08d13255a2bda5aec6290a5a0f3c3fb8c030eb62d146234b1f9a262d046e392591aa1)) (q (ReplayFast.packedGroup 6 0x138c088809f02064ae4243828106c60d840c2839900222c4c4f640118a5a0cf400841b983960a0c21082070fee00cc01880fb0a7614b4294833d06720ccc1d382b903720b4c8f6809f090e0a041b0818508b618a4296840507a10ae607d853b006600c41d38283039610842fa82070c520cf419992b90e8e472c1248033180627740eb82b88397072c07d85e90736033434c839e87370e6c07d85e9073f2c4c68f439b81f617a41418339066609641cd8b131a150e6e3fb824d0a52108422886e107350a0e10381cb0fee03ec06686e10a520ce419982830bd217c46b58dc30d320964228824d07372e242028d90867f03c4543428381f60334370833906660a0c6e385ed014609646ef8d7705a6340434c824d05822e02141c33f019a1b8419c839b1956370405080a30506333c606828119f21a6409a8ad08737033435e80370d320a0c5898d14850703ec0668339066617b421a80a1014635c4669828105a609b42be41cb840e00cc01880fb0a8203341a386291b96002c19f81cb1b7a17c46e786bd2585072e21086291b9603ec06686e10dbe14a419c8333039606e416983df07360a0c2ad8dcf0bd209642288b890cd62e2a1cdcc030c52091c0bc8d16839718a46b68dcb006600c407d853b019a4ae41cd8597084e0a0c3d287590396027c126839e839710840668c030c521b8467a84e303960b046168bd70d7a49bc6e745978c5235b421080fb019a1b841ef8cf509c6072c1608c2d17ae1af42fc8dcf0bd237321efc0fb019a18a404f8443073f37342f4839e850718a46b680fb019a4584160828319ea17a404f839f9b9e1af45ac439b81f614ec06680330c5212e426783a719ea472c08c42838c5235b421080cd0a520ce41998b4d0582109c67a87a5013e1d6466580e704b211441208a1b016e2b1a124cb1303e5072e066862919ea0b040e540fb80660d1c60180fb02d245d20e5c62919ea033436f8dbd09c62eb207dc62901f6372c6b685bf039506c60d88b52839718a407d8d53019a0afc37186df191a098432292be83632d543358b4e821b457c3ee40fb81f603340198347180618a437086df067a0ccc168810d036215140b281eb11a6239433688e28363033407d833305a2043460186290dca1b8c370833d1ade355c15f81b10d32374c30b81cb037a2caa0e5c0fb006603340d886991ba6355c6b782bf06660b4408686df0b1a072c5988b270cd60e7459441cb8dc6300c37086170c521b9419e8333037b48540f541b181f600cc6ab80cd1ade0afc19982d1021a18a437286e1067a2f7459781eb03de06c45eb839f178e0fec0de41b18dc2033415f8b2f0dca2f740d88bbf080206f637086e517ba00dc0198c3b18061b8c2ba8b1302d645646a0861717022d4c0fb8dd30492092c189916a836300dc28084b90dc22cbc3718be10dca2f7401980cd07560e6c0208b1b13ce0fec11385970f8a1bb40d88623062649c20b7cb6b0bb5043601986e50dc2043468d8d6f1aae0afc0e5816f17ba4acc1cd839d16362f5c27f8b130dc21b945ee83fb00660e3c8ac8b5317f61e641ef416f80661b942c7859300f22ef4335839d179104360198347180615140b28d1a81f703340198347180618a437286e1067a0ccc07d8b4d021a15140b281eb05a2234c4a0858f1289043606680fb097200cc199810d0cd601e40b7839b05a216f458d410d819a03ec5a686e50dc20ccc08682d117b904362dd803681f7033460186e50dc61b7c19e833906660b4407d8699006e043461386450abe16fc2dd9185186e2d42086c0cd01f61a6401b86bd06660b4437186df02160afc6bb864318061b94371855d0b76171c6b28b731789042e34c80370dca1b84083c5bb17b903ee37186df01f6190c08340fb81f6041e2ae855b24f236b207dc457019a1b8c36f864504c203ec6ad8d712402370c498855d1b5103ee37186df0c8a03ec59287f682032d4403c40fb8dc6300c37089fd0c2d03461df8748806700cc95040cda4fe366a019c7f70c520cf41998033255e034406681650006150496c81eb15e24b5c0268100819b00cc3fb80d1019a0d1400580fb004e041c578801f0201041e37086df0666041a080cd13168231e492c8c8e81f7034401980fb0fee316c57b40fb8fee00cc29683ef23fa302c068cb41255e05bc06687f7068a1b9437086df0a5a05a4623800b005200b4270868f037606f459a913f07de2c7458c86ef0b26164460740cf82d246a2019c0330fee101466040cd8066033463780cd0c5214b41e787f7068a300c29480a101f645dc2f5875a819b00043fb83451a26300c37086df0a5a0cf419981010216028404f80fb09c244f48f791770b0e1a3c2f785eb056203341af836301a2033c141810d185e413c0c281b908b7004402242839aee156c6b740cd86720ccc12c8529014211440668d6b1a5635c494d8443169616fc6b740cd8142027c27080011a262d04296810d25362eec1f781c3019a075c0368d210082188c0b7410d8a5211443708d3b1a8a3374266844322c6305a085c00700661fdc1a28c030a520ce41998cbb021a1dec0858cc7197245dc2c38a0524fa17bc2f5836325360a04669845104b21db4221824d16ed04360198d1316821fdc19c913d0e6e32d41b18a2119aa0a045dd925919710406080803301f632e400386e30dbe) (q (ReplayFast.packedGroup 6 0x10445174b3585460a6c0c24b2f8a6a14ec17b82fb0b6d2cb60f281789657009c0a4809f253107c61be835e83db07b419781f0964f006c00a84a508360332592c2270812176a3afc299094203843af807c963f014c1888146963b100c27887b696370d0c1a386ab07952c6614c86509627133c21341e38956128c1b041df83be078c03c4b0f8c821b4a584c2fb16912bfe01583e907492bf62c2919895ef11842124af1883615da577c1930a9a48f40bb92910023061414d801095a32b4457783db07ba4392577d0f107b243a2569c5fb1f112b467968f2907ae3caa567c19505420612519c1d714652abe2a68bea9467070c3fb81c4945f08b40338098945b1a1c3674a2b896212b437c4a218d1e1a542f586b89263156401885890fde05e40ba81c505de24c250fc5890efa28562ac8d3d06a212ac20680cc941316243be8a0586be1c1c1b147f783ae4a9c3e287f702f127fe34c860093fb132c91149f1a5021a924f6c1c5038605d40bc87ef0fef0bbc3fb49318b12070c3fbc22b00f11fbe0bc82a302e91f760d081748f8b075c95382a302f11c86390878a8f33064c3bfc17505ee05da0e0c5530b06075419781c1038a00a40ba8195041d1df601883a48edb07543e182f902f11d6e00680ea8e8f0ef461a46ef89961bba39bc4d72455071e0e382f103851c2e0cd81828e0f12940dc46f587b60e5a377c3970f0a10a20eec5830a89012e0ee8b3300960bcc08491ee8dcb00c42c492b70306070c14e86d48dc7071c36a81c28dc3034c0a846df8b124ae236ac23105e201e2360c1950af119260b1816103260052314c20700d917d616881148b8f128c06645bf89ae0e9a2dec10f0299165e00f808118c6011c2bec2fd23dd14c631d92368a3f146428e851f0cda0c2492b452d814211fc2f8843a8a530c0c14491c688b713ec2c9812718461a9a21ac2930bf61942202c6410d9d0f7e1de926a873f0bfc2d686b6873712d415680ea868308ec04e433d894a12cc06c4339896a039a199c0eb0e92115216ac48106c50ae61c18578850714e42ba425d87920d4205fc04d008e08cc04d405d8df61c2c02e9179017d00460088cf084b7004491d424b802247aa124c0112441072e00891ae837300445e0411180221bd2085c011239d041e008877c820300448ea40fb802246ea066c0110a6101e60088340806f0974196825a8067038c9684011806e00cc0088585019a1c1c03c40cd8022300c019834722ee17bc01b8079a4f21fda01bc7f70ab634da008c01101f6033431486df067a0ccc0808079006e041c2f482d10216372c6ab8dd71ade163c15f856304922cc2085c333002203ec08382d10bd2040401b8079019a18a436f833d0abe156c6ae8dcf1aee351c2c782bf162607ac598410780220ccc16880cd020200dc0858011020e37840668101006e042c083862900221a646a982bf1ad9042e31481111b95041e080803700f2004431486df067a0ccc0838dcd1ab6163c59881eb1626082c6a2820116a9041e37186df02022f8c01b810b084214a42fc8451179d0406066862900221b94370833305a2072c0808d531ada0afc08380110c5204046a980cd01f606e46b682bf021617a46e681cb06660b4437286e30cd6458c2dd8bda8203004407d81b903960ccc16885e9019a00cc19e828304961a642ae85bf0b8e36a4080928d17890a0e2dd81ca8497092c019801103960ccc16880cd0dca1b8419e8101041a171c60783e90fed092e2df81cb8666004407d81b905a217a40858421019a18a437186e10dbe14a46e58d571ba635bc34c82bf04962f340e5844d08ae10143248da51786159413d8d40849700cc60184411b16459464441cb98061b9437186e10022355c06680fb037235bc15f833305a218a46e585e91ba61a645ee810b0ae6108429d80330a522f34212844d0f3e0d2c3f992b30ce612e416a41b98372375c31181cb0372375c3148dcb00221b8c19e833305a228545968563049307ac5898d40839703340dc8011184e0afc6b741b98b7e033419980110d7a0b442dd833d0202082c5898d20821703ec06686290492042c2f685f1039606e46e586bd1b9d072e94b8dde8373092400880fb021617c461380cd03960afc34c81b88397072c6b741b98666004407d810b05a217c412486e50dc20cf419c8bdd03722c4c105827f16a62e6c2e18c28837303ec08582490be2033469086bd1a35042e12480cd0c52004407d83331aa236f46e081b90bd2370c1688d6b057e042a124c0fb019a18a401b82490bd217c46e186991b7909261248b651b81092601b801101f6033431486e30dbe0ce419985ed05a209246a98d6d1b9a2b4c15f8b1317c6095c2fd8b82849303ec2f68037019a1a6490341118d32374a008c7f718061b94371914100221fdc202927a802300cc01880fb0a7600440e18333022218a419e82488223004482780fb030600cc018853b038e15041a3800b0fde0ccc1698111074e14a419c809f01ce028c2f484510c42070c31481d7077e346c6c88d8706720ccc12c80cd0496347a008c033006203ec2a083470022002a125c6e50dc61b8436a8699006e2e2460c8c1d14561b042ea829302b2128432987ed192e092c68541cb8d7a35da0dcd2751b81040e9648b048023072c1418421040e1fdc31480fb0a7600cc29483390372) (ReplayFast.packedGroup 6 0x4fe113813e9153089c14c82ed115204fe09f813d06561f4438a48a985da13ec204822709420a643ba8525027614760e7871484e7144c0de8161144a057c540816313ca057456f8be30a560cdc0a983310a3a09cc14a828b05222c545ca8b7f0ada2aec5e98a890812143c45486b90cce15c49648621177213ec24f8a2691530584512815f1502057456f81530bee18343058bcb259213d424d89f08a2706f449e893f02ba2b7c5f1815f06621b5c36c8c43151230849644273837a1ff428e827302a61c9439c8513031a2c52289c1bd0ffa147413985128ffb057456f815f062a0c345448abb172914760af81bd1502057456f833105ca0bb45bf8c172591144e0b189e502a60cac18c857117710c663e88c1484e7058c4f28223044e2c542b68bd2837b2f8c0b1815d02a6057c50981bd01de0b7c4e682730a26147428c849b092a127c2508af915f62ba458183190d862a243fe88a9192e088c1138aa90ade2c02454c15d052a15c455447fd8a560cdc0ae8815100e1b2431086670bee182460c46c38c6e1b4a18cc15d02be0c0c1848acd15762a22139c15d037a03bc0b189cd05be284c0a9815f06322aa411182731512304c58086dd08121b0c1818acd15762c0c03f87030e721ff2361c29504460cac3e8807e84e7284c14a816302ba03bc4e6822305be054c297833b0dae0c2419587d100fe1024139431982ba06f40778163139a284c5f1815302be0cc454f88a906320a2c14c8291159a2c0c565856d1602102455d8a890d86188431d8afb0a0e1b2440987bd17de305e30586b88d8705740af80ef15762a240b189cd08120b7c2958153162e48dc5f78b050d1e17dc6f186a5100620143e987bd0d862c9255dc6390da522a60de80ef02ba229c454815f182e0c14181830915762b345448181184a307619d8c1c984b0cc435b8c218d3a1ae260ec6d30da2082c2f785870d25305e0de80ef02c605744e6852f0676305c1138272982f06f40778a9f02c605744e682df02a60cac3e88c1515d2305c2b88b0298331a945824c17837a03bc0ae8c191596284c0b189cd02a62a7c16f832b0fa23054574856f1602325c4038331182e1ae430980a915f130660de80a71425305e0de82df01de2f8c0ae815f17de2c143e086a50bf6163c2fb8acb198629d260ac40700fd2a7e0ae86dd0db62c042b68b0284e7179c58041bd9426057c1988273153e1ae40de8a9d8c16182453580ad152906f60af8273153e284c54e8299094206f2606c6230d9106f60af8a9d0db60cc435b86b90bd617dc0ae8a4d060e058c4e188831102054c297833b0a9219542f387ed1536089c64b82dd05b62974535869d0d2a161c0de469d8cf231fc369427382ba057c526830702c6270c509852f05c209cc54e829909421a7460686970d1e128414c86d902a6325c3f6865318231884369469d82be05745f18dd118221b3c544815d02be293428786d902c6270c0a98c131536089c2048c970eea1fb434e8654982714bc19d85e698231b640af81631386054c29786210ca61fb464b8c0d843e089c52e924d153509ce34b82730d1e3032607c60d152930365f18c0b98ce058c0b08c0b0ae20052605c16302c2005a139c6d305c21b6434b815d02be293418381631386284c5f181530a5e0cec0b086210c6618e431b8a7301b602dc1458cd70d26179c2c38a9b196e089c15e876b22ce09ca5f1c6690da22f8a601c7b717ff1ea42344bfb82c605744e5822715c12fe60ae815f15c603c4542433f82ba057c19f4a0782ba057c0b08a0701e228425faca9d01de2c0a5f7c0ef09f62c12509c15d02be058450980ef14152fb636d82990942475a5f1c3310cd21adc0b1815d02be14bc5448bdd17b627945f18bed043e089c5f7924d17a52fb60af8a81066219a435b8bd709f60bb40ae8adf0a1e0c540b08a2502c6279436b815317da325c40a916f17ea2f4c3118bd50ad62ee4203849f0ee92fd60a98c970fb2058c59289e497db057456f850f02c228940b189e50dae054c14a8299162a2f542b68bd3081215c42ed8bb90fae127c3de4be382ba057c54483310cd21adc5ee8bdb0a5e0cec2f385bb17a52f8605b828b23e6051a5eec15d02be19c4336810297b705740af866b067f0cfc5724bd18a5e00a401883ee979f058c0af8331067607ac0f98023008d1e2616084d116da1af43c44bcd89ae10dc5e4c1e301992f1e19d833102be058c9584bc5845207ca5e1c44320752f062219222977f034c0a6477d8b121df25dec44b01992eee1de83a697670d842068362975f0bdc12a4bad85fe08a40f44ba98bde15fc34a46fd8dfa06da5d0c3a708160ea25cdc57f0bd61aac34948d782d207b446b47c7868e028c3e384d9173314ec21f4b97877e0e8a5c7c58524712e2e1b891c09713102c2f9922b0b8e10f25c3c44519c92e1623d83628df30d0c37c4b8386e6152c2bb4b7b8a5e0f2c5b94b77841601b25b9c16302be011a5b8c33702ba058406a8db501ad2d96231915c96bf15946a146e78d321b9a5adc15d02c2027c13d80d496b3058c0ae806e96ab159469c4b5382c605741f4806e96a3158c69c4b4f99fe156c67b4b4d968e2d2e2b2855d1a7d2d1e6d1855f1a612d0e0ae8161014230ca5a0ccdb0aca33a259fcd390aca367a59ec7110e492ce6287831502892cde17686a4945f))))) (q (q (q (ReplayFast.packedGroup 6 0x165455b456782ba057c08c8123098a147c67b83311442161c0de816306760b7c2b384ef0b9e27443078611841a0144942460f99be0574198833b158208040d78cdb156648f40f545cf8b7633da2cac33b041a16545ac801f18e1165619d820b0ba214bc1f58ce71706065466c456799ee05742dd8b068a3f048c0ae815f0232340c28f86d10ace19bc3368b068acf4aec56f451f82ba057c08c81231a060cc435b8b0515ca19c43688b10898b048c0ae815f02320cc4297833b098a1adc68185e715c22c043378b0a898b05740af8119024633cc262851f0d7616540fa86d319ee159c2f786970b9e1a4c3e487cb0b0a161c8a886ed19da337c95483928b2b05742ca8c131579165628f84c5024605740af811902c60cc4297833b0bce1b4c5708af30bde159c34b86930b0a161c1f7859519bd181e0278c708a3f1314091815d02be04640b183310a5e0cec510868f0bce16142c3869715c22bcc66f83ef0a3e2af42cac06d035e007c0f78ab08a3f33b4679816302be01a428f83ab008e31c228fc3930b2a1e02262c12302ba057c08c83310a5e0cec1e9851f0ace28842f38cf70b0a161c5808b0d0b9a33b455e8391041a131457645678a5e0cec2f3815d066222ac4568c211615147e1e9812302ba057c08c852f06761a5c34785e719ee1b4c58085ef0d261614676839107b62bb464c84c5879e007c5ac41bd82ba057c297833b037a179c52741bd82ba057c5268a410232048c679852f19ee06f4529866f0b1a163c6818a4514721a3c36985ef0d2616142c38ced079e337c01d84c507a60f6c5ac8c98898b058c0ae815f0a5e291c82883ef069707d403641bd82ba057c08c812319ee219443183310d6e1ae434e85bb14a9048e262815f024606f407a816302ba03cc4d98c13149e102411386dd10ca0584501886317c614ac19b83310a5e147c35c8a5309da0b843038a890d1e0c246e88dd90b1a17045228a470c1e126c24a849f094229245258a4314a20d2c33385670c6a460c1e5460f82ba05840af8a030a56054c3b987750fe20a2c14c86c9147e294431092368c0f057c09181bd01ea057407983310d72294c27684c502c626cc6098a4f0812089c36e81530c0e18363dc86f300fd181e0af815d02c2280c24a84a114961b0c528451f898a057c09181bd01ea058c0ae80f31366304c5278409044e1b740b08a0317c6054c2fb860714a613b417086a5100a1ef424d8495094229245258a510c1a1b0c51e8a890522147a303c5f7098a057c09181bd01ea058c0ae80f31366304c52784090dba058450181530c0e182c3098a5114920a6425084e924961eda303c3310d6e13140af8123037a03d40b1815d01e626cc6098a4f044e1b740b08a0317c6054c19d8a3d05b60a443038a8914420c242c3832b192e1f4440a86cb0b8628ec10680510e29181e0af815d06621adc2f581631366102443281611406218c0a986d30cf218842a286030c0e292452884e917d9131609181bd01ea057c0ae80f310ca05845018863066213f428084c7098a13fc5258a89148e1b4c368863d13e216142a286930d72183c3088513949202b451e41bd82c60574297833b037a272c28984090bce2b82289c52f0676179c0918a070a262fe4250815302ba057c0de8a4109de27ec4548a890a021ef43eb816313962b842dd8b249153048c503851317f205740af81bd148213bc0a988a90da618845f64a6f839e01fa454c12302ba06f450384fd098e131427f8add15b2057444b815f1482226419886d30da218f44f885850d26151435c8611115127c629783eb08f636ba39ccc7f0d721a4a289c9fb02ba06f4091815f13e21ce428984fd0a022b743618a8893f705740de889711322f8c0af83310dae1b646218a8918422b9239cc15d037a048c503849f15aa15ac5fd815d13e2058c4e58571154e0a5403f87030e7206324f8c15d02c6272c4e6c409080e2b842b58ad48a27048c0ae815f037a290427781631396054c29281cf0a262b842b6856b154e2b541118c148a2705740de81631396089c28948a9814e2b12289c15d02c601fc4e541bd8246281c0af833101e206f435c851317f21a7e304860b14fa02b4533451382be048c0788c130a0605742898a890dae0cc40de86b90bee1adc5108585140e0a6425085330c9a058c0af89b9150610240a9852f0ae619543f587bd09d613a453c914b14f906f60b1815f024603c44dc8c1315061024113815d0a262a2436b81bd0a06281c5f18153067e1a3c2768dd118162fe414c84a10eea1ef434f87eb0ca9144e0af812301e214bc19d85130bce2a0a289c1bd024603c40af86d30da218844548bf9139a13b454386790a2527360918a0702c6057c07889b90812140c0a98bec91531b4c0b1815f01e226e420482270dba140c503815d02a60cc40b08abb0d8629bc06d8a7f016e0a2c66484950cae1ae46689249067d144e0af887310e20cc427684e9150e29f430186b8837b058c0af812301e226e4503815d06360c5409d8137061a2a245378c1315762a0c5fc84090ebd048e0de852f0676048c2f38bd284e7143c4fd413fa2fe1952091c161037a28941398bd509420a64289815f1502058c4f2815d15be054c19888a925921adc35c813f0246049209fc93d127e057456f815f062a1a745444125827e102411381250ee9) (ReplayFast.packedGroup 6 0x37c2f48ce319fe0afc5ec86bd19ed037e03d803b0a9e05740af8119097624f449f83af0a8a16642cd80df165112ee0ae815f0232340c0ae815f023212ea1d7c03b02ba057c08c893d17b22f4c49f85450b0233b467b85c30b82451a03dc15d02be046403d8ce2875b00140374123844e1024405407b82ba057c08c8d0300b6048c15f803b02ba057c08c8c7100f6079466c41bd8b0200941e083a680f731c40b1815d02be2cc452d8aab009e143c18a84ef07560f04676917b259e0ff403d412382ba057c08c803b01be31c41e48ce681bf07240b1815f0c0d016e0ae815f0232340c02d8ce302c6057c0b082bf135a26e405389d880b70cc40ae815f0232340c0b1805b0ba605845a48ce3057e26b44dc80a913c5016e0ae815f0232340c0b1833102c2270c4d889e513f219b44fb805b169202a44f9405b82c2058c4d8815f1386029c4ed403b8a5e057c3c08163007607240228025003e037c1f7815f007607243c0816302ba0464091861119be01140128ced009e0eac1c987830df6007c64c863513c206bc02d40df82ba057c08c81230f0200ec0e48163008a007c64c802519da0f6c67b403b8f0218d4308815d02be0464091816306620cec34e81eb00760eac5b98025003e33b464c8ce70ab2037c2ca89ef07b233a45a28c4e81bf048c0ae815f02321e0401d83ab16e60094676839119e60ebc1d68635037a30e40b181610b2a26f44d780df13c1165601d878107562dcc012801f0a5e0fba06fc3070a060b7c09387d50e462e8c06f814280771e0431a812302ba057c08c81630076277c4f58b73137600944548cec80770cc431a812302ba057c08c816300761adc68185950da2174e2e9866f0cd627a22e9c9e70ce228022cac12302ba057c08c8d030c6a184466f816313ca12ee15f8ce280771a743088331067607ac25d85d3007618d40b1883502ca16142ca86d2807712ec34e8781007618440ae815f0232048c66f8ced072a1e2c37681b319ee07d40b1815d0c7a01b464c45d38c6a048c0ae815f0232184466f8163066214bc19d8a2113f2179c67b85850baa27d225dc6110c6a05740af81190246337c25d85d28bab29c467645d382c6057c4dc8161135a338c0da874322aa029c12144bb837a140c3348635024605740af81190c22337c0b18161060e12ec4d584ef05be227c09344bb837a140c334869d0c220cc419d81eb0c6a048c0ae815f023212ec67685851442174c27782df024e13543d587228ba733b41a383070a0619a40b2833702c6057c2e984d50f621bdc0a180b5017202dc4e089b70c820a022e9c16302be0cc42768c21138d12ee3088331067618d4091815d02be046466f833702c614bc1c783cb115217542e984ed09d212ec4e389bf19de112435c45d58566338a2e9c8a9037a140c0de83070c6a048c0ae815f0232184466f8cf31872058c0a9852f06761f2c5d185e719ee271431e8a710ba617545f089c90ee626dc36984950c8227023e5c12302ba057c08c861119be1f2c0de48a9837a0c1c281812302ba057c08c861119be13bc16f81270e462e8c3e5c7cb02891a763c08635024605740af81190c22337c0de8163009e274c4ea89b507560c1c281869d09de0b7c0938669113f1c8c5d187ab028a13543e5c63d19ed1e06091815d02be0464638469d82c60cc435b8d030cde275a31ac12302ba057c08c86110c6a0eac0b1815f06620cec6388ce7009e07ac34e8c4e8c6b05740af8119024606f40b1852f0c6a072466c8c71009e011400f8025193233b41e5918b00aa05d41c987870f42065419b83310676336c2b28ce90ac60dcc8f88cff0df2115c23d8441084a33ba34ec16302c219244d08b408c6b048c0ae815f0232184466f81bd02c614bc31a869d19da0f3c967878119311a760ae815f0232048c308816306620cec34e81ef13ba339a3e4c16302c2069400a469d82ba057c08c81230d3a31c239cc16302c20e1c00b469d82c6057c0128044869700ac0b1815d069519e60d281748c6b048c0ae815f023218440de8c7119be2dcc00f802519324b3c676461182ba057c08c812302c633643e18c708b9f152432b85728acf152432b85748a3f161c0b48aa0898b156c67f41bd824605740af81190a3e159c0de84c5068e19e419886b90f4e3362262c331037a1ae42b3851f098a05740af8119024614bc2e78cdf02d218d4308869c8c6b058c0af83ab18e2013c3e18bce8c232c6c44f45cf835a19dc33c83310d7217440b1815f0a5e1b4c2a486570ae618442e781c919b231c43d38b1b009d18460b1815f06620cec1d58c71009e339c0f5816523a5173e67b81ad19da14bc31e87391932007c5ac8b7b06e60faa0dec1bd0b9e0b7c2b3851f098a05740af8119024633cc0b18cf70da617bc34985850b0e33b466f86110c6a163431e8c990e721e0600f8b5907a60d2c828473982ba0cc4297833b079e07bc556463d87b6080c828463582c605742978b05139e13bc942805107b60fbc57a461185be058c0ae833b0b1e06bc58289cf157e13bc308460f853212848ec45cf837a057456f84ef112e058c4e588990ace147c262815f0232048c6798cf70da616542c285870cf233b466f8ae505da16342c7917b07b64a122cac5ef06621ce22b3c51f098a048c0ae815f02320cc45108cf70b0a161c2b38ae70b86)) (q (ReplayFast.packedGroup 6 0x270c10f8a5d0076016c54082270b36169c54684f70642162c38792170d3e1a9a09dc135027a1c14070413982ba057c0928a4d02c2282c0b189c315022204441805b007604ec09c8051026a014c02a8a65152616a40d8831f05b629ac28c834b0942038401d815f024a04ec54081b100b60b7452e85a50b3614842c587130fa617720d8c15d02be016c01d81251106220409d813900a229340b189c300a6299402a8a930b522a2436b82b5027a04d4540830702c2282c295833702a618cc1a581b10ed61c943f887110d920384310849b0cce182454a463389420a643ae45a98a5e0cec368820d07de06b42bf8bd1074d0ad60af812502ba293402d813b15020c1c0b08a0b02a60cc415a41398276057c0928a8100b60574526830702c2282c0a9833102720ad633482b50d6a17dc3688a890dae16a41a584a10532492c39245a18bee195209cc13b0a42057c0928a8102ba29341838163138600ec295833702a601f43e881390b420d2c33381b1162e2e6c5358c4305b60caa2d0c15f02c604944e1852102ba29340b08a0b066e1d7c05a80b7050229ca09cc15f02c604944e1852100fa1bfc3f887d115020574526830702c2282c02d86210b420d2c3af80b7017204e45398a990d92190454445a18276057c0928a8102ba29341838881110600ec0a981b10b420cac16e82db14ba29ac2cf85ab0a3218cc2a245a182be049454088811106016c01d815d0dba1b5c621859b151215fc33b85a10a8906c60b0815f024a282c145829114e629ac55d8518827714840af81251502016c0ae8a4d060e058c4e186a90a221a7c09d8a89036201f437f87810fe24a7a3c0c69f02be0494540810305c21b640ae8a4d060e0584505803b0b1614ac19b81530e021f4490b832b0d460a642fb8667069506c609d868f02ba057c02d86a90d3e049408184f3152a13dc5758a4d02c6270c01d852b0a5e014409a805519ae2a4c1f883ef16860ef4227413b82be057402d81030d5213dc5758125149a058c4e188830276014c53286d3183a1b442f781b0827704940af81030d5205742888a8105c21b642908a4d060e058450581631386054c5f08a7315760d2c14c813a8d53040c354869f8cd205740af805b0206049434f8a808d53057c0928a8105c21b64290815d149a0c1c0b08a0b00b600ec2c5852b066e054c35387fb100a201c3f88c9705160a641488a73069629ac55d8a890a1e1b243de86210936303c333452182be0494540815d149a0c1c0b08a0b02c6270c02d803b0b16054c290851b08061024575859b0b4e168c0818a5f0d521a9c4038c97052a0a6452c87678ada0d2a354c05b02ba057c334869f8cda1a763688a88824b016c09280a5142516562f786928a3300ec2958331162e182c5d486b482771dc4379807c824b058451285190696128436d869d0d3e058c4f2815d15be016c0a9859517a6089c2048125027604dc3af459582ba2b7c49e893f00b600ec0af8595062a2a24350c6d10da617bc8c8459582c2289428c834b09421a74350869f02c6279401d81530db6162c3ed865517ae1fb42d28c97043e2ca228cc69d0d421a7c0b189e502c2016c01d858b02a61ff428c8c3d0c0e2f4c2b6856b003a318228cc05b0ffa1a74350869f02c627940b08a2502ba2b7c01d858b02a6057c5cd86d115121b5c2ca8bd3044e049464b85190936201c5e586a90c122f5a2cac15d02be016c01d8b9b0da21654544469d82c2289414c834b052a2c54192856d0d391c8e2f985448d4317dc35046fb881218d2350c161144a1a840538b7e8d430cdc19882588d3f00ec19082e905da2ca45eb85a50d3b2f4c0b189e50d37102401d858b0c6b01fc3e892688c231aa420192808c0f089c2048b9e8bab057c0b189c31502016c01d821f044e29742d2859a8ba7168c5ed451388121ffc69444bb80b6144c503803b173617dc2c5815d02be1b44544869f02ba057c52083150a06058c4dc8161067e2f6c27686a10ff6200c3f887d30d92188469484bb1505144e01d8b9b0bee016c2c5816302ba057c0b080f301ea26cc3688a890ce21404184851314a60b8435187fb10061fc43e986c90c4234a425d8a4e8a2705740b0815f1406182430585128b5305740af805b00762e6c3688a8914262a745ee459b82ba057c54d80ef1601165632b816302c212ee2b6856b003a319c63286bd18b90d2e02d834b17a9040e02d815d02be040a1d7c52b066e0cc405480a704b211445be434b82ba057c5fa411987e20e8202dc03b02ba057c08c8c7100b615fc1d785ef0d260d2c0b1815f000a12ea1a5ccf70bde157c1a58cda897701142d68046875b00941d3434b82ce46420d8c03b0afe1a4c34a8167035b15fc2d4919480f71a4c34785ef0da501ce3b3880680b705740af81190076016c66f8b3318e1016e0d6815d02be046468183310da2016c03d86b5075a0ebc03981b10ce212ea039ccf7066e058c0ae83310a5e0cec1018c9900e60d2c67683eb00da132c0008cef098b17c423d843e897706c43378b74875f05740af8119169d0eb60ae815f023233dc262815d02be046467d8cf71872054c0b0862119c60afc0d88a2517ae2f6418982190b86080434d8bd319b6060c307856d17a906b60ae815f023206b419d820b19b2192462740df82c605741d6407b82ba057c08c8d0300f6) (q (ReplayFast.packedGroup 6 0x13b427584e914a62914524859d035a180c35a413d82ba057c02d813b15120494081813701e6058407a8a030942218c43286db007604f40d88a7505ba073c27684eb14a629140d686d0839f201c2c5815d02a6057c29286a70272294a0d8c15f02c605744d98153036214942018409148a169c52741b182ba057c0d8413d824a016c081813701e605740b0815f01ea280c14c816313661b6c01d8153031a29d409e81b189da13ac52985ad148904f602d815f02ba040c09b80f502a6049436d80f302c626cc0b08a030532063453a813b1512218c432803b027a294c2cf85ab232a1b420c6c2dd043e325a09ec12500b6040c09b80f302ba05840af80f514060a64250816313661b6c01d858b02a60b843538c97100a089c10f87bd149e29d420185a7148904ee092805b020604dc079815d02c2057c07a8a03053212840b189b30db600ec2c581530ce21404184813b14a613b417086a7100a201c3de8c970806102410f8a45149e169c53a413b826e0c24081812500b603cc0ae816102be03d4501829902c626cc36d803b0b16054c09d84eb148a168c2d68a4f14ea0b74303413b8076016c081813701e603d409c83090a0219c4092815d02c2057c50184a10db6054c3b987f1181904e60af816302ba26cc2018409148a168c5274137820605740af805b007604dc5cd813901e21b44544850102c6272c27785f7024a281c25086db02a604f420187bd0fd604ea09ec10300b604e4078815d02be00ec09b854f1736225c44c86d1151214042778125140e128436d8ad7027a16640538ac5015215143028ada827b05740b189cb02a62b845fd84090c1904ee3118b18827305740af805b007604dc5cd86d11512040c520850302c626e42fb8125140e0a6425086db0b16054c09c818d150604ec190821f14b6169c2d28a790c220cfa09dc15f02a6281c0b189b902ba2904281818d15060c5409d8403027a174c53c418d844e102409d413982be016c01d81371736040c27584c1098629e46dd83bd1b3104de01d805b02060634276833f027203c40af8163137204dc5418409044e21cc4388125140e0a64250858b02ba06c4028813500a601540708a6114f61c4c2d487d3151216ec2ec41b182c6057c5b489b8831b058c0af810300b604e407889b9026e2a0c2818125140e128436d803b0b16054c289413782be040c02d813901e2140c0928a0709421b6c01d8153036204dc52b818d0a4a1ef40e78805056a0a5452d42b58362057c2c583370662169419f87bf1b42299a14ac16302be26e410f807e831b040c02d813901e2057c09b8a5702c626e4203856f14ed04de01d805b020603c40d8816302be26e42818125140e0a6425086db02ba054c0c6840314f2168c19f81370cd219ac34e413781e2057c0b189b902a6281c28181b1031a100c53c85a3067e169c52f82230b1604f4353813710021c4407041b182be13b4275833f0b4629e20c6c223027704ec5da413d82c6057c4dc858b02a6146c2018a790b4e168c52f833f192e201c353413980b6040c503803b0a56058c0ae815f1396290409c8a89052a06c4201840915ae2b842d1868f192202a41e4845515b504e60ae8139154e058c4e581250206016c01d813d0806102456b8ae10da61b442cc85a30b2904f6503815d02c6272c111815f148213bc44c889709421b6c2c58153066229bc403852509921f0419f86b50cee464209cc15d1132225c0b189cb00b600ec0af813917f6087c53a85a715ae100c35082948273040c0ae815f148213bc0b189cb024a016c50384a10db600ec2c58153027a2a24280818d02722b5214ac05b020605740af8a890362140452084ef024a281c25086db0076162c0a983310f7a20143e0833f0d6a15fc34a85f3075d06c619886690d6a2f6a09cc15d02c6272c0a9856f02710636203860c827b057444c88970d4200ea09cc51315c10496081805b0076162c0b1815d024a03c407989cb15c604e42b8856d15aa2b845fd8d2906321f5a09cc10300b60494078815d01e62a9c02d8103024a03cc0ae80f102c6272c1118ae30076162c4e6807f02ba058c4e589cd02c2284411187030fa21de43eb85dd15c215ac15a8ad4824b040c02d803b0b16058c0af813d027204940d88a071372063414a8409080e2a0c2b58a76852b058c0af89b914ae088c18f807c831b058c0af89b914ae088c14a815d1482162c028813500aa29ec1a58a831a521f6439e818c8697058c29781610ad600741f88c4b064b12041b0431f82c6057c4dc8a5704461c0c3e887790fae1774541856b14ee0ad624f836c8363040c02d816302ba057c0b080f51366280c51b8295044606c4527856b003a290c62e82b50e76063215ac15f02c605744d9840702c2280c24f852f0fa21da403e836b00a20d5c1ee83f1148d06c60ae815f00b6040c07a81631366088c34d41258076162c09282b502c6057c4dc81b115050ad6081805b0076162c0b1815d02be03d44d98a4f0363089c37d413d82ba057c5fc80f514a104e6081852b066e12ec333412582be04942b68a84824b040c02d815d02be03d42b68a508207016c0b1815f024a2a044e181390446089c52c859b0ece049409c815f02c6270c1118a5904322994192815d149a058450584a10206038405a80b70eee29ca081c12502721754081815f02c6) (ReplayFast.packedGroup 6 0x434253fd1150abe4232536c45f07ae29b253ed0950aba42aa53dc6ab0b5d29e62af907a94ef156c81547db837a0f040f287db097529d614e827e94e717ac8bb4a718ab641823d8c4770f61202e1018b608f331aac30e405d826a0172062c7990c660694062880a94df138401d4a6b832a05d2533c28124a92996126905893db157c73345838b0627b2372c4cd240a1b92530c3e3019919d62e6867494bb0afc8a34a5b8f4611b252cc6571421295e2b88a1093db00040ec89ec8c230cc4169861094ab027c0a94a53899a427a307c24d0c1d29462ad90769427284c2af8563224d284e509909a949f293c2af856321ad293e836855b20dd29362b1855f2251280e1368a029473113c51c4a4b9ee6027c7e54a498c2a0bec12a4a478ab63c22522c55b2039290e91e833b0419064e3248192948317a451c4a3fa2de051c51ec6f7102928e632b861a946f2c4c505c79f14161e92515c1d702f1289e2f48a258cae190a3ccc1a506fa1e644054a2189a20e5250ec44f0c351e6619c85788acf0654008818502ee05d43bf852f066e096492685670501064e3cc8b5703264a440bb8229166a01e250cc2bf1f9d28561f481f0802348f40ca8177002205d24ffc24d13fd284e2ad909c94231b443214a0f9466075c3ff49f98b0a21ca0a9c9f902a6053a505c741140f1d6489c4a039eae09a47e646978d2e280a502c2bd0582407a391c5850e45280e123861c9403157c88c42d5849a411a0a9c2d513f201ac0a949f984f612044fc832493f71b4432549f9830a0c8406d49f785de096230fc6530c3e0daa4fac135057a1bf24f9c3c7019927c610181b693df0f9c06649eb976614d45e6472189ba06f207cc3950e4203e24e0c9c104890c6618c801893d313741d3435b8c6615241ad49e7a0fa157c87c49e58abe3af24f1c35b0c6527862af90e893bf43a42af907293a33fbc2af8fc48987130c4e849db87d2130c50449d98abe3eda4ebc55b1f75275616090c893a711d43d849d195fe0fa450249cfa06e02847af49cd8756318a4e5c0b101ed1e461b687790f2127262a685491f71016e02d89c798020382454c54d115127162ae90de856b08dc15a49c388862bda4e0c0f90e3e1d5a4dfc2bd049a090a4dec4dd075126ee2b29006937343147f682bd21c526de2a48d8e936b020402249b3857a06d24d8c19b030a32140c149af8aca26b62ae90849357411449fc55f2005235e04092d105770aec00c48ad845a01e2454c54b113f157481c40e581ca039c2598018910747bc022435b83e2066c0c1818506960d6a440c47d06c121ce01287d5019a0f8c1d24865811e0fba41ac23504760122405c37d0035200617b81ea8fff057c0b180448ffb0bbc12b47e989961b9a3edd1dd0099065e19a8197251d1f661c480188fab0eec06647cb833606123e0c57d00911ec61bd83608f2f0bcc8f747838da219123c0cba101991da629384548ecf2de456180b914311d7e27b87bc8ebb3bbc77983d71dd91d3e3a78ac9016e28723a8ced91dae0af4768474f817a02ec507473b808e0bf4024470f88aa10ea1adc35b0e1e0d6c912857a8e270de41b0470f845e15ea382c6f70fd91bee35c82cf0d19079e0f381e100f115a60c285690c8d18063a886008dcb13341ca46c18336006a354cf150aba3c3a34fc69f1e291a6e34d8ef68d430804790469f8aca3cd234ec37908ee0d8234dc55f1e091a3e26683968cef135c28c8b89075118ce1be83608c53196c3214623848a19d413086bb0c951846271803a8c1f0b0426791608c1b28141d2460782420724026460582b6181a091c15b0245180e0ac860e866712bc19945d582aa289a2e9c4f91809092601082488b7f14043f44137860604da2ddc15b163914a616d85288097008c02545ab942a0e920d8c40b0361049610d81248b53059446b445b85d6116a2cfc6e5209d0ae62a582b88b3b0fdc5db431b82d20c6a02dc4a100b5166e27d8b368b3316045dd459587062e1a298c4a11631148605091a68a3700945cb45198b0a16fa289c0290c5113262a686c0898f13ec3e042958b120a5209cc5530271130e0158b528977154c59644098c922bba1d7c34314550d2e2538530868310741a0425d8aa2097219fc02d25990ce61568338864312cc932431f8ab20d4218dc34722e90c660058017013e0aee15480e6856b104404c429580620e9a0e7c345254906c6293840d06a20d3c2aa8450835b11248e0418d866a09f20c0c4f10769054e13d904e827b08a4104413b854a096209cc1e502e904de16d82890ee104962e285da820708ac0c0820880f70cd4197825480b70a64329403b82ba057c01d805b02762a2403d86d10da615fc2ca407b82ba057c02d813b1512040c09b80f501e600ec09c807b098e1454288812502c2280c14c886302c626cc43286db0b16054c368857f0cee06b42a28a450b5629d40278c81076a1b7c3cb8c770576063209cc6690da101ee0ae815f00b604ec5448125020604dc079816101ea280c250816313661b6c01d858b02a604f418b81b10272294c35388050f7a100c2048a45149e166403d86d0827300ec09286db00b6040c09b80f301ea05740b0815f1406128409e831702762a240d881cf0e9e0aec18d81631366162c0a981390f721f4c0e68a750b4a34a452741b182ba057c43188650662)))) (q (q (ReplayFast.packedGroup 6 0x28a206fc16b1452058c0ae8331067601bc06f8027003e2fc40f785ef157d01a65a6816b0ace11ec1b18361086628a429783ef247a01a46058c1c8acf2d340b58a2914de0d142198c13157e2dec2ac842f0acd10ce2f885ef182510be0ae816114aa120406b416d88f645c20b5ca2902ca290c533816b22fa2fc20b5ca670be60d245218a2906620cec6078a670be60d245a68a431452072419b816302ba057c198833b02c217d45ed806d00de0b3c5a18c2903ea0f4c01d8abf181a0a04219842f03de19fc0c2804702da05ac1d58c270e9e30ac8288d49049a3562533cb4d148628a419b8a6f004e30045334c2b9ace09346db4c0f803e303a614c16506620cec1a29145181d18f631e8cc498032d345f18a2902ca30040054c27998a414465b4c258ac235d2521ca2914862d32610c3ab22a52fee0ff8d5496bb2d746ce8bfb1b452d761ec83dd1b652d365ae8b4c983b2fc42fa8c129833027c08b4c178142300260acd4f1b2a49646c24b5d96ba30525bdc331067607bc0108b7a982b058c0b08d8913423172609c33105a2137c01d4a6f866229ba5aecc191826305c0138c148beb05740af833101462d742fa4c1998260cec10583451452058c0ae8331059e00ec27284e10be62afc0f78c15003e01b260bc33b0416058c0ae806d182b157c64e4c138a5e01441f7835f06e6157c6964c0f957e07ba606ca2902ca0cc419d92830a8a07bc2ac8b7a98170d14514816506620cec8c8837316f607ba602cd351a72133466d4c018662027c5374bef866e0cc419d8c0094530cc419d81e917de2fd45144c01840608148c24bf582c6057c000804694532fbc19d833103d207ac0b1815f17ea011c001800500422fc42bf8a290a892fee1eb83db194928a65f885f309c22f620d9ca2903652fe60d5857697eb0cec198854703d52fc62728bdc97df0cec19881e903d60f246864bed83360052166c15d02be045c08a82cd09bd29be1678a6e97c714ac0ae8161068a00241a480d501ae09ec24141bb837600b4537474786620cec3a34be18a5e49cc1e54bdd80760cc41684bdb82c6057429783eb00dd18f66668cb70c7a32525ecc52b02ba0cc4297803b04920b3a5ebc2a902592f562a58578945f28bc00e4bd3895a10ea5e8c4a9095e10ea5e7cf111e2a0f5c787416d82d605b430e4bcd85860afc7d646798a9a19e25e5c021004a13925d2c2fb0d692dae06c814c9013191c36747b5854a039a3d6c67d0d9d1c26283866d0d92202435246cb889e48bc22845db893a1c2403e4523868e2e921f0c39109d61ed43d684d48317062c329436b86b20daa194c35907c10c762918329063a145c2e085db16d61b2a423c0c702a1210e2a981748e7b213c42188470015062e0c5873d0fd92f260b3827c908f21040d788449087210c0d78846909f2134427800a97770bf40f44bb9846207a25dbc23303d12ea621184d2973f15640ba4899912e22640054b9ba43219525cbc22d03852cd620e8b34972b35fc2218d8c9713008c0eb81be833b07440ce8174970f0be412a4b7f85fa01e4118823300292df61c391c09577153455d4b7985f204c25bac2f923dd1d9e14f876696e70a7c5f84b65853601e2307c4430c1d1d9e2548bf08e9f1d3c3b34b618a960dfc2bb47df8fbe3ef47da84cb1f651f7e3ef84d1099e41325accbc907e12d5e8568fcb09a2426a529ca53214a3f24268909894a7294c26784cb1f8d294e5298fce96a70e642724b4f806216240e14b499f9604d47b94b45a106110c84344878916121c252835e968305340364b3785b60a3c3b54b3584760262598c22f00f12cb62d985af05fe1ad2594c5ed089210ea58ec4a30f012bfe57f91c0963710542b94b198a722c5e2068b15881e15ca588c9690b522c362c78964961715e4583c573047246fa331c663096a09fc06c4b05974247d2581c6170c8e0be414d825496030bbc12a4aff8e0e0d5257ec29d03552bee29c82a3054e15e2482c90512120d644864af98b8e470257bc165006d2bd60b381651ff92bce0b38a4e95df0efc1a84aeda17e08148324aeb83fe080c8504ae991f223342c788fc95cf059c0054ae583fe081485c4ae3805e00c47d541238dba048a302c6dd0c09175636b85d4941f008c5074723868e1c8a570c34715f919de2c28676950715945414a8d8a922a322c1c5530b0504961fd8124835b15540d649e9805e27a24dec02f13792b7e2b18ec095bb0a144744adb857e425a56cc1ff1919093e1a3824e95af17ac2bf854f039d2b5617882ce959b0df42bc4acb883249324d9c2bd04861d4c3a089b2959315748034ac5958a152456440118a9a0042564c9e30a8e2b16319837d033615e4253848695830d1c0b38ac0958707d41308d18958316146264a33804628ca127c169049d07760b481dc957f05948c84abd83fe346255dc1a502ed2ace2af900c95631aac8d042778b0a002413b925e8fb700043ed4a0f8b0e283a13bc011032a09dc19881770f4e09624f4c58513d126f62c289bc949715745254aad8946191a553c415154d2aae0c48576955315e4553c2390bcd2a7e22f8424953b15748564a9b8aba41da54cc55d21512a56863855f20cd2a4e2af90c6951b17a432b86149513110434bc5e922aa1fd412186970ce52a1e1368b64950b480c84a8a838abe158c88f4a81899a) (ReplayFast.packedGroup 6 0x47c2124c03902be058c06f89dd0f8601a48dc851281bf31cc3e48c44807300e42978249079a0b343ff80df003e159c651424982c6057c12f824918f9097e63e8039004a0f0412f456780a2058c0ae815f067605846298d0d0f8619246a782091a5a07fc51d80a51419037e01d816302be46e43ff8ce7003e037a166cbe100d1097e5e387c918a509263e18d0c8073058c0af8249007231f2124cc7d02c6057c0278047004601a20ddc54f1561037e09a8ca28077037c01d83ab03762fd463641bb80760eac06f825f19a218442aa83550bde17d40b480df0c22097c66883430ace11240dd82cd049117d606f85670be9184606f8cbc8bdf037c01d83ab02c6057c2f745f580760eac0b1815f00d217be0278c6c8acf037c636803b0756058c0af80388077037c63680df007633140b1815f13ba32f2089c5ed063500ee06f825f19a2058c0af838f0ace01a408985ef009e1844344863d0afe1ffc00f85f50d0219fc01d468980061ffa31ec5eb0a5e1514550854f0795184600287fe8bdf037c63641138ace2f742b3838f17e2037c0ae815f0972137c1ca80a30f161bb40898115179631b2089c0df17e232dc0b1815d0562044c0db81f50bde01b464a45ef81be080c666456781be058c0af8c6d0f8632c212fc0df066e058c0af83310bee17bc63685670f86097a2b3c16302be037c63685f70ace0094034804f0756007c1988cbd07921ae42fac0df1992331464a8cb70a5e0cec666863d07de179c10683db040630222b3c0df02c6057c3ff8567197917be06f8cbd01be31b4658815f02c627742ac81790f8601a22b3c9dd00d114ae51a81408a27058c0af87c313ba29ba13bc5ef0c8d05ae0ec884281bf05ac06f816302be31ec3e18d0882d7037c0b58277182e2f6463d44338da62e3a217cbef17f509de0b5803b02ba057c19882cf04ee30620e7c55f0ac637520b5c0df02d6027c0e7806902c6057c8dc8c7a839f136426e8a4282d7037c0b1815f02d629bc0e789dd1ac1073e06f8c7a82d7037c5a18d63014205740b080d708fe309206fc0df02d62d0c050815d02c2073c06a827b1b56156c6d141cf82d6028419b815d02c2073c06b42458a9a29aa06fc16102ba05ac05080d702c62d0c06f833701aa11fc13f82450a56058c297816117da0e3213bc331005e00c416740df81be0e1c13b40df82d602840ae816101be035a13bc16b014205840ae80d702c6091600b80df82d610842b080de84830ef44d441cf81aa11fc13f416b82d6073c1208b5516b60914308416b8482073c0b580070012027c454861117d62b84537416b9436073c0b5824104ee2d6c5af4277848205ac0e7861116be09160ae816102ce2f8c13d80d5115210ca120c16b039e0d5c295815d02c2120c21780db04c217d404f8245048215846ee424184ee468c1ab816302ba0cc4297875722be090425c803b059e144c1f842778ac23712122c16b0a5611441228d81243a315a122c1cf06ae10bc0b0815d0a56120c06d85f5013e1844454800104c22f8c0b3816b048a09dc2c283a50752151425c86890482159c3d287591a1a1d1c36f8d07057a468c67d4245839e0d5c0b0815d0a56120c06d85f502d6027c13084e100760ac4122875722be09042b08cff099a36e22b3c16302be09142b3875713ba457c1208d808acf0cdc198833b048a1d5c8af8c83048310a4213845f088637720b5c1cf06ae05ac04f85f502d6073c5ad8b4a82d718440e7835702d617d4308816b02ba058406a827b0c2205ac2a485eb04820c6c270803b056205840ae80d708ae035413081cf0ace1594602915c848305840ae861102d6035c22b80d504c2073c19882cf007612e42b3856522ba336c15e8d2682d7073c1ab88a9048205ac217c52b066e05740b0848304fe036a120c009158209020b5c009000e05aa120ca73182d073e4d0842f013e090400480070492073c696855f1b11073e3088009000e17dc51489b70c2217ac539874f039d2686217809f0012001c12082491af517d6295815d02c24942217c42f0a5605740b080d501ae120c13d8b46885f09042fb85f502ba05841a28b7101aa035c217826108ae26845348ac714ce2b5c5958d7d182a26dc5394b2b8b0a1e9c6864ac782ce4602534c167068a05740af8249229a29a408a8c1f022d29a61a28167049215542978a67005e0d5456b83ce934305840ae80d708ae03541308b7102ce0d1412085f50a56057c198852f0882113c21287a50eb209141588249229a0454595802f07de1a42124ca290c2109064d08241049a34746d3876f1915090604f85f50a560574297816114d2035406b826108ae09043ab915f085212e41248c8a94d3027c50dc15d02c203545d580d693430cc419b82590a5611442fa815f02c2268467d824d088629a40528a1a934317d44d0824d1b4e093468e852b08a2363c52ac3730df12686198833704b214ac228816302c229542218d8f1b4e26846304a5582ba057c5348ac701e203bc8b045f59b3e17d42178a5494cf18440168a4294ab37142ad8dbe948718440ae815f0662304c168802f022928a62aa8aa114e61d3e2c28a6e8beb17d45a88dc48beb36041b983248acf05740b080d501ae09ec2408b3e82d729cc0b5443397d605ae5708c1681bf319423f8c5680d30cec297806907d6037c1068b4d247a)) (q (ReplayFast.packedGroup 6 0x470a1a7c3ab0b2616d41a78eb495d73c4c575906a987f08141008f26987b0bbc03c459987be15442cc810b048130ee22280cc8fe70efc19b41bf865e083c0df467589960afc4fe84270f3e1d043f98675036d30e631888f4986f12c4611c40d0199199660f80cc85430a8429c82ab0cca308a150c2a10cca033261ac8ad120130be6178e071c2130ce112821d11c130c647889750b8625ea606c53f00060ea44b98c0d15a11cf600380030e7930be0b38c1304e2393a616c91f02fa23c2615c20b00e1198616d82e7128919765d3814685430aac29c8c2d054210742bb42a1855a0a9c1558c290cc20a84480865d02ce05a419a8c2a985b0ab415382ab1852198415089010cba059c0b48335083630ae10588231212059c00188e700e205f402b8df89853005420d801a984f015c5e74c17840223a2330c661180b0594456465d82ce05940b482ab05420ab419a865d180a230c60b856904161b4c45b88cb0b9a3892612c01b1159301660282ab0a72308e61180cc980b0aac15082ad094e12c400d8c049847103460fc40f0aed20fe40e8015118620fc45d800700060354446806f016e01546fa4c05907e001c0b280d9180a380a60ec8c9103a230c0b3800302ca05a446585c1041622dc0388c1980ae3c1260bc83f1176001c0b280d9118a30147b386310da6232a60ac26b08bf3e0c22f8f84916b23044648539000614fc02488b50b6616446f74c1384da09a471d4c0f929a106c4164a1b943625a2606c927121e08fc49e4c0b85820af4722449b8936127c4a74ac790da2b1c4854c0982ce05a457a82bf1c79301e0778f48980b22ec05d88c49803300449280b71149300605c80bb11292fee43a887f06b221e25fac0ad014e21ea5f8cf6d1eea117c7b84bef91a200f443742b7856e143c5f74a7582ce29d25f7c2bd057e28f60a18a3d0d912fb636e82250ed52fae284850f13212f8e2fe82930ca12f860b2825497bb11848944bdb8aca43b24d0c007000605a44d082d697b3059c0b48210972f15040038b9695e705a45794bcb93d62f1e0b3816904152f0e251847324c605325dec92506b2246a5d5c1690aca2bd25cdc22b04112e5e25584a508752dfe1e4835496f7001c5b8c16701ae2d9693080dc96bf15947cb4b5d82ce3dd42af8fa28e03100c27b807d0d4e485c3804b5b816602b441d4b59800614fc1dd83a516ab10440234b51934626142fe89149493150429c8165006e0a945244b4d800e000c49e80f111312c6e29c841316352d2e29c84b305522c1a5a3c231237d2d0e4bb835912ad2cfe17a82d094cb29948144b31928e17344754b2b849a3ee258ec165179a2c72593cbc3206d2c760b28169206228147de4aff800605940b481ed05e22bfa582c4d1058624f257fc047046607aa57cc44321792b5e3a2871f01ed2b1e0548848956305940b4823115612ae60b2816915630bc40f447bf85261efc2fd8b9a8b4b0bfc0b281690b4a08d40f54a818416239a539c16905a129be48a80b3130929ae0b381690452082a534c20911ed299e54090d494c73f5c2658fd8936b000c4da4a619846166a521c16905de0b4251dca351d620af473e4a3585860afc73d4a3382ca3a02514c1691d5a0af47534a1b926a25ac3368a1a943f05945c34a1b82ca3a4250bc1691d9a3ab415f8ea6941b014c43547c382d21f0c7ec4a09928a250c2fc893893f314e42bb49f38a7214fc0b2816903da16bc11a81e893df13fc1fb83e093d7059403d49dd865e0cd412c415f81ae0374257815e936f052406b49a1822e252e17982d092632ecc0664921860247ba456ce1b049a389a439c40b10870dfc1a847ff86a2102c3a747f789ca10fa3f3c5ed08921e2a3e7c34502ca19e42a681a5018a1f3c3ea424b86a20f1412547d586fa00623e4cfc30ac63faa3e1cff7057e3f8a37ec1ff0df91e9648f892100151e2e01c843a8f0325244a58544807300e457f4759807222b23a7c03915f11d1e01c8b308e7300e458e470780722c12371c0390f01171e01c85c68dab00e45b246c180722d62344c03916fd1a0601c88728cff00e44f940118072004233bc03914c1160e01c85828c9300e4519460d8072183231ec03913dd184601c89f88beb00e44f545ef807219da2d5c0390fa9079e01c81e68b3f00e45de41df8072077a2b4c039164d159e01c87068a5f00e4371451380721b52217c0390fed0e4e01c893086bb00e450f434d8072282219dc0390b3d0cde01c85aa84b700e412d424b8072092a0e5c039039506e601c81b8822300e4088410b8072042a198c03923e9041e01c810681f700e407d40cd8072033203cc03900f10b3613d8568849300e42e3835c81bf0ef42a880de81871f2c36080c3053e493a122cb9f0a9a0c7c0e7c5a70aed058e04c8c07172d058606b815f853e03aa0aec66d0fcd037e1b9834c80d30f641c9403b848e467201cc03b0e7200e201dcc5101be00e40af816313ba1f0c03487ff003e00ec39c8c488077037c01c815f02c627743e180690ffe007c8dc852f067605840ae820907de00ea0aec0df0072057c0b189dd0f8601a4122403b80760cdc0ae8331067634d466d91851a7e0f6c09a82031571058601c824901be058c0af87c313ba01a43ff801f0a5e0cec0b0817b0412073c1f7842f059a2d7450b80a514c50b3601c825f88f6) (q (ReplayFast.packedGroup 6 0x341c5328915069e233a683cae91a0a170c4704d058b22164c4ce4a6582ca2992680c987111602cc48b4cff8a82192c8db82a119fe2f22618cc31250e17342e2899e8eb725c4450875b12f533fe296800701ae0a8432b83328eb712442ea4123a36e0a842a0864b000e2f2406b81230a5a1d6c1994cfd80ee104420d8c0f1136256c51f88ec8ffb05943fe41238a7246dc15085410c96001c5e480d7096a048c1aa84510eb7150451241238a8228948db853f0a821a3432582a117921a2c1788d010a7216dc00380d7096a000c2268cfd19fe0bcc16581230aee32d42704123896a0a842b8875b024533fe25a82a10a7201e467f80cd0aee0e241cd4d03911e22c422d88629a0314e41b2835102ca40e267fc1a7073533f667d85e5019933ee001853f039648941d284e099f30594593898699eb125c248897c85e305a456a82f1021227cc0f38afe99db0bcc1674b6f89ee13e44444b4d92be227467a896a96772d3407980ef114d252636e86db1335048e4a488d5129e20a444d887512a2255427a8509091e164409146b1821e053a2f5c30b061e2dba0e9c6ab0a9e17ac30a81d30d622cec67643fb87f6177259dc2f7054e2cea67bcdf91c6e0f747194cf5892e1752679c13308ae300405e884a8aff222c4358a3f10f10e3629383cc83a71ac467682f70bd6153c3558615054e074c11a807883a717ac35586b10a9e18541538ced071a0bdc0e98078871b1aac2bf854f0b5e17ac30a865f06860d1c67686b1054e0e3467a8577071233ca67acced0d5615fc2a785af0bd6185432f8cf50d610e362bf85af071a15dc67ac67f23350e361a1834508260e32679c1e7079933c6117924699df129c0664ced837615fc2a786ab0b6210542f58c5d0c2933a623182711249339e28283f90db2319a59dcb3b04a918063008242870b0e1437c84af002d0e862c284d7074109061de8551048212ac1aa4ce3849a3a32670c6390d9d337e3a783608beb16240b483470be211ec2a285f5142211ec61b836099bb17c421f4cdb95460b0c56b4cd98e9248741c38679157606940208cd7803a3356152924e96672ccc7b947db804a05943ed800a966715743e78f6c885f154c599842f2515334e00f8081168133461158d4c84ef195c13e8276848b06941c382448747136401792bd074614ec1f1843d0b8e10fa667c6ab079d32861b98ca0999b053403747e78aaa1f9a662d053049a409a5f9cf9108863e325c0cf65049a3d72591c80f0f5211b206dc0db01b2027c0a743b189e20ec2386c7a30e192c865908b2305ba2e02590c2eb05ce0b845904a9786b2015479b43b187fe0ec2547c50719892a2e54b8a8b09e613d45474a8b952e2a2c27d8bf2952f13c427b84f9152d332e165868c9993056c3de4cc78c121132662c6d723c1182e17d860a9987168c1e54cc1922e242444988e7147f0c4451f4cbd814e02a44854b1f911e2c7c40f4cbb8dae46aa3c9c4f1092e1ee43c9843093bb08041028ed682e727740b94af995f2430265cc6830d6d182e153860b04ad32de18a86c894c329840934cb5986e0e92658c41501992cbe2b28af50a891e661dc80cc8d6317ac2a787988c331ac430a8b2f0c3132be1f1921287bf00ac2cf83e507bd32b61f186c0872f00ac2f740af858213441cb87870e3a455407b80af048532ae3e0804680f701ec36a4ca986de0332653c40d083601ba652d1c10b9e10542cf4ca387ca0e92650c54b06c21ffc1af4c9f8d3a0332299d165077e009429983a4993b12bc0664c9981b20e6c3234ac382ca483a0c2c46f0199060e0c28ac3030532563b68882809f013c2db91e71241324e20b85b28107007c0414c91899e13448654c8f8a4e0fb201ac19b0069322e23d843b1766078c066452985b608fc2948763058d322610e82e306550d4e25984af0a4e0d4c1e646118da21b4c1f883ef08ea184236ac2ef0da9321633d91b69707102c0664ae78962199a556c54b154318cc90e81f1094621cc06640c3895a2ab202fc585154100d60c18343070e48743a480c30032105c573805f006a2e0a641c3c90e913206197820898fb047c08b82f3026131ee14d827e8a7b006c92786f8838714f429b81c2812b08dc04a41c3838a070c0bc87ef045630f213cc2a104f2191a63cc151022d31de197833504ad31d629a84d918ea10fa166c53508fe0b3263ac5350a66136401787398e7210f2639c4d70879314e2838c52988f141c62341ef84720a7403c41e983de2afc0f44c71880e3142194c3f9065131be0328150947f143c02c85cd147d31b615481aa8cbb049402c83110cb909be364826f0ca5049e27d82ed024d31ae29384a7174f0d841f84b83845a026251ace79146a39f2592c5af175a16ca3f2cb39174e2c92155c54b229e2e0c15591e923e11c4625280cc8e071f9459243278e061bcc38887b9064e0382634c2ab00f1319e0ab84fb2502131a632c38319c9318e32d80cc98c319ec36785cf0d65317e19786d10d5e179a62ec65f0199315e183814498ab168c2f34c538c4a1b22628c053043201f25f1c0b70516038224cc49917c531360aa83fd00aa3132627c42309fa300a626c50d06cd312e07785090ba50ab615684b501d109d62dd877904e93126063814c988f18c4364440188021762194c5050651311631b91e8988712a40664c418816) (ReplayFast.packedGroup 6 0x192c8db82a10202040c0c088a51166141c36b82c71146123c199868311320c2436488130cb62e0c066889d07ea10442788cc910350cce24788b30a0e150429f81690cd21a5445382f5059e13a42118bc901da134c05a8bff0f5d0b1e0818101236e12b43048539170630dc06683510ed106060818101236e0a842a0864b0c42150c003866903022f2405a80d7096a11b41fe82c7170603341908333130e471407681228667001c06b82a10c120cca163c6210a82192c8db82a10202001c5e480d7096a11b41fe80b50a7e05a4334869519ba0bd416780ed02460b1a236c3f501990ff62a0864b236e0a840c08bc9016a055408086210a7e05a433483fd0d2a0bd4167874701da048c4c88999133e123c27486dd189d0ff60038541088210ec8db864b054206045e480d7096a02d45f581550206040431086690d062e0c066840f064213840768123147a26444a3899f09e2123c18386dd25250c860b3816907ca08420c0c10302ca46dc080860b054215043258621000e000c334818106020bd45e480b501ae12d461b80cd17060d841fa841100da0fcc39b86cb064234020c0d1b70202040c5f581550c42001c29c80030cd230dc1b0865b019a2e0c1fa840f08220d4403683f3071e1cdc66386570d72162c1fe8cb7101a20443c786f30fa611b40c088f318a220ba236c9650f6623ba1fec99f12b625ac4c386dd0f250c860918321127203bc43d4321864217541fdc48f19ea2542190c4f509e221da18ec18913f10b1e4c3860908a108962d6804303d9040e0b291b70202182c15085410c96188400380030a7e05a433481030d2a0bd41678bc901da02d406b84b5019a0b1c03a8225198205545f5812312f623fc188805902861cd418e88cb051e0c842d288e519363222190c97b11fe01640b282de863b05940f782df98623c12112c00300ea2f2405a807902ca229c45288b3114213f444882250b9a223411b8c1910350b1e0b3800302d21d640378210844b228445983f50426224418985cd0d92204437987d3044a206c02b807c844b08ec67e8cb31155088e47388b7063a089410e88f90b4a2332081c1010d0605948db860b05421504325862102ce05a43348bc9016a088c163815517d6040c16f86d7062a32dc40987f10e6a051c02882110afe3304180807904260c7451f8937166e230a18ec8eb166e22da16fc00302ca05a44a3897b122e222c465830705b60c0414782df0b4a1d1c47288ff00ea01640d78ef885bf25ec0aa816702d2267c5f68ba3028e014402c821111fd040e1638101236e0a842a0864b000605a43348103128e25ec445830100f207bc118822b1862239447f807500b20b7a081cbeb0a82192c1508bc9016a18840b48315196e204440987d30e6a051c02881030afe0c0403c81ef042608dc61886570d72162c2eb883700aa25d2163c165236e040430582a10a82192c3108007000605a43348899114a22cc43188a111260c2428383010d9201e43f882c7111a07bc118822b046e223c03a8c311122206c02b82df835e3c8a163c2130dae0c2459b815b063a206c11d88aa8447001c2a0864b236e0a845e480d7016a04043418621000619a423682c7134e141c16f82230c42059c0b48669062a32dc0778813126e1cd451f814711d6014410842df8cd2188405a89a70a0e11b400380d7236e000c091822391320c2436488110de622840b3800302d20e6c190800f111a206c03783fd0446084403e805711210b1e31081010d06150432591b705422f2405a866908da001c0018121022a22cc4bd8683128e03bc183866905be150432591b705422f2405a89910a12050c3978763058e1ccc3e991b70542150428a80790426289435c856b0b160fec4cf451582ca1ab417d8b2b122d11b628a89911166251c4bd895b0a120c1c07783590922050c23687a90e61145628a89a70eb624cc43a889a934f229449d887581de048a3adc007000612443ad889911420c241ac8b230d911d6e2488123196e03bc40789370f520d642364101a36e0a842a0864b0c42001c29f86690d1a1a2c5e480b501ae12d40808b83134e2d340dc851510ea1d6c4ac898f116225e42488359164632da43ac86310fe14545fd8875196e12445914b4d82d2042467645158a2214523adc9a70a8246dc003864b05422f2406b84b502022e0c310866909f606e45a685158a2a141c285875b12a12d368db853f0a821a34325800705422f2406b84b502022e0c0dc84fb05da055c4d386d7016a18840b4866914b6048c18a8cb7101a204c90b87350d4e051c07682cf15aa0cbc028858b0a72059c0b281690412489c5748577147e014c0d5800d1059296e45288a105e2226a4d3c53f0a821a2c8db80070c960a843468bc901ae12d40808b83016a18840b489911166269c4bd850902aa1b645a682cf05e6296a178c49106b20fe41784b4d8db22e0c4bd810914b706e4066888b12b60fd427d849106b20bc652d87728203150432591b7054214fc3468bc9016a1a2c31081690cd20bc4080832f059e03b40848a3d1a06048c472888b08b6269a51ec89d12d6048e5f583151479040609185390a7e46dc15085410d1a1a2c32582f10b6e001c5e480d7096a18840b3800302d219a408086d50416013467f8cfb1862033461b83f506a2195c2268a8b1a02341c5a687809a0f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc48682a3118a085c2d082dd05c223744c785a50ae9085e0b38169042e082c47a45a189421b6c0b28c970fda168401b47338afe2164150898d0db60cd4452812312760c1c0b3816905b61ccc142829d0c42231410588f5042e180a399c2470afe2164150898d024624ec07c85410a7224946008647047e07e433d898f0de3185c569457f85422634091893b01f2150429c8167053e0a944928647121a08fc0fc867b131e185c2fd8f8907fb41e413890fa83f324ec452800702ce000c4c4811f01ea3f9c7a482711f81048e07c867d131e048c0fc857f1802216437882a1054a0ff2378c12301f219f44c781f90afe300442c85f70ffa24342ff862da49e25f20fcc62d114a03e4343898901e2140c33e898f09da19a40fc898d05422f24492830d0d062434173828902011a0e1778be083f318b409188a501f21a1c4c480f10a0619f44c784ed0cd21a0c4928c01061a0a3442c86f102020b641738be11219040636c815502ce05a435287fb100e2e8c64b8145042601440fc81008de31b640aa816702d20a94154890d118a0b9c35287fb100e2e8c64b8145042e087402888f5027a2372341c67d131e1b640aa816702d20a140c6827d053a188436a820b050e0a7c462890d11ea21641738311042e1bc4298462d824603e434389890cfa263c27681670cd218b4341898d0e6624940c6827d0daa0a1c14f890d10b20b9c250813e8e6705a457a854104c209a4138864721751a0e1508bc90c5f300419c88588c5b05a457a8123114a03e4343898901e219f44c785410a7215fc4928c0104d209c442c8fd121760b2c32382a1096a0ab403c80cd0712069c2f285768aff059c142818d0c721b541fec98d0bf62432078c16901da03c416782f310fd048e0b2857f0abe3d8a080c079190223d207cc101024603e41fe899102ce0a1431789248c4b23fc31288fa8c27251c312894281f303e4091810107fa18b40b38285125e09ac136857f82ca059c7ad445d82ca3312199c9170c4a244a07cc1230ac2117409180f90202059c19982850afe0d841b185d7186e17522ebc6250c5624ba2eac9a50c6224aa2bfc167050a3e0c2bf8cf3125e189419c892a8667001c0b280d70666408a22ec123020211745bd899102ce0a1449286270afe134c4c6457f82ce3e0c138907289a70d84258893088db1504003853902ca035c25780e3096a2924486861b115911762b0812381f22fac080800702ce19a4091907b08da03747c58c0108ba02f41318859132232dc40791b109a624c45ed451582ca40ba269c48d096a194c4c6445d82460404003846d01ba3e2c07c892519e611747f3920d21ea118419990ec88bb040407c812308da001c06e8f8b09a619a4497892519e61504076879710de03c44938683066624b487684fb08c211742ea90f507ea13d65e880cc89a7249467985410a7e1a3448c833321da118487a920d1fce03bc490886e88db04040918167050a001c06b8333044743b40b3856520f5048e080812304450cce1b084b31261088e29c81651c522df481e412381f22fac0808541000e14fc334833302461a3423680dd125e249465b8813102a1fc439a8af3123205a42698cf319aa240416d83150dae055415e8b3900a2493c14382a9226e325c0fc822289a70adc7bf446d82020606003816723a20a12091c101000e2dc4158833301f22fac08081670cd20a144978cb710261cd40918181167207dc56c8af283ef059c0b2900a83030ccc0808167050a03e44928cf319aa2404257816515e6402c07c81350202059c142892519e624bc18a8beb02aa19a42af8c8d03ea07dc0b38285000605940c088bb055203a4006806d1e110606001816502d20a3c65d8f0905b20b94171806d11a22fbc5db412397d6059c142892f196e204c39a831502d23dd47bf8123028e03b402881ff030223a2199c101000e098406e81651ece059c199418182ce05a464082ce81f30404459818111460ff423680f9114a059c14288950c622d744528167050a2254318833382ca09a480540f9856222943348167050a22541878c47102618c436b8507000e35cc7c58c01107a12bc49890ed08c21174199920d0e6e48ac0668fe721e612e434183f501f21d7c458446d914a22cc080816707fa0a1444a86310302228c2a08007000614fc0b2868d113211b4600883d19aa224c11f902e88db001c001889902ce0a1444a81651f1608fc4498613006d0ff60808b7a858f0a7c0814181916622940808541000e059c220843b058e0604453842306660a148e4810286672294003816701ba225431890f5214609a47cf42c7916622940808541000e14fc34688b1058e0a8408180dd112a18c419985f70bfe1ff444943338882150429c816506662c0430e42c7916211044528541000e14e40b38615115e17e431282c716ca0cce87d8167215e0a147d2826911290b1e003816701ae20f41428c011f4906060038541088210ec45288b30202059c00186690d0622641848181115e1894629880f2362126444982c701ae20f41428c010a62110c7cf42c7888229220c0c8b3114a04040b382a1030218c413f8894830305943058893000e000c34188990a82110421d88a50202060406e8895047e3e2c87a8c0108c220f487686330559060615081010207059c13f41018a82001c00186690c42) (ReplayFast.packedGroup 6 0x206c279815b14b51d660aa875f0eb226043ad89748ebf253c476894d105213cc1888c4c8eb305543ac88f311e21d6e27982f08eb30554188865d12de20b4279805306cd1d1e4588979133a197447e43178e66001c06e80d7053e0fd418b88b1130a22244d1896902aa14242788a1f0db61edc48a91b109310c5e399800701ba035c14f844f062e14242cd88af10c622742078a1f1156224c2c687be862f14e400380dd01ae0a7c05a83f5000614fc18b80ed09c22c5c1d24323881a15ca18bc5410a721854003800302ca0c5c50f9193022a013473b4317889e0c5c0aa8323115e228c44984350bf245fa399c493091e260a2cdc5090a0a228218bc6d9089e14943db87bd0dee46c44028317115e10d4449431782860c5c1838a090d49113e27984f712bd06c62938541000e14e400181650362138408a8b0308a106c629380030a7e113c0d883b907490e0607c86870cf6001c06e816701ae0a7c13f8639016a1bc40fd80730cd2108490687370a5a0e042cd873310c622240aa8509110e1b6c1fa84690f461dcc27b8b1b10ed1cce00385410a72000c0b28b0302be04ac3b4808f078a32aa2cdc0030926124444389570836104c655812a870302d45d983f5000e1ccc3a3850901de0c1c0a1872f0e62485c3d48469092612444d189570b36057c2fb83810ed11d1e0ab83f5115e22c436d849309f6300c28288a10816103c20883f3113a22ac40d80510b1a2da2399c157112e250c4a285090db6124c27d8c028de3304407c464d8a7214fc205840f0b5d18be02987508bb708b410445a18a82001c5e881670ac6117a233c541096a191c0b3800717a20d8422f81650aca4122231ca490c35117e5f8845f212a1184851445f88c6119c847427184d609c422f450389660332236c16717e230545ae442996be3dd20fdc1fb01f20ff615986d285933e241358fa4858b059c001816904160844116806e856715046318646852f2e5c066426399e6300441e41fb80e6001c29c81fb05420a7414d829f01ae03341318b970af1098e2a0853902ca0ae42bc84ab0c36098c5f98b811215098e0b28b27114602e442a4217912202e442241fb81f2001c29c816704fa09fc06b8639019a07be259818b81c603065a5857880e70304039846d019901ce07c8007018203740b380d7053e09fc31c898d0c4201cc0c581f903de46fa0fcc5390af2106414141ef865e23d44528539000614fc0f782370462262c418806d11ba2c6c02989610b6601242c88e6c83170fd40b3800302d20844668820b045a014465388c5042620c44a882970bb612742b2818a828305040b381f880e7059c09188f500e603c4080814103f31684785414182ce07fc8c3410182d20b1457a40f18006098a039c0f9000e030406e816701ae0a7c13f812311ea18e44c680b5114a150429c816502d219a407881f9127601cc07680ef10fe24844c78a1f16060402039c16915ea0c440b28141121a095417c803705b20bec43f85f70592263c039859a82830c4436d815505260b6c16487650ec21cd43b581fb028107e64c685410a7205940b4867d00f6263c30b8101921a17ec80d40f1914a03e400380c101ba059c06b829f04fe048c47a83110c7226340b2866903f224ec33e868700f6263c4c4890d09da0b9c2fd850301e20a4c08041f987ea263436d88a502aa05941588307057a0acc0d788dd175e243414981f900f2084c049877110621bcc62841f9921a150400385390006059417f82fd0c2e0454595412382ce05a4214820a818322942a08669024624ec10b81f91792249432383fd016e216425a82ad019a030411f87b5121907f67e5855d1f8903060b3800302d2030457a907703fa082c47a82031e16098e044806c83fb059c83b816915ea000c049842900da23d41018f0a8183229405b8859060e0554001816904c603040fe8093085201b447a82c595ca3c6a0fec1692172352c0b3918904160b6447a82c503fa478a060c167000605a4317820b11ea05f40ff8201118a0304796462f8006024c21488f500da07fc2d0c2011e5910a60498167000605a4108822b194e00621fec1651eba085c5e48925024624ec452823f121a0ff40778a1f10fd0ff610b8bc9024624ec492823f121a001c001816907fa3d1c50f811487fb048c49d81650a8207e410b8bc90c8e249411f890d0c1614fc34984d3000e059c00183fd143e04547aa8201179623d21fec4b91e8a3db47b9920d09ba3dc47b7842907ae487a0fcc217024624ec003816700060594142892503f226341fe85a1047e243431782bd0afe2e1c08a462f82d22bd41358f7e8b4307e44c683fd02ce3e2c2b18f6887fb059c142862e83f3059c1428925042e048c49d88a501f2001c00185a107fa19ec4c4811f03f203d450143fd8c9a059c14289251276150429c898f0de2243430b823f0bf60ff2378c98f114a059c1428925016e2164326893b0a82001c29c800319aa287c4be8615022a21fc2fc80ef14063f922d0c217024624ec45280f9000e000c2d0867b0e661bc450f8115180e21fa378c98f0c9a150429c86f112191cce0b38285124a24ec4528007000608fc4868a1f022a21fc077857e8b43059c14289251276229400380031312047c0fc80f50aff3d141358f56842f2294091893b060e055429c8335050e0a844c6857f10b2)) (q (ReplayFast.packedGroup 6 0x55c178471782ce059411b800d035510a65d9808b011202148df86a686d72ecc00986f1000601c40a780ed0026000c5d986d3017a1bc4038814f241a1504323852707ea059432b803708a210a438b87270e521de43798733106220b4414849106d51cce03f8227043223e238bc12714dd10a640c8879110a21ac02b84288def05945fd8e828de3059c0b4820b042229ac11580830d4d1bae0b2898f05ce2562341c2a10a720cbc8df8576817b1b4c00985270a82000c207841d045e01c40a885e504f21a0c32380db017a03aa341c003083a103c11780710c72211c34142798a8209e2353c165118a230c17388be8d07107420c80170cbb46fc0fc422f82ce05a4117820a8c5f01c40a845b981fa1a4a2cdc8e10b1a238a277c53908db0d44519446582ca20c4416882905cf0d6474141fb817611b2078c91d12ca24d407889068363001c00187ad0cf60472091c915120e233c22d886c81f3247c4ba8937121203c636e8077860614a2039d0ed08c243d2009c0f90da60b9c15081b103f62ecc03980f902ce05a431c8013024603c403b8465092708ac10544658822103420583f5000e14e4001853f02d219a418883f3174227a433d86870b5e1194455889d116222642c68f871ea60af47bd4465892613bc23288eb00a61002232c50902aa05a43a8805311da23bc47e849105c21192277c169128218bc47c44938a12055441588291072209c24882e1106e119627b86dd0b1a4a04353440182ce05a4232407782ce05a416283110802228447889750dba086c03b882d00a6119676b8ed504023b8203bc91f11e20c2c0aa816500ee08dc607905700f2124400682d910a62f8c1458b3c88030b1418883f502ca10041b3841b046e415c03c800d05b2119402c88e911da2114248836b0e2e2f8a232c895112222ac41e830b043617140ac828b22d50d9e1b3889100ae206a200c167000614fc0b48edd1daa3b841ac83d713ba3b7c476812588260e92078c1fb176606c417380f90c72004c09180f1024a1f621b3c05900aa2082092c1b105ce07ec5d980f90c72004c091853915e103c629c8af102ce000c29f816913f2329c206841304220e94092836702ce381470580f11c190d9e0b28f62824b059c0b48211111a207446488c3116e171402a8ee08247059c001853f081e105420e82c5074a02f4156856d107e38147058e0d1c1e03c61eb8c2c817b10742dc401381f20b9c31c81b103f62ecc0398263055a048c0788125002600342b680bd1122226c40d88ab09220d9c45085c506b2015c79a43678dba08640ad83f5000e059c001853f02d219a420583f3113a2e8433d86871162226427b858d05c21a9c40188050de61f4c3de807d0802119462c40bd87ea000c29f81550a1202f447489291236209436e849100a631c437f86f30dd61ee41b3891f08160fcc48e8ba109ee19ec49643678b8a0ca2092c0f107ea124c18b8367017a23a449484ef0032246c2088491123e0dac3a5812489df106c2068825123e014c214c5c50e050d9e0b380030a7e2254448817d13f2106c2068413103622841d28c26862f107420c801885cf06c40fd854105ce0c5c21481b10de207ec5d9852700e6059c142826303f20aa40748013001a0d9c05e891b104a13042078a97123d130629c857286cf0d9c29c8895115e226c146857307ea103c45084bf86b2187a18bc1b103f60c5c07c4493917602f44464317862e0c42214c1b10de207ec5d98167085206c40fd854105cd0e060b381691efe3dd40ff8ee2862f15040b381690da6082c0c686468623000c036841100e90b9e3238bc9053a07e20d8c6f103f62ecc29383f500e603e42a080070a72059c29f8669016a037406b829f04fe18e40d8843f06221a4c18b86830db2185c17388a7132a243c0aa8509092610d43f587bd09e611444bf42e78a4e0fd427682e7097e124c2478380897f055427684fd0db21edc62791b1070210d4228890a870311444c142e7915e224c24982e7086a17ec8bf43118a7219a433e8b1706210d3e27784eb10ed0c4658d8003000e047c29f8ba107ea0b1403a834f083a10642d280490622229c4b9895310660d6402a8e6a8623000c03a859b062222bc44e889b1142206c36d84eb02b60bc2188c36706221b6c4a18b4301ea33aa1a7c59b0006001c08f853f17420fd41c0841b069e124c4ca88af128623ec4bb8967133603d41c885c51fe50d3e4a48003000e047c1a7800300ea0c4444e88a11156206c448839107c3171402b8f3a8703252400180750b36001c08f8367069e0c4444e889b114222ac44884eb072217146d882f086230554188893712ba03d418384eb25250c460aa831111d623bc07a83e086cf124c248895686230554188805906ce1d7426084bf1e710d3e45389731326197447b43178a4e0fd42a085390a7e1a4c4cb89a30d0613f436d84930c2e0c5c2058415058a1d1a18bc8b102aa25a42758c4f08a226120d8c0f9000e03740b380d7053e09fc31c80b50de207ec1fa8073000614fc0b281690cd219ec343838103621ccc3ac83170242045427083a506422d64207840d082219340f68949069e22c44a289691896238a1a7c12115161bdc284889d069e223a37bc1570a4a319c37b8ae9163e164c58647598e66149c1fa81b90816105420b82c50b3625243a387591146) (q (ReplayFast.packedGroup 6 0x26443138924826f059c0b48492817b05bc362404f80261b4c05e804f0c7204dc0a782830a7205a46688095098f14e4001832300e104de369804f0c7202f40098167026e052413e829d0505123e20588b485cf059442c82e710a104de09b801303120c0405e86d3009e18e40a8827900f2123c1188282891f04dc009818906021b4c0a8827900f2483402786390a4e150429c8165091e02448f3867f078a1ae412a8a1c891f04dc0098157a31a062209bc6d3009e18e405e8bb3002614e40b380030a7e05a409b8157163607e42b98389053a33442068b47074a01c42d9814f07c21ccc1b5845b9d36159475d43e1800e000c33d867d0239055e09b86d3009e18e40018b1b008d04de369804f0c7202f4079c539012b106c2b9404f8da6004c2938541000e000c32382a1012a19ec33e804f023a053c5b580f3011203aa079c013000e000c04a867b0cfa013c08e8b6b029e150421f81650da6191c30582a1017a149c334813701e629ac17f807100f21034118801901d503ce29f800317420f1c13b840b10f220b44ba8937123e25cc4848157043e1b740798076878f2384468886911a6207c46788df0dba089c181815701e614a213bc5390a7e16cc0018045000e04740b28e771d0a09dc2668e8684ef258c49e89930b2228a209bc013000e000c04a867b0cfa013c08e8b6b029e150436986470542149c0b3816907a601c4105822b0fb203aa027c53f0006025433d8ba1000e150421f81650da6191c305867d054202f40098bb302ce05a4334830100f2084c0278211029e0fcc0768c0d05da1b7409b823308b203e4568822504ee0ba40ad80f113de0e441f088f5091e23ca174c825047e209a13bc90d1046241c485848f02b627ba112c16502d2089209bc6d3012a15043238301026e162c17441378cd202f404a867d02ca150436986470c160a84009830100f2084c29f80030cf62e845d9804f07e6053c0768007087e059c0b48211181a09dc11b84590ae20bb41fa813681f320b40ad80f885db0fcc4ba89291282244411f8ad0826f1b742ee87cd0fa61eac176813712150bb627483fb05da056c28b8ba910610bb607c84ff0f7104de41789391246056c09b427785420c0403c853915e208f2027c5410da6191c1508013012a0c0403c816701160bb40a48131009e09dc35c404f8a7214fc1e381e7009d116629385390c12331c35c887306fe0f0c20f42ed8a82191c150830100f204bc17681e105d10bb604580030a82191c29380490cfe0ba632b86b8812b004c04a8189029e0ba4176808502550bb600182ed009204aa176c167000605a4205807104160bae19791ee85d3004c2be81898a8214fc07f85b8812b02f429c800302ca05a404a818905d20bac17681ed15e2011a176c0bd012a062429c82ed081a15da1b5cd050b350bc60b28e8885db004c05e809505d60ba45d982ed083614fc00183a50e6601340b287590a7e000c1d28733009a05941788e830b26157476442f18a7e000c1d28733009a19a440f88e111b21c9c2c686871d860e4446f42ed817a0c7404a42eb831214e406d42e9831214e429f85af01b7104c2bb40958a821b4c32382a1017a14e429f836b012a16bc2d884130a2627e204ac53f00060dac3438ba10a821b4c32382a1017a18840098bb30cd202542058413082e1bc4038814f02a203b40e580b50426036c0228127846227e206dcbb307ea05940b481ed0dee11940ab81270db213ec06d88dd11b2235428282f081b7059474180db1d09049e375897881b7049c394872b0de6201403e84c707b2163c4ba4095800e150421f8bb307ea000c0b28aff009a02544b2896112d221dc4b185a90dba163c27e8e831d8e116463340958542000c02680950a7e2e840038541087e2ecc22d80db07e6014403582e910d2222410f8d0505d61c02174c2e911c2238c113858d05da1c02174c16702d2087c68282e91d923a9c74d8701040223f206dc2a10006013404a853f1742059420f85711186231c1c88e84812b2ecc20d841108521a9c0a880db001a025222dc165106e20e440c8833103e1634742845b099a3b1a1b5c5410da6191c05e8013176614e40b380030a7e05a4334836b083610342098cb50b5e011c3998727103a124c3a547278a7e14e42d7816902ca07b43a388690e4e21e23a3c53f0a7216bc0b4816503da1d1c3acc8e312f21c9e7418d050e4d1d1e29f85390b5e05a40b281ed02ce1d1c0288211029e03b422d88d900ae2332399c53f0a7216bc0b28003008e25944ae89690b52163c74187279d0a0f5c764436b8a8214fc34980bd1766004c00181690cd20dac20584110c9a011c393805100d61ccc3ac896512d224d447785a90b1e06bc753475982d20594001804703da1d2c3ad886914be1d64444475b82d205940f6874711c625146828a291ced1d1e0b4816503da2dbc176875911c2234c3a3858d14511d6610f8d050e011d2e0b4816503da20dc4108839104e207c0d7858d1d4d1cce009836b17661b4c2a0853f0d261c9c32684110816191c05e80ed029227e43998339002d1d1e470928510d11cce334816902ca000c02381ed0a82191c1508167035609dc63b88ad02451c9e0a784dd07e50dae2a086d30c8e0a8405e862100260dac20b842902a2036c05a87171192231446088c3117e219c36e850516de) (ReplayFast.packedGroup 6 0x2f413f86390a7215cc9068007002616e40a880d902ce02f413f8639009e033425b845302ca1bdc11c81ab0bce320c04c80168def14e400380130b72054406c8167017a09fc31c85788b73013c06685b90bd7196c8db45b98026013c06680bd0206054414bc0070a7206c606c833d096a062a05ec04f017a140c05e82a90bd502f615085390dee004c0038b6b053a15e415080bd0dee004c003832d16d60a6c393829d009e033419a816702d20a5c25591ef0362082c2dc874a8ec722b43a5472982ce05a457a8b451272236c0d788f28def02f402787290dee074c3afc4ab01991bde0b280370e521bdc9068335009e004c0b38169019a12ac3af81b10ec6233c4858ac715f203f448181af15011d8e02787290eb203323b0c5b9158d1d7e394804f019a12ac05e832d066a150c2a0853902d207a45bf8169066a1ca402780cd241a059c10587590e951d6e0b2905a8eb305941c588ac8e9712ac0b3816911ce242c57c8b4504020e2c729474792fa1cae48680b310fd1ca615085390dee15e2393c5410a721aac30b46f7a41a02f415080130a720a7415186f701e608f40b786ab0d4e046c22983510de3168c2b946a7800e03642a086470df61a9c2dc88488d4f1bc40b286a68df725f45ad890c8def0a742a082a10de7191c36941fb83f61bc648080ad12450b2600380d90a82191c0b3885910ba212442a884b08be17f431591232256118416440bd866a013c2f380bc8dd724ac493891d0db627bc48f46c586c607ea353c0bb1ecd09e636d89ee817b02f419680130d4e1ae40798189029a09e436946a78d4e14e42a082a10546186c02780cd0d6312ac2b946a785420a0a2f5c2a10baf14e42bc45b996b62fd442a40bd809e02f415083350bce0a0a2d4c4ab0af106c615082b8817b004c003829d01b202f4637836302ca0cb419a816903d6000c009804f000e0a8c05e81b1009a0a7406c85410542191c0668b6b02a248344de8081079631942cf85a90baa0a740b38165170216e47ff8ce9204d17560b3890d120209c422f45b982ce05946628b81049a33a480445a982ca38a20d8c3350352027205ec00705460a7406c85410542191c0b2832d066a05a40f5804f0026000c02281b10b5202f40b78e8e8b530a842a0853918820f441e786d3171e167c30d41b180060594196833502d207ac022804f002606c41e789bd029906c61b1800302ca0cb419a816903d601142a082a10c8e004c0b380bd02de3a842b28ec0817b150429c81650cd2053407681b10246185c6718e7e809f02f420e8419009e005c20a853906a2000c2ea85a5009237aa027c0bd0bca105429c841906a21074207804f0a4e004c2a08167000605a42d485b90baa1694024820b00e2211c325866702de3ada2eac0bd083a103c0278517002516e605e840f083a013c00985170b5202f42f286ad00f116a61508429855207e2079c32d0a8214fc0b4868d0d16043c16740bd809e2ecc29380130a72059c0b280f3054202f420d841708220d44214860b0aee1c5c11b81ab0112023c0a7920d047a331c2cdc6f7197a0b9e17388528853013c00980f3017a104420d82a10a8214e429f868d0d161ac455584288b1b08f449045178a82059c001853f02d21a34345810f0d6213f4038832f041502f605e8413009e03cc15085390006145c2c680450b2715dc2c7c5410a7e144c118868d05fe01e22c6c4130816013c0098003047a1634038814e8b1b14e4294c1370aed145e02780bd0816104c4fc813709f730c422cc1651d1502f6009804f01e60a84293854102ca19a405e864b0cce123c22c84fb1d1605945d9816903da145c74185410c960fd42948c31081a15c42be899f131620dc4aa8965125217ac44286d70a0e056c2488c4709f244d22bec59112d6170c477457182ce05a47658e9b1d4e3ab41358c168a53059c001853f02ca05a410882c700a20e9474283d7105a25d44ae859116d1145e2a0864b11ca237447088d10c623b3c19185c1058e236227ec169059d13ee2a0853f047a04bc35682f30d19116629c800302ca05a4024804705fa08f40f582310452053c2bb840d00e102f607982a1002614e45e480c7017a1164206801709272d1c2bb448f8a7214fc53d44598026013c07980bd14d614e4001853f02ca05a420f8071029e483411e804703da16bc357845906aa0e246f5423d8a8214fc07f80fd0d2902f607982a100262f2402785430a82001c29c8167000614fc0b485b3091e0e9405e80710292082c19782cf0d1a1a5435c8609238902f6247841f0712004c0a7920d009e059c0b480f3042230c4150827f0c42149c1fa85410a7e05943348571047a01e40e5868d0c161ab42288b6119f2307461988ad121a244428380bc891f004c5d9848f07e627a40a7448f802603cc1508bc9018e103400b85390a7e16cc0b3827f009e15040b28169029228942bb81ab065e1bea163c16702d213f2092c40d0822006424740f3809e15043218493058e05bc07981250a2e13ec6184517881a130227ec06b04210c8e47288e10b862332092c53909f60c8c09244fb826e0a0a092c00300e22ecc0b380030a7e05a47a090d7223e42ac0ff88f511e20d641ec88ed024a449a0b7c16f0baa2632263c16520b9124e29c80950a82013c3218013000e0a0c53a80d9026e131c0a8416f8bae)))) (q (q (ReplayFast.packedGroup 6 0xa640b2803700b6089448280e10e1a11aa112c1650bf625644bc835900f70b54811405b8a621f843f187a3242e11ac23489050a22141433086a512f100ce0b2803710b22174424885110be214c2fd835905aa43aa009c013044a01ec2a080bd009e03340f781b1000e09bc3238c49029e1884246853900b600cc42c885d05260b245858851002e019442983f9097d0b2625582470a72150430d87588067004c03d85410cd202f402780cd03de06c4003826f0c8e312401984b7071602f402780cd00f607bc33480130362001c13785410066091c29c861b180900ce1488541019a06c4003826f0c8e31240a78621016a123429c84ab0bae0ae400b8033034e0384032812b0ae601e45fe85e718be1fac2c5865307ed0ae629c8b0680b7004c112807b0a8202f402780cd03de06c4003826f0c8e312431080b5091a0ae416483531226212414c805a86a7013c06684ab002601ec2a08669017a07bc0d8800704de191c624814f0c4202d4246853902ca095401b89eb05b20be417d85f70af214e48df8573002e179c032858b07ee193c1a987e310be485c35143f7931a25dc4ab888719ce268a1a9c64f0532271a164c1cd12150ae6009822500f6150405e804f019a07bc0d8800704de191c6248441039a12dc42482b902ce05941c581ab197a0cbc8f7886c857302f40038013009e033403d81ef0362089413781cd0a82191c62484b70a72186c15c8283045e1d2a137c4b50c722daa112c0bd009e03340f785eb0363001c29c8103036107be009807b0299020e48f88e90b9a24ba03dc04f019a004c03d808303de08f40c4822513d209bc0a483eb0da60d84258835284df004c0f78189010608944f4807b009e0fba0f7c1ef009e0334137807b06f20fc20f7c04f019a09bc25584b1017a020c0b281ef175e004c0b3814904fa0d4c1fb86a684df0d8403d804f002609bc159c14907e109be05e804f02ce09f41598083017a07bc03d801306c2163c0328017168e14e42bb86d30ba507be02780cd09660d8425a826f0a7212d40f740838026020c0a4804f00f60fc4041804f193d020e02780cd0e26020a0e6c5410a7205941fe40838106013c06680bd0a8214e40b282c9096612c425581cd07fb00dc12a86ad0c2907360b380bd04fa48342a085390c3607321fbc6d302dd0b260b380bd04fa013c159804f019a01ec00980830b1e01941fe84ad017a040c1fb8017000601149068167059237cc2cd91cd10de02a4491459b8ac239ca2c7c07b009e001c00183ed09ba31e21fec6d3017a040c0b783f70106000c02280171be50fde041804f019a12d4137c35304dd0e3625a853901810d4e05e854102ce09f4323426f809e033425784b5149202f408187470b42119a041c01300f6013c066826f02a21a74041426f809e033413784b1002608f405e854102ce16e2164c16710b2212c164845e8467056c119426f802608f403d8361010605240b380bd04fa013c1fe423382b2205a041c04f07e101ee02780bd0026059c03d814904fa0ff404141fb86020622041c539009e03340fd84b1095a470425a801300f626f41b1800302ca08f4969860b01060bfc35783cb009a166a041c539009e033425884ad238202f429f80790452020c1c682330bc216ca119c65f0d7108a60018233045201c20fdc167002601ec05e814904fa26f490680ed009e0334246826f06a61ac411e858f00f2020c9698ccf03f6263443f899112e223741fb89608b1f150429f86ad19950d4e2a08167002601ec05e814904fa191c36980bd0a72163c2e9857484df15040b3801300f602f40a4827d0c8e0d8c906804f019a123433486b102de0d4c13785d314d630c488f8bdd1f45174e2a0853f0b4a08d40e5868c84df05bc137435382ce004c03d80bd029209f4358816f009e0334246866906a609be4c68925132225c4146830f0a1609ba1a9c6b100f602f429c80030a7e174c379835319e216ca1a9c07b00261ac411e80bd0ba61bcc041816518ee059c0a4827d02de15044de804f019a14e429f83530d4e12ac37b85bd0de21a2a37bc5410a7214fc378868c8de7150429f81cb00f21abc34645d380261ac411e816700f602f40a4827d137a4834076804f019a07ec1e583cf010626d48df82b883f70d8c0b385410c8e117c0b7848d000601340fd892b123e24bc43788d1123a0fde36d850b07ee174a358c54102ce004c03d80bd0b73052413e86f2859309c40fdce7504d23aba039c26900e507362a08647059207ec37d407b809e0334009815100f6031c14b407b802616e40a880ed009e033424680bd000e059c0b281690cd2036413f86210c72084437b86b115ee17dc4f5825500f62ebc2f382d918be0be42c5875b0c9e1f8c90b91ad0d46238c47e8945042a06bc0e6475b93462984443472782d208141018af48d631bdc0b28037000e004c2dc815101b2059c05e827f0c721bdc02785410a720594358861507c20c0412a46b182ce09fc31c80cd0a721ac237bc1670b7202f4009800702a2036413f8639137a013c06685410a72000c37b861b0e4e167c30b86ad09560f2c1f0918d00f220d42b946f7a41a013c06687630ded117622e80ad10a511760b28ad108ba0b543b284430eb51d960b283dd07ae3c023b1c38b02ce05a4108816507061d8a37bc007002616e40a880d902ce) (ReplayFast.packedGroup 6 0x14e466185728117053c043c0bd0026022c0438127055e04f401f80f2827b004c02d80bd00ca018c0458087024e12a425292d1055e19f433d8bc306be14e4293874f094e128c2468541000605a433485730af2092c2d282b90c360134196872923de03b40a4813d06de09e442a873d15f109e629f8003075205641c5827912bd0e2e0568e4d1c9639241eb890884f325bc4bf827913050dbe1348bf3121608fc49c42af8026022c25385390952129409392d116160594009808b0946150425385390c2a00dc254832d055e05241a0d1ef0ec10abe009808b0a72129c25481650946150430a8037029a06243b041fb865a06ea093c0130116128c2a084a70a72049c30a84a902ca07ea149c2d50ec109de0b2816905fe2eda09ec84b02b21baa093c0870026022c09e80f387c2049a043c0130116129429c84a70ae602f407980870102004c04584a90a4e128c0b285e703a607ee01b813d0ec103ce05e80130116129429c8527094e000c260823b068215e415c80f30b1a169462a804c811702f4066841b083a022c044827683631b0c2b940e1800e000c03c81cb03f6047205ec1b10026038425480cd019202f429c80030ae607e420781370c5d06c600980e101920ce2078c6370911038600985410a7e0594070829301e2182c15781b0852702f400b80e1049714e457d8b0a824f0534091c4790da5038607080bd0026150429c81230602049c11e824b027a1b0c30d86b90e420a4c06686d30a4e175c23c8475026e05441f5914884970384093823d02460c0405e80130b8e092c35c829305423112149c5390bbe15ca125c01301c2048c2e38301017a1824098800304962c6c024424b8a7216942b9412781c22484091c0e1017a004c2a085390a7e062409181270c2e1e5c0d841278312049a082c4a30209049e00984a30a7204ac12584548247005c00985410a72059c29f81650c3a47bc3cb832f065a1a340d5812281c302f400b80130a72000c0b2816901c2011c0228127046a169c20a81eb019a0cb42538b470af1049e093829286a70a8424942d58a8214e40b28615006d04162158105089a0ee41a842c9881e10541d242af82d247ea137c53902ce05941374293802e09de29c816702ca1304137c2a117f108a62078225819a129c2bc41ef8c121d820f0c017037714e458540f9819a102c32684c1091e03e20abc0130a7214fc35581d3037616c42518cb0824731142eb40e1817a038207cc2a1002e14e407c85a5092503e600b8165115a233a078c01302ca182c36192d281c3005c0b28de6817b004c0038539000614fc25280cd0832104c13780f101f2055c0f0811d017a16cc55881f8817b02f40f0814901da038400980c902ae03c4137853f0006044425280cd08260e9420c85410a7205940b4866903da07bc22c8c3107c21b4c30b812308fe120422e8ce308a22b444b741ef82d202f40f0814902ce08420f0c15701f203c400984a5019a106413780e1017a14fc001811108260e9402d854102ca05a433481e109fa1a4c34a814f00e22eb41e3827708fe1b4a0f0c4a5019a0cbc19681ef0cb9055e078813d82ae04aa07cc0f104de038400980bd0192150429c80f90cf6185c09e80ff025504f63b0842b023503e6078826f01c2004c25280cd08261064088805b0a8214e429f86450a2e03e42d98225065e1ae430d842b143a0dbc24140f98026044425280cd0a2e03c413785430a8205a417f81e9046207e2078c0130a7e000c25280cd0826106429c8047045216bc2c68003002612940668413009208a40f084190a7e14e42d7858b008e0bf413780e1017a03241fa811100b619a433e867b00f20abc078814f026e01c2078c0c9046614fc00183a502ce05a40768149027a1b4c2408c0d05da086c07880f907220a4a10dc21b044e2082149c0f101f213ac27f8293076908a60018013094a03342098049008e0bf407080bd019208cc20c811100b605940b4866903d6084c114814f01da08f407f80fd0da603c407c8481181a13fc1c884eb0b3a0a4e26a87ab0f1909be001801302221294066841302ca05a4137804700920bf414981eb0452053c361823c85270a840f3426f80261294066838906fe37aa112c013094a033420c8111178e13ea070c0130a7e15040b280e10542182c12a82ef03631b0c34640e181c2004c0018111029e2f2c03840e1817a05240768013019214fc0018111094a033420983a508320fd402d816702ca05a4334803713d617dc2478209100201245bc81b125a61d6c07086d30532128431084810ca21ccc3f1836b16de0eda0d8c54102d20f843228c311d9e3aa476292591d9102f60b280bd065e0cd412a8013094a033420980bd022205441148539083214fc2d9814d065e15040d886c325a61ae4304926306aa28e424341ef894a0e2406641b18006004c25280cd02220544038813703f1038642f8a61107502f6009811100062f1c317405b8026059c001816901a61b840c6805b02221294066841b1855016e00980d302ce0a1413e829d009f18ec2eb4013809e033424680bd0a82001c0b2866903de02d40d886210026108439b922b08762f445cb8447088a12b40f180370c8632141f586870066016c4c68913168601ea02dc165006e016c4c7890d127610d417085fb0fc6485c35186a50b1613dc1e5896080b7)) (q (ReplayFast.packedGroup 6 0x1434186828d05ba08540d7832b15ea1cd41348146859f05942e288e9047e00dc473428f928223ac2e2893684df059478241058006016c03a801302ca0a8462282de81f3016c0098539012209dc07c8105054215dc11b8078820b004c02d809104ee130207cc013027a016c04882770a8214e429f810505f603e2082c32d065e004c09e805b012209dc2a080070a7214fc26084a7188a09bc066868d0d2a15dc0828301001a0354147413d8006016c03a8077002614e40b4813d05ca0c1c61886c3059e0cbc179804d06a62e4c2b943538006013403a816501223992183c00300ea059c3cb804d166a02444f642e5827a004c0b482e5019a128c25482cf05db0bbc179876085cb105461886c3163504f609e835f02ca059c803856520890abe473890900b2224a147c12d0ec104f603b805b09fa0cbc179813d000601d40268b93012239ba0c4c26915b101de009818900ee09de252841b019909ce44a891f00b223a203bc077031209cc0478539002609dc13cccef0ae509de03b818904e6023c01e80130b4a033425184a709520a4a13acad1020223c2139c27304ea08bc11e427580ee06241398bd9010a004c29c822484e706241398077031200f402d80130a720c4406684a70af212a425181671a221d82139c53917d202f211ec539047a2d1a0f3c2011e39062603b805b002614e400181890a4e129c25484a5002e079c0fa806d0af215cc1188b4722e6179c196804723de1c841f780911bfe07a60b381691bf608046fc41e78026062425284a90a4e129c24680170a72059c2eb82311a2215cc2d291730bce08bc47e858b11de239c47d84f70f7d050677c82011ded04060a081008363125c13a4189802606242d28539036204442b9816505fe05a42bb823103d60a840f38076836306242d2805b02ce000c0b2816900de084404882df0312169400985390362000c29f8013031219ec37180cd0cfa016c0b3816900de084404882ff0b4a0e240f48b0f04e507a60098b4703d109ce1bb838906ca059c0b28169066a0a840f581f90b1634441768b691046303c1748ad0846b09cc36388af0c4e22520c4c077000605940b480cd0312105441a804705fa177c0f54189819a004c29c8189027a2c6c15086c30b25062603b81890026000c0b28169008e0bf40f58231039e07a63618282839f150429f868b169a1a320c4c5390a7e19fc2d7413d8ace004a097c40b020f0fc4045c475019901de045807702d205940f681b9020e14e40e7410782d205940f680770b5a169c00985410a7214fc55880f983621a3205ec3530981022e0b4816503da01dc2d3808b002501de0b4816503da004c03b85a5046a27cc55c8bbb05ee29ac05e841d019a171c2548760817b14fc2a0868d0d26016c009800300da02f41d2864d019a0fc423a86d2817b016c0018007022a004c27086d308e2177c066409186ce2284416805311e101de0098077019a022e25384a5098101de0b2816903da123c2a085430a7e14e42d782ff03d231dc118821300b62c94001827700da162c0e483f50a4e022c56a812f0fb2024405e80e1020e01dc40d8821106e208c0aa83070e4e1b740c4407780b60d9c2c5815b00ee0c1c029886b11ce23e4172828f0c0901de02d80130cd222ac44988a10dba044407c807716e62252083c13d02b6041c455889111261b74393830503130a3c16d91690bb104f640d80ef1031041e0778a0c81c3225c413805311d502f60b28e648123223440e88b71182232445c88bd10ce014c16d80ef09f24a12045c16502d207b42a085430a7e14e42d782ff03d208c45928013011627e40888c31011b0e240b28e248117016c00380030cfa19ec08f408783da09dc2d7405b817a004c043808b012e106c59a8539036202f40438013011a0384045814f012e149c20d835f09b6121424180c901fe105c29c835100b615040b292d30c8a182c66387608117021c04680bd0006022c06684170122013407f814e8123021c0a780bd01c2004c04580cd08360d7c048808d00b6150426d8483020e19ec17f8645054201e2083c013011602f4066841b083a14e40d892d28117023404380130006149c25184a9011603fc083808d011603fc00984a90946059429c84a5238203844de85270796074c091c0370ec1038604380bd0026104406680e1029603ce23b83f081c302f40438411011a13741f7408d810e02f4009853901c2104408880cd094e03cc0468be90ae503ce00980bd010e03842088097019a14fc01f8c6f075a11dc647408d802602f404380e10822025c04680f3019a12a42b484a70946022c2a080070a72000c63c811d08ee0bd40e583ed054606f430d86b881e7004c05e80e10822033404592d3024631ba04bc0cd0952025a070c08b017a004c29c80e125a603cc066841b083a06c2079c087011603849698013000e000c0c4812318f1038604380bd00262ec404580f317d208ec2b481a901c103ce079808702a202f400985390da61b0c23c8095019903ce29f808b0a821a5407980cd017a107420d8539027a072c11ec2a10ae504f629c841d083608dc2bb40f3817a021c0098bb10a4e03cc04bc099012e08dc2b4412782ce05a42ed40f3811608f404380130a7e2ec425184a50a72149c3a78003075203cc083c0bf009a15a4083876081e7004c25284a70a4e) (q (ReplayFast.packedGroup 6 0x5660ac832685c30b84384427587e609d2092c40f02490b8e171857e860f028c1d142e5896231aa124c3e904910b8e05a8a02820b110408241c38a9e1862002c005038504e62ac8138828f0c540a342df88820fea167c3470fb50b2e2f98c728593027c4db42af861e311a062c54d01890a3e17a8cb88517028c63a426f895606e212ec6570bd2152430a82fb1481079604f80d6827309741e481e5027212ec2b7919f04dd0a0e0f68231246909de0b28583001509be5cf896d063e2c242b785b4845b32941a8415784da422203bc55d1f95016e116820e80270a2c14c892a801f004c03b805b001e055c2538539094a149c110caa90ae5087615e8ad7036d016e10e80130506016a06dc539183d016e147826f043a003c03b805b002614e4066815701b614e40018221194e15da110c53f00060e940b381690422233447888ef11f21644110921306be09dc144428f80ee14e4066841d083210541a88289800608a2141c5390222199210ec21d04df07d402d80cd062208d604a817d8e4e059c0b2816902f908a60248a32843b003c03b8013000e000c29f8137043a17bc066815704520b2447c4229819a000c466822911e22e0c20888ef0092164417842298ba20334001853f07a60e94209835f0b9e120a10ec077026e2334007805b019a055c188821d0836105c20e841111de23e4478835f0b220886110822922360f6c889422987ba0f64892422182ca3c0a10ec31102ca0874919841311e202441af8f051e020f5c77f421d8a72000c02488431465082e4678841015a236a0aac15502b220f2082c10516a217e448941fb854247a20f3c097002d078621e8486839f0dac53241058bfe2d42036c40f0981003e082800f053a004c1a5853900da09dc2bc406d80b6041419a816902ce082c001806d001e0a7414f801500260d2c29c8579022202440b3813d9bfe157c6fc41058026003c5878105069601dc0b3813d065e063413f80cb08f211fc06681e10d72073c228876083c314e429f85e3163616ca09ec13d00f1051e2878146827b003c009834b00b615040038167000614fc5e4827f019611e423f80cd03ce0bd41808695022a13840f0813c83cf059c007827f00262f2423c80cd08fe032c1a585410a7e1a2c34682cb09c2079c0f0c417082607820f3c167001e09fc0098bc908f20334065834b000614fc09ec3a5022210440f04105802615040b3853f02ca31dc14d8c7b0daa095c32082fb0d19003e03b8003001e04140f38049009a104409e83ef13d2004c4908611039d04f6009800f00ee000c08281e70092104406684a9094e044496881fb03ce004c007811100ee000c08280490822033425492d1094e092c0078077000604140f38049043a016c0098411019a12a425384a3009a044429c835102ca47bc4f49263027a1b4c1108b2711b623cc451892310aa260c4c382e3042a0c3431386db0c05088600380d5112624044858849016e2fca10ec16702d2019c10841e78026003c082811109dd07360b381690e4e399c1008e68839714e4114811113f105f680c81ff200d050600c85690822310a09ec0cd08ea0faa082c013001e044402d80070a72000c205874f027a041409583cd073231f2082c13d0026003c20580cd0952129c0888539007e005c585805b02ce000c0b4833516ee041209ec013001e102c06684a909460594091410580261504919812f07320f04219400f80b60b1400740f9883a324a077c1e71e61003e001805b00ea003c0b381650d3502560b3816502d20504782400f81de26f4001805b00ea004c048800f04ea09dc1af400f80b609cc0b2800f047e03e2007c05b04e60244077800300ea01dc007889111e223ac186813d02fa041404a828705121ff4157417d80ee2334109821d0442072c45b88f903522fa209ec05b11e202444de801302ce0f741ed827706be29fa082c8cd02ca0b8c07cc037055d025602d88910a1a05540098669197623fc369867d0d0e18dc13b88fd11ee23ec47686d909da0fe424e8774801f016c13980ef00ee059c0b28727061603e4007888f042a0254082888c812b01dc02d888f012219a411b81cb050e0a8415482a3115e20f415786db02b21284171876b0e4a1fc48d8823511661b4c33e8621086a22c2007c72700b609cc04880ef000601d429c8059001e04f40e582a1050606a404a809a827b1c9c048816702ca08dc461810582fa401a007c05b000e14e40b38be90476072c15081a90af2230c007817d01aa214c05b8f7281f3041444b40ef8006016c03a80130a7204f407c80ef012209cc20e8be904762cd413b80cd0bce49b41af84a3094e09d42bc81a9039a0abc11f889711d6041602c893681df000c02d807502ca3bec09e800300b601d40b4810504de0a3c44888e9047e239c1678ee901de2dd443542cf82ca0af4772428f82ce0a3c15e82011dcd0a3e0b4855f15e909be47585cb126d04160b38169059d03e609e800300b601d403b816702d203e408282df04de0a3c167cef31e463c5415e88eb02fe2462147c169051e0b3c46c88f1123e06bc11f8af5121205f415188c285bf000c02d807502ca3bea137c13d01f20414001805b00ea01dc0b2816904de0a3c16788d911e2228448f81af047e3ba448480ef04ae0be443c42cf929205a416788ab1336238449488f902aa) (ReplayFast.packedGroup 6 0x14fc00183a9074a14e409180cd0f3206e42d58415082e04ac137842b0aee005c29c8573054246fc4f5876084df033420b801702d20d7c20a800f0a82001c0b3814f05ce1c3c06b8b1b054227e48df8b9b0cae063404886cf180230c477041238a7e000c5cb83a5001e1504003853902ca048c223843b094e186c30a82fb0d6e09542d182a313f1048e0b48b9706be003c2c8810109ba029c0b38165006e048c482823f047609f414e8c2484772ef448f412382ca00dc29f800307522e5c29383a50856129c3b0812b23de0f0419785e7098104065cb835f0a7e000c1d4800f02d20b5c00381651266213c49b8101006e16844818359127610ac05689388203003c0b482d70a82001c29c8447087624e42538615124202a443840a789a604042a1859b001e150400384e30476151c5e881650246150c00784e30b3608ec2a380070a8210ec223803716a605a416b800304de01942b7812b0682213c48180a710e10d062a1800f0b3608ec5a9856f02d20caa137c123001e001c0b482d701ae16bc2d6423b8246001c2a08543001e134c0fa84e30876166c29f84c302d20b5c00183a500e216bc1378417126624dc49d80cd06b2111c2d0412389a607d42a1859b001e000c2718123073208ec03a8071089a11cc0a6423b8202134a105c20b03ea06bc39e81c3927202b448141238b36150c00784e30856001c2698515019a11cc237854117a2000c29f83a5022211540fa853902ca0fc42ed823b0bce15e41a08cd3035204ac03c81c302450d062cd854309a6003c2718455000614fc1d281110a72176c0fa8515019a11cc23783f1047615e42a0800717a210ac0b38165049606ac19683408477000c11d8b408bb7166c2a184d3000614fc1d2811108aa130228ac53f0a29115629f84a7019a115428ac4d5020111560fa800307321154038810089a7166c001853f02ca134c2ed83a50a2a129c2d58e7e8a2b16bc007816905ae000c2cd853f0bb60e944a185151636033228ac54309a6003c271816905ae16bc0b3847108e61b3c14289471232189c28a45db801e05a416b85af0a86134c271842b0a82001c29c878b11d6166c0b38321019a11bc838856521b9134e007816905ae16bc47585430b36150400385db09a60c84271856b97a60332269c00f02d20b5c2d785e1128e176c2cd80030a7e0e9449b84d30bc615ac4a085c121bd178e0b283bf1cfd134e2d7800f02d20b5c49b893b0bb6134c0b2893306b2408a2f0c00f0da1176e00786d1001e05a416b85af127623ac2a1859b0a82190c30985db0642138c0668b970ba1176e0b3907b06c62f6a2ecc99106b2256a2e9c62720f5174629c81370af1171629c85730b460d922cec40d0ebd164e47888f506b223b22a1c00f02d20b5c2a185af1279150e007816905ae164c2cd85430b8a17442e581670ba616722e2c53f00060ea4007854102ce05a426183610202084461b88f711d6284433886cf11fd150e2cd80030a7e2e842c9800f02d20b5c0b385430ba2130c04585c48a87166c2e58593001e05a416b81670b3a150c2a085390a7e05a42e9893d05862cba2e9c167099e159483a45d18b36172c2c9800f02d20b5c7f084dd21ce173e267893c8b97150400380030a7e1ce421f45c58d9e040410885b991fe23dc33888ea8b37166c2dac00f09c916c649b897b0cda25e201cc539007116be007816502d22c7480745ad82ca001c00188991276213c05c8f5c8b4f159426e45a182ca00dc007816905ae137403d89028b3b15947e0459b8b26003c0b482d702ca3eb48078b052049164e007816713cd16462a0800717a211cc2c7c14f01ad16361d58441072a1e148fc4583a3e21a4422b83d30ddd15fe197820e8adf0094655456981462e6495e454f8582090a2a3c3e50199145e28b8205040641a228bcf1104023c7a288caeb040a1a82286c41d00e113fe050914289fb093418544fb87460d4227bc30b22410a563be810b052905860b080dc83d707ac39d81ec80c7018c0a744dd89ba42dc4ea8fd489bb13dc26e82c321dd13de7f082bf1fe113be22485ed086d13b6032801689c346743f789f689bb0b0415e90c8830b06142378676830b484c0c244db82222bba1d0c7990742308c1a840df81be32bc2e344d58056328a0e9c44903a50de65d9837906c112fe2508fde8977158c79944b7937212dc16182bf1fbd12de8d28fd289430afc0c443df83720d7a1bcc3790199094e129807884830ef4120835507be1142249c4512381123e1188c688907422c2659082890312042b28ade89033a842b08e9888eb09ac55e446b8be2296222ec0c902991156253844d882e03320a2c50d0289076e0ed8023037d01060209242886b011402381c9184110ce1ed8203228d017610189f100ba1cfa1fec3a322ca2bbc0f18ca887f70e8c8b2875f15dd0e8e2a583a286e30dc4237836087ef132c22186e687d3080c4fa43e1850600621e6c5f517090d6e2a3835a8797157c88243c78abe3e3a1dbc55f20010ed62ad90c282af09a40ab43a38a9a38742a4854d115240cc2a389e3071740041bbc55f20710dbe1d586e486cf156c81e43658af22a9c2b940ef86ca03bc786436595da07fc101908483e70cd419681f305a607121a9c21f0e010cae51d8a351d4a0b04755432788561b2a18fc5c10d990c2e15f86990c01))))) (q (q (q (ReplayFast.packedGroup 6 0x5a416b851109a50b9e053800f02d20b5c15e83ba81eb053c07a805702d20cac5ec82e71dd213d41f18fdb0aba3f5227ac00f02d23f7457a82d7000614fc23284f50e0e3f6c10285b889eb05a457a84a909660d842b28fd485cf03d427a82e7001e05a416b816711d607fc3938fca89eb03d4053800f02d20b5c0b38ef51dce0afc2c888ea865703d4007816905ae059c5ec84f511d6145c1958ee70b230804779432b97b2003c0b482d709ea0cac02b4517801e05a416b805709ea2f6407a8ee906570384208832a89eb015c007853902d20cac206840b09e914460b4800f0a7213d61a884b680a716d40b48ee90732229c47b80531065139e15f81ff1de9048e053800f02ce05a450c8af481eb003c0b482d701ea029c15e812300ae0cac206853908160d441ddc16702d208441dd4123814e03d415e8057001e05a416b8541000e14e40b3812317a2172c0668b53081a0c841a883bb81de23aa091c0570312033425484b3174d03d609185b501e90cae06683ed095212cc1b04123824605a4007853903120cac06684af0966470425b432b82460624232816915ea003c16b8167127a0844475832b099e30fc86c432b82ce05a428890d28313003c001853f09c62e82091c057001e05a416b8541000e05945e880cd0246139419083e3031223ac0be8ef8831305a457a800f0b4d048e2a0800717a20334001853f174203d6053800f02d20b5c0b28a05203e4054268893c80af0cac02b80a7001e05a407a8189057a0b0486881231e4d062607a800f0656015c0538189057e3bd40918ff483130cac02b81691dd23f5c091c3db089903d6007832b09ca015c053816702d225cc07a812304de0e6415f81891de9048e007832b09ca03d44b98057014e1504003816702d210f421f81231fba3bd47e7818983fe08444784123801e001c00186710cde25ec4bc840516121e9411f890881eb25cc19580570246029c15e80f507320624450432b80ae048c00780030a7e05a41d283a908ca0eec195439189ce3c9a1a0c5d90b9a164a02bc123001e05a416b80030a7e24dc1a083a507522f64475839100ae11960078541000e13d4271405786c6000c29f83a502ca0eec20b841300ae11921c8c16518860eec20b882700af015c73243418b6a001c001800f02d20b5c0a78899126e048c49e859109520d040668bd911d6016436786370a2e0e4458d89348a2f059c0b485171e750d06007816905ae001c001814f1132059c10883408b2305a40b38211001e05a416b80070a8210fc49e839904de134e47582010b4106262a080070296032421f4123801e05a416b8167024606242c88bd909a624dc4758b310b6a24f45ab85a121b243342688fda8b43003c0b482d703fe3bcc79d8b051e85134e09184d3089916460078007029e035c20280d489a7029c00781690b222bd42d082c121a23c9c61f84d28b4305a47eb8ee90e4e134a2c8c0a7001e059c15e82bf1fea3f3c77a820109a70f6c478444d814e003c26982bd057e3fea1a0c00f02d20b5c49b88eb166201647798f3b1e862c1479141898246003c0b482d7000e000c0c48341109e1134272893c889b001c001800f02d20b5c0a58899126e113447580590b223c9c77484d11e3d1646007816905ae24dc00380030296226422688eb00b212e42d085ad123202dc2c88b051dbd16b6007816905ae24dc00380030296226447580590a8210fc0b38285080a1314598875d160a3cea2d0c93711d6016400781671e3208047a1444d8972001c001800f02d20b5c0a5889902ce320422a8919016e11342c8c0a7000e059c7a782e31da20f642628f4c889b2cec8f78870868306240a58123014e003c0038169068212e42a1859108aa113457a8269123e225407a8fd71dd23f741ec867109ba24bc2cdc4c50d9d11360038541097210fc21e84a3014e003c0b382bd057e3fd477a8fcf04d2247c44a839100aa2474226882488ab059c0b484548b23150c25c814b014e003c003816702d2166c15e82bf1fea3bd47e7826903fe09cc47885910509166e2a180070a8212e421f814b014e003c0b48af504d2166c16086711dd209cc20288ff0e4e3f6a2cdc543014e05a457a82690972052c007800702ce43447938fdd04e603d414288a10b2313141ec84dc8a87029c00781690a860af41608f808a87029c00781691e8e0afc7ac43418296048c0b483410ea216d44b988a717b2016447b43418246003c272834089cf0b0477444d3814e003c0b48fdb0582436210bc21711e911560c68208868306240a58123014e003c2a0800702ce05a421f897310b6229c05b8927050a063420284c50412266447b80590b9a1d7415e8f228313048c0a5826f001e139c053816905ae001c0018341127a22641cc818908aa13442678f9b09423ce222ac455099a3cfc09a8fa088ab3cf409a8f9c8313003c0b482d709ce24f41cc826f014e11547ac81891de9115622a8ef109423d4222ac4cb1e9e06247774399801e05a41cc8a631fb90e660b48c91001e05a45334341801e139c053816905ce0d0416090d121aa3e0479384cd026a229a1a0c2e704de003c27380a702ce05a43e18fdd1e8e3f5c77484cb04d225cc453892700b2063453442e7801e2c72137c00f09ce029c0b482d702ce294c57a893d02570af450c4123801e000c29f83a909c6) (ReplayFast.packedGroup 6 0x104409188e9123624a448e88250da201ac36e892f23fe2254287842b0362248a091c12304d22782080c2b1014e0404066840f0822005c079c0f30a7214a447441018562029c09184a7094604042e888e8820304040338065108a02dc4484123801e05a47c18f79057e3e62080c5410a72059400b807b84961744473861b00f503ce72482691c15029e029800f000e059c29f84c30c7a0f9c237808b09be12a414291ff00d613b403ecc2f11d1018e17d82d480a7018c195805280c7014c053816915ea0af409140578006103c2864053801e05a416b80530d9e251c02b893b00c6184c31882a102062462031c053001e1b3c02b807d06c605a416b893702ce018c06bca832155018e4a38b310b8208bc4a040538c42003c0b482d700fa24dc02b805300a215042f089470c86040406b80630259035e007816905ae014c03e85e1128e015c49d89370a0a014400188eb00e22cc4189916f10221e6c1948933083612c4066407d80ae003c2a0807d13f6003c0b482d700ae24ec03e89190d9e251c31885070dae035c0298051186e24cc24880f30a8e03342da83f50822103c205893d104e250449a815b044e13ac5da40f3801e05a416b891901e6015c0538541000e059c25a84ad01b210ec1718fa71f3e138c2e740d7801e05a416b807d1286015c49d89190c56014c00380d701ba01ac475816702ca05a4805905d0402407206bc00f02d20b5c02b893b00fa246431580f316b901f6007816905ae015c49d805302ce059406b8065029a1b44063807d04fe29d415080150c2638a203ec00f02d20b5c02b893b0006001c06b814d018e213c24a805300d623ac36889470626141c0328827043203cc02885410c42284461b8933080e01f437f81590fe21e8c3648469084212f4271893c81af03cc007816905ae015c49d805300a215040038003113214243688947062a051c39a881303021884508916f05422f2406b84b50a8e1fdc2af826e825f12d42bc410180060b1403a40f3816a059c007816905ae029c079826912320a1402b854114220a845e440f5895a2842079c0b500ae014c2a08007000614fc07980f5087e04bc1d28ccd082e03342328100825f015c0038541016a03cc07a843b001e05a416b893b00a6059c001854717a212b44278a1101760a1448c40f580a6015c007816905ae24ec29f84c30a8214e40b3845f0312033450884ad0cb212c449c91c1168903ce00780570a82001c3fb826e80af003c0b482d700ae23ac29c80f3019a03d420e841b0a5103d6007816905ae03d449b805711d61b444a3805300a204b6413822f1282170438140f581e603341fa800f02d20b5c02b88eb0da2251c36b805300a2001c001854702221044207840b058e13944998827128224d444c893d02b6089c275850f01ea21345da8715093a1bfc4a18ba30542051c05a812c81eb056c24f851d0a4903ce007816905ae015c47584a7094a174202bc053000607d402b8bbf00ea02e4253811102ce03cc13e829d0bad03ce253811101c314e423c8a750af1015e0fa8053001e05a416b8057109a12a422e80b98622033202bc00f02d20b5c48c81f500a6029c0b280570da2251c07980cd01720384272826b127a03d423f87de81eb003c0b480f515e6080489884d11ff103d68678201224d03ce007816905ae11e423984a3094e138c01c8943127a189c7f59111099e441a02bc00f02d20b5c48c80070006015c05b814d11310386007816905ae251c0fa805302ce02e4272893d16ae2cc42e18937081e250205cc0030a7e13541f2841700e1015e0b3816502fe3d6a029c00f02d20b5c0038167000603d4070814b00a6213c44c8057123202dc10888eb08021c9c0798b4880af014c007816905ae038422a88eb02ce0a1402b80b9022214e4097835101dd014e05c80e100a6015c053800f02ce05a42a18205057a0e6409182690aca13741f1808b04222b72102c0e10a8602e40298057014e003c0b3816915ea09a410b8211089a08142b288e909ba0a141f1808a842f029c0078169072103ce0ff8f7c8173038402980f500ae029c007816905ae1504003853902ce000c0a78155077610842e5843b09722d4c2ce835101e6213c49d8899126a02e449984950a120ffc2628f4b1ed63b6c65f81ff043a11d410b44c582d203847bb421789f2300a079c0f5029e03842a182e708aa085c1cc8169001e03cc5d584dc8733029c00782bd073102e600380030172213a1ddc05701e6014c0c483f085cf3004131885881e7001c07a814f01c2014c02b800f02d20b5c2a0853902ce000c1f1836104221b040668c3717162844367828502de3ccc079884f11d630041c040f382d2059c10880e101ea150c2268727042d038607a80070b1e03d400380e1029e0352070c0570222014c070840f031211fc53a89f881c3015c07980cc80a705a40b3821100a502e649d80b91131014e02b83ef01c2015c2da800f000e0fcc2cd805281c3015c206853908160d442da80a7001e05a416b8541000e059c1f980530a42131414280e105ce0b8c48c88e90733139c09140e180ae103c0a78411001e05a416b839902d223ac07089471282170c791439982d22bd4195c55f0899014e0a780f500ae104420680170b6a029c007816905ae0cac1cc8053181624f2195c26f00ae103420585b5001e)) (q (ReplayFast.packedGroup 6 0x15040b382850672190a053c7910761022e2eb833900d901f629c812e80db013c036808b0822036c027808b08220d8406683f1014e03cc2a0804f0c96059c03680ad02ca022c11b81ab00fa13b41738107020305bc7b340a782ce01b40568165011608dc0d5841100fa013c029800f000e14e4001853f019a040403c80a709da047c08a92770d120c0408385b70441041e0b3813f050a0b9c29c8165095a197c8e08106814f08dc0a880a7056904fe2a08628820f2fcc7b3897d124618c44c3410181161044036804f01b7003c2a0816704fa202406d86ce811701b4056804f001e15040b38017237e06344fd816900da02b400b91bf001e0cbc1688167031a08e4109808b0d9e04044f581068203005c080823311d2246c4258919125e2094494840705220c1416d85c322d501b6056804f001e15040b482a1053a043c32386cf02de01b400b81011c9e398c48c82bf1c85041e00b8101120101b6056806d009e0a8414e800f0a82191c367816f066a05940d4809b00ca0b9c7b3406d854201b203ec539020e2c540838541009e02b409f829d0c8e0a8c003843f00a6136421d836102ca0fb4066844700fa040461a407d821e0cb40298007000601f209fc107000e013c2a0843f00a6136405683610572484400b4107815a013c1b0800f0a72059c001853f054215b4083840b0822005c8df8b47065e16cc02486b700d638d42b28e58815b02b40b3853904fa0a842bc41078a82001c2b540db8a82192c32d8330815b006c02785390af215dc207800f0a82059436880cd0c96197c0808037186901ee0a882e6809f14e4027822501b6013e5eb804e80d714fc29c85b306d62c42027c06b009e14e4029800f000e059c001816502d201ec066840f0816104400b8b9b047a15cc02482a120ae0cbc0a882d1253101ee027815100f5025e105873d11e602b4473407b894e01ec15c804f0a4e005c04b81a7014e014c0078007000601e428982f3022e0134396846f24ed029e02980070006053408a407b80f6128c246806b001e0a8c36781a90202029a03dc527009e4792035c04f0a72059c142863b0ae6103c083404f80d6013c14e8bc8809f059c035804f050901ae0358141027e003c2a0807b0ada1e0a03dc53904f201ac03d85270822039c00b406b827e01ec03581f500a214e400780030a7e05940b48147094e18dc066840f081610444fc9057168e195c19785b30092095c35a82d11436073c4118b21122a0dac4818917119e19b41a9414780f606ea09fc07b0a72051c06684a7027e2c2a080c167185e0404717414d825201e209fc147019a12a400d807b034e128c03c82ed028e033425484ed00a6001c8ff813f013a13641f5413f801e14fc24584c309bd01ee029800700060cb4150810f00f604b40a380cd095201f627692d1253101ee09f82a100f601f442e884b021e213400785410a721b3c0a38861019a189c25188550bae0a8c424861b047e17f487d407d854214e403e8578828f149c1f38488827f0a84096410182ce30bc6098e0480fb043c150806b03ea003c2a08539054615cc02b86d1019a191424684a300fa30bc053c32d001e14e415085410c361ad4087828712562464480892f124624b416d85fd0cda13cc09f407d838601f40078c0880fb059c717406b801e15040b380a700d601f408088e90396051c15082a3021e23ec47388eb0da208fc47f86450ba5051e007816702ca05a482b832f05a223ac6048e2e8203059c0b28285031a18ec57e85d681e7043c5e4407d814e23b4028805301da01f427688451122127c05b814711d102de18680b70a562f8a03ec4a9019a104403e406b8aca01aa053c06b0aca01ac0b380a70173157471b408b82ce059411585d1054206aa03dc76701e501ae04580a700f6022c03580b90a7e130c08040b9897205a457a83d3001e059c26f809d20e6425c52e908c813b11bc31e406b80d6014c003815923fd022e03d800f02ce02e404e88e9020218f41f3808b094e1b3c47d88ff0c4e38ea080c1671c6503ce007854109520ab431e8783091102e60b4807b15ea003c0b380b9095203cc31e88eb15b641ca05cc07b0a72059c0b284ed062202e43a79003001e059c29f84c308de137c47b8483210101ee03d810100a2014c076800f014e23ac47680f3108a13b424f88910da223fc59c87310ef20da2087c00f02d205fa079c05100a603b400781690952033405c840f0816104408780fd11f2208416888f710d60d3c16c9284814f019c00b807d97ae006203dc09d00f6103c1f380f280f70274007853f019a053403d84c308de029c26f815900f905fe19682d082b3003c03589a080f7033425184a70a8214e40b2807a829b0334253809d025b003c2a08782813b003c0b38169050a18ec58c809d05a20cb45e4410182ce0ac408082850c762c6404ec14702ce0634142863b025a003c20280cd091a128c238809d0ba2059c142862111da23ec42288210532101c30f409d80a2014c076800f000e000c0338065013a23b447f889111e647fc08a803f1672137c477872f071e0ffc278878f0765051e0b382850c7604b4310800f080a014402980ed09da006c00b87770822171c47d884511fe224424d829916721c14329412d8a7212a4091cb150199040615880a700a6003c003810109520334242840f0816) (q (ReplayFast.packedGroup 6 0x102c2078539000604c405e8048814f01fc02380650542013c0298007000614fc0f280d901fe040c0538ba118c5029e03f8047009e014c164836107e501fe61b8064808f019425a804f00a6003c003800302d205fc06480cd00fe04540238b3f0c99011e001804f02fe0324029800700fe045c08a8065096a0a3c00180cd08161044023840f0a7201940278541064e0624099861d064a07ea03fc065096a0334205840f00a614e429f807f02520bf4180806b0b660bc203fc065096a0334208840b0542000c0b2816900fe04c402483e101d501fe03282a117c214fc29c8065096a05fc066840f081616cc0e480e70b16001c029804f0192000c0c5811f097210441fa80cb0ffe0f4c0b4815b105220bc41b882b10460ba424b807f014e07d40d990b482b7003c0ad86d10376089c31a41bb9302267c4aa88ab12ca1b5c28787928317003c0b4894a82ff019425a80cd02fe014c007800302ca05a4207840b082200640c581bb17ca0a0c8f3806b05e106ee0c5817f0822006429c840b081e019429f864d0b660c04247407f843617743eb87d10f2a01fc414882f086220aa0c5c17f08220064205840f0a72000c29f816502d2011c0c5864d0b660bfc5dc418b809e000c2058411008e103c1b0806500a6003c003816702ca05a40f681330d6e1acc17a8609022a047412e8149018e318464084590ae20734191857d11f104ce0b4816503da059c09941898006102c2088047081e0194150804f07a6014c007800702ce05940b4860b04aa2ebc32682ef00d604547538a1702463a6a0bfc39b00c904ce035845a824704cc0a486fd1cd9039e205840f00ca003c29c853f0c9a182459640658316048c02780650f62149c02982b301cd041608281471215039e02780e700ca006c0918053000e079406a847914e901960bf818901ce013c0038be900ca03542eb81b1853a0ae20bfc1230a4e039c0278053000e06c42548477002e06ec0bf82b8835f05a4485890311ce233c0d78af88377039c2eb41b18246149c073804f00a60d840c581a985920fc20c5c12301ce013c29c818a8313039c260417f853a0acc06a412381ce14e40914159865e0b42073c40d019a013c0888007067a003c2a0816701ce0a6c508827e829b003c52140e78222001c027833d00a612cc164814d001e1504073810f1422040a0a6c00f0a82059c36891370c8609fa073c5390956150430d804f00a604442598007067a0b2400786d10c86040c19686b500db01b40738147820a2d442fd898281cf150432185390c3604bc0a080ad01ce189447a414183862132097c16502d2406a073c16701ce41e40ff8f2e81cf003c0b282bf20bd02b6007816921f644cc15f90da80db2434481890b11ce0ccc48b8915020a0c1427982e0809f003c2a08167009e04440368285186e2842036c04f022215040368c370c8d01b60278111001e01b407384b101531b3c0b7406d809e30dc036804f022202a405680e79846013a054c06d009e10340888053001e039c42580cd09562e5c4918b5d04c61b3c497812f123204fc49380ff015221ba09fc671084644b2097c053001e03f452186a681cf013c2068502815b2d745cb837900e7059c039845e80db013c088800f0a8201b44c88c37101101b602781110d7601b461b816e80db013c088806d0a821aec325808b1312014c00780070006059408e8a7305ea263c3359060811726242a086bb0c9624940078167011624ec33890fd216609a47d3408b80a6003c07e89a080db013c08886bb081a30dc066816f096612ac42c897d00da02a443f406d8a821aec325805302d2042407f893b05ce22947bf82b71f15013e29c80ad08da022c03682a9009d02b6036808b055204bc027c0e7015a01b404582a90e2e1784027800f0a82001c24684b517a212bc0b792771492119c4a88831132226344be890d1312101c0ad86d7093213a428092c4825f04bc036808b05521c5c029851323cd04be056806d01160aa438b85e1009e014c00785410a72000c0b28169027e04bc39d91e717c20a0c073924f0672186c2c5848d02de1ad4233898f131a243422787be827f02b4036808b05521c5c2f0804f001e150400385390816033424684b517a212bc0b792772382292423389890c3625444188991127625f45ca84070b7d04be2f08541009e02b4325806d01160aa438b8361000e14e40b38351025e050422082df0876117c0a384f102b204fc414882507fe18c41878d93029905660b3845f125e09c487082691f2504fe16f813f02b224ca09fc15b05be100c27886d70a0e1ef440981670a82192c1b08007088210ec22f816902b2246c31882af027e0afc1348f7e82b3141c36b85bb0ef2100c1b6414d8abe2a3a0a3c1670bc2150402780ad0c960d8400384410876117c16f806d01160aa438b800f0a7214fc3c0891d105624d44b584070c62056c2df846712c6033426f8547064223bc1c082690a290506036808b055217840a0924f130d0506056806d01160aa40a0924f12450506097804f015a01b404582a90c62119c073413f8c62088a097c5e10a82013c056864b00da022c1548717124a264449d862d01b720c44a8840712c214e41a8816502d20b7c27880db11ba08c48cd8bbb0e55036e36b815b001e059c10f82dd1d6e3a5c75c86bf04c902b603685e1009e) (ReplayFast.packedGroup 6 0x3c01f80130a82034c5088053007e033400980d3029200e400785390d9e29d40818bd9021e0a6c2d4806c802700fc01c804700a6003c2a080070a72059c001853f02ca05a4009814901b20334251847908ee1854367803717b2041414980ff01fa0ea413a8141015a01fc03190b1187e44ba009c03f00a6150402180ff019a004c0458013007e010c066805301fe16f401c800f0d9e00cc2e38760806714e42a08617008e0d8c0b786a7095600cc5ae8059017624ec4c6898f121a17ec0564013807e010c066848d00a603fc2de8039001e15040b2803705aa17dc2cf84470b8e078c06186cf02de004c7c980b7001e01cc134893b131e264433690fc8027212c495892d125e2464437801302b9010e01c8053001e150400385390006059402180370c2a0334255804914860472024cafb143d010e01c8541008e003c0038165019a04b4367804900aa010a045c0c30ec1010e24685390a82185c023800f000e1b3c0248363087e05bc353811b0066010c009898d131e264443f890d131217ec5b3407d82ca05a417e803d176d01561b1843f02de022c82a8b5c8087011c1b185390a82185c01986c500b100fe029800f000e000c0b4803f022e252c08f403f80861c44066805501c200fa03ac165006e025c097403f82ca14e42a080390086171c30a80370e22033402a8761008e003c0b380030a7e0a140c685d708e21ddc0d884df00ea005c1d2803f0131015601c80430b8e178402a4063857e04ba02ac1650a72150430a8037020a003c0b381690c8a01540a0806315ea42c415f907880c7158c056405582ca00dc029805182121d82021c0530a820794021805105ce191c02a816f1ce901562a0800f10110146029800702ce000c02a40438072010c02981e5000e14e40b3800300a203cc0c6811502521d7c03c829d0af1014602981e50a82001c001816505ce191c0288115145a0402028c5410072010c029800f021220242a0864705ce014c0f2804706c600e4007816902de03347cb8f7f1f4e3e2c25582bf0b6224cc1ac893a8087014c0f2854102ca014402182e70c8e040400786ce8087059429c85410c2a00dc003843b008e014c0078167000614fc079818d022a04a426f8079074a14cc021803f00de44dc04881af028e3c1a028c05303ca001c0b3800300a20156079811502620cb413e405180a60794007854105ce191c0548b5c8093011c2a080070946078201cc00f0da2012402380530a82014402a8645017a01f401c80cd094a12a41af806302922f640538a8302ce29f2053c16702d203bc03f4063808e15043228053000e121c21e80ff02ca1d8403182550546175a03ec0d500aa01240b780bd000e150421d804706c6191402880a700a6003c29c80cd02a201f406d861b01ba03fc5ae808b00e624644978923027e249a045c08b1321037600780630d6e011c02980070a72000c29f8165023a137c12a83a50546168c2ba40db801e1ad45d283010d4d01f60b785410c8a003c02784b30d6a01f41c6846706020bfc00689b5127624944be89910b8a036a06ac055052e033205ec055000e171c05e8c9d01b102f602a80490b8e05bc2a0864516ba015402485c702de1504322816702ca0334255805920160594134902e816f011c1b1800f02ce05a457a845f20f642cc15f893a80b3011c1b181650476412202ac0510092016414e8055019a12ac2eb40598a82059c13f8bc901a6190a02ac00f0a8214e4196829b0c361ad2028c0a70092014c0078541000e14e40b38003022a0c0435a80cd017a171c30d8051053609fc23c8bc880a3003c001800700a6029c08a83010d6a02f425484a5091a17dc02380d500aa0374091805112ee189c4bd405182ce05a405b805100b2084403f4123915e189c45940b78606014c07681450e0a02da06ec9430c4e251a05bc05301da037405b885c81bb0a3432a4055801e000c0038053014e045418086b50bee011c076891f109624ac48c892f112a142c009805518ae492c3984055912a011c48f805100aa09cc093882481ab001c06a85410c8a003c0018053014e045418086b502aa011c2fb8be503ee037448f884b1256246449789231236142c36d853106120fe43f087eb0f7a1fc4278831f123a168c49440dd808e0d7c5ed826916bd02f62fb804700a603b40078541000e059c00181690c86060406e816f009e0b9c7d38f7f1f163dd415f8943109a24ec48c8899126e14c428282670e0a050a053c00f02d22cfa03fc8ff11f6189c474406598621a7a027c5410a7212bc231404998ba0594305800f0d6a0c0406684b5095a1d82023c053009e019403f8047024a02f403f8047009201940b280a70c16003c29c853f081e102c2d981ef0d6502f603f8047014e003c29c85a505fe1ad409180cd0822005c05e412380ca013c0038167094e196433140a780fe011c032804f00a6029c091864d0249048e03f804700ca013c029816502d207b40918125819a129c1b081a882470124001840b16a9029e091864d014d048e03f804700ca0a840278007019a129c073c0d90cb6040a053c07f008e019402783d300a6003c003816702d2103c205841123ce01ac18e8a171d4e3a6c092812303ca035431d8a748093012403f8047014e019425380cd0822005c2078682809301fc02380a700ca129c0668411002e)))) (q (q (ReplayFast.packedGroup 6 0xefc26a83fa81170efc95a83ad0a96042c1a840839f5e020c01a8e12809311fc024408983362b32043c41107dd020e4ec8fa880ff48742c6874880a30e1c028405f869217c48c740038006017a03ec00317bd01ee001919680eb000c291407380061c8a038c00315c101be001831880db000c8a2406b80061dea032c00322f9018e001863e80c3000c62d4059800634ca005c0030015015e001854480ab15942af8fee807f11fc050803f087d014e1a1855103b900ce019836080a3006c0718492809f06940f887cf247e1f540308b348093000c2f88349014209ec1668cdd0c96151434284e4808f2aec90e8cd5034a1d241c38c3b082e0072021c1ad037248b201fc003069211ac63f8685144d00e62538220806702741af40178be2322a009c5f71391003e15d8016801b12bc2558016800f17cc1e883cf089211142c28707171d000e00680130006104c20b8017000e149c15d40038006011c006801307121d2420f808f1465000e001800d002614e40b281690832107418b85df06a20a0c114400d8026014c00785390a7e013c00685770836104c0198bc714d60cbc8f385b30d6e01ac6f740338006011c29f80130a72013c006857708260e9420d81f9007200fc0038527001e01c413a8033186201240788ce1012201ec6fa400d809e004c09b800d0836010a006c00d11f2001c023805301da003c001882100e205443688891012230c43f288fe809f00fc0068013008e059c001853f083a105411783a511e201c413a80330abe33da024c007008e000c317400d846a004c00181f5008e01c42f080570019010e0098539083a08dc2b982a1237d00fe009804722b500e600380130a4e03a415684288067001c007816702d237fc71b8e411cc2128470740078006004c0038415083a106429c835102ca05a42ef85e503d60a22003c5e1000e0036023853f0026105c20d835f0a72059c0b281690aee15cc11b82a10356022404782111862003407c800f02ce00cc03586b30cae480c263403382ce429c2b2911a801b004c20b85390a7e05940b48086800f011c0b4816700a6321c10885e11862001c006816902ce0844007853902ca00e400b85731bfe38dc7268e411cc20a840ff82bf035600cc4754039811a004a006c007002630a40238053190e05a40b38211008e003c0b286d118623892003c013000e105c01c8047000601bc0b481670422024429383df082a178403240078072001c01f80130712011c009841f001a27e201fc003008e004c029816702ca05a418b841d00de177c10882830122479c73240078072004c293804700a6003c00380030a7e010c01f8415074a012423f84df009d01260098415083a10642938b730006011c037835f001e059c0b482110d9e024434f8003008e14fc1d2835f02d2059c10882750a720d4404181e911e22f3c1358f32807f05a40b38049042200e4023801300a2105c04885270826014c003800302ca015408f803f0b56399202ac1670a7205940198c6d0aed014601c80130a4e011c0298007000614fc1d2803f009f047c08780ea807f05a40b380490422010c01c8047001e137c8fe847f0d9e30c401f80910d3d00fe009853908361304150803e809300e40238053058a2d8a021c0070072004c2938160807f1c5c2bb40398026011c029800f02ce05a40a480c7019200e402185e500921b3c1088c3102d2059c108804706c6013c01f9244809f059c06b4049801e15044fd40438192031c007854113f605a4029814902ce082401c804701920d8c0638013001e1b3c01f80431e2e3c5478c8f0f0d7a30c44bd84190681010e0b480530292031c064803902ce082400786cf007e0124021403f807e012472f817d11fe30e44744049808e0d8c00980030a7e30c404187270832105447f88f111ea164c1d283db0c62445a01fc04706c6004c001853f02d237fc6188083083210541d2827504d63cdc79282010b2500e60648053018e05242a0816702d217843258039041200fc0b3804706c6480a021c16702ca401a01fc04706c6004c0b384c71862106401f87270abe164c84a403f808e0d8c79b80950b2500e60098093034e1f62009c01300860124028803f0026003c2a083390c8e1b3c01f805100260ce40b780cd007e150402880130672191c01c8167095e12cc0278a49020a2d7402c90af04d243ea028c013053e010c0b3827d0093038c06640438026140c0098539019a12d4060403f9886004a019c00f02d20562009c03300260334256803f00a6003c4d0814d00a100fe029800f01fa290c3b040338066004c01f8043019a001c0298003023a12c42568017003601f432f813700e9010e066800700a6000c01f811d002600e42a084a7087e010c1508165170e12c429c84ad094e15040b2861d0cb622b40b38285008e0d7c2ea89051cb9010e00384a70542039a01fc013007e014c07f80cd095a05943b0865f006d00fe0098cef00a6079400780cd0da212c42568043020d00ce2fb801302ca00dc019803f10aa02ac485403f802617dc019804302ca00dc2218cc5002600fc021c541000e33bc21d403f8026033402385390962129c1af91c1120a43fa019c4ad0199004e01c853902ce004c01980f304fa0a7414d80cd007e16a4082403f8a72150430b85a90282003c0b28169205a417c15f901a8067) (q (ReplayFast.packedGroup 6 0x3bfc1ed89fd0882487204ac02d013a48741c38094811f00d44d5400f801e02640478e2b0b06387204cc0c51c3d01f6546825d0d6d003e062800f0211009e0628099004e386c70e8e2b1c3e023c70c867508820e8c5184027871e0074811904b2086404c26582bf0cea10cc22084431dfe40cc8238027013a15541aa8f6107562a1c1ca807d2091026606281090132043c05e810b001a0eda087c0c502120264007810702173a0c06890328133026405e83a3127e2a841db4109a08200747104099801e026450a9032813300d4007ce1d1bce0ff470f400d805e0d1c657809d06ea0ff467284fb074600340078099092608dc2578c1a820f07c404182e50ced041606289aa80570d24050802a820717c4051878b0203111406680ff878a210a02dc5550225012e0de83c12516016c02540fd8f0e2a244fe40fb8706196c1b240f18b1200c4197820f038d03be1eb80ae816302c4589402b8056002a062c0c5113d038e23f8cdc81bb17c413d847f193103162ae80dd0189038622084fc81bb00d471240d5877e165a065c44313fd03162ae89ba8177152c1c38749018e0d9432d8492816700040758598815b486c1ca408f871e007400b8e2280df161c0e2400d801a01ba007c3750896003c20b80c4803b2ab400e804f06ed01f634b8786803b01d400e86330f9618ec0414075809e4002030c4a903cd0076030863306fa07c400e87ca80e702cc2a74061802e18cc1be81f1158a1f2c0cd870b019602b4517403387b61e2200bc25b01aa005a00ec19b0e16288c00e40178066023c00b40298052075c0408c94802f00cc00b806100e601d2019c563002e0184039803301b901ce103818724520a02030c07d00e60184070407d8ac601cc0308a5080e701f403980330175023e65080ba80fb158c039c06100e600cc844407599424222039c061241201cc03a40338066005a03ac01700c201d403e86cf04da0a1409582d7173a023c019c3730065023e84286bd211501f603e8ca121020664044c04f1c6101d652780619942018486f801700c2019403a408386b6022203acfe9217e0af4929903880c30184039c065002d01860308011010501866508367076a156c870819503050076033801c802f01840718017009e04f2030c06100ea018403983cd011d039e5a786df0afe0b4a047c0e301ce023c84240e781c6156c2af908880e7038c039825b01b70f1c7b5407380e6036c07180e71f863f4c25f8fec81cf02d406d814b00e6038c09a821105ae03bc25b8ab681c7004400b40e194f243da06dc06109b2028c06d87c7195a10e206dc061060e11bc06683e308260d7a039c07300c3018400b801101c2284a00bc01700ea036c00b4075830a47c200bc38b002e408202ecae70ae9005e02e80171e0a3b4c05080f0802f40e402e8421139e039c0718017049e01d453889d7058229141018c8d04c2499c827405d80ba3bf2078c017148d017607380e3207201741d180a31f5e156c81e85f1170a0c6c1e983e92021017600b824f00ea40f425b901100ba3eba073c0612069038e030807320690176136805c81b3157c6f8406180c2035606a8ca11c3a004471880d78abe394a06ac47b13a624c2030cca100c1031604c8335046e493c60d40bd8abe385a043c24d201101860308087009e4082030c08700c2013c740406180c2021c06b8409017a01ac062825b01aa3e4a062c0b508120a1410880ef0296031406c40d78716021c03085f304b6035c1a283a322ed03667998eeb1e3a03bc8fb8f0c818b03143e440d58ac63daa062c157026a2ad2043c0610be60d1470e8deb1bfa391c0438e09157e01ac70a80bd1c7e395415e826d00ba10b488440bd8746283a043c0a10ede02f2030c06108f618cc030825f0be211ec72b8e4701c638540b680c480c3021c030838f01f6013c030801101fa38c2030c087071e03ec0438e8100c2020c1a280a10016008c23e84b720420d8c0a783d309fe40fc13080e6810f3284043804f010e035400884bb1bf1021e06c80f106ea0e3c1af8371010e003a078c0d51df903666fb80d581aa013c06c80f101fb158c72a40d99942035402780d5002238c206ac0d519423d7a06ac0d901fa0e3c06a40fda07e3a040358083026a0b0426880fd0dd209b41ed905c81fb04d416084d1138103ee8fe80fb110103c607891f0818b13445b682c10f0e45543fa862280771d5c3a282bf036a090c0e4803a809f03141a2804f001503e62ac84e081e711141d040f1830a036a076c29506a103ae2a88240807f17c401f40e989b215a2073cbf716d9038e2f880a31915038623d8b8517660fba06ec55b2109036e12f80d481b329dc81740d7832e083438540d58d2248cc1f7840f245a0aaa04ac09511ad034e0bd856514fd03262b28a92818f15241c3822c8187157c2b29100813b0d0c04e40c18ac6157c87b40bd8be611f421d814f02bd02ee2af910c81571d24055921c816f157c88140ad83e221943ea40ab88820dba003c5f309ae161400083a30a320ea400384370222470203ec5f30b0a0e8c03e40a98aca2802039c3a300e5029e0858aee813b027c005409b8746337a04bc3770abe158c2a5807120b90256040800c812702fc175809a800f0ee41de84d70126000400340938b8e1cda01cc37b0a4e00e431940918abe023e2b1910c811b) (ReplayFast.packedGroup 6 0x96010801b02f603ac012855303b2276c0174025803603ac010854d01d2013c08780251bd500be5a7820f045605ca012c54d002e020c155401d8f32068c1d783830af5006e00d855f0235006e2b2855f003600840bd801d005e00948858021003a05ec2af8565003600bc012842f088615340428a0f221209340384025804a075c21783430ab2467407c91770f8a091c5c482590eda076c0338691223644741fb9120805f157c8828021085e15942af8559149a020c88c401d8abe00748858ca10aca3afa00ec021005e159400e81d900a900be010802f00ca047c1a28aaf0121019665080ea805f010401780651d6a0934221855f00e31fa488740659942159475d824d088615942af87e9224101565cf919d01f20a8c0e082588083157c09690de805f006c039401d9bd60074759401b8abe15940838041049a042400d81170042008c0eb855f0aca041c00b8559233a283c3e282591506448417c80b1009a00bc02a401b8036045a020c0172239006e2b280170042006c6f6402f875603b200dc679034a2aec1c381d50276006a012c53b0a6a192200cc387034a19e43a4804100310086012855f217e00840bd8065004a293c2a68071002e00bc08c4065819200960108065004a0b3c05b40658aca157c0108025059e3af2012c54d00420094049855f00ca039c0489105221644240388443049a0c2c887406580ca02de2af804f1be1019601285650126157c0108a832236446488e80710886093427b4025802e15942af80210a9a048c01280652201024e2b2855f020e02162a685650abe030486f90e90107020c1b9849280cb0efc0328093010a4592049c0ff0e92024a042c065077e30ec042856e813b0d2409540218abe027401090be813b049c010809d0272046204ec1290043008405b80d50043035c0938125194215942af90e9022a008472d809d02390496093855901fe02b206bc55f024a440c09280d58186035406b4111857a0442092c559024e04940988081070a0e1c2494131994204c2092c07b024904c62b2812f8abe396a096c5650abe3284874412b814201b203dc34919b219e43a480a100f504a600b80c8824f157c76280eb194203546f541258abe159400b8e5a8237034c650910280e715942af911919424412017c073005d04662b2855902f6157c52790c714aa020c22840d981b2013c075c55f0aca3af2073c55922ca046c577402f822600bc2c083bd01ce03ac27181188247159400b89e482171564085411f8aca3aca08bc0170185042e122811681cb069433c8abb0efe042c55282a501c904760d2867915760e1c3a4921d0082335a08bc1a50cf20e1c3bf8aa5003104567f7911501ba4462079c2450175001e00380f30595044e2c083bd066d044633c925b1575043e91292270ef9042e0ba877f154a0052084c01701a5041e00b90e882070d242f88ac281fb110451b400583b205ac002827681f7077c0ba40f18b0a1fca028c05101c503b65108be70a9d03a60e8819f02e5039e1e1837f1351038e0d283870a79037e8a8915f072a46cc8fc40518ab2069402840dd8ab246f2046c54b01f50126046804881ab0e3c00e40bf801e02fc006c00d200d01fe265807e817f0ddc2af80bf155a3892067c3d913f9004e00b801280af0d242f6855500ad01f6224807c817f003c08240bd802e009a007c0c5001d02c62a581028127024c3e080be801f004c00781070039029e1a180ce80cb0efc26c828b01d2136c28d40498746000495a83bf014e0e9a015c02b00ca0122056c5950199026e2688a210756023a01ac0350133003481c4035994200d204bc9cd072902561d1824322c21d5c22091510159023e00082c31546181c07b4045808a0be4441405d80ba15da041c5270cb60e0c110407381be47c2030c71f22be02c407b4035818a40cc01a809880970284071403981420372019c3970b0a0234003400d804e003c00e800d012e00c4800801d010618cc560834b0f9500c60078aad004f0314009d033018a023c007ce1d19420262006c0c5001a005c007893f002e031401a9032801f031400680171c3d0036006800f0066007404a9020801b003c019801d001a004c01c80610096009c01880f101ce01cc1db4027955a009c81b404b8026018401c800f00660074006809b06760d340fa83d307c6012c81b82c1099e156c77e8719207a054c7af409b801e004c03082c1007200cc00e8095004e26c480b40279dfa009c8084095995e012a030cab30026003c019801d00c20d341f1804b207d018650289b1203d00e600780390065004e0078033003a00347de803900263eac571806080e700742c48caf0b320ff40f98bc502c614bc5c840618b1218341f18faf00970dd404d40139dca2f344f8874322aa090c595801315423eba01cca15003900ce0078ca11c39003e00680c52046412c8218fb10132003c8198eff004e404c3079047099e0b042aa8039208200cc37a83db01fa412201cc60f208e155407683bf1d05009e267880b04061d143a1821d22be45540398426801f40cc7d89043001e02ac820400f81aa3a0a006c027001e025405e801d020e0034025801d03e20df431983e300c219da006c00d0b123a041d180390d0102f64ed801c801b00341ba8caf0492339204ac00f004e031482590431d0640cc0689041012a))) (q (ReplayFast.packedGroup 6 0xa40488025001217243ce87bb000200140658e34800b009400f807f000d0006012801f000e01fc012801f00c2036400380090002385c03880051c5900a600f8ca100c2036405f801f1942018406c8003016a2a440718027817238ca012c0d9003e328403080bc803f036407440098082002406c8ffe8013036400d90711942019a003c009019203640358009002e009c02883a300e6001c017802500520af400f803b012209344df924101ee1d543a9871f22a21fe40e4874102f21fbc0db8259042a0be40198ea3015e134407683d50e9a19ca019c001013601140268e3d01020eac034808a803f38c474b908b015e007c02f4029804a00bc0398029211602b40574029800602d401480471bd100a601d8025005e000c05a8029008e38b2014c073005238f40778e36804b0e8c012803320ca283c74b402580e604440198e30800f014401283a3000238c46f4803b0226001c0249165007a38d471e80e11c59009603983a3022201dc8328e9703ae009203bc07b1d2616240818017090101ce0518076808b028c000804480d7002406c80428053028c1d18001005228ac3e280df04b1014600b801d20fe005c8018003016a011c719401d802e03e2004c01d01b20024073908e803b159406c80b080130324039400381b6028400180090796036406d80a10006420c004cca10006036c05080a90006036406d80a10181000e0018ca1013203640448003811e014400180d9003a00bc0049065015638b2004c08f01b201ac4d6807900a2023c06c801d005e1334004806b074602145078a2b048e02541608a9c810b023c06c801d005e03ac0284079818a01aa00ec06b018a023c00180d9003a38b483280d10216419200ec06b01b226bc2c48001000a0e4c1ae808503aa0744926801d00f10026047800301b241c48318009005e012474a4009811e0364838800900a101262c48048811f1594035405180d6159403580d9149500260558e2e800701ac06380c500d6159406c8a4b011e159406c800100a2000c0788009039219e471840098b0a00244d9824d0f4e0242001c0d91d2e027c0e489b3049a000c048409f81b219e46f44051811e0e8c15e925d1416159406c80512116027c2208425153e115c8598ea300922bbc29d8a56813f0e8c8b28ea280a30e8c92082bd00a1023e2b280d901b6027c1d190711f82034c83e808f0882459474a408f899e109c3cf8e950e361d041df808e81a7159406c9071000203c474a40c780d6159406c80c501a638bc06c80db013e01ac2b280d31f8241c401780dd012241dc53680c720f5037606c80db013e15947e084cd17820f5c83b40d380d6159406c802f14960e8c15e84cd2482282c38f89cb084d01ae02780fb00d603644ef80d3211a41fc06e900281f701ac06c80d3004e006c74c801b20fe277c1d1800101e2459407e909680d7036406d809f00d62742069c0db013e03644e8406b81b201ac061c0c320fd01ae06c806b004e006c83380fb072501be069802e80d7009c06c83a30002006c017907320ce01ac3ab80ff02f2091c121854f056201bc84b40ff803603ee0eb8e9881ef0e8c3768a0681b703dc2b2855f1f2a328406c80da81f3004401340f781b203da04cc01b013103de7388e0516663d6a075c0ab1bd103a6030806480eb03a455680e900c201d2074c061194238c2073cca121050196032808981124002035d15122be46d483f4023a006008c0eb806b20fe15648ce8a0f0f8a091c84b825901ce0be41d5804c81af063c0b940ad87ae421203ec35700a9017e1ec808a806702842ae805e800f00cc003405f802e38dc023802680b7011c71b4057959e15d2021c01700cd00ee224921d245a00ec22480430ace1be2021d22d1bce0f14056403b8aaa1124277835500ae005c01380430cd211242aa85ed06aa006c008802f0076091c30e839f233900ee224855506aa0eac27784b9072a454400d8b290146016c021801701ce2a6c00d80ed00763efa02dc0430cd2016c02f8b2909de028c272405f80be12940d6405f80be005c06b848880bf010c334805f00f9039e83980ed1f89037e17b82ef037d010e02180d9802200d206bc0a10fcd010e0648043002e02f654e9096808702f4008804301ab005c02a404383a648b404680428193005c0274057873a015a060c0b11942423a058c55d214101565418054814b157474e40918122328484340919532424a01ece3901a23a7a017d08121361574650908c802b01b429b8343069202c4060801b0192068404887dd005e005401e8453168a21f40528856819314dc06081a501f502de06480b7211903261ee83d92135030603080b1068a02fe0629002816f0f6c84840b18a6e064c01a40978a4e199c264408b9e1a1aa45568df880730b340c980388107020c04b40078b0a022c00340978126005c3544093803602fa048c2a5055205da042c5270f320cda041c011001d01c601d84cb01bd019e83b855d20e501964d7907e80ab01548488561215501562ae8a84803f020400f84d105860152030c04f0036157c650903880ab10d409080f719b61c740e48787012d013e013801b8036013c06c4051899e0182027ca910aae077c07d8179033e094a017c1a104a100960ce86df0fba30f40bc4021834a2aec1c38051054e2f5200dc025003600842c483a30c91) (q (ReplayFast.packedGroup 5 0x1d402780650006328480180011942015400180f31c65000e06c856506ae009c06c80030aba159400090850e9202ec07983c91d15000e06c807c80030004062801b01b20064000c0030002495401a40038002000c003800e8007000400680030076005c000803508123942001c035032a153400180d702e20a6c02e8009000a179a004c05d001615e2000c001002e2a5400b800900c24242004c01700aa002400b801100363a62008c0170abe02fa004c00f0a5a00242a581008013003c00485f108fe14b407a803f00490026004800f009612e423f8017241a135c0378015013a004400d8012802b005c041809308660af47e24013802e0412006c0d9002a004c00640078056001a00ac015138a004e06c8017003a007c00982452005004e00f801b0025007e00e82450189007600b801d1c66005c097401d8aca00660218015818a036400780010692006c00a86791576072412380190052018c0858fc31366419200cc01b003226b200ac0d9003602e2007c01d001d004600b8e98801f003c00b80c9200638cc023907e801f159406289af0aba016a006c0170185002600b89de800303240008008801710642f3400180220002004c0350001000e001854d032a01745658097249900162938666800715340108acf15961322000c003001a155c000800f141e0052000c00b000a26bc000801f00fe00ba002c0b90015000e00180018002008c85040038006002c1ab81fd00160d5c05f8005002a10bc00f8009005e1a3c3c387a1258e11044d68d3d00aa0f1404680cc800b001400a40238aba002a002c00b000a26b2001c003002b029400540038122110c005801f005e000c01181d7067e003c00a80cf0115005600a8e3080472b24005c00b19420222005ce99000641fa000c01f005e005c000800b0076008c74c400b8002005c83f4001935a157406a8001002e02fa000c5f100a600ec04883490ab245dc000800f214e41dc2208699049a18041608fcb005a002a000c0010f1500a6000806c804b0004387401580020052005c001001500860c88056803f0004127400fa1162a746509096801302dc5e740078072003a002c00100b1000e05380018002007c650806101b238cc000806101b202e2000c01f0062000400f80070842000c05a83a300423364122851f01c9000600f8ca100c2036400384210052000480180211c65000606c806100520244012801f0012001c210800307461184000802f016600141c3921d0042124c8028087006e1acc2518699171900160038421003e018406c8001005e02cc0148091004a00240018e351386043406540018006001c23080d900c2) (ReplayFast.packedGroup 0 0x1b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38300 : (runProg 6 (evenMask 217) (s38300,get4 s38300 0) p38300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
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
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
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
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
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
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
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
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h50 h51 h57 h67 h74 h89 h95 h110 h111 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s38300 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R (R Z7491 u18 18) u34 34),(R u65 Z28 65)⟩,⟨Z1161,Z4903,Z1161,Z1161⟩,⟨(R u48 Z2044 48),Z5813,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6745 u4 4),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z380,Z4170,(R Z7589 u34 34),Z380⟩,⟨(R (R Z1409 u89 89) u95 95),Z5143,(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨Z2235,(R Z6070 u6 6),Z2235,Z2235⟩,⟨Z3140,(R (R (R Z6949 u6 6) u18 18) u34 34),Z3140,Z3140⟩⟩,⟨⟨Z650,Z4422,(R (R Z7737 u34 34) u119 119),Z650⟩,⟨(R u96 Z1561 96),Z5303,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2404 48),Z6344,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3393,(R Z7087 u18 18),Z3393,Z3393⟩⟩,⟨⟨Z967,Z4658,Z967,Z967⟩,⟨Z1857,Z5606,Z1857,Z1857⟩,⟨(R u113 Z2713 113),(R Z6542 u34 34),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3661,Z7342,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3994,(R (R (R Z7512 u18 18) u34 34) u89 89),(R u65 Z225 65)⟩,⟨(R u32 Z1216 32),Z5000,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2083,Z5857,Z2083,Z2083⟩,⟨Z2999,(R (R Z6798 u4 4) u18 18),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z447 65),Z4222,(R Z7614 u119 119),(R u65 Z447 65)⟩,⟨(R u96 Z1446 96),Z5186,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),(R Z6128 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3179,(R Z6969 u6 6),Z3179,Z3179⟩⟩,⟨⟨Z671,Z4484,(R Z7793 u119 119),Z671⟩,⟨(R u32 Z1633 32),Z5432,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2468 48),(R Z6396 u18 18),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3449,Z7111,Z3449,Z3449⟩⟩,⟨⟨Z1029,Z4720,Z1029,Z1029⟩,⟨Z1918,Z5677,Z1918,Z1918⟩,⟨Z2771,Z6584,Z2771,Z2771⟩,⟨Z3703,Z7382,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z289,Z4062,(R Z7531 u18 18),Z289⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5062,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z5950,Z2136,Z2136⟩,⟨Z3044,(R (R Z6825 u4 4) u119 119),Z3044,Z3044⟩⟩,⟨⟨Z539,Z4278,(R Z7649 u34 34),Z539⟩,⟨Z1485,Z5234,Z1485,Z1485⟩,⟨Z2304,(R Z6256 u34 34),Z2304,Z2304⟩,⟨Z3226,(R Z7007 u6 6),Z3226,Z3226⟩⟩,⟨⟨Z745,Z4538,Z745,Z745⟩,⟨(R u96 (R Z1658 u95 95) 96),Z5501,(R u96 (R Z1658 u95 95) 96),(R u96 (R Z1658 u95 95) 96)⟩,⟨(R u113 Z2519 113),(R Z6436 u119 119),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3521,(R Z7168 u119 119),Z3521,Z3521⟩⟩,⟨⟨Z1090,Z4762,Z1090,Z1090⟩,⟨Z1960,Z5724,Z1960,Z1960⟩,⟨Z2795,(R Z6640 u119 119),Z2795,Z2795⟩,⟨Z3764,(R Z7412 u89 89),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z330,Z4118,(R Z7566 u18 18),Z330⟩,⟨Z1360,Z5104,Z1360,Z1360⟩,⟨Z2204,(R Z6018 u4 4),Z2204,Z2204⟩,⟨(R u116 Z3093 116),(R (R Z6880 u4 4) u119 119),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z590 u4 4),Z4354,(R (R Z7695 u34 34) u89 89),(R Z590 u4 4)⟩,⟨(R u32 Z1523 32),Z5264,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2343 u110 110) u111 111),Z6304,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7064 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4598,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5564,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z6494 u34 34) u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3589,(R Z7311 u18 18),Z3589,Z3589⟩⟩,⟨⟨Z1137,Z4851,Z1137,Z1137⟩,⟨Z2002,Z5750,Z2002,Z2002⟩,⟨(R u116 Z2879 116),Z6708,(R u116 Z2879 116),(R u116 Z2879 116)⟩,⟨Z3858,(R Z7435 u89 89),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R Z7498 u18 18),(R u65 Z32 65)⟩,⟨(R Z1195 u95 95),Z4915,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u48 Z2050 48),Z5830,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,(R (R Z6769 u4 4) u34 34),Z2984,Z2984⟩⟩,⟨⟨Z386,Z4182,(R Z7595 u34 34),Z386⟩,⟨(R u32 Z1414 32),Z5147,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2240 u111 111),(R (R Z6088 u6 6) u119 119),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3150,(R (R Z6954 u6 6) u18 18),Z3150,Z3150⟩⟩,⟨⟨Z654,Z4438,(R (R Z7759 u34 34) u119 119),Z654⟩,⟨(R u32 Z1576 32),Z5307,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2408 48),(R (R Z6358 u18 18) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3399,(R Z7093 u18 18),Z3399,Z3399⟩⟩,⟨⟨Z989,Z4674,Z989,Z989⟩,⟨(R u116 Z1863 116),Z5636,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2726 113),(R (R Z6554 u34 34) u119 119),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3668,(R Z7350 u89 89),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4010,(R (R Z7517 u18 18) u89 89),(R u65 Z232 65)⟩,⟨(R u96 Z1229 96),Z5028,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5864,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3008 51),(R (R Z6804 u4 4) u18 18),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u10 Z472 10),Z4236,(R Z7627 u119 119),(R u10 Z472 10)⟩,⟨(R u96 Z1456 96),Z5203,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),Z6152,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3184,(R (R Z6978 u6 6) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z705,Z4498,(R Z7828 u119 119),Z705⟩,⟨(R u32 Z1639 32),Z5459,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2482 112),Z6404,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3455,(R Z7119 u89 89),Z3455,Z3455⟩⟩,⟨⟨(R u116 Z1035 116),Z4732,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1923,Z5696,Z1923,Z1923⟩,⟨Z2777,Z6592,Z2777,Z2777⟩,⟨Z3719,(R Z7398 u18 18),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4070,(R Z7537 u18 18),(R Z296 u66 66)⟩,⟨Z1311,Z5066,Z1311,Z1311⟩,⟨Z2170,(R Z5958 u4 4),Z2170,Z2170⟩,⟨(R Z3050 u115 115),(R (R Z6830 u4 4) u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z545,Z4298,Z7659,Z545⟩,⟨Z1490,Z5241,Z1490,Z1490⟩,⟨Z2311,Z6274,Z2311,Z2311⟩,⟨Z3234,(R (R Z7027 u6 6) u119 119),Z3234,Z3234⟩⟩,⟨⟨Z761,Z4554,Z761,Z761⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5508,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6450 u89 89),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3528,(R Z7296 u89 89),Z3528,Z3528⟩⟩,⟨⟨Z1095,Z4767,Z1095,Z1095⟩,⟨Z1969,Z5731,Z1969,Z1969⟩,⟨(R u51 Z2805 51),Z6652,(R u51 Z2805 51),(R u51 Z2805 51)⟩,⟨Z3824,Z7416,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z342,Z4130,Z7570,Z342⟩,⟨Z1374,Z5120,Z1374,Z1374⟩,⟨Z2212,(R Z6028 u4 4),Z2212,Z2212⟩,⟨Z3105,(R Z6889 u6 6),Z3105,Z3105⟩⟩,⟨⟨Z616,Z4374,(R (R Z7701 u89 89) u119 119),Z616⟩,⟨(R u32 Z1533 32),Z5272,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),Z6314,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3324,Z7070,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4614,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1842 u4 4) u34 34) u52 52),Z5579,(R (R (R Z1842 u4 4) u34 34) u52 52),(R (R (R Z1842 u4 4) u34 34) u52 52)⟩,⟨(R u116 Z2669 116),(R Z6504 u89 89),(R u116 Z2669 116),(R u116 Z2669 116)⟩,⟨Z3613,(R Z7321 u89 89),Z3613,Z3613⟩⟩,⟨⟨Z1142,Z4858,Z1142,Z1142⟩,⟨Z2016,Z5788,Z2016,Z2016⟩,⟨(R u113 Z2921 113),(R (R Z6718 u4 4) u6 6),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3862,(R (R Z7449 u34 34) u119 119),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3884,(R (R Z7502 u18 18) u34 34),Z186⟩,⟨(R (R Z1200 u95 95) u119 119),Z4926,(R (R Z1200 u95 95) u119 119),(R (R Z1200 u95 95) u119 119)⟩,⟨(R u112 Z2065 112),Z5836,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2990,(R Z6777 u4 4),Z2990,Z2990⟩⟩,⟨⟨Z395,Z4198,(R Z7601 u119 119),Z395⟩,⟨(R u32 Z1425 32),Z5164,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),(R Z6098 u6 6),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3155,(R (R Z6958 u6 6) u18 18),Z3155,Z3155⟩⟩,⟨⟨Z663,Z4454,(R Z7768 u34 34),Z663⟩,⟨(R u32 Z1580 32),Z5312,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2456 48),(R Z6368 u18 18),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3434,Z7099,Z3434,Z3434⟩⟩,⟨⟨Z1017,Z4690,Z1017,Z1017⟩,⟨Z1873,Z5649,Z1873,Z1873⟩,⟨Z2750,(R Z6560 u34 34),Z2750,Z2750⟩,⟨Z3674,(R Z7359 u34 34),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4026,(R (R Z7521 u18 18) u89 89),(R u65 Z239 65)⟩,⟨(R u96 Z1238 96),Z5053,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2119,Z5869,Z2119,Z2119⟩,⟨Z3018,(R (R Z6808 u4 4) u34 34),Z3018,Z3018⟩⟩,⟨⟨(R u10 (R u2 Z477 2) 10),Z4246,Z7631,(R u10 (R u2 Z477 2) 10)⟩,⟨Z1466,Z5218,Z1466,Z1466⟩,⟨(R u112 Z2285 112),(R Z6238 u18 18),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3202,(R (R Z6991 u6 6) u89 89),Z3202,Z3202⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4512,(R Z7851 u119 119),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1650 96),Z5463,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z6414,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3463,(R (R Z7133 u34 34) u119 119),Z3463,Z3463⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4746,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1945 u34 34),Z5704,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2782,(R Z6613 u119 119),Z2782,Z2782⟩,⟨Z3741,(R Z7402 u18 18),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z300,Z4082,(R (R Z7548 u18 18) u119 119),Z300⟩,⟨Z1348,Z5070,Z1348,Z1348⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z5974 u4 4) u18 18),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3075,(R (R Z6839 u4 4) u34 34),Z3075,Z3075⟩⟩,⟨⟨Z554,Z4322,Z7666,Z554⟩,⟨(R (R Z1514 u89 89) u95 95),Z5256,(R (R Z1514 u89 89) u95 95),(R (R Z1514 u89 89) u95 95)⟩,⟨Z2315,Z6282,Z2315,Z2315⟩,⟨(R (R (R Z3261 u95 95) u111 111) u119 119),Z7053,(R (R (R Z3261 u95 95) u111 111) u119 119),(R (R (R Z3261 u95 95) u111 111) u119 119)⟩⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z4566,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1761 u66 66),Z5538,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2554 113),Z6468,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3553,Z7300,Z3553,Z3553⟩⟩,⟨⟨Z1122,Z4783,Z1122,Z1122⟩,⟨(R Z1976 u110 110),Z5740,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2840,Z6686,Z2840,Z2840⟩,⟨Z3828,(R Z7423 u89 89),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4146,(R (R Z7578 u34 34) u89 89),(R Z349 u67 67)⟩,⟨Z1380,Z5132,Z1380,Z1380⟩,⟨Z2218,(R Z6042 u6 6),Z2218,Z2218⟩,⟨Z3121,(R Z6919 u6 6),Z3121,Z3121⟩⟩,⟨⟨Z622,Z4390,(R (R Z7708 u89 89) u119 119),Z622⟩,⟨(R u96 Z1547 96),Z5284,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2359 48),Z6324,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,Z7075,Z3333,Z3333⟩⟩,⟨⟨(R Z930 u66 66),Z4626,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1846,Z5584,Z1846,Z1846⟩,⟨(R u116 Z2674 116),(R Z6524 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3617,Z7325,Z3617,Z3617⟩⟩,⟨⟨Z1146,Z4879,Z1146,Z1146⟩,⟨(R (R Z2028 u111 111) u119 119),Z5795,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u113 Z2933 113),(R (R (R Z6727 u4 4) u6 6) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3868,Z7460,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3978,(R (R Z7508 u18 18) u119 119),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1209 32),Z4979,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),Z5848,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2995,(R (R Z6794 u4 4) u18 18),Z2995,Z2995⟩⟩,⟨⟨Z403,Z4212,Z7605,Z403⟩,⟨(R u32 Z1432 32),Z5178,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),Z6110,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3163,(R Z6962 u6 6),Z3163,Z3163⟩⟩,⟨⟨Z667,Z4470,(R Z7778 u119 119),Z667⟩,⟨(R u32 Z1628 32),Z5423,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2461 48),(R (R Z6386 u18 18) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3443,Z7106,Z3443,Z3443⟩⟩,⟨⟨(R u116 Z1024 116),Z4706,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1899,Z5660,Z1899,Z1899⟩,⟨Z2763,(R Z6566 u34 34),Z2763,Z2763⟩,⟨Z3680,Z7369,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z282,Z4042,(R (R (R Z7527 u18 18) u34 34) u119 119),Z282⟩,⟨(R u96 Z1245 96),Z5058,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2131,Z5895,Z2131,Z2131⟩,⟨Z3032,(R Z6815 u4 4),Z3032,Z3032⟩⟩,⟨⟨Z519,Z4262,(R (R Z7639 u89 89) u119 119),Z519⟩,⟨Z1479,Z5227,Z1479,Z1479⟩,⟨Z2295,Z6248,Z2295,Z2295⟩,⟨(R Z3210 u110 110),(R (R Z7000 u6 6) u34 34),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z737,Z4526,Z737,Z737⟩,⟨(R u96 Z1654 96),Z5480,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2510 113),Z6422,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3510,Z7145,Z3510,Z3510⟩⟩,⟨⟨Z1070,Z4757,Z1070,Z1070⟩,⟨Z1951,Z5712,Z1951,Z1951⟩,⟨Z2786,Z6622,Z2786,Z2786⟩,⟨Z3760,(R Z7408 u18 18),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z320,Z4098,(R Z7558 u18 18),Z320⟩,⟨(R (R Z1356 u74 74) u89 89),Z5083,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2191,(R Z6004 u4 4),Z2191,Z2191⟩,⟨Z3081,(R Z6851 u4 4),Z3081,Z3081⟩⟩,⟨⟨(R Z562 u67 67),Z4338,(R Z7684 u119 119),(R Z562 u67 67)⟩,⟨Z1519,Z5260,Z1519,Z1519⟩,⟨Z2339,(R Z6294 u18 18),Z2339,Z2339⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7057 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4582,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z5558,Z1770,Z1770⟩,⟨(R u113 Z2558 113),Z6482,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3561,Z7306,Z3561,Z3561⟩⟩,⟨⟨Z1128,Z4827,Z1128,Z1128⟩,⟨Z1990,Z5746,Z1990,Z1990⟩,⟨Z2864,(R Z6698 u119 119),Z2864,Z2864⟩,⟨Z3832,Z7427,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u6 6),Z4158,(R Z7585 u89 89),(R (R Z374 u4 4) u6 6)⟩,⟨Z1396,Z5139,Z1396,Z1396⟩,⟨Z2225,(R Z6056 u6 6),Z2225,Z2225⟩,⟨Z3133,(R Z6934 u6 6),Z3133,Z3133⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4406,(R (R Z7729 u89 89) u119 119),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z5293,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),(R Z6336 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3341,(R Z7083 u18 18),Z3341,Z3341⟩⟩,⟨⟨(R Z934 u66 66),Z4642,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u116 Z1852 116),Z5592,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z6532 u89 89),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,⟨Z3654,Z7334,Z3654,Z3654⟩⟩,⟨⟨Z1151,Z4897,Z1151,Z1151⟩,⟨(R u48 Z2035 48),Z5807,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2958,(R Z6735 u4 4),Z2958,Z2958⟩,⟨Z3872,(R Z7484 u119 119),Z3872,Z3872⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3877,(R Z7492 u18 18),(R u65 Z29 65)⟩,⟨Z1164,Z4904,Z1164,Z1164⟩,⟨(R u48 Z2045 48),Z5814,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2978,(R (R Z6765 u4 4) u18 18),Z2978,Z2978⟩⟩,⟨⟨Z382,Z4172,(R Z7590 u34 34),Z382⟩,⟨(R Z1411 u95 95),Z5144,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R Z2236 u111 111),(R Z6074 u6 6),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3141,(R (R Z6950 u6 6) u18 18),Z3141,Z3141⟩⟩,⟨⟨Z651,Z4426,(R (R Z7744 u34 34) u119 119),Z651⟩,⟨(R u32 Z1573 32),Z5304,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2405 48),Z6346,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3394,(R Z7090 u18 18),Z3394,Z3394⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4662,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u116 Z1858 116),Z5607,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2714 113),(R Z6544 u34 34),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3663,(R Z7344 u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3998,(R (R Z7513 u18 18) u89 89),(R u65 Z226 65)⟩,⟨(R u32 Z1218 32),Z5001,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,Z5859,Z2084,Z2084⟩,⟨(R u51 Z3004 51),(R (R Z6799 u4 4) u18 18),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u65 Z450 65),Z4226,Z7616,(R u65 Z450 65)⟩,⟨(R u96 Z1450 96),Z5189,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),(R Z6130 u34 34),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3180,(R Z6970 u6 6),Z3180,Z3180⟩⟩,⟨⟨(R u10 Z677 10),Z4486,Z7794,(R u10 Z677 10)⟩,⟨(R u32 Z1634 32),Z5441,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2469 48),(R Z6398 u18 18),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3451,(R Z7114 u119 119),Z3451,Z3451⟩⟩,⟨⟨(R u116 Z1030 116),Z4722,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1919,Z5679,Z1919,Z1919⟩,⟨Z2774,(R Z6586 u119 119),Z2774,Z2774⟩,⟨Z3704,(R Z7393 u119 119),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z293,Z4064,(R Z7532 u18 18),Z293⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5063,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u10 Z2146 10),Z5951,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R Z3046 u115 115),(R Z6827 u4 4),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z541,Z4282,(R Z7650 u34 34),Z541⟩,⟨Z1486,Z5235,Z1486,Z1486⟩,⟨Z2305,Z6260,Z2305,Z2305⟩,⟨Z3228,(R Z7011 u6 6),Z3228,Z3228⟩⟩,⟨⟨Z747,Z4542,Z747,Z747⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5503,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2520 113),Z6438,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3522,(R Z7169 u119 119),Z3522,Z3522⟩⟩,⟨⟨Z1091,Z4763,Z1091,Z1091⟩,⟨Z1962,Z5727,Z1962,Z1962⟩,⟨Z2796,Z6644,Z2796,Z2796⟩,⟨Z3810,(R Z7413 u34 34),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z334,Z4122,(R Z7567 u89 89),Z334⟩,⟨Z1368,Z5107,Z1368,Z1368⟩,⟨Z2205,(R Z6020 u4 4),Z2205,Z2205⟩,⟨Z3094,(R Z6883 u4 4),Z3094,Z3094⟩⟩,⟨⟨Z600,Z4362,(R (R Z7696 u34 34) u89 89),Z600⟩,⟨(R u32 Z1530 32),Z5265,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6306 u89 89),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7066,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4602,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5565,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6498 u89 89),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3591,(R (R Z7316 u18 18) u119 119),Z3591,Z3591⟩⟩,⟨⟨Z1138,Z4852,Z1138,Z1138⟩,⟨Z2004,Z5751,Z2004,Z2004⟩,⟨Z2882,Z6710,Z2882,Z2882⟩,⟨Z3859,(R Z7437 u89 89),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3881,(R Z7499 u18 18),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R Z1196 u95 95) u119 119),Z4916,(R (R Z1196 u95 95) u119 119),(R (R Z1196 u95 95) u119 119)⟩,⟨(R u112 Z2058 112),Z5831,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,(R Z6770 u4 4),Z2985,Z2985⟩⟩,⟨⟨Z389,Z4186,(R Z7596 u34 34),Z389⟩,⟨(R u32 Z1419 32),Z5158,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2241 u111 111),(R Z6090 u6 6),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3152,(R (R (R Z6955 u6 6) u18 18) u119 119),Z3152,Z3152⟩⟩,⟨⟨Z656,Z4442,(R (R Z7763 u34 34) u119 119),Z656⟩,⟨(R u32 Z1577 32),Z5308,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2409 48),(R (R Z6360 u18 18) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3424,(R Z7096 u89 89),Z3424,Z3424⟩⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z4678,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u116 Z1864 116),Z5637,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2734,(R (R Z6556 u34 34) u119 119),Z2734,Z2734⟩,⟨Z3670,(R Z7351 u89 89),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4014,(R (R (R Z7518 u18 18) u89 89) u119 119),(R u65 Z233 65)⟩,⟨(R u96 Z1232 96),Z5040,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,Z5865,Z2110,Z2110⟩,⟨Z3009,(R (R Z6805 u4 4) u18 18),Z3009,Z3009⟩⟩,⟨⟨(R u10 (R u2 Z473 2) 10),Z4238,(R Z7628 u119 119),(R u10 (R u2 Z473 2) 10)⟩,⟨(R u96 Z1457 96),Z5211,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),(R Z6156 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3189,(R Z6981 u6 6),Z3189,Z3189⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4502,Z7830,(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1642 32),Z5460,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R Z6408 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3456,(R Z7120 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z1036,Z4733,Z1036,Z1036⟩,⟨Z1924,Z5697,Z1924,Z1924⟩,⟨Z2778,Z6594,Z2778,Z2778⟩,⟨Z3733,(R Z7399 u18 18),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z297,Z4074,(R Z7538 u18 18),Z297⟩,⟨Z1314,Z5067,Z1314,Z1314⟩,⟨Z2176,(R Z5966 u4 4),Z2176,Z2176⟩,⟨(R Z3051 u115 115),(R (R Z6831 u4 4) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z548,Z4310,Z7660,Z548⟩,⟨Z1502,Z5242,Z1502,Z1502⟩,⟨Z2312,Z6276,Z2312,Z2312⟩,⟨Z3235,(R Z7029 u6 6),Z3235,Z3235⟩⟩,⟨⟨(R Z771 u95 95),Z4556,(R Z771 u95 95),(R Z771 u95 95)⟩,⟨Z1749,Z5514,Z1749,Z1749⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6451 u89 89),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3531,(R Z7297 u34 34),Z3531,Z3531⟩⟩,⟨⟨Z1099,Z4773,Z1099,Z1099⟩,⟨(R Z1971 u110 110),Z5733,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u51 Z2806 51),(R Z6676 u119 119),(R u51 Z2806 51),(R u51 Z2806 51)⟩,⟨Z3825,(R Z7419 u119 119),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z346,Z4134,Z7571,Z346⟩,⟨Z1375,Z5122,Z1375,Z1375⟩,⟨Z2213,(R Z6032 u6 6),Z2213,Z2213⟩,⟨Z3108,(R Z6892 u6 6),Z3108,Z3108⟩⟩,⟨⟨(R Z617 u74 74),Z4378,(R Z7702 u89 89),(R Z617 u74 74)⟩,⟨(R u32 Z1534 32),Z5280,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),Z6315,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,(R Z7072 u34 34),Z3326,Z3326⟩⟩,⟨⟨Z920,Z4618,Z920,Z920⟩,⟨(R (R Z1843 u4 4) u52 52),Z5581,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u116 Z2671 116),(R Z6508 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3614,(R Z7322 u34 34),Z3614,Z3614⟩⟩,⟨⟨Z1143,Z4871,Z1143,Z1143⟩,⟨(R (R Z2024 u111 111) u119 119),Z5792,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u113 Z2924 113),(R (R (R Z6721 u4 4) u6 6) u34 34),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3863,(R Z7451 u34 34),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3885,(R Z7503 u18 18),Z187⟩,⟨Z1201,Z4932,Z1201,Z1201⟩,⟨(R u112 Z2067 112),Z5837,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,(R (R Z6779 u4 4) u18 18),Z2991,Z2991⟩⟩,⟨⟨Z398,Z4202,Z7602,Z398⟩,⟨(R u32 Z1426 32),Z5167,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z6100 u6 6),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3156,(R Z6959 u6 6),Z3156,Z3156⟩⟩,⟨⟨Z664,Z4458,Z7771,Z664⟩,⟨(R u32 Z1581 32),Z5362,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2457 48),(R Z6372 u18 18),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,Z7100,Z3436,Z3436⟩⟩,⟨⟨Z1018,Z4694,Z1018,Z1018⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5652,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2754,(R Z6561 u34 34),Z2754,Z2754⟩,⟨Z3675,(R Z7360 u34 34),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z276,Z4030,(R (R Z7522 u18 18) u34 34),Z276⟩,⟨(R u96 Z1241 96),Z5054,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2122,Z5870,Z2122,Z2122⟩,⟨Z3026,(R Z6809 u4 4),Z3026,Z3026⟩⟩,⟨⟨(R u10 Z478 10),Z4250,Z7632,(R u10 Z478 10)⟩,⟨Z1471,Z5221,Z1471,Z1471⟩,⟨(R u112 Z2286 112),(R Z6240 u18 18),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3205 u110 110),(R (R Z6992 u6 6) u34 34),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z724,Z4514,Z7852,Z724⟩,⟨(R u96 Z1651 96),Z5473,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2507 113),Z6416,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,(R Z7135 u34 34),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4751,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1946 u6 6) u34 34),Z5705,(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,⟨Z2783,(R Z6614 u119 119),Z2783,Z2783⟩,⟨Z3756,(R Z7403 u18 18),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z308,Z4090,(R Z7549 u18 18),Z308⟩,⟨Z1351,Z5071,Z1351,Z1351⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z5990 u4 4) u34 34),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R Z3077 u52 52),(R (R (R Z6844 u4 4) u34 34) u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z557,Z4326,(R Z7669 u119 119),Z557⟩,⟨(R (R Z1515 u89 89) u95 95),Z5257,(R (R Z1515 u89 89) u95 95),(R (R Z1515 u89 89) u95 95)⟩,⟨Z2318,Z6284,Z2318,Z2318⟩,⟨(R (R (R Z3262 u95 95) u111 111) u119 119),(R Z7054 u18 18),(R (R (R Z3262 u95 95) u111 111) u119 119),(R (R (R Z3262 u95 95) u111 111) u119 119)⟩⟩,⟨⟨Z777,Z4570,Z777,Z777⟩,⟨(R Z1762 u66 66),Z5540,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u113 Z2555 113),Z6476,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3557,Z7302,Z3557,Z3557⟩⟩,⟨⟨Z1125,Z4802,Z1125,Z1125⟩,⟨Z1977,Z5743,Z1977,Z1977⟩,⟨Z2843,(R Z6692 u119 119),Z2843,Z2843⟩,⟨Z3829,(R Z7424 u34 34),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4148,(R Z7579 u89 89),(R Z351 u67 67)⟩,⟨Z1383,Z5133,Z1383,Z1383⟩,⟨Z2219,(R (R Z6046 u6 6) u18 18),Z2219,Z2219⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6923 u6 6),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z628,Z4394,(R Z7710 u89 89),Z628⟩,⟨(R u96 Z1548 96),Z5288,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),Z6330,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,(R Z7078 u119 119),Z3335,Z3335⟩⟩,⟨⟨Z931,Z4630,Z931,Z931⟩,⟨(R u116 Z1847 116),Z5585,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z6525 u89 89),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,⟨Z3618,(R Z7328 u119 119),Z3618,Z3618⟩⟩,⟨⟨Z1147,Z4884,Z1147,Z1147⟩,⟨(R (R Z2029 u111 111) u119 119),Z5800,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u113 Z2936 113),(R (R Z6729 u4 4) u6 6),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3869,(R Z7464 u119 119),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3982,(R Z7509 u18 18),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1210 32),Z4984,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),Z5849,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2996,(R (R (R Z6795 u4 4) u18 18) u89 89),Z2996,Z2996⟩⟩,⟨⟨Z404,Z4214,(R Z7608 u119 119),Z404⟩,⟨(R u96 Z1440 96),Z5183,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),(R Z6115 u18 18),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3165,(R Z6966 u6 6),Z3165,Z3165⟩⟩,⟨⟨Z668,Z4474,(R Z7787 u119 119),Z668⟩,⟨(R u32 Z1629 32),Z5427,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2462 48),(R (R Z6388 u18 18) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3445,(R Z7107 u89 89),Z3445,Z3445⟩⟩,⟨⟨(R u116 Z1025 116),Z4710,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1900,Z5661,Z1900,Z1900⟩,⟨Z2764,(R Z6568 u34 34),Z2764,Z2764⟩,⟨Z3684,Z7370,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z283,Z4050,(R (R Z7528 u18 18) u34 34),Z283⟩,⟨(R u96 Z1247 96),Z5059,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2133,(R Z5938 u119 119),Z2133,Z2133⟩,⟨Z3035,(R Z6816 u4 4),Z3035,Z3035⟩⟩,⟨⟨Z522,Z4266,(R Z7641 u89 89),Z522⟩,⟨Z1480,Z5230,Z1480,Z1480⟩,⟨Z2300,(R Z6252 u89 89),Z2300,Z2300⟩,⟨Z3211,(R Z7004 u6 6),Z3211,Z3211⟩⟩,⟨⟨Z738,Z4530,Z738,Z738⟩,⟨(R u96 Z1655 96),Z5484,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2515 113),Z6424,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3514,(R Z7148 u119 119),Z3514,Z3514⟩⟩,⟨⟨Z1076,Z4759,Z1076,Z1076⟩,⟨Z1954,Z5720,Z1954,Z1954⟩,⟨(R u51 Z2792 51),Z6626,(R u51 Z2792 51),(R u51 Z2792 51)⟩,⟨Z3761,(R Z7409 u18 18),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4102,(R (R Z7561 u18 18) u119 119),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5091,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2193,(R Z6012 u4 4),Z2193,Z2193⟩,⟨(R u116 Z3086 116),(R (R Z6852 u4 4) u119 119),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z563 u67 67),Z4342,Z7685,(R Z563 u67 67)⟩,⟨(R u32 Z1520 32),Z5261,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2340,Z6298,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7058 u34 34),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4586,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,Z5561,Z1796,Z1796⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6484,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3564,(R Z7307 u18 18),Z3564,Z3564⟩⟩,⟨⟨Z1129,Z4833,Z1129,Z1129⟩,⟨Z1993,Z5747,Z1993,Z1993⟩,⟨(R Z2865 u52 52),(R Z6700 u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3842,(R Z7430 u119 119),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z377 u6 6),Z4162,(R Z7586 u89 89),(R Z377 u6 6)⟩,⟨Z1406,Z5140,Z1406,Z1406⟩,⟨Z2229,(R (R Z6058 u6 6) u89 89),Z2229,Z2229⟩,⟨Z3134,(R (R Z6935 u6 6) u89 89),Z3134,Z3134⟩⟩,⟨⟨Z645,Z4410,(R Z7730 u89 89),Z645⟩,⟨(R u96 Z1558 96),Z5298,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),Z6338,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3384,(R (R Z7084 u18 18) u89 89),Z3384,Z3384⟩⟩,⟨⟨Z936,Z4646,Z936,Z936⟩,⟨Z1853,Z5597,Z1853,Z1853⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z6534 u34 34),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3656,Z7338,Z3656,Z3656⟩⟩,⟨⟨Z1154,Z4898,Z1154,Z1154⟩,⟨(R u48 Z2038 48),Z5809,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2959,(R Z6736 u4 4),Z2959,Z2959⟩,⟨Z3873,(R Z7485 u119 119),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3878,(R Z7496 u18 18),(R u65 Z30 65)⟩,⟨Z1167,Z4909,Z1167,Z1167⟩,⟨(R u48 Z2047 48),Z5815,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2982,(R Z6766 u4 4),Z2982,Z2982⟩⟩,⟨⟨Z383,Z4174,(R (R Z7593 u34 34) u119 119),Z383⟩,⟨(R (R Z1412 u89 89) u95 95),Z5145,(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R Z2237 u111 111),(R Z6076 u6 6),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3145,(R (R Z6951 u6 6) u18 18),Z3145,Z3145⟩⟩,⟨⟨Z652,Z4430,(R (R Z7750 u34 34) u119 119),Z652⟩,⟨(R u32 Z1574 32),Z5305,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2406 48),Z6348,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3395,(R (R Z7091 u18 18) u119 119),Z3395,Z3395⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4666,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1859,Z5624,Z1859,Z1859⟩,⟨(R u113 Z2724 113),(R Z6550 u34 34),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3665,(R Z7346 u89 89),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4002,(R (R Z7514 u18 18) u89 89),(R u65 Z227 65)⟩,⟨(R u32 Z1219 32),Z5007,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5860,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3005,(R (R (R Z6802 u4 4) u18 18) u119 119),Z3005,Z3005⟩⟩,⟨⟨(R u10 (R u2 Z470 2) 10),Z4230,Z7617,(R u10 (R u2 Z470 2) 10)⟩,⟨(R u96 Z1451 96),Z5192,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),Z6134,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3181,(R (R Z6971 u6 6) u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u10 Z678 10),Z4490,(R Z7808 u119 119),(R u10 Z678 10)⟩,⟨(R u32 Z1636 32),Z5453,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2471 48),(R Z6400 u18 18),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3452,Z7116,Z3452,Z3452⟩⟩,⟨⟨(R u116 Z1031 116),Z4726,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1920,Z5686,Z1920,Z1920⟩,⟨Z2775,(R Z6588 u119 119),Z2775,Z2775⟩,⟨Z3706,Z7395,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4066,(R (R Z7535 u18 18) u119 119),(R Z294 u66 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5064,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2164,(R (R Z5954 u4 4) u6 6),Z2164,Z2164⟩,⟨(R Z3047 u115 115),(R Z6828 u4 4),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z542,Z4290,(R Z7651 u34 34),Z542⟩,⟨Z1488,Z5236,Z1488,Z1488⟩,⟨Z2308,Z6262,Z2308,Z2308⟩,⟨Z3232,(R (R Z7012 u6 6) u119 119),Z3232,Z3232⟩⟩,⟨⟨Z748,Z4546,Z748,Z748⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5505,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u113 Z2521 113) u115 115),Z6440,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3524,Z7294,Z3524,Z3524⟩⟩,⟨⟨Z1093,Z4764,Z1093,Z1093⟩,⟨Z1963,Z5728,Z1963,Z1963⟩,⟨Z2797,Z6646,Z2797,Z2797⟩,⟨Z3817,Z7414,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z335,Z4124,(R Z7568 u34 34),Z335⟩,⟨Z1369,Z5110,Z1369,Z1369⟩,⟨Z2207,(R Z6022 u4 4),Z2207,Z2207⟩,⟨(R u116 Z3098 116),(R (R Z6887 u6 6) u18 18),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R Z612 u74 74),Z4366,(R Z7697 u89 89),(R Z612 u74 74)⟩,⟨(R u32 Z1531 32),Z5266,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6308 u89 89),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7068 u18 18),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4606,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z5569,Z1818,Z1818⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6500 u89 89),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3595,(R Z7317 u18 18),Z3595,Z3595⟩⟩,⟨⟨Z1140,Z4854,Z1140,Z1140⟩,⟨Z2007,Z5752,Z2007,Z2007⟩,⟨(R u116 Z2885 116),Z6712,(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z3860,(R Z7441 u89 89),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3882,(R Z7500 u18 18),Z184⟩,⟨(R (R Z1198 u95 95) u119 119),Z4923,(R (R Z1198 u95 95) u119 119),(R (R Z1198 u95 95) u119 119)⟩,⟨(R u112 Z2061 112),Z5832,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,(R Z6771 u4 4),Z2988,Z2988⟩⟩,⟨⟨Z391,Z4190,Z7597,Z391⟩,⟨(R u32 Z1420 32),Z5160,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,(R Z6092 u6 6),Z2242,Z2242⟩,⟨Z3153,(R (R Z6956 u6 6) u18 18),Z3153,Z3153⟩⟩,⟨⟨Z657,Z4446,(R (R Z7764 u34 34) u119 119),Z657⟩,⟨(R u32 Z1578 32),Z5309,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2410 48),(R (R Z6362 u18 18) u34 34),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3432,(R Z7097 u34 34),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z1015 u4 4) u18 18) u52 52),Z4682,(R (R (R Z1015 u4 4) u18 18) u52 52),(R (R (R Z1015 u4 4) u18 18) u52 52)⟩,⟨Z1866,Z5641,Z1866,Z1866⟩,⟨Z2748,(R Z6557 u34 34),Z2748,Z2748⟩,⟨Z3671,(R Z7355 u34 34),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4018,(R (R Z7519 u18 18) u89 89),(R u65 Z237 65)⟩,⟨(R u96 Z1235 96),Z5045,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2113,Z5866,Z2113,Z2113⟩,⟨(R u51 Z3016 51),(R Z6806 u4 4),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u10 Z475 10),Z4240,(R Z7629 u119 119),(R u10 Z475 10)⟩,⟨(R u96 Z1458 96),Z5213,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),Z6168,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3191,(R (R Z6987 u6 6) u89 89),Z3191,Z3191⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4506,Z7832,(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1648 96),Z5461,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2484 112),(R Z6410 u34 34),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3460,(R (R Z7124 u89 89) u119 119),Z3460,Z3460⟩⟩,⟨⟨Z1042,Z4740,Z1042,Z1042⟩,⟨Z1927,Z5700,Z1927,Z1927⟩,⟨Z2780,Z6596,Z2780,Z2780⟩,⟨Z3735,(R (R Z7400 u18 18) u89 89),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4078,(R Z7539 u18 18),(R Z298 u66 66)⟩,⟨(R u10 Z1317 10),Z5068,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R Z2183 u110 110),(R Z5968 u4 4),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3052,(R (R (R Z6835 u4 4) u89 89) u119 119),Z3052,Z3052⟩⟩,⟨⟨Z550,Z4314,(R Z7663 u119 119),Z550⟩,⟨Z1512,Z5253,Z1512,Z1512⟩,⟨Z2313,(R Z6278 u119 119),Z2313,Z2313⟩,⟨Z3236,(R Z7030 u6 6),Z3236,Z3236⟩⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z4558,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1759,Z5534,Z1759,Z1759⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6452 u89 89),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3533,Z7298,Z3533,Z3533⟩⟩,⟨⟨(R Z1119 u6 6),Z4779,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R Z1972 u110 110),Z5736,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2807,Z6680,Z2807,Z2807⟩,⟨Z3826,Z7421,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4138,(R Z7574 u119 119),(R Z347 u67 67)⟩,⟨Z1376,Z5126,Z1376,Z1376⟩,⟨Z2214,(R Z6038 u6 6),Z2214,Z2214⟩,⟨Z3109,(R Z6896 u6 6),Z3109,Z3109⟩⟩,⟨⟨Z618,Z4382,(R Z7703 u89 89),Z618⟩,⟨(R u32 Z1535 32),Z5281,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),Z6318,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,Z7073,Z3328,Z3328⟩⟩,⟨⟨Z922,Z4620,Z922,Z922⟩,⟨(R (R (R Z1844 u4 4) u34 34) u52 52),Z5582,(R (R (R Z1844 u4 4) u34 34) u52 52),(R (R (R Z1844 u4 4) u34 34) u52 52)⟩,⟨(R u116 Z2672 116),(R Z6516 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3615,Z7323,Z3615,Z3615⟩⟩,⟨⟨Z1144,Z4875,Z1144,Z1144⟩,⟨(R Z2025 u111 111),Z5793,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u113 Z2927 113),(R (R Z6722 u4 4) u6 6),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3864,(R Z7452 u34 34),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3886,(R Z7504 u18 18),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1203 32),Z4935,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2070 112),Z5844,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2993,(R (R Z6783 u4 4) u34 34),Z2993,Z2993⟩⟩,⟨⟨Z400,Z4206,Z7603,Z400⟩,⟨(R u32 Z1430 32),Z5173,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z6106,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3157,(R (R Z6960 u6 6) u89 89),Z3157,Z3157⟩⟩,⟨⟨Z665,Z4462,(R Z7772 u119 119),Z665⟩,⟨(R u32 Z1582 32),Z5368,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2458 48),(R Z6376 u18 18),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3437,(R Z7103 u119 119),Z3437,Z3437⟩⟩,⟨⟨(R u116 Z1019 116),Z4698,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5658,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6562 u34 34),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3677,(R Z7366 u119 119),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z277,Z4032,(R (R Z7523 u18 18) u34 34),Z277⟩,⟨(R u96 Z1242 96),Z5056,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2128,Z5871,Z2128,Z2128⟩,⟨Z3028,(R Z6813 u4 4),Z3028,Z3028⟩⟩,⟨⟨Z512,Z4254,(R (R Z7633 u34 34) u89 89),Z512⟩,⟨Z1476,Z5223,Z1476,Z1476⟩,⟨(R u112 Z2287 112),Z6244,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3207 u110 110),(R (R Z6996 u6 6) u34 34),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z735,Z4518,Z735,Z735⟩,⟨(R u96 Z1652 96),Z5476,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2508 113),Z6418,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,(R Z7141 u119 119),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4753,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1948 u6 6),Z5706,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2784,(R Z6616 u119 119),Z2784,Z2784⟩,⟨Z3758,(R Z7404 u18 18),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z309,Z4094,(R Z7550 u18 18),Z309⟩,⟨(R (R Z1354 u74 74) u89 89),Z5072,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R Z5992 u4 4) u34 34),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R Z3078 u52 52),(R (R Z6846 u4 4) u34 34),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z559 u67 67),Z4330,Z7672,(R Z559 u67 67)⟩,⟨(R Z1516 u95 95),Z5258,(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨Z2319,Z6288,Z2319,Z2319⟩,⟨Z3264,Z7055,Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4574,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1763 u66 66),Z5541,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u113 Z2556 113),(R Z6478 u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3559,(R Z7303 u119 119),Z3559,Z3559⟩⟩,⟨⟨Z1126,Z4808,Z1126,Z1126⟩,⟨Z1978,Z5744,Z1978,Z1978⟩,⟨Z2844,(R Z6694 u119 119),Z2844,Z2844⟩,⟨Z3830,Z7425,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4150,(R Z7581 u89 89),(R Z352 u67 67)⟩,⟨Z1385,Z5137,Z1385,Z1385⟩,⟨Z2223,(R (R Z6048 u6 6) u18 18),Z2223,Z2223⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6930 u6 6),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z634,Z4398,(R Z7716 u89 89),Z634⟩,⟨(R u96 Z1549 96),Z5290,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),Z6332,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3337,Z7081,Z3337,Z3337⟩⟩,⟨⟨(R Z932 u66 66),Z4634,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1848,Z5586,Z1848,Z1848⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z6526 u89 89),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,⟨Z3619,Z7330,Z3619,Z3619⟩⟩,⟨⟨Z1148,Z4894,Z1148,Z1148⟩,⟨Z2030,Z5804,Z2030,Z2030⟩,⟨(R Z2942 u89 89),(R Z6732 u4 4),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3870,Z7467,Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),Z3986,(R Z7510 u18 18),(R Z192 u67 67)⟩,⟨(R u32 Z1212 32),Z4985,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2076 112),Z5850,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2997,(R (R (R Z6796 u4 4) u18 18) u34 34),Z2997,Z2997⟩⟩,⟨⟨Z405,Z4218,Z7610,Z405⟩,⟨(R u96 Z1444 96),Z5184,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),Z6118,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3175,(R (R Z6967 u6 6) u119 119),Z3175,Z3175⟩⟩,⟨⟨Z669,Z4478,(R Z7791 u119 119),Z669⟩,⟨(R u32 Z1630 32),Z5429,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2466 48),(R Z6390 u18 18),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3446,(R Z7108 u34 34),Z3446,Z3446⟩⟩,⟨⟨Z1027,Z4714,Z1027,Z1027⟩,⟨Z1905,Z5662,Z1905,Z1905⟩,⟨Z2768,Z6570,Z2768,Z2768⟩,⟨Z3697,Z7376,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z287,Z4054,(R (R Z7529 u18 18) u34 34),Z287⟩,⟨Z1250,Z5060,Z1250,Z1250⟩,⟨Z2134,Z5943,Z2134,Z2134⟩,⟨Z3037,(R Z6817 u4 4),Z3037,Z3037⟩⟩,⟨⟨Z531,Z4270,(R Z7645 u34 34),Z531⟩,⟨Z1483,Z5231,Z1483,Z1483⟩,⟨Z2301,(R Z6254 u34 34),Z2301,Z2301⟩,⟨Z3222,(R (R Z7005 u6 6) u119 119),Z3222,Z3222⟩⟩,⟨⟨Z739,Z4534,Z739,Z739⟩,⟨(R u96 Z1656 96),Z5487,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2516 113),Z6432,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3515,Z7151,Z3515,Z3515⟩⟩,⟨⟨Z1082,Z4760,Z1082,Z1082⟩,⟨Z1956,Z5721,Z1956,Z1956⟩,⟨(R u51 Z2793 51),Z6636,(R u51 Z2793 51),(R u51 Z2793 51)⟩,⟨Z3762,(R Z7410 u18 18),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4110,(R (R Z7562 u18 18) u119 119),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5097,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2198,(R (R Z6014 u4 4) u119 119),Z2198,Z2198⟩,⟨(R u116 Z3087 116),(R Z6854 u4 4),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z564 u67 67),Z4346,(R (R Z7688 u34 34) u89 89),(R Z564 u67 67)⟩,⟨(R u32 Z1521 32),Z5262,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2341,Z6300,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7059,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4590,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1812 u115 115),Z5562,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6488,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3572,(R (R Z7309 u18 18) u89 89),Z3572,Z3572⟩⟩,⟨⟨Z1131,Z4848,Z1131,Z1131⟩,⟨Z1996,Z5748,Z1996,Z1996⟩,⟨(R Z2866 u52 52),Z6702,(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3848,Z7433,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4164,(R Z7587 u89 89),(R Z378 u4 4)⟩,⟨(R (R Z1407 u89 89) u95 95),Z5141,(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨Z2230,(R (R Z6062 u6 6) u34 34),Z2230,Z2230⟩,⟨Z3135,(R Z6945 u6 6),Z3135,Z3135⟩⟩,⟨⟨Z647,Z4414,(R Z7732 u89 89),Z647⟩,⟨(R u96 Z1559 96),Z5299,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2402 48),Z6340,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3388,(R (R Z7085 u18 18) u34 34),Z3388,Z3388⟩⟩,⟨⟨Z941,Z4650,Z941,Z941⟩,⟨(R u116 Z1854 116),Z5601,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2680 116),(R Z6538 u34 34),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3658,(R Z7339 u119 119),Z3658,Z3658⟩⟩,⟨⟨Z1155,Z4900,Z1155,Z1155⟩,⟨(R u48 Z2039 48),Z5810,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,(R (R Z6738 u4 4) u34 34),Z2962,Z2962⟩,⟨Z3874,(R Z7489 u18 18),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3879,(R (R Z7497 u18 18) u119 119),(R u65 Z31 65)⟩,⟨Z1186,Z4910,Z1186,Z1186⟩,⟨(R u48 Z2048 48),Z5816,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2983,(R (R Z6768 u4 4) u89 89),Z2983,Z2983⟩⟩,⟨⟨Z385,Z4178,(R Z7594 u34 34),Z385⟩,⟨Z1413,Z5146,Z1413,Z1413⟩,⟨(R Z2238 u111 111),(R Z6084 u6 6),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3147,(R (R Z6952 u6 6) u18 18),Z3147,Z3147⟩⟩,⟨⟨Z653,Z4434,(R Z7752 u34 34),Z653⟩,⟨(R u32 Z1575 32),Z5306,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2407 48),(R Z6354 u18 18),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3397,(R Z7092 u18 18),Z3397,Z3397⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4670,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u116 Z1860 116),Z5635,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2725 113),(R Z6552 u34 34),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3666,(R Z7348 u89 89),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4006,(R (R Z7515 u18 18) u89 89),(R u65 Z231 65)⟩,⟨(R u32 Z1221 32),Z5026,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5862,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3006,(R (R Z6803 u4 4) u18 18),Z3006,Z3006⟩⟩,⟨⟨(R u10 Z471 10),Z4234,(R Z7623 u119 119),(R u10 Z471 10)⟩,⟨(R u96 Z1452 96),Z5197,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),Z6144,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3182,(R Z6977 u6 6),Z3182,Z3182⟩⟩,⟨⟨(R Z695 u6 6),Z4494,(R Z7813 u119 119),(R Z695 u6 6)⟩,⟨(R u32 Z1638 32),Z5455,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2481 112),Z6402,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3454,Z7117,Z3454,Z3454⟩⟩,⟨⟨(R u116 Z1034 116),Z4730,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1922,Z5692,Z1922,Z1922⟩,⟨Z2776,Z6590,Z2776,Z2776⟩,⟨Z3716,Z7397,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4068,(R Z7536 u18 18),(R Z295 u66 66)⟩,⟨Z1307,Z5065,Z1307,Z1307⟩,⟨Z2165,(R (R Z5956 u4 4) u6 6),Z2165,Z2165⟩,⟨(R Z3049 u115 115),(R (R (R Z6829 u4 4) u34 34) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z544,Z4294,(R Z7656 u119 119),Z544⟩,⟨Z1489,Z5240,Z1489,Z1489⟩,⟨Z2310,Z6268,Z2310,Z2310⟩,⟨Z3233,(R Z7017 u6 6),Z3233,Z3233⟩⟩,⟨⟨Z749,Z4550,Z749,Z749⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5506,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6444,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3525,Z7295,Z3525,Z3525⟩⟩,⟨⟨Z1094,Z4766,Z1094,Z1094⟩,⟨Z1966,Z5730,Z1966,Z1966⟩,⟨(R u51 Z2804 51),Z6648,(R u51 Z2804 51),(R u51 Z2804 51)⟩,⟨Z3823,Z7415,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z336,Z4126,Z7569,Z336⟩,⟨Z1371,Z5116,Z1371,Z1371⟩,⟨Z2209,(R Z6026 u4 4),Z2209,Z2209⟩,⟨Z3101,(R Z6888 u6 6),Z3101,Z3101⟩⟩,⟨⟨(R Z614 u74 74),Z4370,(R Z7698 u89 89),(R Z614 u74 74)⟩,⟨(R u32 Z1532 32),Z5267,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2346 u110 110),(R Z6310 u34 34),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3318,Z7069,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4610,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1840 u4 4) u34 34),Z5570,(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,⟨(R u116 Z2668 116),(R Z6502 u89 89),(R u116 Z2668 116),(R u116 Z2668 116)⟩,⟨Z3596,(R Z7318 u18 18),Z3596,Z3596⟩⟩,⟨⟨Z1141,Z4857,Z1141,Z1141⟩,⟨Z2010,Z5760,Z2010,Z2010⟩,⟨(R Z2890 u119 119),(R (R (R Z6717 u4 4) u6 6) u18 18),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3861,(R Z7442 u89 89),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3883,(R (R Z7501 u18 18) u89 89),Z185⟩,⟨(R (R Z1199 u95 95) u119 119),Z4924,(R (R Z1199 u95 95) u119 119),(R (R Z1199 u95 95) u119 119)⟩,⟨(R u112 Z2064 112),Z5833,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2989,(R (R Z6775 u4 4) u119 119),Z2989,Z2989⟩⟩,⟨⟨Z392,Z4194,Z7598,Z392⟩,⟨(R u32 Z1424 32),Z5163,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2243 48),(R Z6096 u6 6),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3154,(R (R Z6957 u6 6) u18 18),Z3154,Z3154⟩⟩,⟨⟨Z660,Z4450,(R (R Z7765 u34 34) u119 119),Z660⟩,⟨(R u32 Z1579 32),Z5310,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2411 48),(R (R Z6364 u18 18) u34 34),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3433,Z7098,Z3433,Z3433⟩⟩,⟨⟨Z1016,Z4686,Z1016,Z1016⟩,⟨Z1871,Z5644,Z1871,Z1871⟩,⟨Z2749,(R Z6558 u34 34),Z2749,Z2749⟩,⟨Z3672,(R (R Z7358 u34 34) u119 119),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4022,(R (R Z7520 u18 18) u89 89),(R u65 Z238 65)⟩,⟨(R u96 Z1236 96),Z5051,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2116,Z5868,Z2116,Z2116⟩,⟨(R u51 Z3017 51),(R (R Z6807 u4 4) u89 89),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u10 (R u2 Z476 2) 10),Z4242,Z7630,(R u10 (R u2 Z476 2) 10)⟩,⟨Z1463,Z5217,Z1463,Z1463⟩,⟨(R u112 Z2281 112),Z6236,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3193,(R (R Z6990 u6 6) u89 89),Z3193,Z3193⟩⟩,⟨⟨(R Z721 u110 110),Z4510,(R Z7850 u119 119),(R Z721 u110 110)⟩,⟨(R u96 Z1649 96),Z5462,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2485 112),(R Z6412 u34 34),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3462,(R Z7125 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z1044,Z4743,Z1044,Z1044⟩,⟨Z1932,Z5702,Z1932,Z1932⟩,⟨Z2781,Z6602,Z2781,Z2781⟩,⟨Z3737,(R (R Z7401 u18 18) u34 34),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4080,(R Z7545 u18 18),(R Z299 u66 66)⟩,⟨(R Z1329 u18 18),Z5069,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z5970 u4 4),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R Z3073 u52 52),(R (R Z6837 u4 4) u89 89),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z551,Z4318,Z7665,Z551⟩,⟨(R (R Z1513 u89 89) u95 95),Z5254,(R (R Z1513 u89 89) u95 95),(R (R Z1513 u89 89) u95 95)⟩,⟨Z2314,(R Z6280 u119 119),Z2314,Z2314⟩,⟨(R (R Z3258 u111 111) u119 119),(R (R Z7032 u6 6) u119 119),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4562,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R Z1760 u66 66),Z5537,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u113 Z2553 113),(R Z6454 u34 34),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3534,Z7299,Z3534,Z3534⟩⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z4782,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨(R Z1974 u110 110),Z5737,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2811 u53 53),Z6684,(R Z2811 u53 53),(R Z2811 u53 53)⟩,⟨Z3827,Z7422,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4142,Z7576,(R Z348 u67 67)⟩,⟨Z1378,Z5127,Z1378,Z1378⟩,⟨Z2217,(R Z6040 u6 6),Z2217,Z2217⟩,⟨Z3115,(R (R Z6897 u6 6) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z621,Z4386,(R Z7704 u89 89),Z621⟩,⟨(R u96 Z1546 96),Z5282,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),Z6322,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3331,Z7074,Z3331,Z3331⟩⟩,⟨⟨Z927,Z4622,Z927,Z927⟩,⟨Z1845,Z5583,Z1845,Z1845⟩,⟨(R u116 Z2673 116),(R (R Z6520 u89 89) u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3616,Z7324,Z3616,Z3616⟩⟩,⟨⟨Z1145,Z4878,Z1145,Z1145⟩,⟨(R (R Z2027 u111 111) u119 119),Z5794,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u113 Z2930 113),(R (R Z6726 u4 4) u6 6),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3866,(R Z7457 u119 119),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3974,(R Z7505 u18 18),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1206 32),Z4971,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2071 112),Z5845,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2994,(R (R Z6793 u4 4) u18 18),Z2994,Z2994⟩⟩,⟨⟨Z401,Z4210,Z7604,Z401⟩,⟨(R u32 Z1431 32),Z5176,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),Z6108,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3158,(R (R Z6961 u6 6) u34 34),Z3158,Z3158⟩⟩,⟨⟨Z666,Z4466,Z7774,Z666⟩,⟨(R u32 Z1627 32),Z5417,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2460 48),(R Z6384 u18 18),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3439,Z7105,Z3439,Z3439⟩⟩,⟨⟨(R u116 Z1022 116),Z4702,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5659,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6564 u34 34),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3679,Z7368,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z281,Z4034,(R (R Z7524 u18 18) u34 34),Z281⟩,⟨(R u96 Z1244 96),Z5057,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2130,Z5872,Z2130,Z2130⟩,⟨Z3031,(R (R Z6814 u4 4) u119 119),Z3031,Z3031⟩⟩,⟨⟨Z518,Z4258,(R Z7634 u89 89),Z518⟩,⟨Z1477,Z5224,Z1477,Z1477⟩,⟨Z2292,Z6246,Z2292,Z2292⟩,⟨(R Z3208 u110 110),(R (R Z6999 u6 6) u34 34),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z736,Z4522,Z736,Z736⟩,⟨(R u96 Z1653 96),Z5478,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2509 113),Z6420,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,Z7143,Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4756,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1950 u6 6) u34 34),Z5707,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨Z2785,Z6618,Z2785,Z2785⟩,⟨Z3759,(R (R Z7407 u18 18) u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z310,Z4096,(R Z7551 u18 18),Z310⟩,⟨(R Z1355 u89 89),Z5077,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2189,(R Z6002 u4 4),Z2189,Z2189⟩,⟨(R u116 Z3080 116),(R (R Z6847 u4 4) u34 34),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z560 u67 67),Z4334,(R Z7683 u119 119),(R Z560 u67 67)⟩,⟨(R (R Z1518 u89 89) u95 95),Z5259,(R (R Z1518 u89 89) u95 95),(R (R Z1518 u89 89) u95 95)⟩,⟨Z2338,Z6290,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7056,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4578,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5555,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R Z6480 u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3560,Z7305,Z3560,Z3560⟩⟩,⟨⟨Z1127,Z4811,Z1127,Z1127⟩,⟨Z1989,Z5745,Z1989,Z1989⟩,⟨(R Z2862 u52 52),(R Z6696 u119 119),(R Z2862 u52 52),(R Z2862 u52 52)⟩,⟨Z3831,Z7426,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z353,Z4154,(R (R Z7584 u89 89) u119 119),Z353⟩,⟨Z1394,Z5138,Z1394,Z1394⟩,⟨Z2224,(R Z6054 u6 6),Z2224,Z2224⟩,⟨Z3132,(R (R Z6932 u6 6) u18 18),Z3132,Z3132⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4402,(R (R Z7728 u89 89) u119 119),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),Z5291,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),(R Z6334 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3339,(R Z7082 u18 18),Z3339,Z3339⟩⟩,⟨⟨(R Z933 u66 66),Z4638,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u116 Z1850 116),Z5591,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z6528 u89 89),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,⟨Z3620,(R Z7333 u34 34),Z3620,Z3620⟩⟩,⟨⟨Z1149,Z4896,Z1149,Z1149⟩,⟨(R u48 Z2032 48),Z5806,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2946,(R (R Z6734 u4 4) u18 18),Z2946,Z2946⟩,⟨Z3871,Z7473,Z3871,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z3990,(R Z7511 u18 18),(R u65 Z221 65)⟩,⟨(R u32 Z1215 32),Z4996,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2079,Z5852,Z2079,Z2079⟩,⟨Z2998,(R (R Z6797 u4 4) u18 18),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z443 65),Z4220,Z7611,(R u65 Z443 65)⟩,⟨(R u96 Z1445 96),Z5185,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),Z6120,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3176,(R Z6968 u6 6),Z3176,Z3176⟩⟩,⟨⟨Z670,Z4482,(R Z7792 u119 119),Z670⟩,⟨(R u32 Z1632 32),Z5430,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2467 48),(R Z6392 u18 18),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3447,Z7110,Z3447,Z3447⟩⟩,⟨⟨(R u116 Z1028 116),Z4718,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1911,Z5671,Z1911,Z1911⟩,⟨Z2769,Z6574,Z2769,Z2769⟩,⟨Z3701,Z7381,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z288,Z4058,(R (R Z7530 u18 18) u34 34),Z288⟩,⟨Z1255,Z5061,Z1255,Z1255⟩,⟨Z2135,Z5946,Z2135,Z2135⟩,⟨Z3041,(R (R Z6819 u4 4) u34 34),Z3041,Z3041⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4274,(R (R Z7648 u34 34) u119 119),(R (R Z538 u3 3) u9 9)⟩,⟨Z1484,Z5233,Z1484,Z1484⟩,⟨Z2302,(R Z6255 u34 34),Z2302,Z2302⟩,⟨Z3223,(R Z7006 u6 6),Z3223,Z3223⟩⟩,⟨⟨Z740,Z4536,Z740,Z740⟩,⟨(R u96 Z1657 96),Z5499,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2517 113),(R Z6434 u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3519,Z7157,Z3519,Z3519⟩⟩,⟨⟨Z1089,Z4761,Z1089,Z1089⟩,⟨Z1957,Z5723,Z1957,Z1957⟩,⟨(R u51 Z2794 51),(R Z6638 u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩,⟨Z3763,Z7411,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z329,Z4114,(R Z7565 u18 18),Z329⟩,⟨(R Z1359 u74 74),Z5100,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2203,(R (R Z6016 u4 4) u119 119),Z2203,Z2203⟩,⟨(R u116 Z3092 116),(R (R Z6879 u4 4) u119 119),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u10 Z569 10),Z4350,(R (R (R Z7693 u34 34) u89 89) u119 119),(R u10 Z569 10)⟩,⟨(R u32 Z1522 32),Z5263,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6302,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7060,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4594,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5563,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6492,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3579,(R (R Z7310 u18 18) u34 34),Z3579,Z3579⟩⟩,⟨⟨Z1133,Z4850,Z1133,Z1133⟩,⟨Z2001,Z5749,Z2001,Z2001⟩,⟨(R u116 Z2878 116),Z6704,(R u116 Z2878 116),(R u116 Z2878 116)⟩,⟨Z3854,(R (R Z7434 u34 34) u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z4166,(R Z7588 u34 34),(R (R Z379 u4 4) u6 6)⟩,⟨(R (R Z1408 u89 89) u95 95),Z5142,(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨Z2231,(R (R Z6064 u6 6) u34 34),Z2231,Z2231⟩,⟨Z3139,(R (R (R Z6948 u6 6) u18 18) u89 89),Z3139,Z3139⟩⟩,⟨⟨Z648,Z4418,(R Z7734 u34 34),Z648⟩,⟨(R u96 Z1560 96),Z5301,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2403 48),Z6342,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3392,(R Z7086 u18 18),Z3392,Z3392⟩⟩,⟨⟨(R u51 Z954 51),Z4654,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u116 Z1856 116),Z5603,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2712 113),(R Z6541 u34 34),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3660,Z7341,Z3660,Z3660⟩⟩,⟨⟨Z1160,Z4901,Z1160,Z1160⟩,⟨(R u48 Z2041 48),Z5811,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2965,(R (R Z6744 u4 4) u119 119),Z2965,Z2965⟩,⟨Z3875,(R (R Z7490 u18 18) u89 89),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38300 ok38300)
