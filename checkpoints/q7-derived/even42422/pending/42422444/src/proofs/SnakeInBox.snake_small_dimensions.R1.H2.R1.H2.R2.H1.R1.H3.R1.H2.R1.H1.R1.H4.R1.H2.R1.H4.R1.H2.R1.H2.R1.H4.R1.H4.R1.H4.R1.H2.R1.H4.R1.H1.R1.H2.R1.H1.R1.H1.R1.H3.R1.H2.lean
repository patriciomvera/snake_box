import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s14239 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 11006427172) (lf 2113540) (lf 2113540)) (lf 1515577) (lf 69827109511223) (lf 7600842268271616311320)) (node (lf 1252047979033116695) (lf 12819325111) (lf 3547567) (lf 6346436652957855711262)) (node (lf 8191210140627843072142) (lf 1744981) (lf 3391829) (lf 1318932)) (node (lf 95119232770189) (lf 1826911) (lf 7526956208386795044880) (lf 9395912716))) (node (node (node (lf 109961364504713) (lf 137450094542886) (lf 109961364504713) (lf 109961364504713)) (lf 16711622809) (lf 1702429936701104218) (lf 7896026202248525037592)) (node (lf 32437673631771) (lf 1564833) (lf 3391773) (lf 9297996769550045495326)) (node (lf 98967590600869) (lf 65427317907479) (lf 3539313) (lf 1157518573728776228)) (node (lf 97318524510351) (lf 17114587295) (lf 8043618164838932889616) (lf 1098956382189207566))) (node (node (node (lf 43432789811215) (lf 606278) (lf 43432789811215) (lf 43432789811215)) (lf 16845856939) (lf 9445872513900345000124) (lf 7896161310237346398232)) (node (lf 15944730714125) (lf 118761216090248) (lf 3440941) (lf 981886980865081402)) (node (lf 22542605918217) (lf 14564368537) (lf 3391869) (lf 10805198918)) (node (lf 11879702701) (lf 958501) (lf 6862900447727854010392) (lf 606228))) (node (node (lf 97316511015053) (lf 12685107373) (lf 2105593) (lf 8043555121041219354652)) (node (lf 34636696870935) (lf 43435743043599) (lf 3260743) (lf 725162012908371982)) (node (lf 163830319906859) (lf 6241869909) (lf 117657945423896) (lf 9127772168)) (node (lf 16443220149) (lf 202318730371120) (lf 7822176175558769311768) (lf 134150485868566)))) (node (node (node (node (lf 1409392645) (lf 11006820388) (lf 1409392645) (lf 1409392645)) (lf 3825639449) (lf 1684415537855774774) (lf 9150368770466037219352)) (node (lf 117659959230615) (lf 12819292335) (lf 3490065) (lf 6862945487022662680606)) (node (lf 270353) (lf 12544200349672429731860) (lf 3375457) (lf 17247584276)) (node (lf 97318390243469) (lf 8523604055) (lf 7895909104260166680592) (lf 9529622542))) (node (node (node (lf 42333143965709) (lf 91267384623142) (lf 42333143965709) (lf 42333143965709)) (lf 67623924883483) (lf 139654890217690) (lf 9371765728147973521432)) (node (lf 1270046982769180699) (lf 1548449) (lf 3490079) (lf 9298140884738121613342)) (node (lf 1368103) (lf 122060287959190) (lf 3342711) (lf 17248337958)) (node (lf 11879702671) (lf 1827033) (lf 6346382606463792283672) (lf 738675003700232212))) (node (node (node (lf 113811198828687) (lf 16778215494) (lf 113811198828687) (lf 113811198828687)) (lf 1548349) (lf 14093889002893308837950) (lf 9372062965723380514840)) (node (lf 51131384569883) (lf 1679437) (lf 3424565) (lf 1319041)) (node (lf 11342766245) (lf 1794139) (lf 3359103) (lf 9126969352)) (node (lf 11879686289) (lf 2031784) (lf 7822131139562495524888) (lf 16778215444))) (node (node (lf 29139004497941) (lf 12685058205) (lf 3227907) (lf 8043618171436002656284)) (node (lf 34636696838159) (lf 122059751022734) (lf 3244363) (lf 88520216068110)) (node (lf 102266259734699) (lf 6241820701) (lf 11275206696) (lf 1125974681821560840)) (node (lf 31339772698647) (lf 68727597867061) (lf 9150341748868272947224) (lf 90170288537626)))) (node (node (node (node (lf 13745036271621) (lf 765703200816054310) (lf 13745036271621) (lf 13745036271621)) (lf 12416639145) (lf 13872528070710125068344) (lf 7379508360984463310872)) (node (lf 101715094462601) (lf 17114325167) (lf 3227927) (lf 7379481342685233922078)) (node (lf 1319057) (lf 16376332501) (lf 3514795) (lf 747686058896179222)) (node (lf 12684992677) (lf 14967070927) (lf 6862900443329807499280) (lf 91268994875406))) (node (node (node (lf 112711552966797) (lf 134151828045866) (lf 112711552966797) (lf 112711552966797)) (lf 16845873339) (lf 2072701) (lf 8043618169236979400728)) (node (lf 102815008792731) (lf 1450145) (lf 3309863) (lf 7822320299542938452008)) (node (lf 161631833489447) (lf 8120901719) (lf 3473785) (lf 1318982)) (node (lf 12819226795) (lf 1810649) (lf 7526974227183351070744) (lf 11006148628))) (node (node (node (lf 927837191354318991) (lf 16778215498) (lf 927837191354318991) (lf 927837191354318991)) (lf 8389107771) (lf 1153061709118423230) (lf 7526983236581629083676)) (node (lf 103914386186381) (lf 1495245659191222284) (lf 3375425) (lf 10805641224)) (node (lf 11879653541) (lf 67626072629275) (lf 119856431841296) (lf 90169080578056)) (node (lf 1523894) (lf 2064556) (lf 9297870665461944008728) (lf 747680006213517334))) (node (node (lf 10182981059645553156100) (lf 16980091037) (lf 3293443) (lf 9371783744745506291740)) (node (lf 122606218076311) (lf 14027448525) (lf 3391821) (lf 88520752545812)) (node (lf 1417261) (lf 14832853197) (lf 12214730806) (lf 76973732954124)) (node (lf 11437260579666835849238) (lf 139104933028021) (lf 7527046284777389129752) (lf 10335436826)))) (node (node (node (node (lf 40134925950981) (lf 11140677670) (lf 40134925950981) (lf 40134925950981)) (lf 12416622745) (lf 69827377979483) (lf 7379517368183718068248)) (node (lf 972878685320454294) (lf 96718788214909369626001440) (lf 3195163) (lf 7822257243650597011486)) (node (lf 2751766533) (lf 52232641470487) (lf 3408241) (lf 88520753037334)) (node (lf 1433647) (lf 17114587351) (lf 7895963147455695224848) (lf 9530130446))) (node (node (node (lf 112161730035853) (lf 1098971775351963690) (lf 112161730035853) (lf 112161730035853)) (lf 16845889723) (lf 14020102025498824769596) (lf 8043708241229526974488)) (node (lf 981886983952629915) (lf 179226167328839) (lf 3244331) (lf 8043618180232095678508)) (node (lf 11678318759) (lf 14564384969) (lf 3277179) (lf 16375513121)) (node (lf 12819226767) (lf 1777825) (lf 6346391613663047041048) (lf 93463186325524))) (node (node (node (lf 44531361898505) (lf 16375529588) (lf 44531361898505) (lf 44531361898505)) (lf 4094009373) (lf 1056889) (lf 9150296715071022415900)) (node (lf 8117414157133615939724) (lf 1695823) (lf 3506497) (lf 88520081440780)) (node (lf 11879653513) (lf 1126021967399051418) (lf 95667712540696) (lf 765686711362863112)) (node (lf 93091568025198314593222676) (lf 2080974) (lf 6715371531134182948888) (lf 765694405528338454))) (node (node (lf 47832447049751) (lf 8523341883) (lf 3416479) (lf 981870488190664732)) (node (lf 7010483411371519295630) (lf 50033618231379) (lf 3195219) (lf 90168610816020)) (node (lf 11068316686594672459788) (lf 14832803997) (lf 14362214486) (lf 91268860657676)) (node (lf 12819292311) (lf 138555110105268) (lf 6715398552731947221016) (lf 6272640672762163413028))))) (node (node (node (node (node (lf 872488965) (lf 11006459940) (lf 872488965) (lf 872488965)) (lf 3825655861) (lf 69826975031351) (lf 7822203197156533583896)) (node (lf 100615985504407) (lf 12819325103) (lf 3383707) (lf 6420223629252828135454)) (node (lf 1318945) (lf 48933972369429) (lf 3424597) (lf 2105364)) (node (lf 11611234469) (lf 6376087639) (lf 7895891089861657165840) (lf 134149814779916))) (node (node (node (lf 109962438246537) (lf 91264968605734) (lf 109962438246537) (lf 109962438246537)) (lf 1531963) (lf 1702428837122097210) (lf 8043600154838469885976)) (node (lf 50029859676187) (lf 2105535) (lf 3440925) (lf 9371783745845017919518)) (node (lf 11544101029) (lf 65426780905495) (lf 3211639) (lf 11007172644)) (node (lf 11879702699) (lf 1056861) (lf 7896134284241535614992) (lf 78073245024270))) (node (node (node (lf 43433863553039) (lf 671814) (lf 43433863553039) (lf 43433863553039)) (lf 16845856923) (lf 2089087) (lf 8043744270026546003992)) (node (lf 33537051025429) (lf 181424653697099) (lf 3457325) (lf 9150566947541339553850)) (node (lf 97318121824421) (lf 16711885001) (lf 3416479) (lf 10805493830)) (node (lf 11879702697) (lf 23891705892) (lf 7379409281792660979736) (lf 671764))) (node (node (lf 114908697059465) (lf 12685107357) (lf 3162371) (lf 6862999529118679597084)) (node (lf 52228882915351) (lf 52232104501263) (lf 3293511) (lf 9529729038)) (node (lf 163831125213227) (lf 8389369947) (lf 119857237147676) (lf 137448081276936)) (node (lf 16443154597) (lf 1657395039200477232) (lf 7895963151853741735960) (lf 10067296278)))) (node (node (node (node (lf 2483134469) (lf 137449960325156) (lf 2483134469) (lf 2483134469)) (lf 8120639541) (lf 2039929) (lf 9297942723055982067736)) (node (lf 117659959279767) (lf 12819292319) (lf 3178773) (lf 7379454321087469649950)) (node (lf 1319071) (lf 12544308438262509879316) (lf 3408225) (lf 17247944724)) (node (lf 11879686309) (lf 8523604047) (lf 8043483056850111528976) (lf 78070291791886))) (node (node (node (lf 42334217707533) (lf 11409080362) (lf 42334217707533) (lf 42334217707533)) (lf 11585104751533025091626) (lf 139654890217658) (lf 7379535382582227583000)) (node (lf 1270064574955225115) (lf 1515697) (lf 3178789) (lf 9371927861033094037534)) (node (lf 30239724216359) (lf 14899929238) (lf 3408249) (lf 91270270205990)) (node (lf 96218744414351) (lf 1827025) (lf 6420169582758764707864) (lf 10334978068))) (node (node (node (lf 95668115996815) (lf 671818) (lf 95668115996815) (lf 95668115996815)) (lf 4094124085) (lf 17114816735) (lf 6346391615862070296604)) (node (lf 85835946946058649289785356) (lf 44535388921869) (lf 3359031) (lf 725157614459142152)) (node (lf 11879653543) (lf 67626072694859) (lf 3383707) (lf 1125974681820758024)) (node (lf 11879653521) (lf 1638568) (lf 7895918115857467949080) (lf 137447141359636))) (node (node (lf 46731190542357) (lf 16980091061) (lf 3252619) (lf 837755300114546716)) (node (lf 52228882882575) (lf 5436448841) (lf 3260747) (lf 88520216166414)) (node (lf 11678351531) (lf 8389369933) (lf 119858310889516) (lf 738667307118788620)) (node (lf 34638307581975) (lf 66528305913909) (lf 9297915701458217795608) (lf 91269800181786)))) (node (node (node (node (lf 22541129293829) (lf 765703204037279782) (lf 22541129293829) (lf 22541129293829)) (lf 12416639129) (lf 16712114393) (lf 7600869289869380583448)) (node (lf 119309428007049) (lf 17114325151) (lf 3277079) (lf 6862999530218191224862)) (node (lf 1351717) (lf 16376365269) (lf 3539297) (lf 10805755926)) (node (lf 11611185293) (lf 17114587355) (lf 7526983229984559317008) (lf 93468018163726))) (node (node (node (lf 94568470151309) (lf 11409473578) (lf 94568470151309) (lf 94568470151309)) (lf 138001394393243) (lf 14020102025499227619420) (lf 9150485864056349065240)) (node (lf 120409073885339) (lf 9445588753034933305504) (lf 3326247) (lf 7896107275837910876200)) (node (lf 161631833538599) (lf 5973385289) (lf 3187075) (lf 2105414)) (node (lf 11745452175) (lf 1810593) (lf 7600761203478323494936) (lf 765703198936973332))) (node (node (node (lf 113261375897743) (lf 16375513170) (lf 113261375897743) (lf 113261375897743)) (lf 4094074925) (lf 2105473) (lf 7822131141761518780444)) (node (lf 121506572230797) (lf 14027432077) (lf 3408193) (lf 88519813414920)) (node (lf 101716168319113) (lf 104576584825608357357961242) (lf 138548129792016) (lf 738665113598590984)) (node (lf 1482805) (lf 1671340) (lf 9371657641756916432920) (lf 747680007018823702))) (node (node (lf 1237015) (lf 1564735) (lf 3318163) (lf 8043699236229295472668)) (node (lf 105014032031887) (lf 14027448521) (lf 3457357) (lf 88521021014036)) (node (lf 26941055131661) (lf 14832853149) (lf 119859250413626) (lf 82472767504396)) (node (lf 12416639143) (lf 136905641074869) (lf 7600833261072361553944) (lf 134150754304026)))) (node (node (node (node (lf 40134926082057) (lf 11140743206) (lf 40134926082057) (lf 40134926082057)) (lf 16711622837) (lf 69827377979451) (lf 7527091320773662916632)) (node (lf 7969822190145161576584) (lf 1564861) (lf 3244315) (lf 8043618172535514284062)) (node (lf 3020201989) (lf 65426781003847) (lf 3457393) (lf 88520753332246)) (node (lf 25841409253391) (lf 14967038111) (lf 8043555114444149587984) (lf 134149948997646))) (node (node (node (lf 918828892453732493) (lf 1098971775351996458) (lf 918828892453732493) (lf 918828892453732493)) (lf 138001528610987) (lf 16980599029) (lf 9150512885654113337368)) (node (lf 119859250954395) (lf 1646665) (lf 3260715) (lf 8043618184630142189620)) (node (lf 12215189671) (lf 16711885015) (lf 3309947) (lf 16375881844)) (node (lf 7010555477762724118670) (lf 2105553) (lf 6420178589958019465240) (lf 93463454760980))) (node (node (node (lf 82209907429036952849072140) (lf 137455329034356) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8389107757) (lf 1056881) (lf 9297870667660967264284)) (node (lf 990895282853224588) (lf 44535523139655) (lf 3522881) (lf 141296639574028)) (node (lf 6789194545579406164104) (lf 137453719216282) (lf 100065759117336) (lf 9127378952)) (node (lf 12416622757) (lf 2080942) (lf 6862945483724127797272) (lf 10066903062))) (node (node (lf 1252030385236410391) (lf 4228309039) (lf 3449251) (lf 9150566931048665137180)) (node (lf 8191075032088930599054) (lf 185823237144659) (lf 3227987) (lf 141298250317844)) (node (lf 97318390292645) (lf 16980353229) (lf 14630649946) (lf 93467883945996)) (node (lf 12282290327) (lf 136355885252788) (lf 6862972505321892069400) (lf 91270471270436))))) (node (node (node (node (node (lf 1409359877) (lf 11006525476) (lf 1409359877) (lf 1409359877)) (lf 3825655849) (lf 1684415537923154006) (lf 7895990173451506008088)) (node (lf 100066162573463) (lf 12819325087) (lf 3211535) (lf 6641584558137745408030)) (node (lf 270367) (lf 51132995624981) (lf 3359067) (lf 10805100564)) (node (lf 12684992683) (lf 8523604059) (lf 5829873768000938803216) (lf 9396207628))) (node (node (node (lf 1155085) (lf 91267384524838) (lf 1155085) (lf 1155085)) (lf 33539064422427) (lf 1702429936633724986) (lf 9150404799263056248856)) (node (lf 50031738724379) (lf 1548473) (lf 3473693) (lf 981871587702292510)) (node (lf 12080971941) (lf 14899937495) (lf 3252619) (lf 17248321572)) (node (lf 97318524477583) (lf 106390194915959185433296928) (lf 5829873772398985314328) (lf 1098956382323769358))) (node (node (node (lf 43433863667727) (lf 16375513158) (lf 43433863667727) (lf 43433863667727)) (lf 138001260044443) (lf 115457138711704186634616894) (lf 9150548914451132366872)) (node (lf 51129237069845) (lf 181425459003467) (lf 3506477) (lf 9298140900131284402234)) (node (lf 101716168335525) (lf 14564270233) (lf 3441021) (lf 10805493842)) (node (lf 11879702673) (lf 16711753897) (lf 7526983234382605828120) (lf 16375513108))) (node (node (lf 97316510998665) (lf 16980091067) (lf 3195139) (lf 8043591149838238384156)) (node (lf 52228882915343) (lf 14027448463) (lf 3342663) (lf 10805690382)) (node (lf 163831125229611) (lf 6241869853) (lf 92369580261406) (lf 74774710140936)) (node (lf 1098981675520925860) (lf 1657395039200477232) (lf 8043537104443686584344) (lf 137449020801046)))) (node (node (node (node (lf 2483200005) (lf 1125990074984349732) (lf 2483200005) (lf 2483200005)) (lf 8120639513) (lf 113643749955258445950812216) (lf 9371729699350954491928)) (node (lf 13745439023113) (lf 17114325175) (lf 3277077) (lf 7895963155152276619294)) (node (lf 1319069) (lf 12544308438262711230484) (lf 3440993) (lf 137449758998548)) (node (lf 11879686285) (lf 8523603999) (lf 9150287701274697891856) (lf 82472901722126))) (node (node (node (lf 42334217674757) (lf 11409113130) (lf 42334217674757) (lf 42334217674757)) (lf 12685107371) (lf 138555311210682) (lf 7600896311467144855576)) (node (lf 1270064576834273307) (lf 1515681) (lf 3211559) (lf 7379508369780556333096)) (node (lf 1324087980348211239) (lf 1777753) (lf 3424633) (lf 91270270599206)) (node (lf 11745452199) (lf 2105567) (lf 6862891440528599253016) (lf 747687700647411732))) (node (node (node (lf 113260302041231) (lf 16375513162) (lf 113260302041231) (lf 113260302041231)) (lf 4094124077) (lf 17114816703) (lf 6641539521041959993372)) (node (lf 85837127537679366701088780) (lf 51132458688525) (lf 3359035) (lf 88519813005320)) (node (lf 12416524455) (lf 50033349713947) (lf 3506559) (lf 82472499068936)) (node (lf 1491124) (lf 16980222125) (lf 8043492068447412797464) (lf 90170020102166))) (node (node (lf 46732801155093) (lf 12684992669) (lf 3260675) (lf 9150422815860589019164)) (node (lf 86441664369572614550798350) (lf 5436448785) (lf 3293515) (lf 1098966829294845966)) (node (lf 12483657899) (lf 8389369885) (lf 11677859886) (lf 747674506507747340)) (node (lf 65425170161687) (lf 68727329169461) (lf 9371702677753190219800) (lf 10335338522)))) (node (node (node (node (lf 40133315338245) (lf 9224137740059081523238) (lf 40133315338245) (lf 40133315338245)) (lf 16711622839) (lf 1153058410180837560) (lf 7896017195049270280216)) (node (lf 828750302635278472) (lf 499769) (lf 3326231) (lf 8043591150937750011934)) (node (lf 29140078370853) (lf 1761367) (lf 3424613) (lf 88520752939030)) (node (lf 12684992653) (lf 14967070879) (lf 7895918111459421437968) (lf 765690009897746446))) (node (node (node (lf 112160656195725) (lf 137450362978346) (lf 112160656195725) (lf 112160656195725)) (lf 12819325099) (lf 14020102025499227619388) (lf 9371846792941266337816)) (node (lf 102265185861787) (lf 179225630408775) (lf 3162411) (lf 9150485872852442087464)) (node (lf 100617059377319) (lf 8120901717) (lf 3219847) (lf 1318986)) (node (lf 12819226791) (lf 1777873) (lf 8043483061248158040088) (lf 11140382740))) (node (node (node (lf 1187857) (lf 966738) (lf 1187857) (lf 1187857)) (lf 4094074909) (lf 1056895) (lf 8043492070646436053020)) (node (lf 846764701413228684) (lf 14832738445) (lf 3440961) (lf 88519813447688)) (node (lf 12416524453) (lf 137453853442267) (lf 86871619387416) (lf 91268592222216)) (node (lf 11363464596172608667668) (lf 16913105068) (lf 6420223625954293252120) (lf 747680009434742806))) (node (node (lf 30238650343447) (lf 4228341815) (lf 3326211) (lf 7896134290838605381660)) (node (lf 122606218076303) (lf 14027432137) (lf 3490125) (lf 141297579147284)) (node (lf 24741897609229) (lf 14832804045) (lf 117661971955796) (lf 6125057699778824273932)) (node (lf 12416639127) (lf 139104664330421) (lf 7895981166252251250712) (lf 10335731738)))) (node (node (node (node (lf 110512261243017) (lf 134151559610406) (lf 110512261243017) (lf 110512261243017)) (lf 12416524441) (lf 68727731871803) (lf 7600878297068635340824)) (node (lf 972878685320454280) (lf 1564857) (lf 3277083) (lf 837756399626174494)) (node (lf 10773132750418941878276) (lf 47834326425623) (lf 3482023) (lf 10805788698)) (node (lf 34637770711055) (lf 17114587343) (lf 7895990169053459496976) (lf 9530425358))) (node (node (node (lf 1171471) (lf 93466407813162) (lf 1171471) (lf 1171471)) (lf 138001528610971) (lf 139105067245789) (lf 9298086838244058185752)) (node (lf 119859250970779) (lf 14027399305) (lf 3309867) (lf 8043699252721969889338)) (node (lf 12215238823) (lf 14564384921) (lf 3342715) (lf 16375619700)) (node (lf 1450033) (lf 1712289) (lf 6641539518842936737816) (lf 93466407550996))) (node (node (node (lf 82209907429036952849072136) (lf 16778215542) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8389107741) (lf 2105599) (lf 9371657643955939688476)) (node (lf 1302559) (lf 44535523106831) (lf 3547567) (lf 10805673996)) (node (lf 1400875) (lf 137453853434010) (lf 109961363914776) (lf 9127411720)) (node (lf 16443187381) (lf 1687726) (lf 7379454317788934766616) (lf 10066935830))) (node (node (lf 1252047977422454807) (lf 8523341879) (lf 3482023) (lf 9298140883638609985564)) (node (lf 8191210140627843104918) (lf 185823505580115) (lf 3277139) (lf 93469293232148)) (node (lf 97318390292621) (lf 14832738461) (lf 16912449648) (lf 9395814412)) (node (lf 105015642742935) (lf 138554908508340) (lf 7379481339386699038744) (lf 93469494558756))))) (node (node (node (node (node (lf 2483101701) (lf 134151425392676) (lf 2483101701) (lf 2483101701)) (lf 8120639543) (lf 1684412239320891446) (lf 8043564126041450856472)) (node (lf 117658348617879) (lf 17114325179) (lf 3244303) (lf 6715371534432717832222)) (node (lf 270361) (lf 64327135158293) (lf 3318163) (lf 10805133332)) (node (lf 11611234445) (lf 6376087583) (lf 6862891436130552741904) (lf 137448349712396))) (node (node (node (lf 24740957921293) (lf 91264968638502) (lf 24740957921293) (lf 24740957921293)) (lf 67624059232283) (lf 140204578660539) (lf 9297978751853001097240)) (node (lf 50031738740763) (lf 1548465) (lf 3490077) (lf 9150566932148176764958)) (node (lf 12081004709) (lf 14497276054) (lf 3277175) (lf 765703206922960934)) (node (lf 11879702695) (lf 1827037) (lf 6198808653873847435288) (lf 10066509844))) (node (node (node (lf 1216014783430770703) (lf 966726) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 9224227824150619963546) (lf 14093889002893577273406) (lf 9371909843336049639448)) (node (lf 51129237069837) (lf 181425459019851) (lf 3391797) (lf 9371927876426256826426)) (node (lf 92919941079177) (lf 16711884953) (lf 3473789) (lf 76974940848136)) (node (lf 11879686313) (lf 2031816) (lf 7600770210677578252312) (lf 966676))) (node (node (lf 7674638256168252850312) (lf 12685058221) (lf 3219847) (lf 7822257242551085383708)) (node (lf 52231030431771) (lf 14966972559) (lf 3195211) (lf 9530515470)) (node (lf 102816082665643) (lf 6241820749) (lf 119858042454056) (lf 1098953083788886024)) (node (lf 1499191) (lf 2007157) (lf 756688307798474776) (lf 6125057707475405668378)))) (node (node (node (node (lf 1122313) (lf 93469628776486) (lf 1122313) (lf 1122313)) (lf 12416639157) (lf 13872528070710259286072) (lf 6715425574329711493144)) (node (lf 84628054252200188107210772) (lf 12819226783) (lf 3211543) (lf 7527046288075924013086)) (node (lf 1319065) (lf 14765719765) (lf 3490145) (lf 738678859641421846)) (node (lf 103915460010125) (lf 14967070935) (lf 6346391609265000529936) (lf 90169483231246))) (node (node (node (lf 42334217805837) (lf 11409178666) (lf 42334217805837) (lf 42334217805837)) (lf 12685107355) (lf 139654822838458) (lf 7896044216647034552344)) (node (lf 1270064576834289691) (lf 2105529) (lf 3260711) (lf 7379517376979811090472)) (node (lf 161631296618535) (lf 5973401685) (lf 3449251) (lf 11409825834)) (node (lf 105015105904783) (lf 1826977) (lf 7379400274593406222360) (lf 765702099425329172))) (node (node (node (lf 113261375783055) (lf 966730) (lf 113261375783055) (lf 113261375783055)) (lf 4094124061) (lf 140204578693311) (lf 6862900449926877265948)) (node (lf 85837127663781805736230924) (lf 12249052440094493458444) (lf 3350935) (lf 725162012505718792)) (node (lf 11342766217) (lf 67626072694811) (lf 117657408552976) (lf 84671522357256)) (node (lf 1523892) (lf 2064588) (lf 9150296712871999160344) (lf 91269531746326))) (node (node (lf 10182836931263069331460) (lf 16980091053) (lf 3285391) (lf 9297996768450533867548)) (node (lf 87421577519247) (lf 7583965201) (lf 3342667) (lf 88520216461326)) (node (lf 12483674283) (lf 14832853205) (lf 119858847760436) (lf 9395404812)) (node (lf 65424633159703) (lf 139104933028053) (lf 6420241640352802766872) (lf 10335371290)))) (node (node (node (node (lf 22541666164741) (lf 11140644902) (lf 22541666164741) (lf 22541666164741)) (lf 12416622761) (lf 2056315) (lf 6863008534118911098904)) (node (lf 972865490711134344) (lf 1056829) (lf 3490073) (lf 7896026205547059920926)) (node (lf 3020234789) (lf 48934106587159) (lf 3285391) (lf 88520752971798)) (node (lf 6936768500368374268044) (lf 14967038159) (lf 8043492064049366286352) (lf 9530064910))) (node (node (node (lf 112161729937549) (lf 93463454990378) (lf 112161729937549) (lf 112161729937549)) (lf 12819325083) (lf 114852675792889672658288700) (lf 7896134288639582126104)) (node (lf 119857371906203) (lf 179226167279687) (lf 3195179) (lf 7896134297435675148328)) (node (lf 100067236446375) (lf 8120901657) (lf 3244411) (lf 1318994)) (node (lf 11745419407) (lf 2105561) (lf 6198817661073102192664) (lf 11408850964))) (node (node (node (lf 26939175854089) (lf 16778215506) (lf 26939175854089) (lf 26939175854089)) (lf 8389107765) (lf 1056893) (lf 711654510547943452)) (node (lf 990895282853224602) (lf 120960239378572) (lf 3473729) (lf 88519813513224)) (node (lf 11342749833) (lf 122060556427418) (lf 92369177608216) (lf 93467615510536)) (node (lf 11363716799950966136852) (lf 17114456239) (lf 6641584554839210524696) (lf 93468555034646))) (node (node (lf 47830836387863) (lf 4228341791) (lf 3350935) (lf 8043735265026314502172)) (node (lf 105014031999119) (lf 14027432081) (lf 3162451) (lf 90170758299668)) (node (lf 90671650296583557193433100) (lf 16980353237) (lf 119861129461846) (lf 90169349013516)) (node (lf 12819292327) (lf 138555110105300) (lf 6641611576436974796824) (lf 137449289236506)))) (node (node (node (node (lf 92369178460297) (lf 11141038118) (lf 92369178460297) (lf 92369178460297)) (lf 16711622825) (lf 69827243499579) (lf 7822239225953552613400)) (node (lf 1269787) (lf 1564849) (lf 3375389) (lf 9150422816960100646942)) (node (lf 99517413531813) (lf 65426781003799) (lf 3506545) (lf 765702107411333156)) (node (lf 97318524510375) (lf 14966972575) (lf 7896026197850478526480) (lf 137448483930126))) (node (node (node (lf 25840603766799) (lf 93466407878698) (lf 25840603766799) (lf 25840603766799)) (lf 12550758555) (lf 16980598973) (lf 9371873814539030609944)) (node (lf 1286173) (lf 14564270217) (lf 3391789) (lf 8043735281518988918842)) (node (lf 1384489) (lf 14564368585) (lf 3375485) (lf 16778535034)) (node (lf 7583703057) (lf 9445732885817342951584) (lf 6715326495137909162008) (lf 573460))) (node (node (lf 79724190736521) (lf 12685107381) (lf 2105597) (lf 7379454319987958022172)) (node (lf 17044242358287) (lf 52232104534087) (lf 3211591) (lf 88520215658510)) (node (lf 1342104577880981547) (lf 1810525) (lf 113259898847256) (lf 9127477256)) (node (lf 12685058213) (lf 17047339182) (lf 7600815246673852039192) (lf 10067001366))) (node (node (lf 1252047979033067543) (lf 8523341855) (lf 3514795) (lf 9371927859933582409756)) (node (lf 8191210140627843104910) (lf 185823505596499) (lf 3342675) (lf 141298653020180)) (node (lf 11879686315) (lf 16980353181) (lf 5756068777307456864272) (lf 9395847180)) (node (lf 855785096552431766) (lf 69827109511255) (lf 7527055291976643887128) (lf 765702101572861988))))))
set_option maxRecDepth 524288 in
private def p14239 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17dc0218612840f16ac02185b282ef076414c812d898e150c26940cf88b20c3428084790a1614ac1d283210819026e06f809f00e600440098057021200f40028003000e026c20b80cf04020a7415284eb025a16dc10b82110b7a16fc12a8691090a091c0ae81d50992224423d827b098216ec0bb81670b7104b6152829d0402086410e82130dfa1a243438685048e09540ae81d50992224423d827b09821a0c0bb81670d01033e09680df00e6004400980050006001c00784cd0e1216dc06787ca83d302bc0c7c4fb02b7149424d40cf801e004403984cd01be00540038003000a0424009809b0e12170c2db812d00ae063c139829b053e0a541bb815b0df207941e283e703ee173c2df8207019e07a42e483f50ba10dde06f8073099a1c2437f85b6852b001c00180050212015c00880130b6e00542e182a3053609cc20b85bd04aa0f142e7820b03d222440ec85d107ce0fac22083770b91033e19a8369061a1404281847908f614ac2518411052a033a0c7c00f0022133400980bf00aa0014003818f0a721ec2392c7250e460aca29cc5b7017e21940ef876c831f004400985b700aa001400387b110ca049c0e3818f0a711db620b809f048e14e42e0814304521eca29cc417013e14e412382290b81026e09680df013e01cc00a8011002600f40028003000e003c04d87f9053a13ac3ff85b70ed605143b647ff855a01cc28e47f9813604b406f80730022004c0028003000e003c26685330b6e1f2e3b581490ed91ebe11c81f703a1025603980948ee30f142e74721824e1daa38fc1c704ce047c0cb470980e614ca348c2550d211bfe0a487b48a3b087425d44cd813e00f408580f9013e1334052851c8dfb093c1008219043a084c34286870d2309d431cc89103a9159613381c7056514ce08780948a3b0a8401e80fb051e0ea41ca839f0926181c021863889d7042c07c44cd854200f407d8285051e0ea41cf84930c5a010c2fd44bb8d16129e1a28096890b1a2410e85c088df129c14c847f09b1112600287b484571a4425685ba813702fc02a8005000e026c0c4c03303021ec204dc449025a02fc06f8011007a062404d822b013e01cc008801300aa001c23781e700f6123c2338499096e139c0578223039e1474107817104ce05843fc871f0e4207dc07c8485056511be02a81d1044602bc24e846f097613ac28e8223000a001c0b884cc8457010c115451d80760b2416244858382071c34141898136001c401409b889204b405f80df007a027c03980150022004c02a8005001e00cc0c781890136079c03d848f08ce12640578223039e083c38187b50e021472224c533090a010c05280bf01be027c01e84488a731bf437f82b2889301540028007006600d40b882c908921ebc161886902c5112602a8035059200cc0398011002611240f3807b112e123a224c1d1039a112408f85648a67001c40180bf00aa00cc0b880a501be027c03980150022004c01e8005001e026c0f3807b091e119c25b81630f6d14760fb82b2813707440e68449023e076c34585b70e02026a266c15f0f5d12b6087809b868a026a249c10f0135121605280bf01be004402a8005000e00cc0b887ff02be12dc2338485091e011c03d81e709260d3417088428927200c0e881cd04c206240ed87cb0e121c1c11c82b28893042c14280f8884314cc25643a3858a0c6627484fa83d70c7443d82b6825b004c00880df025a07aa115c2c7112a139c111846703a2123c0f3807a83d7000c00284930ee107a612e851c833b083c0ff412d8026004406f8493074602fc02b810900aa04b40cc819d00861334406822b000a000c44a82c7049e139c275846708de123c29c807d00f607a40f5851d090610842a4845507121122115c011021208ac163431786320c5c1d2422b800a000c27384eb08ce11bc247849d045520361a880130022124c02a8007006620343ff4899856a137c44bc46709ce0b0a406c181111e20323ffc0050f6d133605f80070ffd08ae057807b049e08ac0f5854b0999124e0f78492911f09040b7412d8026004406f812d03de0e8c05f80550066061c41947ff8066061c3ff438b88aa0e2c22441eb893e13440f5451d88ae0db414c80cf09a6150c25044d78532146c28e84d683d7223c0f547ff83261ffa44ac0af093a11bc27582c6912713ec29bc5250a6d21960c08032892701ec249846f095e04c20f5c1e903d60a62261c86905890e8e1d18013097f066c43281608747015c08480050006001c12c83a3019e1296252847d098605e21d1c0df0022004c0cd812d03d207ac12c80070006042402b83a30532134c23c84bf02f1224626384c908f211ec26984a30532223e1d180ce825b04b403d888d895e222e28b849291030d3c43f450791020ad2271c50709c522260cd816490db002443b800110da126a239c4bd08e300042398470910f21a40b2488589660ae423bc47709c9220e23083c707920aec09f82b5025e22062718507096121fe18d887d857221ee17f887989be14ce29a84f889d31494274448b8a66122a43bc0c1015921d628b84fc90e703040048070895714cc2554871858a21be00084e910db1494234486b80be013a434c4bd09db141c2764867858e0ae443184e690cb12dc23384ad025d218e29a84de8973149425c4861826612dc42fc5350959) (ReplayFast.packedGroup 6 0x3c06582a30bba1a2c32f849301d60cb41a083470d621ad41b4845904e90a8e06580bb00f601cc008801300aa0014001800f095a16dc01f80410baa0a8c3b742cf85060aca151c007000a003c03984ad0b6e177c1bb82f3006a0b3c15082a305060a2405c85d907220dc403c83bf0672178a167c03303820b3c05a437780e61bcc3d486f5024a048c0e0826705660a241a9c5d900f2178c103c339019b0e5c19440cb802a0044066855d040e02ec1a980ca86cb137c15b4353846e02d218bc391077d08ae11582728197032c02a80050006001c18b81c706a50c5e18b835380661dba18bc11f04ce0c5a197c37505ad0c8617982e8859f0014190422b8086010411540cb819a081c05d807b0022015c0028003059e032c14180b4819700f405b80b5050e032c14ac2f30529032e065845506ed0b3e10380bb000a000c00382ce86430984381870105650b3e02a80b5059e09840e3831703261b6c36c82b2862f1bec37b82b286170bd414ac39105d109ce2e3803f0c01096e2698298840f01ec00287aa83db01e430e40cb84e60424103829504aa032c250847909a60a64105830a829b16fc01f85f8819b01cc0078532817701ec03980150022004c02b8059021200f40028003000e003c08581ed04b6080414e84eb02020e041ca839b074202ec05880cd0bda17942f185db08aa09e420f814d042a083c2f485d707fe092c184c445055f128c14c414d8bda178c2ec84030f8d0336084821704220c241d583a9058102ee039803d02160a7408083a107360e541d38381055e0a9408480bb0b4e17b42f285e308aa0d940bc80cd0bc2127c250848308f2141428583a5062e0cc41a985e9082e106419785ea817701cc01e810b053a04041d0839f072a13ac1008055042e0844190821705560a7405d82cf02ce05340dd432182120ddc10382950642095413e863884b7096c145828503a10c2e1e2863b00861822184c3090c69096e0f6810b00e600540088013007a003c275810107520eac1d6825b0162073c18582c10bb90c2e13482b300e6074417cc14b03fd096e039803d021604041d0839b072a0eb41d3838103da01ec008801300b20424002800304b60be42d385ed0bca178c22a836502f203342f0849f0942120c23c85050a160e9418b833106a617a420b841f08320fcc2ed85eb04be110217cc0070006001402b801100e601ec0f6825b00aa00f40858101075a1594019839f02120c2c0e1820705f2096425280ca86170acc0028003000e077c3b542f98bde010c2f9425b80e600f4085810107420e6c1ca838103da01ec008801300b204240028003000e0c2c1c182f90bae169c2f485e50bc6095412d438388aa1164324425b86ca032c198825a86ff120428942f9800e000c0028055007a01cc275810b02020eb417c839501750c2e039803d021604041d0839b072a0eb41d3838102120c2c2eb85a70bda17942f18255019611541b2849f094205e424184790bc21414285831706a6105c20f84190bb617ac132832f87de1102185c03d021604041ca83ad09d6015417c80ba8613115430c8611025a18aa17cc10b059e071c13082b2859f00cc39041ed821601cc01e800f03da0a7408083a9012d0a6e207829788f614b213ac0cd04b70e9425085430a1507b6085809482f30d840f6409b88de032a03dc073002a0044009805700b2042401e8005000e027c06f809b00f60a7415282ad09d605e42d285b7042e084410f85bd0b7e173c22c812d01521264233848f00fa035c1af837306f217342e481ed87060be2096c275025905e61568073001e147207cc45903b2131c23c84d30a560a640f6840c80f7026c06f809f0022004c02b8059000a000c003800f0e1203e42d285b7021a01ec14d829701ae0de41be837f0b9217142e887b1023e16e412d817881b304341be803101b10a5e03d829b01be00440078003000a042402c8057013e026c38480f90b4a04342de80d706be0dcc1bc837d06fe17342e485c50ba20a5c22b83ed0712107421b85450a8e11ec23e850309e60c2c1a682ce85f30cbc17c83a50612131628585430a010e2613985c101520a0414384990b7e174c233820308aa123c14c807d09b20cbc1c4847f88fe143c1d2436b85060dac2e0429786ce01ec13980f9001e000c08480590022005406f809b0e1201cc14b824b0b8202a41408287050612642df85d30456119c021848f00fa0cbc1c48403074a1424285848308f215242788445059e0d4444a436b84e60a2414885bf0ba60b4622a812c80f7037c008800f000e000c02c80570026027c04d870901f2169408685b700f609a406b837d06fe0dac2e285d10b72096c168417986ce05e2260c3a905d10dae13481c7023e1c9203dc00f000e000c002810900b2015c0098011013e037c04d870901f216dc2d285bd00f60dac13681270f610dae08680d705660df41bf81c70b8a17442dc825705a30dac0bcc17905a2131428884f489471344229c54b0a9101ee002800708a6117422f84610ba617442e7825707d2082c0ec84c708f2134c14c827904fa02a403d849902ef14d424740fb87d205da07cc00f0022027c04d870900e600f408580f901f60a3c14d83a7073e035c10341d58802100c322412d8496080c14c812d03a9126e2a184c686ef1834021863e864317e4021861c852b)) (q (ReplayFast.packedGroup 6 0x19e088806681ab043406a41018216040207ec10b01f90276087809c8133043c04c438b88c2105207fc10b01fd0e2622e84508707117c220437f85320e941bf84da87030a6426e84da86f303bc026437780be00da1b5c0ef01790da6163831905fd0d9618d834b10f9032e23083bb076e0f1c06582c086a7061c0b6433d88da000219ac1ab02790cc61a782fe865b1a5c020859e862f11a4000430d8a2e149a185c50702650c261a582d190de0b1a167c34d10fd0abe1a882c6854711c4258429b82ea058a14ac00102ca12e42344273863a08aa138c42511260bfa12bc0ef0115094e191822a8493079c0e8422b8572082e00084df0a6a1192103c53506c9080e07780528403130c0b141d983f20744142808483ab116c1f1418988be086c1f8841481b7043406d417986720e5c17983be829f010c098414d8a3e04b6288848881f706fc177805a81d703ac33f8671014e1972075c0eb0d46028c36340f989ae0f92075c0a501421aaa074c22902c5036623d85030619035e2a584ca819f144424b40cd8a6a148a065c461029e0f2205dc29909aa11ec2968410816711f428d4097837e0bbc1f240958a86150203cc23f03a1016612181d080af0bfc02ac00109fa145c2364047848602d2021c4b308ee0ada01fc34b05f9005622e839d077d004e17a82c080230054008801300ae01640028007001e02ec02a8047012a155c04a8109007a00fc2aa80410aba087c1088217040201cc02180790abe081c07d86210c2a191419a83eb01f2094c2fa80970496059c3174097843e1914108862105560a740dd814507ae191c200880880f30c5403c80fb0c3a183c312833507d6033c22c836704560c2c30d404380e60cfc021855f019a1582021c21100f2156a01fc211012a01cc021814d04e6025c01f80790bfa081c3024097812a010c1398211029a087c10b82a5040204242e185bd0b9e11640968485012e172419a83eb01f2094c2dc80cb0672172c0bc80cf0b9a0d9c05980d8812f010c139833f019502560868073043a084c06b80950d5e01e4359833d012d035e10e810d00e612ea04ac10d0311011e02a80110026003c02380950aad026e0c98122808f015400a8011001e0254023855c80f7043406b4047801e001402c80110176015404a810d021200f402382690aaa03a4075804100f60cb41db833906860cfc10181c303b20acc1488283051203ec10586210c8e18bc0ea809b052a190a105c29105120e0c14a822a80f7010407580e90212080c381807a81f7187c03c864080f7070c134810d00e60acc1488289078a01ec066863f0c3a03ec31d407b84d204340e182b305220a0c14483c507060764179807b041608ac31086450c8e18bc3208643066a075404d422b80f2187c0bc8622841709a40868379017a035a101c03f0ab107b61d284c5061903ee20087c6813711541b0841f074a1114229850880f704341054047801e001c002805900ae004400a80bb00aa02540398109007a011c07480eb008208ac03d832d076e0ce41a1833f01f6076404d81c3021a07b431086450c82080c22c83eb025a03e43178249059d07b603c86250c3e11640bc82950c4507660398637013607b207dc07304ad01ee0e18073053603ec17983c5019a026c086807b0c42191422c812d0c5e098c14182b308ba191c200870a80f701e431281d900f6117431483ff0e1501ee08682b305220a0c314861707fe01ec311820b86e60c5a0ecc20b08b2092413882990c4e134c1f48479098e076207dc1c3021a026c30e820305460f1431d8459025a18b413182b308be03ec31e42a385220a0c31f82d10c590a6e0398613019a095e30a80790136183a115c03f00e6042401e822b0bee095c196833906860cfc30286090c06116410583eb02f2033c3038367061617fa12bc2f3007e03ac074807302120f143048459041603343028079029a0a8c14d845f0c1603ee12b80fa8537043414d83be85470dcc1bc860702f2180a14dc331041611641c8839d0c0e18341ff807b0bf609d40e385ef04a60a6414d84d480f7082c22c82a2808f003c003800500b2015c00880150176015404a8073021216f4184819903860dac03d85bf0ee2015408680bb0022015c0848005000e1164105812d055e17040238263090e0acc235845f0922174403e825707d20cc407c42af84161164086812d0b82098c159845d08be174c2e8827d0802095c157838a861316f40398109007a08ac065832d06720d0c19f85cb0b9e172422c820b07d605e406785cd06ce0c2c2e240d981b21712151c24b083e0c2213ac10d04c60a0415940cb85e60b0204ac10d0129026e144807b826a07fa02ac0bb00f60054008801300ae042400280030196080402a809b0bba1a2c32f8219044203a435682750d69026e1008217043a087c30885c30b5e0a8c31940558196080405d807b00e60044009805702120014001800f00aa0da42db85a701d201042ef8377013609542eb820f06a50dde22d85e686d30ab40c4c073094d01560658201017601ec0088057000a000c00382170422087410f83690ede015401e818905560a740dd81450f610da6084814d06d200fc13d85a50b7a09d42e743698b7616ac2fb8609054703a413ac25508b2026a021c043008216ea065c0bb00f601cc00a80110026016408480050006) (q (ReplayFast.packedGroup 6 0x19aa036c0b90a2e01a428d820d066e028c08581110b220a641f383e90a6202cc04b869c80d30a6428480b90216043404a81090a2e01b405180fb01d6075c20c80690d3201ac386406982160fcc34980690e19075e08580b90a12042403680a30a2e0fbc34c806b041101b605c81090a2e14241f3810b021a03ec07581d707de0fc4333866300da082638683510e0d075e085810d0c9e09fc1c384c708320d8c10483d6821314241f380b90216043405280a701f603ac20f838504f2075c32d82510212082629f845307c9075e085810f021a16941f783f10ca61934036870c812b0a6428480b9075e0444085810d054215cc288845f08b60e2407582790412162c0df809703ae148428c809504b6094412582270cf9082622d80b90a220f9c088810b020602841278597037e025c290851907020254104869507e211141b683e284b70f9c081810d02120e0433e8209044f0fc433241d78216043405c850901f603ac32a82770a220f9c081822708360fbc1f886770cca0824036825b0936075a22fc10b021a19e405086a483ab02e40ea86c2888b02e4085810d09650a6614c873a86ff0c6c1a6805685330ab41dc838b07820dfc14c4169830605a2000c873091600021bfc3b9077a0f2424b83c685330ab415482b105421c920eac10b021a144a096c111021a166c014866081f70ebc150838881cf06fc0ea40e5866e117a05cc10b021a02e438e40cf82ae048a063c445057103161c684c4811f039417781bf06fe0a6406280c7025a033c07d80df011d03960df80e701ca038c14c812d019e145228dc10b021a1a7c051866c898f042c08684c68a2f042c086810f0b5a028c2e0451581f6030404745138cf60284353436d81420db435445118216043408785cd014216d220dc10b021a107c20d84b28833042c0868419098f131c35044638636118a208c3710821143e11781ce8a1b08b40e7450b836605ba137c26f0382065a0f4c331069e07a2284c43b0859141e1d083888a0b078c1fe4503835e06841594501839e083c0e844d38502049c269812489fb0bf4449842289eb0c6c18e871a89e70444085804c81db0e3413f80ec89e30b6402644eb842e083c09d44dd8326049a06dc0ef06d602d41b980da899b0b84115432b83860f22193c32b07520c9a176c2ed06ce0e9210ec13d027607340e882830386085c0f082b2831706440c582b283fb07f409e4147828e1204092821d084f04ec144820f019503fe14983a101fd06060c08426894b055c0c18122884f05ac0b684cd09490e761c9842707110d1e1ce8346894b060425284dd09d6049a233c34b08cd13ae12f81c30565137e1be80da82a7054c09244dd8302129410b812687370e6c07f44db836e04f226cc1490245135e1a582fe86d30d2c1b444d582de09840b544d3842213460e38261056512ee38786cf00eb04440878074895b042c08784ac865b042c086823f016901d60a3801e808b06ac02540178222168c0858595008a16740208075065a023403982ad054207fc09a84bb002e006c1d584e5056e1c12020c1110216043c31b85830082172a267c3d107a609ac1bd83828787020415c83c309c90d1e146838884430d1c110809c899b05ac141816c89970f7414883d8891b0b541e940cb81961232119c0cb046505e6065817887d7032c1f54275819609d21dfc0cb077d0ace06582b2899305fc0b54139819605ac09c813d02fe084415944b389661aa2263c0a30cdd131613f83e4898708a40b2414f864607bc0a744bb8d1a1adc020859889671b14050867c895b07ec04244a9869a0bf2029c0dd0332014a253c2e1113112960c0812288bb221c161421d828e048a065c21d0332117416c80cb0e66220c39444a3830e0b5a22ec45d07b112860f381d3039911d623a84fa893f09140b7449d847e05ba24cc2a30261125e0ab82c0843b11741ed401d803a087404e420b84160ad224ac2bb0795124e18f8440892311cc0b1445182e21142247c1e3039d02ae19e83bb0155123613381c1056512260ef843688fb0c8c23e4487861a12ba14bc29707d1121618f81ef0101120e18d82b68903052409c447f863e11f60f7844088f7078c0e644798ea200143d84477842a0e2a23ac4b902c511be0cc813288db00343da446b81a202d2234c0050679119e163831905f9119622184088297052c09c4463860e0bea219c34d0865118602a82fa88bf08341bf445783de04ca22ac2d901ba014a207c19b0265101e43081608493088c12444058336058213ec407080a115413e840f07c9114609f8122888f0adc222c87905f51106046800500fe222c19e443d800a0eaa21cc0ef009510de11881ce846708cc11e82b2886b00142384433858e0c641ff43a3869a0e8c1ff441d836e04e220ac19902c1104621e842c881f11fc2a6440d83c6100e12181ce840f081c1ca4401888610121ffc34d05fd0fb617082b887d7085c2b243e988b210421f2c455088d042622b843480b7042402d43e188b60f82047c107011d0f8e22b843887af115c21943c58a2212a21d5c4cf07550f0e2678494875b14bc1d643bb8a2e12721dbc51709190eb628a83c2874b14341d2429989b20a62000c46300010eae23a8000872b119400040ed820a03b202ec10900b903ee08480fa812f116c04b4013867e004a197c2f5065d) (ReplayFast.packedGroup 6 0x43c01385a9005615fa01ac0ad00d100be057871d006a1b740af80a9005d00a6088810d007600a436e40af802e042c086804681530304380402f811e0cf41dd80a8805300bc0144027821a043c01385b0815b088c14a40278222043c2f880270b0102a606f80a908b602aa017c111021604340178651004e164a017c11102160434017802b0b09005e00b82410e5e0cb411586dd02be1c7439f83af0222042c1d9873506b20d4403480af07560c5c277815b058e0b1405682d9005e01440b3812c8457005c115872e852b044408583ab052a13bc0cc82c705b2014200bc15d002d00a6088810b021a1a3c32580290b1d090611182408157037c055424180d20ebc1d9835484570444086818700750676006805682bf0024380408f811e1c4a057c08f0e3a1b940578712808b023c088810b008a0ab415081ff026709040e84043808604ca097c2a3025d023e1dc83af0216023a0a4c00b02ea1242047c10f02bd01d62078249111101ae0a0812e80831c741a6873480230044240808e802f0ebc085810d07660aa41aa80b68023023c25682b10226004425d86e10e2e1bc438a871905c2001427a822a80230ac404784ad07720ebc19483bd05d201d408680170292004436a86cb0dae1b3417080410cea01ac06340118292067438386df05c200420cec149011a11a443a804108821bbc37581e708c611ec3764149863a0c8c3a240178da61ba43a187050e82023418f80408023005c008822a826f052409b408f87720ebc085810f011e057e1928086811f057c3958727011e05c4388872d064606741118163096e218c24b82b8833b0a840ce415f8e62023c0b881110216012c026819905b20d5c03482230e5e057c15a84b686af0ebc1d983570216043422f80b4811f0ebc1de82e90542023c1ee42a9875e0aa41d982a10935080611182008937091c1ac806888bf0ebc1d9835704860d52158c45f05620aa40cb80358222043401a445f8592117c36887350222043c01082bb0e62129c44c86e5092f0b64279445f8e46001c0b882c90e6a1cbc1d5847109de12f422f4495863a015a246c3bd0766128a074c47301d11206088810b036e012a22fc2c502c6116e1a4822300d111660ed81cc88a70d0c23b43fd823e0ff220dc2f106f70b5c1bd83d0838b0a240e241c98392065a1b7c289050205ba104c1e3083504d61078209026a223a0fec43b0a1210ac1c9836f06ad06d60da81fc836307340e7821104e9068e0d881a2885310a4222c445069a0d3c428444590ae0d4442544298fee1fc41a587ee884f078c090419d83a206740e7426d9036207418387b4809f012c136804e883f08d41208388833f05ec0cf816a8837134c0e744198e3e0f2a1fcc20f042a0fe220ac05f0045101618f805687eb0d2405e41a383460aca1f8c43b08510fbe0a4809a87d3055c09243e588760f521f1c34d06360a3a1e6c43b07a10e9e43c82b6856b218c42f82b506c604ba1cec1d310e504ee0a4813a84f3015413c438d82ae026a1c3c43b079d0e161a682c6870310f427f437783c613721b6c19909850d8e09f849486bb10ec1fe435b8692142219bc18709190c4e06f808181020cf2057c0df015e0cf2040c88b01010c462408149024a109c09142fd83de04c20a3c2d3028d0b5616a803485ef05c420a4071817e01c2126c47104990bb602f8034815f0eec0574299860e0bf214bc2e105a10a3e170886684ff0b241bb4279863a0ffa13bc25d0eed09b61cf80fc84bb002c00487b081ab0354131826d02d9096e00487b684b31e1c00487c884ab0a241ed4251801a1f0a127c7c5001a201a126c4bd0809092e4468484844f017c019420d863a081a104c24102d903961a680e483af026400f41c5838a0aca0eac007001a1d220d3c31d0571065618d82b8813314cc04c8345004501ee019803706fa01ea0a3c2d5077d042608681110065019e134826702120a9c134826700ce00ca09ac2890195042601c82f7006504061478100820706540c682b281f709040e740f9869a21c2075c23f039d039e18983b10621039602a82fc81b3041c072405b837e016a064c2930a0d030e03a814681770cec23b40b9850e0e7200ec3450039029e116850280b70bbc02d814d01cd02961ae83a706b5028e130829f046a065a04ac1a70279023e0e081ba80db070c1448135037501a605c81110216040c086810f05320f9c284806900da075422c809501461a6c31885a101f60cdc075838d011e096412a80c90186097435c86bb0d8a0fd41e686bf0d7a0364176408f80da028c08180b902161a6c08885a1012a043c318806903aa1164106810d0532142407d80eb04fe0cdc04786c0814702e4036810300d2075404a824f0a220834088810b0142165c08682990a1203ec075827908be11640df82ef01f10256034806d03aa116414c850907ce02e4088810b0206043408786690b1616d432a8337041a03ec075838d012a0934128824b0cc219f433283cd07ea19cc33b829705d90256085810d00da195405c82990cd209dc03481d5021e16d410683370222162c1f3809508b2040c05d4095837e117a036c0b900da0294085810f021a029c2d280690cb2083419b81110b0a0a641f383e90a6202cc04b865680db01a414c83e70172044408685170a360cdc106806d0b0e0fa429880b3012e)))) (q (q (ReplayFast.packedGroup 6 0xf1a017c39508e202bc03a883f005e0aec266831510be0b8404f81bf07960ad409f8199033604c41ed87d903ce03fc04542b7855a0adc160834d0266039418083c1002a1e92160c7a30636118418080150f4206f43c542b7855a02bc15b42b9869a0a5a15bc47100ea0eac27782b705c20e1215bc3ab09fe0acc41d883d037a1eea159c0150602041441e42ad855a210a158c3c110990ab642080e506020054143412d879604b41e342a9861a08ca151c31d078501d625884bd00e9008602f8020844b07bc191822485430f0442941bf864606fa14ac3c10f350a4e21d81e4822f093408b812e852300343df428787822112142c00b0f010a0e005877a82d706cc0b5427b83ea073210dc00d07550686037816e813b02740d081ce83570e2c23b821b039904d609a83d080ab015414c41a5863e135a03bc1ab066a13541b78076829706940a54277845a0e0a138c2d9057608ca137c0070e9d051e02a803e82670c6c02b408d8fde02343f880a50fee0d2c3fa87ed06ca0c6c16c83dd07b215dc1cc8146811b04cc3f4826f002a10ec070828107f20f341e7808d01420cbc1e541338fd204cc0e681d104720914137c3c10fe5091600a81dd07e60f341e480a10e3d08f6164823c84830f6c1a383dc847b05c41e9423b8796114c1e441f183d2073a0d0c1a102dd027604e823503e108ce1e383d908161002010c341067e0082115c2f9008103d60a383d8809b03d402641af835e2062112c885026102e618c803e812f02e404b40298052022a10fc3150115087618e828e84170d3c114833104e213ec22184b906da0f7a104c1d104be07320e3c1ef05fa121c20441bf83de0c4a0a2c1bf0081050e0a18145008104b60e3812c840b08d402041fd86360fb20d7c8210696206a0d0c1a1035e01bc088816c83e708b402041f1845a072e2648040837b0c6c1838460832f0b841b24135850604d20c6c2170221062e10c806e82ff084410b81cc809f0a7c027412f833604ba0b3c437039a07cc020413d83a210b40e7826b041e010204bc0c9016a02f41b9809682570c6c223404f8396013a08fc7db0926211a085c0070e9903ee1a6829881db0a1402540e183fa005206bc21103150236108808c80ff0dc40b3401b90c60adc42f817700fe006c09840c5801a09da059c0ed018902b61cb839907b100c602682e70061020e0858083104a0c744144083863e0c8c411407386020052028c00d0f8d00c61728044802b10ec1ae83f704360f3401883cf002a0ff4047809b07960bd416b837108220a1c1f8403184ce05fc020823b085608740b7401588760fdc2098031079a0d7410d843b079e099c02881c90e3e005409e40518142063405684cb0722038200ac00f0876099c1f38417032e1c7c14f81bd03820f2c00f83db07ba0bcc2258321002a00f4025804f06be047c041807307ae14fc2a380d701660f842b885690ada0814095827b03e100c61ae83cd04ce10ec1fb821b079e03ec104821d093e0144105803101420b5c1218410823f15f402e855280a3099c028811f00610876148806e8417023c04d84df050e0a4c05a4031853e0a1c1498197006202d2104c43b08560fc411e837101420b5a07dc43b06ba0f341e782d305ea03ec2158245083103ee1e782f505a603ec02883ca81f70a4424f841881c30fc4284844f01c102be09980af01f507b611f849d02b605b20f4c1dd03c201020e2c46d0ff5005e02f804e800b001400b413d87960f2417a83430581041e3f087df060e1e9a07ec2eb06ce03f2080c1fb0201040e19c8102820307340e88095027a13ac0884049873e0124080410586360bea03ec107020a0c741ca817700f906fe0a881228347068c3a480030edd068e00480050e8d062e0ff8143008106063af80050f8505e60f9845880d30ed4260406181de0184020806908d501860d48061009505ce1da83b105ad059e1c882f1008905961a1838a80030024000415f81be0c740f4415b839e140403740eb80b202bc075414d847210bc14681d0828f0a441c44139879e09bc1e9408d8502023209ac2650081025e1c9835480bb025c0a6805c8023004423d412d843e010207ec33303d9020e04183a101f90176177805c8223097c141804081b307ec06c410f884a0594221819907bd03b62a683c501d90436077808482171f443ea831b0fa5042618e87e282070cec1e340e3909a0d343f9405d837e0172055c009018202aa043c0ef010d038612f80408023004410440d980220872065c011038902ee00881a2815f004409a40ad8022051a054c0110621029e008818081430044081409d8022029a047c0110315023600884d080ef004409c406f8022032a034c0110465014e0088178802b004400a405180220faa022c011077d010600882b2807712140298456806b016412181e708ca10ba017c2e1041500ae07782570053021c109809c804f0d2c1624017811a11a41db806e8023005c1de83b305ae04242468010802f02bc01a83490222043400b802f0dca0114008803b0dba057c047871d0052038407187350e5e1b240858295075611c41118225014213bc25e81d1004e0b14163807705960b3416c805107ca06640b08173005603642c480bb0b1900d6088810d002e00bc3728045002200ec36e815f0e6a1cbc057803500821cda013c111021a) (ReplayFast.packedGroup 6 0x20c400287b7105e026c0ab80510ead00163db882d1062065427f81a507550006008814d000a0004420877f0f8221340de884e800300043df87c9069602d424a87a7020e033c0b880e90f56036c0348788820f1f241a580bf80520b4205ec2c9004d02d60a581a28003044c0008845036a1cf439c817310b500061838221016a0fa406781d3017a04bc0a388490f0e1e7c1d5800108c213fc3fb831d01b6041a05ec25908ce023c16c84ca816b068c10688490f0e06f442e4005843a212c00287c28057076c0a9400590860e3411088570302026c26e815103a6077c020800501661fc2002c23703fa1d7c07980bd016a02fc069800506aa1f7c1d4838f0055087642588570f8608740a5c221029508763c0821d0fe210a4134421d8ebe210c10e87df01b607f6034879881b708840fe80db046e03aa110c1db02aa049210ec47d10a90836183814680530b64014410f845212e42748537021d00a61ec825d01920e641d4802884030d2c02841fd83be143a0bdc17b02a2109a0bfc3010a09048604e818302fe076c09041f383f208e40e841d7846e07420dac78300121f120d2c25b0ef5063e43b818f0951066e02580ef03ad06561a58298820f041c01f87e4803b08841e3801d079105ce1d683ab09fe00fc1848303060a0b7c16d83a4817302e4013406d82e601b20a5c1570295059611a81f2829b064c26784dc81ff03fc0d2414b879605941e44145896211ba080c199080d03ae047814481b3053440540958296003203ec3930aed00d63c780351001014621e84ff053100d64028035001a014201ac803101200d418d81fd09c221d41ff80eb011901463fd87fd00d2200a01ac80500a22022006c00d100a00343c7800d1012003401a807d011a0f8c401407d80a2090c080805903ce1f340ca880280a3202c0cb8802806b2004006c0d9001a1e6412880350fbe07ec0da809503d20a8201ac85504a6212a006c0d9001a1e740df831b02021e34139820d04e20e52006c0d900fa00d404f800d00a2065c174400d85c2003418e83690f9100d603e80d90202042404f82e100a207f443f84e106920d34186803501190656170821d03360a8a03ec0d900fa065410087e303f606d404a83c103d22162100c20103f606d404a81e9025a065c15842018fca065c3ee419587560c7426682af109d01f6080810900fa1f7415c808d051e090c1ad820080fb01f4266884e80fb0e54066886300fa105c2308405032a120c199836105c60b7415d82ad04f9094e170825281b30a4442182931092211c143884101b20d2c20287da85d304b406c87e48527040442088430fb6211c1d5831f09fe0ffc046824300b2079c149420b91020c6c16c820a85cb21fc02842af89ca14a41574271819a09c2157c31b032a09c424141ed85c20c220dbc2e1055d059e0058772829b002c3c3410f86a2043a0a5c1b70202107426d87af029605340b3843f04ce0f42087c1ed021d0b5e191825308aa020216ac05f03ad0b4e02f801e836f06dc12084da859b023c1e94293863e02040cd840484d709ac14942c3853a0b0a165c2a703c90b0e15581f503d1037606e84f083d307a40e642c1869a0872126c24d03a106f600481bc839702ec0e542bf869e04ca159c37b07a50ab620583c685070dc41b982ec84d308a4436425d81ea0f72127c77f0016200a126c1cd0412079414e824680a30144404424b8ff6002c3bc424588921d520eac1d508f108ae115880a837f06fc3c7423b8eaa000c3bc40c584ba03143b742318f9a00343d3422b800e00343a5412f849a11440974201855a1f32096c12d101507b616c82ae829b0844115413d829a04f2027c1c3009d071e14187fc82cf1ebc0b3418d83860632009c113002504b61e0885a80f301e40f682890939037e1e0881c81670eac1a8822908e214f416884bd05b2043a03ac0df00e901ce1648200805f0c7c0e380b30495008618f83ff086613e416c817710be00ea009c01301d601cc006800b005e004c0ea876f00be0f04010824e80e7004c2018059048611c40f384b1026204fc122823a80db0dd41874021802a008418780d305a9011e121840301de036c134804680c30164201820f03f20182009c07300da0f0442980e1002a10ec1e6823904620f3c009812c80e701b415080e1002a10ec1e6823904620f3c0968375057e0c3a036c06d056601ca084c31b02110ad60d480408567003404687c10f7e1f1c11ec31b01f30b3c1ff83a305b213ec16484b901c501ce046806d00e60d3423882d101f212f416c82c901c70f7417b83d280e721043e083ab09fe213c0998105037a01cc071406d80da003405787b680db023411e82b300da02bc046834d026620ca036c08d015e0394180830700d90ace046823d015e20f441b81bd075620ec27f82b2847b08f4057834d0f7204cc3de423d815e1eea0cdc0dd07e901b600a883880d30b840cd82b5096e139c0b0823d058500be017808d0486016420180eb048a01b40344245848a10ec146842a80db01b411d42b7851a0f6a125c24b05f90ab61e087e080eb0c8c0f783c2805f01d401781bf801a1e2207fc42105f901d60178251005e03fc03a41ab8236046425f40ff801a027c170834d10fe1f1a04fc00d0f8101d6148802f856e1e6415682b7005e212a034c3db07ba112c03483210356)) (q (ReplayFast.packedGroup 6 0x8e03c8007003e1e4c03c8007105a007c042800700f220ac4178835032e20ca00fc0230556007c02f81590335008e00f805f009603cc01181cf0a0201040688267044d008e00f805f0096090c06483da803f01e402d8089003e0aac28081bb048601340408023016e03bc02480f48047022402d8079055606ec026850101a602c4018809305a606340d8401f811201e402d801f0376010411780d102b6089a00fc19900f2016c0e180650382007c01180370066026415d834505920bd41be832b008a0f440788053015a022c0f3847703120f340e78223008601fc3c88823094e209a03fc007105d010e03f80071056010c18d8795094e20f203fc791103201fc22e82e1102d01fe4088813032e2052029c2c90576066403c805b06f20b64029807f04ae0dac0f38223012e203c22e8818812f0c2c048c0071055022614481d6810f01041fc81e8810b0004009803480e705e4039819f02c9020e09281270322050a03bc301002a09b2039c1ad02d101a60f98069011d018e14e807280430084031407383ea0244044839b0109018e0b6816f030a02ea006c07700190176073832704da020c2ba405b8186025202bc08f019d011e1d384d6807b004c3fe403b80021ff2017c0011002004c4244021845a08d40e5401d8182158a00cc18706a60cdc13b83d080170c6c082812b018e09c427c4007800e000401a800b00321e5a005c001006a00643cc801d000200d4009800b0f3d007600081be803306ac08b40078032001c009884910862104423801d0fb6057401782870586006c01081f9048202840d483d1008209940f8402f800e004c42488431082211c00e87db06960574000877d02ea0a1c00d802103f209040d4813900e607c2010c20903a2022c12b80f7048d00761a580ff02321012005c309075611c416c84ef097a02f4071400780160084003884f0636004c428815d003a017c040820b0fde00bc077803b08720dac05b81f5035209d2017c05f001e00f4193854f00ba15e200ec007109e004c42880210eba0504016820b0fba1fbc00e801b820602b4192400b8042001c427831b00ad001e010800b000e004c0ae8001003600bc02f803b03f207d40968241014206a4113804104c607c2017c01302ba00043c38175005e00ec104806303920aca00dc00f002600f41a5801b00be02042a8805d0af500ee02d81d080370d2c00080c50266006a012c0010119006e0008013069603143c2817501d21fd407787c7005e087c0ce400780160084009815d0002001c42e831b025a006c0ce87c880370b0c1a4842906d6011c117823701d6032c12040078002004c003834b02660d2c00d8315003a02cc3fa401d803a021a00dc19d0f8d001e003822b0ec20d2c18d836504160bfc16c826f09f6080c25c819902360582005c021064e0424009801b001602042bb834b10ba1f940f78025007502060528283009a0d52005c1090026002c01d87e5069606743d3403b84e60e5424a82d902ee217c1a5803b10b9002e009800101b2002c0b381210f09006e00980810036004c3f287e306ca0b641a581090aee029404b83d88037125400d834b03de2172040c0130002001c085822b0ec2046407f405780021dfc127820706c602aa028c31d04e6037404040258026046c08c840702620664258886b09c613b416c81a7058e0d2c3f2401b863a0e5424a801b06961d8a010c02100260144012805700be0574083805b03ea03ac0508263044d016e104810c804b017c42a8025007a0c9c3ef83230a9e016c2bc4051802621543af8141005a1f7c028805785420b0c0e781d103c207e415a824080a32154009875f028200b43ef815d05420b0c02381f9048202840d48134808f082400e80be805b0c8c17e814f044a12bc15d82d905510086009878102ea008401681d1005f079c0808240805b1e0414280b50ebe004c0ba815d0002088c14d82a1058600b409f83cb057a0acc13080a3039203aa016c4b7096a217c255813109420472010c855050a01443ef4019805a0004402880110120c6c40180191016008403080f901190086000880b100a202401e87cd008e1d4401087e9005e090c280813f05a9011e000847f0f610066000880306360d9416c80190f9a036c02f83790416023200cc34b000203fc20281eb027e0aec00c84150ea100b60008777100a2004404831b100604a409780470002088c121808d069a0e8c17f802d00ad011e3bb88050f62011c0de80e1100d04be0008803100a2004404831b10160d2c02b8001018904a600088030eee202418d81290f9a0484405812f03a2073c10781ff03720ada097c0010446090c046834d04f20e8c17f802d805a11d2090c00106960314202410d820e02fc04880ea820f06e407640eb848e01040d4843881b70d2c0ea8056817f07640868246816b0504055c14904921262018c04500c600c2028c1ef08e2051416b404d80be0b9c026400180021224028822101d501a60ed827a80a308e4226825503a100160f980ea800300140f1800102f6060c213850d039e05541024005800212940008183000a029c03480ab0852068c18b84e900a20b1416483d2815700040c18005014e1fc421481a30f021e6442587c3015602fc3ef406982420002028c75d0f8201444264005847e05b2000c001106a0044416882f0696) (q (ReplayFast.packedGroup 6 0x9b400687eb000a20840ca80b909ee0b24067848b00720914038400d8002002c1bb826d0f6a20640c9881b095213fc067843d0ea9002e006800b000220643bc8223001e13ec27b802b09d2122c00881af058e0b642658056801700043bc800b0446123c40e800f09ee122c00887b510421d5440c820110350046000800500ee073c3f5839d0f69003e0008223091e207440c881b0f6a065407d801e801b000440c881b002220740068821035e003c27d81950f69003e001881b097213a429b8163004e108c0b882c908620f52006c00110321de440d800500ee1fac00687b4801700043da88190ef2206c005800500ee1fac006c34d031d002e00087b50eaa206440d8821035e002c29d842308620e040008195007e05fc40e400b8f6a10d43aa4009800e02543fd4007800e000e00c801707ce00340048001002600d400180af00f2003c214801b0f3e1e5c37386e30f3a0c6c1b28047033a0e8c16f80fd0015006e00680af00f210a400780190006006c15c8133109d006e00680090002004c01a809f001a0024057807908520064000800305c20b9200cc84b00261e640068009015e215c00080350006006400781b709de086c3e1401980f2003200bc017001a00240578001002600d4001829505420f04096819710b1005e00680090002004c158803480270074006400f801a0094004400d801a008c01d880e801b20bc00b8113012a0054021800d0eae004c41a882d061211c425882d900d606641ee400d801e20bc0898095002a005c0218013106a20b400181ed001a1e4a00bc0030226025400a80170eae0504419802d0fae044c41780171066025400a8013106a20b40148364802b044c40d80190fd62064001801b103d000e00180070041000e0018095102d000e019877d0002205c010805b00621d6c00a8003008900ce00083ef102d00be2398036804320ac4208009000220040178843050e01e43f6834f0066000401a8847005e0a1c1a582910042101416187da80370c6c002882106960d9416c825d003601f41ec403183f604ea011c0a90129007628581b307ba0f6c173841e801b000400e803d006221043ae800d002e008c15f80790fdd00c600e803d009202bc025803100f20092018c00106fe00c43b1404b86360d2c1b282d9008e0bfc15d84f9019a08ca024c01d007a0004400802f06960f040198844807b001c000803d000e20b4003882b0636001c00087fd106a0d2c0ce87b6803b012400b884f009602bc00087850f8e217403c834b011a0354052801c8097001c4194049800e00043ac8765015e1da41a58753078200cc3b34045862e079c25c8036808700040e34041811e050c0914037826e0bdc26c4031802e0362006c80300262142004c00900e60034004c009002201e4018881a8013206c00480df006e00d43f3850b02d6088c40c834d030e1dd443687ac806f00dc2528754806f003c0048819014e08ec3f5826d01c900263da8037103a002400281af00a900de3bc80df014e1fea019c09d053a0aac152850103ba07a40438223042a10c41fd830109f900c600c87ea80470004127401f8fd600144104019902e206400f80190f21007e40c8817003e208401180af101d008e40c8817047a207a00fc01f101e043c27d83310636207a00fc7fb069a05ac0108187049612543e782c301bd00660e282b8802b1d6c3df811f108500162018059041e0014135801907a2099c0f2838700da005200cc0590486100c107800504d610ac146809503fe005c2018059041e028403083cd00ce0792002c00501520064206800100b90066244840300b2083c0f98069008200640e1812280330b3420d83dc800b12242018059041e001404d840d0912000402c80d70f5e017200bc38d00b6007c018804b0032005c019805f004607fa019c007006607fc140828902de20aa019c085011a00cc3ef878d0fca1f7411881ec806700cc3cc884b05c201d442a4033810a10a4052831d064e15da00bc019009600c4003801f011a07441118033006e005c04288350f2620bc0af87d6802f074410481cd0086013c14f82d3002e062c0244037803e00640198091006100ce0e88209046a00ca00cc031003e011401b81dd041e021412680850031011615282ab053a00c400f808d039a073c1088045006a02140528247030e11142b78567022a15aa025c01f0096018c0fa80370399012e02581d1039e07e402681a102d901360188007009a1ff400f8031000e0144416404d80fe00c2025c031000e007c025882f003e012c0188007009a1ff400f803100a3001c4158013014a02341a688330636006c2bb404d803e012c01880071059012e11a822d00670104032817d00f500c602d8819003e0234018805b0f2200cc1a68817038a0a5a018c0310086007c15582a7053e0284024c05f00f5010e02181cd008b0114109821105a50116140827500820984113404380be097c01b811101da010201bc219042e0b4a018c0310067016c40d403180b6205c02d80330f9e007c046803103a2079c160879100be07140284033803e0234018805b102e07440fc81cf041e016c40f82cf05b20b843c8886b00de0c6c13f83a280470a24145804a803f008c00f803180b6206200fc01f00b6008c3c8881705c2206c0e281ed05a220841a484030486140409e85090595) (ReplayFast.packedGroup 1 0x70046005400180090002016c26c8193000a07dc0d1802e800b05e404181df0081000600480011036002c0c984dd1032074c1bb881d0f6a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14239 : (runProg 6 (evenMask 217) (s14239,get4 s14239 0) p14239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h73 h74 h89 h98 h116 h118 h119 h121 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u120 := (R u119 (R u118 (R u116 Z2867 116) 118) 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R (R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117) u121 121)
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have good : Claims4 f s14239 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R Z7522 u34 34) u98 98) u99 99),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,Z1413,Z3006,Z4971⟩,⟨(R (R Z538 u3 3) u9 9),(R u96 Z1599 96),Z3339,Z5193⟩,⟨Z775,Z2136,Z3708,(R (R (R Z6194 u34 34) u74 74) u98 98)⟩,⟨Z1127,Z2401,Z4742,(R (R (R Z6994 u34 34) u98 98) u105 105)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z7596 u34 34) u98 98),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1458 96),(R (R Z3126 u53 53) u57 57),Z4996⟩,⟨Z621,(R u96 Z1646 96),Z3452,Z5266⟩,⟨(R (R Z931 u81 81) u114 114),Z2208,Z3832,Z6356⟩,⟨Z1177,(R u112 Z2437 112),Z4854,(R Z7149 u101 101)⟩⟩,⟨⟨⟨Z309,(R (R (R (R Z7733 u34 34) u98 98) u99 99) u101 101),Z309,Z309⟩,(R u89 Z1510 89),Z3207,Z5036⟩,⟨Z676,(R (R Z1866 u98 98) u99 99),Z3530,(R Z5743 u120 120)⟩,⟨Z992,(R u112 Z2281 112),Z3874,(R (R Z6574 u99 99) u105 105)⟩,⟨(R u96 Z1229 96),(R u50 (R u49 Z2531 49) 50),Z4926,(R (R (R (R Z7249 u34 34) u74 74) u98 98) u101 101)⟩⟩,⟨⟨Z382,(R u96 Z1547 96),(R u112 (R u96 Z3309 96) 112),Z5097⟩,⟨Z736,Z1990,Z3647,Z6106⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u48 Z2349 48),(R u97 Z4100 97),(R (R (R Z6846 u34 34) u98 98) u123 123)⟩,⟨(R u89 Z1340 89),(R (R (R Z2862 u52 52) u54 54) u55 55),Z4945,(R (R Z7359 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z7529 u34 34) u98 98) u123 123),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u32 Z1425 32),(R (R Z3025 u51 51) u57 57),Z4976⟩,⟨(R (R Z562 u67 67) u73 73),(R u96 Z1603 96),Z3397,Z5197⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z2158 u34 34),Z3758,(R (R Z6204 u74 74) u101 101)⟩,⟨Z1133,(R u48 Z2407 48),Z4762,(R (R (R Z7043 u34 34) u74 74) u98 98)⟩⟩,⟨⟨⟨Z262,(R (R Z7616 u105 105) u123 123),Z262,Z262⟩,Z1486,(R (R Z3152 u117 117) u121 121),Z5001⟩,⟨(R (R Z639 u5 5) u9 9),(R u96 Z1650 96),Z3465,Z5305⟩,⟨Z936,(R (R Z2240 u99 99) u123 123),Z3857,(R (R Z6412 u34 34) u98 98)⟩,⟨(R u119 Z1184 119),(R u112 Z2473 112),Z4906,(R Z7188 u74 74)⟩⟩,⟨⟨⟨Z346,(R (R (R Z7740 u34 34) u98 98) u99 99),Z346,Z346⟩,Z1519,(R Z3236 u55 55),Z5055⟩,⟨Z681,Z1924,Z3566,(R (R Z5915 u34 34) u98 98)⟩,⟨(R u116 Z1019 116),Z2295,Z3880,(R (R (R Z6754 u34 34) u74 74) u98 98)⟩,⟨(R u96 Z1241 96),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),Z4930,(R (R (R Z7256 u34 34) u74 74) u98 98)⟩⟩,⟨⟨Z471,(R u96 Z1557 96),Z3321,Z5143⟩,⟨Z741,(R (R Z2025 u99 99) u101 101),Z3665,(R Z6134 u99 99)⟩,⟨(R (R Z1090 u81 81) u117 117),(R u48 Z2361 48),(R (R u97 Z4300 97) u120 120),(R Z6883 u123 123)⟩,⟨Z1368,Z2959,Z4949,(R (R Z7401 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z152,(R Z7569 u99 99),Z152,Z152⟩,(R u96 Z1444 96),(R Z3078 u52 52),Z4981⟩,⟨Z599,(R u96 Z1607 96),Z3425,Z5225⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z2186 u74 74) u98 98) u105 105),Z3763,Z6242⟩,⟨(R u118 Z1139 118),(R u112 Z2429 112),Z4773,(R (R Z7097 u34 34) u98 98)⟩⟩,⟨⟨⟨Z293,(R (R Z7649 u34 34) u98 98),Z293,Z293⟩,(R u89 Z1499 89),Z3158,Z5007⟩,⟨Z647,(R u96 Z1655 96),Z3505,Z5375⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u48 Z2248 48),Z3862,(R (R (R Z6534 u34 34) u98 98) u99 99)⟩,⟨(R u119 Z1189 119),(R u112 Z2477 112),Z4912,(R (R (R Z7205 u34 34) u74 74) u98 98)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R (R Z7747 u34 34) u98 98) u101 101),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u32 Z1523 32),(R Z3260 u123 123),Z5064⟩,⟨Z705,(R (R Z1950 u34 34) u54 54),Z3614,(R (R Z5990 u34 34) u98 98)⟩,⟨(R u116 Z1028 116),Z2315,(R u97 Z4032 97),(R (R Z6796 u34 34) u98 98)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),Z4935,(R Z7323 u99 99)⟩⟩,⟨⟨(R Z484 u9 9),(R u96 Z1561 96),Z3325,Z5147⟩,⟨Z763,(R u112 Z2058 112),Z3672,(R Z6170 u74 74)⟩,⟨Z1095,(R u112 Z2376 112),(R (R u97 Z4500 97) u120 120),(R (R Z6915 u74 74) u123 123)⟩,⟨(R Z1381 u25 25),Z2985,Z4957,(R (R (R Z7446 u34 34) u98 98) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z157,(R (R (R Z7589 u34 34) u98 98) u101 101),Z157,Z157⟩,(R u96 Z1451 96),Z3108,Z4992⟩,⟨(R Z614 u74 74),(R u32 Z1642 32),Z3443,Z5261⟩,⟨(R u50 Z899 50),Z2202,Z3827,(R Z6266 u105 105)⟩,⟨Z1148,(R u112 Z2433 112),Z4793,(R (R (R Z7130 u34 34) u98 98) u105 105)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7657 u99 99),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u89 Z1505 89),(R Z3184 u54 54),Z5031⟩,⟨(R Z667 u73 73),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3521,Z5459⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2273 112),Z3870,(R (R Z6557 u34 34) u98 98)⟩,⟨(R u119 Z1194 119),(R u112 Z2483 112),Z4922,(R (R Z7229 u74 74) u99 99)⟩⟩,⟨⟨⟨Z360,(R (R (R Z7766 u34 34) u98 98) u123 123),Z360,Z360⟩,(R u32 Z1533 32),(R u48 (R u32 Z3283 32) 48),Z5070⟩,⟨Z721,Z1977,Z3618,(R Z6034 u74 74)⟩,⟨(R u116 Z1034 116),(R Z2345 u101 101),(R u97 Z4068 97),(R Z6827 u123 123)⟩,⟨Z1333,(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),Z4940,(R Z7336 u105 105)⟩⟩,⟨⟨Z531,(R u32 Z1576 32),Z3331,(R Z5183 u120 120)⟩,⟨Z771,Z2084,Z3699,(R Z6179 u74 74)⟩,⟨(R Z1121 u54 54),(R u112 Z2387 112),(R (R u97 Z4680 97) u120 120),(R (R Z6961 u34 34) u98 98)⟩,⟨(R u89 Z1398 89),(R (R Z2994 u114 114) u121 121),Z4967,Z7489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z7523 u34 34) u98 98) u101 101),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1414 32),Z3018,Z4972⟩,⟨Z544,(R u96 Z1600 96),Z3341,Z5194⟩,⟨Z777,Z2140,Z3710,(R (R (R Z6196 u34 34) u74 74) u98 98)⟩,⟨(R u118 Z1128 118),(R u48 Z2402 48),Z4745,(R (R Z6998 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z7598 u99 99) u105 105),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1466,(R (R Z3130 u53 53) u57 57),Z4997⟩,⟨Z622,(R u96 Z1647 96),Z3454,Z5267⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z2209,Z3852,(R (R Z6362 u34 34) u98 98)⟩,⟨(R u119 Z1178 119),(R u48 Z2463 48),Z4877,(R (R Z7150 u101 101) u123 123)⟩⟩,⟨⟨⟨Z310,(R (R (R (R Z7734 u34 34) u98 98) u99 99) u105 105),Z310,Z310⟩,(R u89 Z1511 89),Z3211,Z5042⟩,⟨Z677,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3531,Z5744⟩,⟨Z1016,(R u112 Z2285 112),Z3875,(R (R Z6594 u99 99) u123 123)⟩,⟨(R u96 Z1232 96),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),Z4927,(R (R (R (R Z7250 u34 34) u74 74) u98 98) u105 105)⟩⟩,⟨⟨Z386,(R u96 Z1548 96),Z3317,Z5116⟩,⟨Z737,Z1995,Z3649,(R (R Z6129 u34 34) u98 98)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u48 Z2351 48),(R u97 Z4172 97),(R (R Z6847 u34 34) u98 98)⟩,⟨(R u89 Z1342 89),(R (R Z2865 u52 52) u55 55),Z4946,(R (R (R Z7360 u34 34) u98 98) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7530 u34 34) u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u32 Z1426 32),Z3052,Z4977⟩,⟨(R (R Z564 u67 67) u73 73),(R u96 Z1604 96),Z3412,Z5198⟩,⟨(R u112 (R u96 Z813 96) 112),(R Z2161 u34 34),Z3759,(R (R Z6228 u74 74) u123 123)⟩,⟨(R u118 Z1134 118),(R u48 Z2409 48),Z4763,(R (R Z7045 u74 74) u101 101)⟩⟩,⟨⟨⟨Z263,(R (R (R Z7643 u34 34) u98 98) u99 99),Z263,Z263⟩,(R Z1488 u25 25),(R (R Z3153 u117 117) u121 121),Z5002⟩,⟨(R (R Z640 u5 5) u9 9),(R u96 Z1652 96),Z3488,Z5306⟩,⟨Z941,(R (R (R Z2241 u99 99) u105 105) u123 123),Z3859,(R Z6414 u99 99)⟩,⟨Z1186,(R u112 Z2474 112),Z4907,(R (R (R Z7192 u34 34) u74 74) u98 98)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R (R Z7741 u34 34) u98 98) u101 101) u105 105),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u32 Z1520 32),(R u119 Z3251 119),Z5058⟩,⟨Z692,Z1928,Z3572,Z5958⟩,⟨(R u116 Z1022 116),Z2312,Z3881,(R Z6763 u74 74)⟩,⟨(R u96 Z1244 96),(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),Z4931,(R (R Z7271 u74 74) u101 101)⟩⟩,⟨⟨Z472,(R u96 Z1558 96),Z3322,(R Z5144 u120 120)⟩,⟨Z742,(R u48 Z2041 48),Z3666,(R Z6142 u105 105)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R u48 Z2362 48),(R u97 Z4352 97),(R Z6903 u74 74)⟩,⟨Z1377,Z2962,Z4950,(R (R Z7413 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z153,(R Z7576 u123 123),Z153,Z153⟩,(R u96 Z1445 96),(R u116 Z3092 116),Z4983⟩,⟨Z611,(R u96 Z1608 96),Z3427,Z5236⟩,⟨Z883,(R (R (R Z2187 u74 74) u98 98) u105 105),Z3764,(R (R Z6254 u34 34) u98 98)⟩,⟨(R u118 Z1140 118),(R u112 Z2430 112),Z4775,(R (R Z7108 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R Z7650 u34 34) u98 98) u123 123),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1502,(R Z3179 u54 54),Z5018⟩,⟨Z654,(R u96 Z1658 96),Z3506,Z5376⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u48 Z2253 48),Z3866,(R (R (R Z6536 u34 34) u98 98) u99 99)⟩,⟨(R u119 Z1190 119),(R u112 Z2480 112),Z4913,(R Z7215 u74 74)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R Z7751 u34 34) u98 98) u105 105),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u32 Z1530 32),Z3264,Z5066⟩,⟨Z706,(R u118 Z1966 118),Z3615,(R Z5994 u99 99)⟩,⟨Z1029,Z2318,(R u97 Z4044 97),(R Z6804 u123 123)⟩,⟨Z1307,(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),Z4936,(R Z7325 u105 105)⟩⟩,⟨⟨Z512,Z1572,Z3326,Z5160⟩,⟨Z764,(R u112 Z2061 112),Z3675,(R Z6174 u74 74)⟩,⟨Z1098,(R u112 Z2378 112),(R u97 Z4536 97),(R (R Z6922 u34 34) u98 98)⟩,⟨(R u89 Z1388 89),Z2988,Z4958,(R (R Z7450 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z7590 u34 34) u98 98) u105 105),Z161,Z161⟩,(R u96 Z1452 96),Z3109,Z4993⟩,⟨Z616,(R u96 Z1643 96),Z3445,Z5263⟩,⟨(R u50 Z902 50),Z2203,Z3829,(R Z6286 u123 123)⟩,⟨Z1160,(R u112 Z2434 112),Z4808,(R (R Z7134 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z7664 u101 101),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1507,(R u118 Z3189 118),Z5033⟩,⟨(R (R Z669 u69 69) u73 73),Z1818,Z3522,Z5603⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2274 112),Z3871,(R (R Z6558 u34 34) u98 98)⟩,⟨Z1195,(R u112 Z2484 112),Z4923,(R (R Z7230 u74 74) u101 101)⟩⟩,⟨⟨⟨Z377,(R (R Z7767 u34 34) u98 98),Z377,Z377⟩,(R u32 Z1534 32),(R u48 (R u32 Z3284 32) 48),Z5071⟩,⟨(R Z723 u74 74),Z1978,Z3619,(R Z6036 u74 74)⟩,⟨Z1036,(R (R Z2346 u101 101) u105 105),(R u97 Z4076 97),(R (R (R Z6839 u34 34) u98 98) u99 99)⟩,⟨(R u89 Z1335 89),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),Z4941,(R (R (R Z7353 u34 34) u98 98) u99 99)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R u32 Z1577 32),Z3333,Z5184⟩,⟨Z772,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3701,(R Z6180 u74 74)⟩,⟨Z1122,(R u112 Z2388 112),(R (R u97 Z4696 97) u120 120),(R (R Z6972 u34 34) u98 98)⟩,⟨(R u89 Z1400 89),(R (R Z2996 u114 114) u121 121),Z4968,(R (R Z7491 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z7524 u34 34) u98 98) u105 105),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1418 32),(R (R Z3020 u51 51) u57 57),Z4973⟩,⟨(R (R Z559 u67 67) u73 73),(R u96 Z1601 96),Z3384,Z5195⟩,⟨(R u48 (R u32 Z787 32) 48),Z2143,Z3733,(R (R Z6198 u74 74) u99 99)⟩,⟨(R u118 Z1130 118),(R u48 Z2404 48),Z4751,(R (R (R Z6999 u34 34) u98 98) u123 123)⟩⟩,⟨⟨⟨Z247,(R (R Z7603 u99 99) u123 123),Z247,Z247⟩,Z1474,(R (R Z3131 u53 53) u57 57),Z4999⟩,⟨Z628,(R u96 Z1648 96),Z3455,(R Z5303 u120 120)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z2236 u99 99) u105 105) u123 123),Z3854,(R (R Z6364 u34 34) u98 98)⟩,⟨Z1180,(R u48 Z2471 48),Z4904,(R Z7170 u123 123)⟩⟩,⟨⟨⟨Z320,(R (R (R Z7738 u34 34) u98 98) u99 99),Z320,Z320⟩,Z1512,Z3234,Z5044⟩,⟨Z678,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3533,Z5745⟩,⟨Z1017,(R u112 Z2286 112),Z3876,(R (R Z6646 u105 105) u123 123)⟩,⟨(R u96 Z1235 96),(R u116 Z2674 116),Z4928,(R (R (R Z7254 u34 34) u74 74) u98 98)⟩⟩,⟨⟨Z391,(R u96 Z1549 96),Z3319,Z5122⟩,⟨Z739,(R u119 Z2013 119),Z3651,(R (R Z6130 u34 34) u98 98)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u48 Z2352 48),(R u97 Z4192 97),(R (R Z6861 u101 101) u123 123)⟩,⟨(R Z1359 u74 74),(R (R Z2866 u52 52) u54 54),Z4947,(R (R Z7361 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7566 u123 123),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1432 32),Z3075,Z4978⟩,⟨Z567,(R u96 Z1605 96),Z3417,Z5202⟩,⟨(R u112 (R u96 Z819 96) 112),(R Z2162 u34 34),Z3760,(R Z6230 u74 74)⟩,⟨(R u118 Z1137 118),(R u48 Z2411 48),Z4765,(R (R Z7058 u34 34) u98 98)⟩⟩,⟨⟨⟨Z266,(R (R (R Z7644 u34 34) u98 98) u101 101),Z266,Z266⟩,(R u89 Z1497 89),(R (R Z3156 u117 117) u121 121),Z5004⟩,⟨(R (R Z643 u5 5) u9 9),(R u96 Z1653 96),Z3500,Z5342⟩,⟨(R (R Z957 u3 3) u17 17),Z2242,Z3860,(R Z6442 u123 123)⟩,⟨(R u119 Z1187 119),(R u112 Z2475 112),Z4910,(R Z7202 u74 74)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R Z7745 u34 34) u98 98) u101 101),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u32 Z1521 32),(R u119 Z3252 119),Z5060⟩,⟨Z693,Z1933,Z3589,(R Z5962 u74 74)⟩,⟨(R u116 Z1024 116),Z2313,Z3885,(R (R Z6769 u34 34) u98 98)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R u118 Z2780 118),Z4932,(R (R Z7310 u34 34) u98 98)⟩⟩,⟨⟨Z475,(R u96 Z1559 96),Z3323,Z5145⟩,⟨Z748,(R u48 Z2045 48),Z3668,Z6158⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R u48 Z2364 48),(R (R u97 Z4408 97) u120 120),(R Z6904 u74 74)⟩,⟨Z1379,Z2965,Z4951,(R (R (R Z7444 u34 34) u98 98) u99 99)⟩⟩⟩,⟨⟨⟨⟨Z154,Z7577,Z154,Z154⟩,(R u96 Z1446 96),(R Z3101 u123 123),Z4985⟩,⟨(R Z612 u74 74),(R u32 Z1632 32),Z3430,Z5242⟩,⟨Z894,Z2189,Z3778,(R Z6258 u99 99)⟩,⟨(R u118 Z1141 118),(R u112 Z2431 112),Z4778,(R Z7116 u123 123)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z7651 u34 34) u98 98),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u89 Z1503 89),(R Z3180 u54 54),Z5020⟩,⟨(R (R Z665 u69 69) u73 73),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3517,Z5379⟩,⟨Z967,(R u48 Z2254 48),Z3868,(R (R (R Z6538 u34 34) u98 98) u101 101)⟩,⟨(R u119 Z1192 119),(R u112 Z2481 112),Z4916,(R (R (R Z7217 u34 34) u74 74) u98 98)⟩⟩,⟨⟨⟨Z353,(R (R (R (R Z7752 u34 34) u98 98) u105 105) u123 123),Z353,Z353⟩,(R u32 Z1531 32),(R u48 (R u32 Z3274 32) 48),Z5068⟩,⟨(R Z718 u74 74),(R u118 Z1970 118),Z3616,(R Z5998 u101 101)⟩,⟨(R u116 Z1030 116),(R (R Z2342 u101 101) u105 105),(R u97 Z4056 97),(R (R Z6808 u34 34) u98 98)⟩,⟨(R Z1328 u25 25),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4938,(R Z7330 u123 123)⟩⟩,⟨⟨Z518,(R u32 Z1573 32),Z3327,Z5166⟩,⟨Z765,(R u112 Z2067 112),Z3677,(R Z6176 u74 74)⟩,⟨Z1101,(R u112 Z2385 112),(R u97 Z4652 97),Z6946⟩,⟨(R u89 Z1389 89),Z2991,Z4960,(R (R (R Z7451 u34 34) u98 98) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z7594 u34 34) u98 98),Z187,Z187⟩,(R u96 Z1456 96),Z3115,Z4994⟩,⟨(R Z617 u74 74),(R u96 Z1644 96),Z3446,(R Z5264 u120 120)⟩,⟨(R Z904 u17 17),Z2204,Z3830,(R (R Z6310 u34 34) u98 98)⟩,⟨Z1165,(R u112 Z2435 112),Z4820,(R (R (R Z7135 u34 34) u98 98) u123 123)⟩⟩,⟨⟨⟨Z300,(R (R Z7665 u101 101) u123 123),Z300,Z300⟩,Z1508,Z3190,Z5034⟩,⟨(R (R Z670 u69 69) u73 73),(R u116 Z1863 116),Z3524,Z5720⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2275 112),Z3872,(R (R Z6559 u34 34) u98 98)⟩,⟨Z1201,(R u112 Z2485 112),Z4924,(R (R Z7236 u74 74) u123 123)⟩⟩,⟨⟨⟨Z378,(R (R (R Z7768 u34 34) u98 98) u123 123),Z378,Z378⟩,(R u32 Z1535 32),(R u112 (R u96 Z3300 96) 112),Z5072⟩,⟨Z724,Z1984,Z3620,(R (R Z6062 u34 34) u98 98)⟩,⟨Z1042,(R (R Z2347 u101 101) u105 105),(R u97 Z4084 97),(R (R (R Z6840 u34 34) u98 98) u101 101)⟩,⟨(R u89 Z1337 89),(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),Z4942,(R (R (R Z7354 u34 34) u98 98) u101 101)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R u32 Z1579 32),Z3335,Z5185⟩,⟨Z773,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3703,(R Z6186 u74 74)⟩,⟨Z1124,(R u112 Z2389 112),(R (R u97 Z4716 97) u120 120),(R (R (R Z6992 u34 34) u98 98) u99 99)⟩,⟨Z1403,(R (R Z2997 u114 114) u121 121),Z4969,(R (R Z7502 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7528 u34 34) u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1420 32),(R (R Z3023 u51 51) u57 57),Z4974⟩,⟨(R (R Z560 u67 67) u73 73),(R u96 Z1602 96),Z3385,Z5196⟩,⟨(R u48 (R u32 Z796 32) 48),Z2146,Z3756,(R (R Z6202 u74 74) u101 101)⟩,⟨(R u118 Z1131 118),(R u48 Z2405 48),Z4757,(R (R Z7000 u34 34) u98 98)⟩⟩,⟨⟨⟨Z261,(R (R Z7605 u101 101) u105 105),Z261,Z261⟩,Z1476,Z3147,Z5000⟩,⟨Z634,(R u96 Z1649 96),Z3456,Z5304⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z2239 u99 99) u105 105) u123 123),Z3855,Z6402⟩,⟨(R u119 Z1181 119),(R u112 Z2472 112),Z4905,(R (R (R Z7178 u34 34) u74 74) u98 98)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R (R Z7739 u34 34) u98 98) u99 99) u123 123),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1516,(R Z3235 u55 55),Z5046⟩,⟨Z680,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3564,Z5746⟩,⟨Z1018,(R u112 Z2287 112),Z3877,(R (R Z6721 u34 34) u98 98)⟩,⟨(R u96 Z1238 96),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),Z4929,(R (R (R (R Z7255 u34 34) u74 74) u98 98) u123 123)⟩⟩,⟨⟨Z404,(R u96 Z1556 96),Z3320,Z5141⟩,⟨Z740,(R u119 Z2023 119),Z3663,(R (R Z6131 u34 34) u98 98)⟩,⟨Z1070,(R u48 Z2359 48),(R u97 Z4296 97),(R Z6881 u123 123)⟩,⟨Z1360,Z2946,(R Z4948 u120 120),Z7398⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7568 u34 34) u98 98),Z141,Z141⟩,(R u96 Z1440 96),(R Z3077 u52 52),Z4979⟩,⟨Z588,(R u96 Z1606 96),Z3424,Z5213⟩,⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z2184 u74 74) u98 98) u105 105),Z3762,Z6238⟩,⟨Z1138,(R u112 Z2428 112),Z4769,(R (R Z7085 u34 34) u98 98)⟩⟩,⟨⟨⟨Z267,(R (R (R Z7645 u34 34) u98 98) u105 105),Z267,Z267⟩,(R u89 Z1498 89),(R (R Z3157 u117 117) u121 121),Z5006⟩,⟨(R (R Z644 u5 5) u9 9),(R u96 Z1654 96),Z3503,Z5353⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u48 Z2243 48),Z3861,(R (R Z6454 u34 34) u98 98)⟩,⟨Z1188,(R u112 Z2476 112),Z4911,(R Z7203 u74 74)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R (R Z7746 u34 34) u98 98) u101 101) u123 123),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u32 Z1522 32),Z3253,Z5062⟩,⟨Z697,(R Z1946 u34 34),Z3613,Z5966⟩,⟨(R u116 Z1025 116),Z2314,(R u97 Z4028 97),(R (R Z6783 u34 34) u98 98)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),Z4934,(R (R Z7322 u34 34) u98 98)⟩⟩,⟨⟨(R Z480 u9 9),(R u96 Z1560 96),Z3324,Z5146⟩,⟨Z761,(R u48 Z2050 48),Z3670,(R Z6162 u123 123)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u112 Z2375 112),(R u97 Z4452 97),(R (R (R Z6907 u34 34) u74 74) u98 98)⟩,⟨Z1380,Z2984,Z4952,(R (R (R Z7445 u34 34) u98 98) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z155,(R (R (R Z7588 u34 34) u98 98) u99 99),Z155,Z155⟩,(R u96 Z1450 96),Z3105,Z4991⟩,⟨(R Z613 u74 74),(R u32 Z1635 32),Z3437,Z5252⟩,⟨(R u50 Z896 50),Z2193,Z3823,(R Z6262 u101 101)⟩,⟨Z1142,(R u112 Z2432 112),Z4779,(R (R (R Z7129 u34 34) u98 98) u101 101)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z7652 u99 99) u101 101),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u89 Z1504 89),Z3181,Z5030⟩,⟨(R (R Z666 u69 69) u73 73),(R (R (R Z1789 u3 3) u33 33) u51 51),Z3519,Z5391⟩,⟨(R (R Z984 u81 81) u115 115),(R u48 Z2261 48),Z3869,(R (R (R Z6542 u34 34) u98 98) u105 105)⟩,⟨(R u119 Z1193 119),(R u112 Z2482 112),Z4921,(R (R (R Z7228 u34 34) u74 74) u98 98)⟩⟩,⟨⟨⟨Z359,(R (R (R Z7753 u34 34) u98 98) u105 105),Z359,Z359⟩,(R u32 Z1532 32),(R u48 (R u32 Z3280 32) 48),(R Z5069 u120 120)⟩,⟨(R Z720 u74 74),(R (R Z1972 u98 98) u101 101),Z3617,(R Z6002 u105 105)⟩,⟨(R u116 Z1031 116),(R (R Z2343 u101 101) u105 105),(R u97 Z4060 97),(R (R Z6819 u34 34) u98 98)⟩,⟨(R Z1330 u25 25),(R u119 Z2833 119),Z4939,(R (R Z7333 u34 34) u98 98)⟩⟩,⟨⟨Z519,(R u32 Z1575 32),Z3328,Z5173⟩,⟨Z767,(R u112 Z2071 112),Z3697,(R Z6178 u74 74)⟩,⟨Z1116,(R u112 Z2386 112),(R u97 Z4676 97),(R (R Z6949 u34 34) u98 98)⟩,⟨(R u89 Z1397 89),(R (R Z2993 u114 114) u121 121),Z4966,(R (R Z7452 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z7595 u34 34) u98 98) u123 123),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1457 96),Z3121,Z4995⟩,⟨Z618,(R u96 Z1645 96),Z3451,Z5265⟩,⟨Z920,Z2205,Z3831,Z6354⟩,⟨Z1175,(R u112 Z2436 112),Z4843,(R (R Z7136 u34 34) u98 98)⟩⟩,⟨⟨⟨Z308,(R (R Z7671 u105 105) u123 123),Z308,Z308⟩,(R u89 Z1509 89),(R u118 Z3193 118),Z5035⟩,⟨Z671,(R u116 Z1864 116),Z3528,Z5733⟩,⟨Z989,(R u112 Z2279 112),Z3873,(R (R Z6566 u34 34) u98 98)⟩,⟨(R u32 Z1221 32),(R u112 Z2487 112),Z4925,(R (R (R (R Z7248 u34 34) u74 74) u98 98) u99 99)⟩⟩,⟨⟨Z380,(R u96 Z1546 96),(R u112 (R u96 Z3306 96) 112),Z5078⟩,⟨Z735,Z1988,Z3644,(R Z6102 u74 74)⟩,⟨(R (R Z1063 u5 5) u17 17),Z2348,(R u97 Z4092 97),(R (R (R Z6841 u34 34) u98 98) u105 105)⟩,⟨(R u89 Z1338 89),(R u119 (R (R Z2839 u115 115) u117 117) 119),Z4944,(R (R (R Z7355 u34 34) u98 98) u105 105)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R u32 Z1582 32),Z3337,Z5186⟩,⟨Z774,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3706,(R Z6188 u74 74)⟩,⟨(R u118 Z1125 118),(R u112 Z2390 112),Z4733,(R (R (R Z6993 u34 34) u98 98) u101 101)⟩,⟨(R Z1411 u123 123),Z3005,Z4970,(R Z7504 u101 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14239 ok14239)
