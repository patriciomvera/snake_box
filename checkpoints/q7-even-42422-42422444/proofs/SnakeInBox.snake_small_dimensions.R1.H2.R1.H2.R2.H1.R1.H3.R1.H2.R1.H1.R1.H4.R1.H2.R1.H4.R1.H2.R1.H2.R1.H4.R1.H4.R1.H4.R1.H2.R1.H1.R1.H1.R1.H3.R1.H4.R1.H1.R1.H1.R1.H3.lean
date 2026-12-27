import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s23234 : Store4 := (node (node (node (node (node (node (lf 319503) (lf 9150512902146787754038) (lf 319503) (lf 319503)) (node (lf 8389107771) (lf 1071967769371164684) (lf 8389107771) (lf 8389107771)) (node (lf 14966972575) (lf 1098987168514752548) (lf 14966972575) (lf 14966972575)) (lf 3522881)) (node (node (lf 50031738724379) (lf 108856349040652) (lf 50031738724379) (lf 50031738724379)) (node (lf 14362935495) (lf 1107963581578117134) (lf 14362935495) (lf 14362935495)) (node (lf 140203907735759) (lf 1107983372787269674) (lf 140203907735759) (lf 140203907735759)) (lf 3187075)) (node (node (lf 58827831877675) (lf 1157552658723962918) (lf 58827831877675) (lf 58827831877675)) (node (lf 16174948559) (lf 130849266024468) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371822262) (lf 9002920932959310135346) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 6420241642551826022428)) (node (node (lf 33538661834789) (lf 97859890479116) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626206978075) (lf 1098962979258712090) (lf 67626206978075) (lf 67626206978075)) (node (lf 3187075) (lf 9224480031222948347974) (lf 3187075) (lf 3187075)) (lf 8855211866882985787432))) (node (node (node (lf 42333143965709) (lf 9371900854828492554298) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228309039) (lf 78067741655054) (lf 4228309039) (lf 4228309039)) (node (lf 2105561) (lf 16778215460) (lf 2105561) (lf 2105561)) (lf 3539279)) (node (node (lf 121508719730843) (lf 1157533965415399438) (lf 121508719730843) (lf 121508719730843)) (node (lf 1486246156383649867) (lf 127552879132686) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16577896691) (lf 1098987168514752554) (lf 16577896691) (lf 16577896691)) (lf 3506559)) (node (node (lf 1433647) (lf 11946696754) (lf 1433647) (lf 1433647)) (node (lf 133055538446547) (lf 557076) (lf 133055538446547) (lf 133055538446547)) (node (lf 69827377979451) (lf 909835981346619460) (lf 69827377979451) (lf 69827377979451)) (lf 7600896313666168111132)) (node (node (lf 65424633258023) (lf 115454224138252) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003676356819) (lf 111061009776666) (lf 138003676356819) (lf 138003676356819)) (node (lf 3178773) (lf 9224444004624952574026) (lf 3178773) (lf 3178773)) (lf 9297942734051098345516))) (node (node (node (lf 113261375783055) (lf 8043744296414825070664) (lf 113261375783055) (lf 113261375783055)) (node (lf 516145) (lf 891790796242845710) (lf 516145) (lf 516145)) (node (lf 66527500509225) (lf 909818389160558630) (lf 66527500509225) (lf 66527500509225)) (lf 3514795)) (node (node (lf 270361) (lf 115459526115348) (lf 270361) (lf 270361)) (node (lf 13960323274) (lf 1071941381091704852) (lf 13960323274) (lf 13960323274)) (node (lf 1675405039931916340) (lf 1071984262045827114) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 8855211853688846254096)) (node (node (lf 855780697969049742) (lf 1044946175029739594) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1761367) (lf 1126010965704917012) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 1098993765584617540) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 6862945487022662680606)) (node (node (lf 16711622839) (lf 115454224187404) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 97859890659364) (lf 6241869853) (lf 6241869853)) (node (lf 3522847) (lf 137455329034356) (lf 3522847) (lf 3522847)) (lf 9372062976718496792620))) (node (node (node (lf 1243039680132513813) (lf 9298239994716249522262) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1450145) (lf 1044913185855193102) (lf 1450145) (lf 1450145)) (node (lf 8255266891) (lf 115459861659686) (lf 8255266891) (lf 8255266891)) (lf 3506545)) (node (node (lf 100067236446375) (lf 108860308766756) (lf 100067236446375) (lf 100067236446375)) (node (lf 131405532684431) (lf 801731996492808212) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298276040562678857908) (lf 1044932977064706098) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 6346391615862070296604)) (node (node (lf 16174686381) (lf 17248993398) (lf 16174686381) (lf 16174686381)) (node (lf 5973401673) (lf 747682203089272858) (lf 5973401673) (lf 5973401673)) (node (lf 115457138711701987074490430) (lf 111063962566726) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 8043618172535514284062)) (node (node (lf 94905178124558541550665754) (lf 127550328700940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087639) (lf 1071954575231434788) (lf 6376087639) (lf 6376087639)) (lf 3309867) (lf 9371900848231422787630)))) (node (node (node (node (lf 1253521) (lf 9372026953419035902006) (lf 1253521) (lf 1253521)) (node (lf 8389107757) (lf 14093533196) (lf 8389107757) (lf 8389107757)) (node (lf 761945) (lf 13556596772) (lf 761945) (lf 761945)) (lf 3260741)) (node (node (lf 1270064576834289691) (lf 115459526115340) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 57729796874309) (lf 9002902898769591320590) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773485231) (lf 115454224400426) (lf 140203773485231) (lf 140203773485231)) (lf 3309947)) (node (node (lf 1342130966965354539) (lf 1125991177113255974) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 16174948553) (lf 97861098684436) (lf 16174948553) (lf 16174948553)) (node (lf 66528440393833) (lf 115460666966066) (lf 66528440393833) (lf 66528440393833)) (lf 8043555121041219354652)) (node (node (lf 64324987297813) (lf 115454224007180) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232909840411) (lf 8560090975604278968346) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 9076743951245441122378) (lf 3318163) (lf 3318163)) (lf 8043618178033072422952))) (node (node (node (lf 1207006484530167821) (lf 9298140900131284402234) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8523341871) (lf 909805195020632078) (lf 8523341871) (lf 8523341871)) (node (lf 9445732885817342951584) (lf 909818389160345638) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3277139)) (node (node (lf 1302559) (lf 10805690382) (lf 1302559) (lf 1302559)) (node (lf 129207314800843) (lf 134149948997646) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846348531) (lf 1044946171204288554) (lf 16846348531) (lf 16846348531)) (lf 6862891436130552741904)) (node (node (lf 25841409253391) (lf 1157562555134066738) (lf 25841409253391) (lf 25841409253391)) (node (lf 46734814781461) (lf 1044943972181000212) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243499579) (lf 1098987168514752580) (lf 69827243499579) (lf 69827243499579)) (lf 8855274910680699322396)) (node (node (lf 16577388723) (lf 135247849357324) (lf 16577388723) (lf 16577388723)) (node (lf 120410684874907) (lf 134150754304026) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 127557442535506) (lf 3408153) (lf 3408153)) (lf 7379535393577343860780))) (node (node (node (lf 82209907429036952849072140) (lf 9372062992111659581512) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564861) (lf 1071934784022020110) (lf 1564861) (lf 1564861)) (node (lf 136905372803241) (lf 1071947978161815590) (lf 136905372803241) (lf 136905372803241)) (lf 3228003)) (node (node (lf 1319065) (lf 137449758998548) (lf 1319065) (lf 1319065)) (node (lf 1695823) (lf 97859890610196) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 16375513130) (lf 139104933028053) (lf 139104933028053)) (lf 8043618164838932889616)) (node (node (lf 8781505959783715618958) (lf 1071967770646528074) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104422856315822150) (lf 1126015363751493652) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 14020102025499227619388) (lf 1108013059601662020) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 8043555122140730982430)) (node (node (lf 16711622825) (lf 134148203560972) (lf 16711622825) (lf 16711622825)) (node (lf 6241755165) (lf 115454224187428) (lf 6241755165) (lf 6241755165)) (lf 3260709) (lf 9150404811357684154414))) (node (node (node (lf 14362591384) (lf 9298276037806919712880) (lf 14362591384) (lf 14362591384)) (node (lf 46734412161093) (lf 1107963581577904142) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943819) (lf 9076843010646034153510) (lf 16040943819) (lf 16040943819)) (lf 3309941)) (node (node (lf 1384489) (lf 137449758998564) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297806) (lf 945847186716147732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528440148023) (lf 1107983372787417138) (lf 66528440148023) (lf 66528440148023)) (lf 6862900449926877265948)) (node (node (lf 1378133375436881971) (lf 78066667864076) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8120901705) (lf 909811792090529818) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099733975230) (lf 115462009143366) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 9371783745845017919518)) (node (node (lf 138001394393243) (lf 135247849619468) (lf 138001394393243) (lf 138001394393243)) (node (lf 8523604055) (lf 111055641018404) (lf 8523604055) (lf 8523604055)) (lf 3195187) (lf 9150666020136072118318)))) (node (node (node (node (lf 1646745) (lf 8043681238323460374586) (lf 1646745) (lf 1646745)) (node (lf 16980091067) (lf 15570108428) (lf 16980091067) (lf 16980091067)) (node (lf 1827037) (lf 1126010965704917028) (lf 1827037) (lf 1827037)) (lf 3293511)) (node (node (lf 119859250954395) (lf 88520215658510) (lf 119859250954395) (lf 119859250954395)) (node (lf 15638012103) (lf 111060204470286) (lf 15638012103) (lf 15638012103)) (node (lf 1144046262788145326) (lf 134148203773994) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3416479)) (node (node (lf 24741897609229) (lf 111059332055082) (lf 24741897609229) (lf 24741897609229)) (node (lf 185823237144659) (lf 1044932977064558612) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775554793) (lf 8781695112063214223410) (lf 136905775554793) (lf 136905775554793)) (lf 6862972507520915324956)) (node (node (lf 1098981675520925874) (lf 134148203380748) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 67626072694811) (lf 1071941381092048922) (lf 67626072694811) (lf 67626072694811)) (node (lf 3514795) (lf 9076843030437243453514) (lf 3514795) (lf 3514795)) (lf 9150512894450206359592))) (node (node (node (lf 43433863553039) (lf 9372062984415078187066) (lf 43433863553039) (lf 43433863553039)) (node (lf 17114325179) (lf 1125977980355641358) (lf 17114325179) (lf 17114325179)) (node (lf 1990891) (lf 1125991174495354918) (lf 1990891) (lf 1990891)) (lf 3359063)) (node (node (lf 10551960982613844549646) (lf 91270269943828) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 128657491869899) (lf 9076897040647423164430) (lf 128657491869899) (lf 128657491869899)) (node (lf 16846315699) (lf 1126010965704917034) (lf 16846315699) (lf 16846315699)) (lf 6346391609265000529936)) (node (node (lf 61026049810447) (lf 1157536168196784198) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704738771155) (lf 1107994367903711252) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067032763) (lf 1044946171204288580) (lf 139105067032763) (lf 139105067032763)) (lf 8043699236229295472668)) (node (node (lf 3825655833) (lf 91264028819468) (lf 3825655833) (lf 3825655833)) (node (lf 8191345281055680184474) (lf 801731996492808228) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3244315) (lf 137453047332946) (lf 3244315) (lf 3244315)) (lf 8855274919476792344620))) (node (node (node (lf 14026940559) (lf 9150539936938691559502) (lf 14026940559) (lf 14026940559)) (node (lf 2105535) (lf 6567788565847425204238) (lf 2105535) (lf 2105535)) (node (lf 1117024664621449384) (lf 8560181054193896308774) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3211625)) (node (node (lf 160532187643941) (lf 1157540563290570778) (lf 160532187643941) (lf 160532187643941)) (node (lf 114912858267791) (lf 115454224138260) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664461525) (lf 1108016358136594474) (lf 139104664461525) (lf 139104664461525)) (lf 8043483061248158040088)) (node (node (lf 3288702993) (lf 1157555960211685458) (lf 3288702993) (lf 3288702993)) (node (lf 122609976631495) (lf 15972810772) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609606975676) (lf 16509747268) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 8043591150937750011934)) (node (node (lf 67624059232299) (lf 909824986230177804) (lf 67624059232299) (lf 67624059232299)) (node (lf 16980353243) (lf 135247849406500) (lf 16980353243) (lf 16980353243)) (lf 3211559) (lf 8855274920576303972398))) (node (node (node (lf 1253401) (lf 137449759055994) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 9002812826777043746830) (lf 1630279) (lf 1630279)) (node (lf 69826572574799) (lf 9224443984833743274022) (lf 69826572574799) (lf 69826572574799)) (lf 3277175)) (node (node (lf 57727649128485) (lf 801731996492808225) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465169) (lf 1107976775717404692) (lf 5436465169) (lf 5436465169)) (node (lf 1684412239320891446) (lf 108863597101106) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7822131141761518780444)) (node (node (lf 102816619602099) (lf 78069889089548) (lf 102816619602099) (lf 102816619602099)) (node (lf 14564384969) (lf 747682203357724698) (lf 14564384969) (lf 14564384969)) (node (lf 1056895) (lf 127556637229126) (lf 1056895) (lf 1056895)) (lf 8043708244528061857822)) (node (node (lf 855787295844221082) (lf 13288128524) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967070935) (lf 130849266237476) (lf 14967070935) (lf 14967070935)) (lf 3326259) (lf 9150422829054728552500)))) (node (node (node (node (lf 13490266257) (lf 8043708259921224646714) (lf 13490266257) (lf 13490266257)) (node (lf 4228341815) (lf 16509747212) (lf 4228341815) (lf 4228341815)) (node (lf 1810649) (lf 1126015363751493668) (lf 1810649) (lf 1810649)) (lf 3260747)) (node (node (lf 33537051025429) (lf 88520215838734) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663051) (lf 9224281842053018107918) (lf 1663051) (lf 1663051)) (node (lf 13577380161131920359472) (lf 945864778902454314) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3359103)) (node (node (lf 1441965) (lf 1318954) (lf 1441965) (lf 1441965)) (node (lf 133605361377491) (lf 1125997771565187092) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445854496202495295672) (lf 134152364916786) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 6862999529118679597084)) (node (node (lf 134153036562613) (lf 2818867212) (lf 134153036562613) (lf 134153036562613)) (node (lf 138003542139091) (lf 108861986488346) (lf 138003542139091) (lf 138003542139091)) (node (lf 3440913) (lf 135253487173706) (lf 3440913) (lf 3440913)) (lf 9372062974519473537064))) (node (node (node (lf 113811198713999) (lf 8855392028460266979400) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819226783) (lf 747675606019506190) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 7748434242956652068902) (lf 1908841) (lf 1908841)) (lf 3408225)) (node (node (lf 8191210140627843104910) (lf 108856349040660) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 51132458639373) (lf 84665214124052) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867061) (lf 1098993765584617514) (lf 68727597867061) (lf 68727597867061)) (lf 6420241635954756255760)) (node (node (lf 131403519221927) (lf 1126008766681628705) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269854716114) (lf 13556596756) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372081034555501134042) (lf 1126010965704917060) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 9150566931048665137180)) (node (node (lf 8120639529) (lf 1107976775717404684) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956382669815962) (lf 945847186716147748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490077) (lf 134156391448686) (lf 3490077) (lf 3490077)) (lf 9298140892434703007788))) (node (node (node (lf 46732801155093) (lf 9372081009808703979598) (lf 46732801155093) (lf 46732801155093)) (node (lf 2105533) (lf 78069889318926) (lf 2105533) (lf 2105533)) (node (lf 1925227) (lf 8781559997477323096102) (lf 1925227) (lf 1925227)) (lf 3408241)) (node (node (lf 3691323431) (lf 1157562553523453978) (lf 3691323431) (lf 3691323431)) (node (lf 113813078204559) (lf 134148203511828) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298276040563618513108) (lf 1126035154961088554) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 6862963498122637312024)) (node (node (lf 7583703057) (lf 1157560359734657128) (lf 7583703057) (lf 7583703057)) (node (lf 14967038151) (lf 1099009158747635732) (lf 14967038151) (lf 14967038151)) (node (lf 69827243729007) (lf 1126034055449444420) (lf 69827243729007) (lf 69827243729007)) (lf 7527109338470707314718)) (node (node (lf 32439015923739) (lf 1071954575231434764) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832803997) (lf 909824986230177828) (lf 14832803997) (lf 14832803997)) (lf 3162411) (lf 7822338317239982850094))) (node (node (node (lf 1777817) (lf 10804871180) (lf 1777817) (lf 1777817)) (node (lf 1468220762757857351) (lf 1044913185855406094) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 13503521126143666798638) (lf 909824986230177834) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3449251)) (node (node (lf 128105521160359) (lf 891803996489564198) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436416017) (lf 111055640805396) (lf 5436416017) (lf 5436416017)) (node (lf 136905775308983) (lf 7748542335944778924082) (lf 136905775308983) (lf 136905775308983)) (lf 9150296715071022415900)) (node (node (lf 133053122248883) (lf 1098956382188716044) (lf 133053122248883) (lf 133053122248883)) (node (lf 14564270233) (lf 801725399423074330) (lf 14564270233) (lf 14564270233)) (node (lf 2105599) (lf 137452242026566) (lf 2105599) (lf 2105599)) (lf 9150566932148176764958)) (node (node (lf 1126004372998078618) (lf 1126008766681628684) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967038159) (lf 909835981346619428) (lf 14967038159) (lf 14967038159)) (lf 3408193) (lf 9372062981116543303732))))) (node (node (node (node (node (lf 581647) (lf 9371900852629469298742) (lf 581647) (lf 581647)) (node (lf 4094074909) (lf 1098989367538040844) (lf 4094074909) (lf 4094074909)) (node (lf 17114587295) (lf 1107994367903711268) (lf 17114587295) (lf 17114587295)) (lf 3547567)) (node (node (lf 50031738740763) (lf 108862456250380) (lf 50031738740763) (lf 50031738740763)) (node (lf 14362984647) (lf 1125977980356034574) (lf 14362984647) (lf 14362984647)) (node (lf 140203907735727) (lf 1125997771565187114) (lf 140203907735727) (lf 140203907735727)) (lf 3219847)) (node (node (lf 58827831894059) (lf 17248337958) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448465) (lf 134148203560980) (lf 14027448465) (lf 14027448465)) (node (lf 1117028513516011702) (lf 9076707909254282559538) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 6862963500321660567580)) (node (node (lf 29140480991253) (lf 4563566604) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909905995) (lf 1125984577425588250) (lf 52232909905995) (lf 52232909905995)) (node (lf 3219847) (lf 8560235117180634153034) (lf 3219847) (lf 3219847)) (lf 8855220874082240544808))) (node (node (node (lf 42334217707533) (lf 8043744288718243676218) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228309023) (lf 78068144308238) (lf 4228309023) (lf 4228309023)) (node (lf 1777825) (lf 1126030756914511908) (lf 1777825) (lf 1777825)) (lf 3162451)) (node (node (lf 120957017759898) (lf 909815644944941070) (lf 120957017759898) (lf 120957017759898)) (node (lf 1486246157188956235) (lf 9076842997451894620174) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16846332147) (lf 1107994367903711274) (lf 16846332147) (lf 16846332147)) (lf 3539327)) (node (node (lf 26941189349391) (lf 17248436274) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 137447141310484) (lf 1744981) (lf 1744981)) (node (lf 68727732002875) (lf 945864778902454340) (lf 68727732002875) (lf 68727732002875)) (lf 7822257242551085383708)) (node (node (lf 12416639143) (lf 127550328438796) (lf 12416639143) (lf 12416639143)) (node (lf 122610245066907) (lf 115459056353306) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277077) (lf 9076897073632771997770) (lf 3277077) (lf 3277077)) (lf 6862999537914772619308))) (node (node (node (lf 927837191354318991) (lf 9298122893429356281928) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1056831) (lf 909805195020763150) (lf 1056831) (lf 1056831)) (node (lf 1621361843598065704) (lf 945847186716393510) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3539297)) (node (node (lf 270353) (lf 141302814277652) (lf 270353) (lf 270353)) (node (lf 120960239378634) (lf 1125984577425457172) (lf 120960239378634) (lf 120960239378634)) (node (lf 1675407238955171892) (lf 1108013059601661994) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 9371720687753653223440)) (node (node (lf 1071961176731410598) (lf 13557309514) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 65426915254355) (lf 14093533204) (lf 65426915254355) (lf 65426915254355)) (node (lf 9372076526007534436538) (lf 1108000964973576260) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 8043537107742221467678)) (node (node (lf 12416622761) (lf 127550328487948) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 4563746852) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 137455463252086) (lf 3178789) (lf 3178789)) (lf 9372080991117006307372))) (node (node (node (lf 14429905049) (lf 9298239996915272777818) (lf 14429905049) (lf 14429905049)) (node (lf 2105521) (lf 9529802766) (lf 2105521) (lf 2105521)) (node (lf 8255266859) (lf 9076743931454231822374) (lf 8255266859) (lf 8255266859)) (lf 3539313)) (node (node (lf 11678318759) (lf 115459526115364) (lf 11678318759) (lf 11678318759)) (node (lf 131406606491791) (lf 91264028819476) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023543) (lf 11945934898) (lf 2023543) (lf 2023543)) (lf 6420178592157042720796)) (node (node (lf 16174686377) (lf 16778535034) (lf 16174686377) (lf 16174686377)) (node (lf 5973401625) (lf 84665214205978) (lf 5973401625) (lf 5973401625)) (node (lf 140204578889967) (lf 8781560015069509140550) (lf 140204578889967) (lf 140204578889967)) (lf 8855274911780210950174)) (node (node (lf 94905178124558541550600218) (lf 557068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087631) (lf 1107983372787269668) (lf 6376087631) (lf 6376087631)) (lf 3326251) (lf 9150548926545760272430)))) (node (node (node (node (lf 1384593) (lf 9298276005921082507318) (lf 1384593) (lf 1384593)) (node (lf 8389107741) (lf 1071972167417741324) (lf 8389107741) (lf 8389107741)) (node (lf 1056857) (lf 1071967769371164708) (lf 1056857) (lf 1056857)) (lf 3293509)) (node (node (lf 102265185861787) (lf 141301337702412) (lf 102265185861787) (lf 102265185861787)) (node (lf 57730333745221) (lf 9224263827654508593166) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773255855) (lf 127550328700970) (lf 140203773255855) (lf 140203773255855)) (lf 3342715)) (node (node (lf 1342130966965370923) (lf 141299189956650) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1728595) (lf 891810587452260372) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950812216) (lf 8781596032871411892274) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8855211860285916020764)) (node (node (lf 134702591025331) (lf 127550328307724) (lf 134702591025331) (lf 134702591025331)) (node (lf 67626341195803) (lf 97866870046746) (lf 67626341195803) (lf 67626341195803)) (node (lf 3350935) (lf 9224317903835385970762) (lf 3350935) (lf 3350935)) (lf 7600959370658021179432))) (node (node (node (lf 1171471) (lf 9371927876426256826426) (lf 1171471) (lf 1171471)) (node (lf 8523341855) (lf 9529622542) (lf 8523341855) (lf 8523341855)) (node (lf 2900074) (lf 945847186716180518) (lf 2900074) (lf 2900074)) (lf 3293523)) (node (node (lf 34636696870927) (lf 17248141326) (lf 34636696870927) (lf 34636696870927)) (node (lf 119860593524939) (lf 137448483930126) (lf 119860593524939) (lf 119860593524939)) (node (lf 16577880275) (lf 13556596778) (lf 16577880275) (lf 16577880275)) (lf 7600761199080276983824)) (node (node (lf 61026049810471) (lf 1318980) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158293) (lf 13288128532) (lf 64327135158293) (lf 64327135158293)) (node (lf 13946297033705294348346) (lf 1107994367903711300) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 9150422815860589019164)) (node (node (lf 12819292327) (lf 137447141048332) (lf 12819292327) (lf 12819292327)) (node (lf 138003407855771) (lf 135250265948186) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424537) (lf 130855977467986) (lf 3424537) (lf 3424537)) (lf 7822257251347178405932))) (node (node (node (lf 10035389090458612408334) (lf 9298239989218691383372) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1564857) (lf 1098956382188896270) (lf 1564857) (lf 1564857)) (node (lf 132506789159081) (lf 1098969576328691750) (lf 132506789159081) (lf 132506789159081)) (lf 3260771)) (node (node (lf 1319057) (lf 88521021095962) (lf 1319057) (lf 1319057)) (node (lf 61028197556295) (lf 4563697684) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028021) (lf 16509747242) (lf 139104933028021) (lf 139104933028021)) (lf 7600977371862391160848)) (node (node (lf 1071961176664227982) (lf 1157552661676752978) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 15570108436) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658288700) (lf 1126027458379579460) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 6862972508620426952734)) (node (node (lf 16711622809) (lf 137447141097484) (lf 16711622809) (lf 16711622809)) (node (lf 8389369885) (lf 127550328487972) (lf 8389369885) (lf 8389369885)) (lf 3309861) (lf 9371765740242601426990))) (node (node (node (lf 14362787992) (lf 88520216551438) (lf 14362787992) (lf 14362787992)) (node (lf 178125984563269) (lf 1125977980355821582) (lf 178125984563269) (lf 178125984563269)) (node (lf 16846250187) (lf 130853024677926) (lf 16846250187) (lf 16846250187)) (lf 3342709)) (node (node (lf 26940786663461) (lf 141304022384676) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125265038) (lf 1044926379994693652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826975031351) (lf 1125997771565334578) (lf 69826975031351) (lf 69826975031351)) (lf 7379409283991684235292)) (node (node (lf 168228903354419) (lf 78067741605900) (lf 168228903354419) (lf 168228903354419)) (node (lf 5973286937) (lf 945840589646364698) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099197104318) (lf 8781596043866528170054) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 8043681222930297585694)) (node (node (lf 105015911276699) (lf 137447141310476) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604047) (lf 115454224400420) (lf 8523604047) (lf 8523604047)) (lf 3227955) (lf 9298239972726016966702)))) (node (node (node (node (lf 1646761) (lf 9150485882748046737466) (lf 1646761) (lf 1646761)) (node (lf 12685058205) (lf 1126027458379579404) (lf 12685058205) (lf 12685058205)) (node (lf 1827033) (lf 14093533220) (lf 1827033) (lf 1827033)) (lf 3162443)) (node (node (lf 119859250970779) (lf 725164211931660302) (lf 119859250970779) (lf 119859250970779)) (node (lf 15638077641) (lf 8781559984283183562766) (lf 15638077641) (lf 15638077641)) (node (lf 1144045712696787118) (lf 135247849619498) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3473789)) (node (node (lf 33538124898317) (lf 115459526115370) (lf 33538124898317) (lf 33538124898317)) (node (lf 185823505580115) (lf 1071954575231434772) (lf 185823505580115) (lf 185823505580115)) (node (lf 9445854497302812360920) (lf 9003056040948131495986) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 7527055294175667142684)) (node (node (lf 1098981675520925874) (lf 137447140917260) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 67626072629275) (lf 1125984577425801242) (lf 67626072629275) (lf 67626072629275)) (node (lf 3547567) (lf 9224416983027188301898) (lf 3547567) (lf 3547567)) (lf 9150539916047970631720))) (node (node (node (lf 3154370575) (lf 8855365006862502707272) (lf 3154370575) (lf 3154370575)) (node (lf 12819292335) (lf 693632410356760590) (lf 12819292335) (lf 12819292335)) (node (lf 16242262244) (lf 801731997700866086) (lf 16242262244) (lf 16242262244)) (lf 3391835)) (node (node (lf 10671579279) (lf 141298384551956) (lf 10671579279) (lf 10671579279)) (node (lf 1679437) (lf 9224470993237368012814) (lf 1679437) (lf 1679437)) (node (lf 16309182643) (lf 1044950569250865194) (lf 16309182643) (lf 16309182643)) (lf 6862900443329807499280)) (node (node (lf 61026049777679) (lf 1157540566243360838) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206611) (lf 1126008766681628692) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204578791643) (lf 13556596804) (lf 140204578791643) (lf 140204578791643)) (lf 8043708243428550230044)) (node (node (lf 3825639465) (lf 891803990382395404) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 91264028819492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277083) (lf 9224444009022999085138) (lf 3277083) (lf 3277083)) (lf 9150422824656682041388))) (node (node (node (lf 936845490254913678) (lf 9150666037728258162766) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1548473) (lf 7453232281387094294542) (lf 1548473) (lf 1548473)) (node (lf 1080992018976014504) (lf 108862791794726) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3211631)) (node (node (lf 160532187676709) (lf 1157552657918656538) (lf 160532187676709) (lf 160532187676709)) (node (lf 131405666967695) (lf 127550328438804) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104664461493) (lf 1126030756914511914) (lf 139104664461493) (lf 139104664461493)) (lf 6862900447727854010392)) (node (node (lf 7583703085) (lf 1157559258746617938) (lf 7583703085) (lf 7583703085)) (node (lf 135804116164807) (lf 16375513108) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606779068) (lf 16778215492) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 6863008537417445982238)) (node (node (lf 67624059232283) (lf 945853783786012684) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853149) (lf 137447141097508) (lf 14832853149) (lf 14832853149)) (lf 3227943) (lf 9297996778346138517550))) (node (node (node (lf 1261056277933719577) (lf 88520215609356) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 5302198343) (lf 9224173755661961019406) (lf 5302198343) (lf 5302198343)) (node (lf 69826572574767) (lf 9224480013630762303526) (lf 69826572574767) (lf 69826572574767)) (lf 3309943)) (node (node (lf 10920940896786848227366) (lf 801732001794506790) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5436448841) (lf 97859890659348) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537855774774) (lf 8781541989675883348018) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 7895918118056491204636)) (node (node (lf 133603213631667) (lf 891790796242665484) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711885015) (lf 747682205102555162) (lf 16711885015) (lf 16711885015)) (node (lf 1056893) (lf 130855172161606) (lf 1056893) (lf 1056893)) (lf 8043735266125826129950)) (node (node (lf 1126004373065261234) (lf 1071965570347876364) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967070927) (lf 134148203773988) (lf 14967070927) (lf 14967070927)) (lf 3359035) (lf 9371783757939645825076)))) (node (node (node (node (lf 13490266265) (lf 8855364999165921312826) (lf 13490266265) (lf 13490266265)) (node (lf 4228341807) (lf 16778215436) (lf 4228341807) (lf 4228341807)) (node (lf 1810641) (lf 15570108452) (lf 1810641) (lf 1810641)) (lf 3293515)) (node (node (lf 51129237069845) (lf 88520216051726) (lf 51129237069845) (lf 51129237069845)) (node (lf 50033081294923) (lf 115458251046926) (lf 50033081294923) (lf 50033081294923)) (node (lf 1153054011731607728) (lf 1044943972181000234) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3383707)) (node (node (lf 12617908397) (lf 2105386) (lf 12617908397) (lf 12617908397)) (node (lf 119861130461395) (lf 111055641018388) (lf 119861130461395) (lf 119861130461395)) (node (lf 2056315) (lf 137450899849266) (lf 2056315) (lf 2056315)) (lf 8043591149838238384156)) (node (node (lf 1499191) (lf 97859890610188) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 8781541976481743814682) (lf 121510733439131) (lf 121510733439131)) (node (lf 3457297) (lf 137452510462026) (lf 3457297) (lf 3457297)) (lf 7527055302971760164908))) (node (node (node (lf 113811198828687) (lf 9150539933640156676168) (lf 113811198828687) (lf 113811198828687)) (node (lf 17114325167) (lf 78068144439310) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642313) (lf 97867675353126) (lf 66528037642313) (lf 66528037642313)) (lf 3440993)) (node (node (lf 1318945) (lf 108862456250388) (lf 1318945) (lf 1318945)) (node (lf 12249052440094493458444) (lf 801725399422943252) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66528305913909) (lf 1108000964973576234) (lf 66528305913909) (lf 66528305913909)) (lf 7527046280379342618640)) (node (node (lf 105015105872015) (lf 1126008769299300422) (lf 105015105872015) (lf 105015105872015)) (node (lf 134154915848402) (lf 1071967769371164692) (lf 134154915848402) (lf 134154915848402)) (node (lf 9372081034555501134010) (lf 1044950569250865220) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 9298140883638609985564)) (node (node (lf 8120639513) (lf 97859890659340) (lf 8120639513) (lf 8120639513)) (node (lf 6241869909) (lf 11140382756) (lf 6241869909) (lf 6241869909)) (node (lf 3359007) (lf 135255903092846) (lf 3359007) (lf 3359007)) (lf 9371927868729675431980))) (node (node (node (lf 46732801187861) (lf 9371927890719907987540) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515697) (lf 891790796242894862) (lf 1515697) (lf 1515697)) (node (lf 8255299691) (lf 9002920926362240368678) (lf 8255299691) (lf 8255299691)) (lf 3441009)) (node (node (lf 3691372583) (lf 91270269943844) (lf 3691372583) (lf 3691372583)) (node (lf 122609439694991) (lf 135247849357332) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298276040563618513076) (lf 891810587452407858) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 8855211858086892765208)) (node (node (lf 11879702697) (lf 17248927854) (lf 11879702697) (lf 11879702697)) (node (lf 16577650887) (lf 1108016358136594452) (lf 16577650887) (lf 16577650887)) (node (lf 69826975227999) (lf 1126035154961088580) (lf 69826975227999) (lf 69826975227999)) (lf 7600896314765679738910)) (node (node (lf 67623924949035) (lf 1125997771565187084) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353229) (lf 945853783786012708) (lf 16980353229) (lf 16980353229)) (lf 3195179) (lf 9150512897748741242926))) (node (node (node (lf 1269787) (lf 97867339808780) (lf 1269787) (lf 1269787)) (node (lf 118211393167559) (lf 9530015758) (lf 118211393167559) (lf 118211393167559)) (node (lf 13503584176538449985582) (lf 945853783786012714) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3473785)) (node (node (lf 15637749927) (lf 891803994342080550) (lf 15637749927) (lf 15637749927)) (node (lf 7583965201) (lf 115454224187412) (lf 7583965201) (lf 7583965201)) (node (lf 140204310421719) (lf 8560199075189475590194) (lf 140204310421719) (lf 140204310421719)) (lf 9297870667660967264284)) (node (node (lf 133053390684339) (lf 2416082956) (lf 133053390684339) (lf 133053390684339)) (node (lf 16711884953) (lf 84666959085594) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 9003083073541012045894) (lf 2105597) (lf 2105597)) (lf 9298140884738121613342)) (node (node (lf 4094124085) (lf 945866977925742604) (lf 4094124085) (lf 4094124085)) (node (lf 17114587351) (lf 945864778902454308) (lf 17114587351) (lf 17114587351)) (lf 3440961) (lf 8043618185729653817398))))) (node (node (node (node (node (lf 581671) (lf 9150666024534118629430) (lf 581671) (lf 581671)) (node (lf 8389107765) (lf 1107996566926999564) (lf 8389107765) (lf 8389107765)) (node (lf 778329) (lf 1126008766681628708) (lf 778329) (lf 778329)) (lf 3178821)) (node (node (lf 1270046982769180699) (lf 108860308766732) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1646665) (lf 7453376396575170412558) (lf 1646665) (lf 1646665)) (node (lf 132507191861423) (lf 108856349327402) (lf 132507191861423) (lf 132507191861423)) (lf 3244411)) (node (node (lf 1342104577880981547) (lf 1107976775717404705) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027432137) (lf 135247849406484) (lf 14027432137) (lf 14027432137)) (node (lf 1144050661371592886) (lf 9224281861844227407922) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 7527046286976412385308)) (node (node (lf 64324987412517) (lf 108856348934156) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232909905947) (lf 801725400631099418) (lf 52232909905947) (lf 52232909905947)) (node (lf 3252619) (lf 115462277578826) (lf 3252619) (lf 3252619)) (lf 9150368779262130241576))) (node (node (node (lf 42334217805837) (lf 8855419042361449857082) (lf 42334217805837) (lf 42334217805837)) (node (lf 8523341879) (lf 801718802353127438) (lf 8523341879) (lf 8523341879)) (node (lf 2105553) (lf 91264028852262) (lf 2105553) (lf 2105553)) (lf 3195219)) (node (node (lf 990895282853224602) (lf 945844441963970574) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1486246157188972619) (lf 9224416950041839468558) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16443662547) (lf 1126008766681628714) (lf 16443662547) (lf 16443662547)) (lf 5829873768000938803216)) (node (node (lf 61026184060971) (lf 1157555958064201778) (lf 61026184060971) (lf 61026184060971)) (node (lf 48933972369429) (lf 909835981346619412) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727731871803) (lf 13288128580) (lf 68727731871803) (lf 68727731871803)) (lf 7896044218846057807900)) (node (node (lf 12282388647) (lf 294924) (lf 12282388647) (lf 12282388647)) (node (lf 122610245001371) (lf 127553684439066) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293461) (lf 9224471026222716846154) (lf 3293461) (lf 3293461)) (lf 6863008545114027376684))) (node (node (node (lf 113261375897743) (lf 9371909869724328706120) (lf 113261375897743) (lf 113261375897743)) (node (lf 466993) (lf 945833992576598030) (lf 466993) (lf 466993)) (node (lf 136904835899593) (lf 1044926379994939430) (lf 136904835899593) (lf 136904835899593)) (lf 3162467)) (node (node (lf 1319071) (lf 1318932) (lf 1319071) (lf 1319071)) (node (lf 14765629642) (lf 91262015537172) (lf 14765629642) (lf 14765629642)) (node (lf 139104664576213) (lf 1126027458379579434) (lf 139104664576213) (lf 139104664576213)) (lf 7527055287578597376016)) (node (node (lf 1071953480082833550) (lf 17248632906) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 65427317907539) (lf 1071972167417741332) (lf 65427317907539) (lf 65427317907539)) (node (lf 2072701) (lf 1126015363751493700) (lf 2072701) (lf 2072701)) (lf 6862963501421172195358)) (node (node (lf 16711622837) (lf 344076) (lf 16711622837) (lf 16711622837)) (node (lf 6241820701) (lf 108856349114404) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 9224480053213180903534) (lf 3195173) (lf 3195173)) (lf 6863008546213539004462))) (node (node (node (lf 14429905055) (lf 9372026973210245202010) (lf 14429905055) (lf 14429905055)) (node (lf 2105505) (lf 1071934784022069262) (lf 2105505) (lf 2105505)) (node (lf 7181262891) (lf 9224317884044176670758) (lf 7181262891) (lf 7181262891)) (lf 3178869)) (node (node (lf 12215189671) (lf 1318948) (lf 12215189671) (lf 12215189671)) (node (lf 8781650092566125297862) (lf 891803990382395412) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69827109511255) (lf 1071954575231582258) (lf 69827109511255) (lf 69827109511255)) (lf 6641539521041959993372)) (node (node (lf 1466419) (lf 17249026170) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 801725399423025178) (lf 8120901717) (lf 8120901717)) (node (lf 9445881521099734106334) (lf 9076707920249398837318) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 9150422816960100646942)) (node (node (lf 103916399648923) (lf 130849266237452) (lf 103916399648923) (lf 103916399648923)) (node (lf 8523604059) (lf 1125997771565187108) (lf 8523604059) (lf 8523604059)) (lf 3359023) (lf 9371909855430677545006)))) (node (node (node (node (lf 1646737) (lf 9372062982216054931510) (lf 1646737) (lf 1646737)) (node (lf 12685107381) (lf 1108000964973576204) (lf 12685107381) (lf 12685107381)) (node (lf 729121) (lf 1098989367538040868) (lf 729121) (lf 729121)) (lf 3342661)) (node (node (lf 119857371906203) (lf 141302814277644) (lf 119857371906203) (lf 119857371906203)) (node (lf 128107668906183) (lf 7748542316153569624078) (lf 128107668906183) (lf 128107668906183)) (node (lf 1144046262788374734) (lf 557098) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3375485)) (node (node (lf 26941055131685) (lf 108862456250410) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033618231379) (lf 909824986230177812) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445145505848) (lf 9224317890641246437426) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9297933718055750565916)) (node (node (lf 134702859460787) (lf 163852) (lf 134702859460787) (lf 134702859460787)) (node (lf 67626072694859) (lf 8781451904489196240922) (lf 67626072694859) (lf 67626072694859)) (node (lf 3449251) (lf 127556905664586) (lf 3449251) (lf 3449251)) (lf 7822320299542938452008))) (node (node (node (lf 25840603766799) (lf 9298239979323086733370) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325111) (lf 1098956382188765198) (lf 12819325111) (lf 12819325111)) (node (lf 1925349) (lf 11140415526) (lf 1925349) (lf 1925349)) (lf 3342675)) (node (node (lf 52228882915343) (lf 1125988427059118094) (lf 52228882915343) (lf 52228882915343)) (node (lf 128656686547147) (lf 9003083042754686468110) (lf 128656686547147) (lf 128656686547147)) (node (lf 16577880243) (lf 1098989367538040874) (lf 16577880243) (lf 16577880243)) (lf 8043483056850111528976)) (node (node (lf 34637770743823) (lf 2105412) (lf 34637770743823) (lf 34637770743823)) (node (lf 64327135043605) (lf 1071965570347876372) (lf 64327135043605) (lf 64327135043605)) (node (lf 13946306040904549089338) (lf 1126008766681628740) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 9297996768450533867548)) (node (node (lf 16577388711) (lf 91262283989004) (lf 16577388711) (lf 16577388711)) (node (lf 138003407790235) (lf 137449289236506) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490073) (lf 134154512400466) (lf 3490073) (lf 3490073)) (lf 7896044227642150830124))) (node (node (node (lf 10035389090458612408332) (lf 9298276018015710412876) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1564849) (lf 1107963581577854990) (lf 1564849) (lf 1564849)) (node (lf 136904835670185) (lf 1107976775717650470) (lf 136904835670185) (lf 136904835670185)) (lf 3309923)) (node (node (lf 29140078370853) (lf 141297579278362) (lf 29140078370853) (lf 29140078370853)) (node (lf 100949364644900102929432590) (lf 108856349065236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641205941) (lf 16778215466) (lf 136905641205941) (lf 136905641205941)) (lf 5829873772398985314328)) (node (node (lf 3288719401) (lf 14094180434) (lf 3288719401) (lf 3288719401)) (node (lf 14564384979) (lf 1071984262045827092) (lf 14564384979) (lf 14564384979)) (node (lf 14020102025499227422780) (lf 15972810820) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 8043564129339985739806)) (node (node (lf 1531963) (lf 97861098684428) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 344100) (lf 14832853205) (lf 14832853205)) (lf 3326245) (lf 7600896323561772761134))) (node (node (node (lf 117659959279768) (lf 10805583892) (lf 117659959279768) (lf 117659959279768)) (node (lf 178126521434181) (lf 801718803561332750) (lf 178126521434181) (lf 178126521434181)) (node (lf 137454927306954) (lf 134151559610406) (lf 137454927306954) (lf 137454927306954)) (lf 3211639)) (node (node (lf 31338833174565) (lf 91270269976614) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436465229) (lf 11140382740) (lf 5436465229) (lf 5436465229)) (node (lf 1684415537923154006) (lf 7453376416366379712562) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 7526983236581629083676)) (node (node (lf 168229171789875) (lf 78068144259084) (lf 168229171789875) (lf 168229171789875)) (node (lf 8120901657) (lf 10335059994) (lf 8120901657) (lf 8120901657)) (node (lf 9445881518900173848766) (lf 9076743949046417866822) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 7600977379558972555294)) (node (node (lf 138001528610971) (lf 909835981346619404) (lf 138001528610971) (lf 138001528610971)) (node (lf 6375989279) (lf 127550328700964) (lf 6375989279) (lf 6375989279)) (lf 3277107) (lf 9372062977818008420398)))) (node (node (node (node (lf 11342651537) (lf 9371846811632964010042) (lf 11342651537) (lf 11342651537)) (node (lf 16980091061) (lf 15972810764) (lf 16980091061) (lf 16980091061)) (node (lf 2105567) (lf 1071972167417741348) (lf 2105567) (lf 2105567)) (lf 3195211)) (node (node (lf 1286173) (lf 88520215789582) (lf 1286173) (lf 1286173)) (node (lf 15638143177) (lf 9002920913168100835342) (lf 15638143177) (lf 15638143177)) (node (lf 13577380161132323012656) (lf 137447141310506) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3506557)) (node (node (lf 12617908397) (lf 141301337702442) (lf 12617908397) (lf 12617908397)) (node (lf 185823505596499) (lf 1098976173398310932) (lf 185823505596499) (lf 185823505596499)) (node (lf 9445854497302812229816) (lf 9224416969833048768562) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7600842270470639566876)) (node (node (lf 134152768102578) (lf 10334978060) (lf 134152768102578) (lf 134152768102578)) (node (lf 104576584825608357357895706) (lf 7453376403172240179226) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3358983) (lf 130855440597066) (lf 3358983) (lf 3358983)) (lf 9371927866530652176424))) (node (node (node (lf 5301854223) (lf 9150512912042392404040) (lf 5301854223) (lf 5301854223)) (node (lf 12819292319) (lf 84671925010446) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 7305712385186817523750) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 12819095695) (lf 10804871188) (lf 12819095695) (lf 12819095695)) (node (lf 44535388921869) (lf 9224480000436622770190) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007157) (lf 14093533226) (lf 2007157) (lf 2007157)) (lf 7526983229984559317008)) (node (node (lf 91277957943850287122137102) (lf 13288874054) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269854716114) (lf 945866977925742612) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204578791611) (lf 1071967769371164740) (lf 140204578791611) (lf 140204578791611)) (lf 8043735265026314502172)) (node (node (lf 3825639449) (lf 945847186716147724) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029609626) (lf 891803990382395428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293467) (lf 9224471030620763357266) (lf 3293467) (lf 3293467)) (lf 8855355984270085161004))) (node (node (node (lf 29139004497941) (lf 9298239990318203011150) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548465) (lf 7748380186566983991310) (lf 1548465) (lf 1548465)) (node (lf 1117020815994978472) (lf 9076689888258703278118) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3244399)) (node (node (lf 1368103) (lf 10805788698) (lf 1368103) (lf 1368103)) (node (lf 122609439695047) (lf 294932) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664330421) (lf 1108019656671526954) (lf 139104664330421) (lf 139104664330421)) (lf 8043492068447412797464)) (node (node (lf 3288670225) (lf 1157560358258262098) (lf 3288670225) (lf 3288670225)) (node (lf 14430134471) (lf 16509747220) (lf 14430134471) (lf 14430134471)) (node (lf 1153060609204125884) (lf 1099009158747635780) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 8043600158137004769310)) (node (node (lf 67624193450027) (lf 1044932977064558604) (lf 67624193450027) (lf 67624193450027)) (node (lf 14832804045) (lf 97861098684452) (lf 14832804045) (lf 14832804045)) (lf 3326247) (lf 9371783754641110941742))) (node (node (node (lf 10330573028833030774804) (lf 10804690956) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 5839069255) (lf 909805195021025294) (lf 5839069255) (lf 5839069255)) (node (lf 62129856700463) (lf 97861098684458) (lf 62129856700463) (lf 62129856700463)) (lf 3408249)) (node (node (lf 11879653543) (lf 91270270189606) (lf 11879653543) (lf 11879653543)) (node (lf 7583965261) (lf 4563746836) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672215) (lf 9002902918560800620594) (lf 140204444672215) (lf 140204444672215)) (lf 8043492070646436053020)) (node (node (lf 102266796671155) (lf 909805195020582924) (lf 102266796671155) (lf 102266796671155)) (node (lf 14564384921) (lf 7748380193164053757978) (lf 14564384921) (lf 14564384921)) (node (lf 1056889) (lf 134153707094086) (lf 1056889) (lf 1056889)) (lf 8043744273325080887326)) (node (node (lf 1126004373065261210) (lf 1098987168514752524) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 17114587355) (lf 135247849619492) (lf 17114587355) (lf 17114587355)) (lf 3350935) (lf 9150539922645040398388)))) (node (node (node (node (lf 109962438312080) (lf 9371873833230728282170) (lf 109962438312080) (lf 109962438312080)) (node (lf 4228341791) (lf 1108016358136594444) (lf 4228341791) (lf 4228341791)) (node (lf 2105565) (lf 15972810788) (lf 2105565) (lf 2105565)) (lf 3342667)) (node (node (lf 33537051025421) (lf 141296774184974) (lf 33537051025421) (lf 33537051025421)) (node (lf 58829174317131) (lf 9076743918260092289038) (lf 58829174317131) (lf 58829174317131)) (node (lf 9445818464106941382832) (lf 13288128554) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3408255)) (node (node (lf 1540269) (lf 141304022384682) (lf 1540269) (lf 1540269)) (node (lf 133055269994707) (lf 115454224400404) (lf 133055269994707) (lf 133055269994707)) (node (lf 69827377979499) (lf 9224443991430813040690) (lf 69827377979499) (lf 69827377979499)) (lf 6863008536317934354460)) (node (node (lf 65424767508531) (lf 108856349065228) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510733373595) (lf 9076689881661633511450) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490065) (lf 9003083075740035301450) (lf 3490065) (lf 3490065)) (lf 7822203208151649861676))) (node (node (node (lf 95668115996815) (lf 9298113886230101524552) (lf 95668115996815) (lf 95668115996815)) (node (lf 17114325151) (lf 801718802353258510) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642281) (lf 8781451911086266007590) (lf 66528037642281) (lf 66528037642281)) (lf 3473761)) (node (node (lf 270367) (lf 108860308766740) (lf 270367) (lf 270367)) (node (lf 120960239378634) (lf 891797393312530452) (lf 120960239378634) (lf 120960239378634)) (node (lf 68727329169461) (lf 1126015363751493674) (lf 68727329169461) (lf 68727329169461)) (lf 7600833256674315042832)) (node (node (lf 131404458746023) (lf 1126008767151816774) (lf 131404458746023) (lf 131404458746023)) (node (lf 134155184283858) (lf 1098989367538040852) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372081034555501002938) (lf 14093533252) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 9371927859933582409756)) (node (node (lf 12416639157) (lf 108856349114380) (lf 12416639157) (lf 12416639157)) (node (lf 6241869901) (lf 1107976775717404708) (lf 6241869901) (lf 6241869901)) (node (lf 3408159) (lf 137454926381166) (lf 3408159) (lf 3408159)) (lf 9298239971626505338924))) (node (node (node (lf 1243022086335823893) (lf 9150666041026793046100) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1515681) (lf 909805195020812302) (lf 1515681) (lf 1515681)) (node (lf 7449960523) (lf 9224281855247157641254) (lf 7449960523) (lf 7449960523)) (lf 3457393)) (node (node (lf 1324087980348211239) (lf 108856349065249) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 131405532717199) (lf 137447141048340) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298276040563618382004) (lf 909824986230325298) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 9371765728147973521432)) (node (node (lf 11879702673) (lf 17248977012) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571270) (lf 1126030756914511892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186634616894) (lf 7748542346939895201862) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 7822257243650597011486)) (node (node (lf 67623924949019) (lf 111055641018380) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832738461) (lf 1044932977064558628) (lf 14832738461) (lf 14832738461)) (lf 3244331) (lf 9298086850338686091310))) (node (node (node (lf 32437673631771) (lf 10805084172) (lf 32437673631771) (lf 32437673631771)) (node (lf 117661570236615) (lf 1071934784022282254) (lf 117661570236615) (lf 117661570236615)) (node (lf 140203907735787) (lf 11945787434) (lf 140203907735787) (lf 140203907735787)) (lf 3506553)) (node (node (lf 1044936280432255142) (lf 909818394999078950) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14027448525) (lf 127550328487956) (lf 14027448525) (lf 14027448525)) (node (lf 140204310192311) (lf 111062620389426) (lf 140204310192311) (lf 140204310192311)) (lf 9371657643955939688476)) (node (node (lf 133053390700723) (lf 91262015406092) (lf 133053390700723) (lf 133053390700723)) (node (lf 1794139) (lf 891797393312661530) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 9224444002425929318470) (lf 2105593) (lf 2105593)) (lf 9371927861033094037534)) (node (node (lf 4094124077) (lf 1044946171204288524) (lf 4094124077) (lf 4094124077)) (node (lf 14967038111) (lf 13288128548) (lf 14967038111) (lf 14967038111)) (lf 3473729) (lf 9371846809433940754486))))) (node (node (node (node (node (lf 144040721170446) (lf 9298239977124063477814) (lf 144040721170446) (lf 144040721170446)) (node (lf 4094009373) (lf 1044950569250865164) (lf 4094009373) (lf 4094009373)) (node (lf 778321) (lf 945866977925742628) (lf 778321) (lf 778321)) (lf 3227973)) (node (node (lf 1270064576834273307) (lf 111061479538700) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 57729259987013) (lf 108861181181966) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773485263) (lf 111055641018410) (lf 140203773485263) (lf 140203773485263)) (lf 3277179)) (node (node (lf 1342130966160048171) (lf 1107976776456257574) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 14027432081) (lf 137447141097492) (lf 14027432081) (lf 14027432081)) (node (lf 1144050111280234678) (lf 8560235103986494619698) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 7822194192156302082076)) (node (node (lf 64324987412501) (lf 111055640625164) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626341195851) (lf 7305712378589747757082) (lf 67626341195851) (lf 67626341195851)) (node (lf 3285391) (lf 8781596046065551425610) (lf 3285391) (lf 3285391)) (lf 9371765736944066543656))) (node (node (node (lf 1206988891270283277) (lf 9150566947541339553850) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 4228243487) (lf 78069889138702) (lf 4228243487) (lf 4228243487)) (node (lf 1712289) (lf 891803990382428198) (lf 1712289) (lf 1712289)) (lf 3227987)) (node (node (lf 120958896832669) (lf 1157540562485264398) (lf 120958896832669) (lf 120958896832669)) (node (lf 120410416455883) (lf 130851414065166) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662515) (lf 945866977925742634) (lf 16443662515) (lf 16443662515)) (lf 6420169578360718196752)) (node (node (lf 34637770743847) (lf 1157560356110778418) (lf 34637770743847) (lf 34637770743847)) (node (lf 64327135158341) (lf 945864778902454292) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827243630683) (lf 1071965570347876420) (lf 69827243630683) (lf 69827243630683)) (lf 8043618171436002656284)) (node (node (lf 135801968418983) (lf 130849265975308) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 130852219371546) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326229) (lf 9224480033421971603530) (lf 3326229) (lf 3326229)) (lf 8855256905078282829868))) (node (node (node (lf 10035389081661512728588) (lf 9298276015816687157320) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 96718788214909369626001440) (lf 9529753614) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 136905372803273) (lf 11140628518) (lf 136905372803273) (lf 136905372803273)) (lf 3195235)) (node (node (lf 1319069) (lf 2105364) (lf 1319069) (lf 1319069)) (node (lf 14765654221) (lf 2818867220) (lf 14765654221) (lf 14765654221)) (node (lf 139104664576181) (lf 15972810794) (lf 139104664576181) (lf 139104664576181)) (lf 9371765723749927010320)) (node (node (lf 1071961176731410574) (lf 1071967769371164705) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 65426781003847) (lf 1108000964973576212) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727732084797) (lf 15570108484) (lf 68727732084797) (lf 68727732084797)) (lf 7527046288075924013086)) (node (node (lf 12416524441) (lf 130849266024460) (lf 12416524441) (lf 12416524441)) (node (lf 8389369933) (lf 111055640805412) (lf 8389369933) (lf 8389369933)) (node (lf 3227941) (lf 9224480056511715786868) (lf 3227941) (lf 3227941)) (lf 7896026214343152943150))) (node (node (node (lf 12215107736) (lf 9372063002007264231514) (lf 12215107736) (lf 12215107736)) (node (lf 9445588753034933305504) (lf 1098956382188945422) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16846282987) (lf 127554489745446) (lf 16846282987) (lf 16846282987)) (lf 3277173)) (node (node (lf 12215238823) (lf 2105380) (lf 12215238823) (lf 12215238823)) (node (lf 8191291231262545068174) (lf 909818389160312852) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827109511223) (lf 1098976173398458418) (lf 69827109511223) (lf 69827109511223)) (lf 6715326497336932417564)) (node (node (lf 32439284441139) (lf 1126035157578367094) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973385241) (lf 84666959036442) (lf 5973385241) (lf 5973385241)) (node (lf 9445881521099734106302) (lf 9224281872839343685702) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 9297996769550045495326)) (node (node (lf 138001394393267) (lf 134148203773964) (lf 138001394393267) (lf 138001394393267)) (node (lf 6376087583) (lf 108856349327396) (lf 6376087583) (lf 6376087583)) (lf 3162419) (lf 9298140893534214635566)))) (node (node (node (node (lf 1384601) (lf 9372080996614564446262) (lf 1384601) (lf 1384601)) (node (lf 12685107357) (lf 1126015363751493644) (lf 12685107357) (lf 12685107357)) (node (lf 106390194915959185433296928) (lf 1107996566926999588) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3211591)) (node (node (lf 981886983952629915) (lf 2105356) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14564270279) (lf 8560199055398266290190) (lf 14564270279) (lf 14564270279)) (node (lf 1144046262788374702) (lf 130849266237482) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3391869)) (node (node (lf 33538124898341) (lf 141300532297770) (lf 33538124898341) (lf 33538124898341)) (node (lf 1522266157846528083) (lf 945853783786012692) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 113643749955257345633878072) (lf 127555295051826) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9371720694350722990108)) (node (node (lf 103366442524850) (lf 130849265844236) (lf 103366442524850) (lf 103366442524850)) (node (lf 50033349713947) (lf 10335322138) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 8781695125257353756746) (lf 3482023) (lf 3482023)) (lf 8855364989270316662824))) (node (node (node (lf 43432789811215) (lf 9298276008120105762874) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325103) (lf 1107963581577723918) (lf 12819325103) (lf 12819325103)) (node (lf 1990885) (lf 1107976775717437478) (lf 1990885) (lf 1990885)) (lf 3391829)) (node (node (lf 52231030431771) (lf 88521021014036) (lf 52231030431771) (lf 52231030431771)) (node (lf 128657491853515) (lf 9224443971639603740686) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846315731) (lf 1107996566926999594) (lf 16846315731) (lf 16846315731)) (lf 9371648630159615164432)) (node (node (lf 61027123585067) (lf 909835987185123398) (lf 61027123585067) (lf 61027123585067)) (node (lf 102762974726248130400632852) (lf 1098987168514752532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204713140459) (lf 945866977925742660) (lf 140204713140459) (lf 140204713140459)) (lf 9371783744745506291740)) (node (node (lf 9076653869361651925158) (lf 801731996492808204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 91262283989028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522841) (lf 135254024044626) (lf 3522841) (lf 3522841)) (lf 8043618180232095678508))) (node (node (node (lf 11879456911) (lf 9372081008709192351820) (lf 11879456911) (lf 11879456911)) (node (lf 1564833) (lf 1125977980355772430) (lf 1564833) (lf 1564833)) (node (lf 1117024664621449416) (lf 1125991174495567910) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3342691)) (node (node (lf 160531650773029) (lf 1157522971104264218) (lf 160531650773029) (lf 160531650773029)) (node (lf 114912858300559) (lf 111055640756244) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905641074869) (lf 1099009158747635754) (lf 136905641074869) (lf 136905641074869)) (lf 6862891440528599253016)) (node (node (lf 3288719377) (lf 17248698450) (lf 3288719377) (lf 3288719377)) (node (lf 14564384967) (lf 1099005860212703252) (lf 14564384967) (lf 14564384967)) (node (lf 14020102025498824769596) (lf 16375513156) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 6862999530218191224862)) (node (node (lf 33539064422427) (lf 891810587452260364) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832853197) (lf 130849266024484) (lf 14832853197) (lf 14832853197)) (lf 3162407) (lf 8043618181331607306286))) (node (node (node (lf 14362787998) (lf 2105377) (lf 14362787998) (lf 14362787998)) (node (lf 178126521466949) (lf 97866064740366) (lf 178126521466949) (lf 178126521466949)) (node (lf 1957999) (lf 137450094542886) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 57727112241189) (lf 141298384584742) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965263) (lf 1071947978161569812) (lf 7583965263) (lf 7583965263)) (node (lf 1684415537923153974) (lf 7748524321546269409330) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 7600770212876601507868)) (node (node (lf 168229171806259) (lf 801718802353078284) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564384981) (lf 1125984577425539098) (lf 14564384981) (lf 14564384981)) (node (lf 2105473) (lf 9224317901636362715206) (lf 2105473) (lf 2105473)) (lf 8043699237328807100446)) (node (node (lf 138001260109979) (lf 945864778902454284) (lf 138001260109979) (lf 138001260109979)) (node (lf 8523603999) (lf 557092) (lf 8523603999) (lf 8523603999)) (lf 3309875) (lf 8043618184630142189620)))) (node (node (node (node (lf 13490135185) (lf 8043699252721969889338) (lf 13490135185) (lf 13490135185)) (node (lf 16980091037) (lf 16375513100) (lf 16980091037) (lf 16980091037)) (node (lf 1826977) (lf 1108000964973576228) (lf 1826977) (lf 1826977)) (lf 3244363)) (node (node (lf 15944730714125) (lf 747686058359308302) (lf 15944730714125) (lf 15944730714125)) (node (lf 1044953874766045382) (lf 9076707889463073259534) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 111225898279995991730552880) (lf 909835981346619434) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3539325)) (node (node (lf 12617908397) (lf 344097) (lf 12617908397) (lf 12617908397)) (node (lf 120410953392339) (lf 1107983372787269652) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854497302006923448) (lf 130853829984306) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 8043564128240474112028)) (node (node (lf 134153036538034) (lf 91262015537164) (lf 134153036538034) (lf 134153036538034)) (node (lf 121510733439179) (lf 7748524308352129875994) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293453) (lf 134153975529546) (lf 3293453) (lf 3293453)) (lf 9150666016837537234984))) (node (node (node (lf 43433863667727) (lf 9371873840927309676616) (lf 43433863667727) (lf 43433863667727)) (node (lf 17114325175) (lf 9002704740385986658318) (lf 17114325175) (lf 17114325175)) (node (lf 16376463589) (lf 7453286337776762372134) (lf 16376463589) (lf 16376463589)) (lf 3375457)) (node (node (lf 14966579343) (lf 97867339808788) (lf 14966579343) (lf 14966579343)) (node (lf 42336231399437) (lf 84664811470868) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867093) (lf 1071972167417741354) (lf 68727597867093) (lf 68727597867093)) (lf 8043492064049366286352)) (node (node (lf 97318524477583) (lf 17248600134) (lf 97318524477583) (lf 97318524477583)) (node (lf 120960776315090) (lf 1044946171204288532) (lf 120960776315090) (lf 120960776315090)) (node (lf 138005018534075) (lf 1107996566926999620) (lf 138005018534075) (lf 138005018534075)) (lf 8855419025868775440412)) (node (node (lf 3825541145) (lf 11140382732) (lf 3825541145) (lf 3825541145)) (node (lf 9224362949183415074970) (lf 909818389160312868) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391773) (lf 130857453863016) (lf 3391773) (lf 3391773)) (lf 9371864818334892130348))) (node (node (node (lf 46731190542357) (lf 9372062995410194464846) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548449) (lf 91268994875406) (lf 1548449) (lf 1548449)) (node (lf 1117024664621220008) (lf 111061815083046) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3285391)) (node (node (lf 3154452519) (lf 17248239642) (lf 3154452519) (lf 3154452519)) (node (lf 131405532717255) (lf 130849265975316) (lf 131405532717255) (lf 131405532717255)) (node (lf 134705544077493) (lf 1126034055449444394) (lf 134705544077493) (lf 134705544077493)) (lf 6420241640352802766872)) (node (node (lf 7583703081) (lf 17248878696) (lf 7583703081) (lf 7583703081)) (node (lf 16577650899) (lf 16778215444) (lf 16577650899) (lf 16577650899)) (node (lf 2089087) (lf 1126030756914511940) (lf 2089087) (lf 2089087)) (lf 7379535385880762466334)) (node (node (lf 67624193450011) (lf 11945787404) (lf 67624193450011) (lf 67624193450011)) (node (lf 16980353237) (lf 891810587452260388) (lf 16980353237) (lf 16980353237)) (lf 3424553) (lf 9150485876150976970798))) (node (node (node (lf 1515673) (lf 91270269943820) (lf 1515673) (lf 1515673)) (node (lf 5839118407) (lf 945833992576860174) (lf 5839118407) (lf 5839118407)) (node (lf 69826438094895) (lf 891810587452260394) (lf 69826438094895) (lf 69826438094895)) (lf 3424633)) (node (node (lf 12416524455) (lf 891803990382395425) (lf 12416524455) (lf 12416524455)) (node (lf 7583965257) (lf 108856349114388) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672183) (lf 9224263847445717893170) (lf 140204444672183) (lf 140204444672183)) (lf 8855148809891132719132)) (node (node (lf 1089973376620331187) (lf 9529573388) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14564368585) (lf 91269800181786) (lf 14564368585) (lf 14564368585)) (node (lf 1056881) (lf 135253218738246) (lf 1056881) (lf 1056881)) (lf 8855419026968287068190)) (node (node (lf 1126003273486450842) (lf 1107994367903711244) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14967070879) (lf 137447141310500) (lf 14967070879) (lf 14967070879)) (lf 3375425) (lf 9150548929844295155764)))) (node (node (node (node (lf 24740957921293) (lf 8043735281518988918842) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523341883) (lf 1126034055449444364) (lf 8523341883) (lf 8523341883)) (node (lf 1810593) (lf 16375513124) (lf 1810593) (lf 1810593)) (lf 3391821)) (node (node (lf 85837127663781805736230924) (lf 891801246435426318) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 58829979623499) (lf 9224317870850037137422) (lf 58829979623499) (lf 58829979623499)) (node (lf 1153054011328954544) (lf 1071965570347876394) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3473791)) (node (node (lf 12617908397) (lf 1157552659529269298) (lf 12617908397) (lf 12617908397)) (node (lf 133055538430163) (lf 127550328700948) (lf 133055538430163) (lf 133055538430163)) (node (lf 69827377979483) (lf 9224480020227832070194) (lf 69827377979483) (lf 69827377979483)) (lf 7527109337371195686940)) (node (node (lf 34638307680295) (lf 111055640756236) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245066955) (lf 9224263834251578359834) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522833) (lf 9076870052035007725642) (lf 3522833) (lf 3522833)) (lf 8855220876281263800364))) (node (node (node (lf 113260302041231) (lf 9371900862525073948744) (lf 113260302041231) (lf 113260302041231)) (node (lf 516153) (lf 78069889269774) (lf 516153) (lf 516153)) (node (lf 62129453998121) (lf 891803990382641190) (lf 62129453998121) (lf 62129453998121)) (lf 3490145)) (node (node (lf 270365) (lf 111061479538708) (lf 270365) (lf 270365)) (node (lf 120960239378634) (lf 10334978068) (lf 120960239378634) (lf 120960239378634)) (node (lf 1675407239156768852) (lf 15570108458) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 7822194185559232315408)) (node (node (lf 131403384938639) (lf 945866983227408458) (lf 131403384938639) (lf 131403384938639)) (node (lf 134155184308437) (lf 1107996566926999572) (lf 134155184308437) (lf 134155184308437)) (node (lf 9372081034554964132026) (lf 1071972167417741380) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 9372080982320913285148)) (node (node (lf 12416639145) (lf 111055640805388) (lf 12416639145) (lf 12416639145)) (node (lf 8389369947) (lf 1125991174495322148) (lf 8389369947) (lf 8389369947)) (node (lf 3490079) (lf 135256305746036) (lf 3490079) (lf 3490079)) (lf 9372026947921477763116))) (node (node (node (lf 1243039680132481045) (lf 9372062998708729348180) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 2105529) (lf 945833992576647182) (lf 2105529) (lf 2105529)) (node (lf 7449960491) (lf 8560235097389424853030) (lf 7449960491) (lf 7449960491)) (lf 3482023)) (node (node (lf 100617059377319) (lf 108862456250404) (lf 100617059377319) (lf 100617059377319)) (node (lf 122609439662223) (lf 91262283989012) (lf 122609439662223) (lf 122609439662223)) (node (lf 9150688575524852891828) (lf 945853783786160178) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 8043618169236979400728)) (node (node (lf 16174686383) (lf 16510099574) (lf 16174686383) (lf 16174686383)) (node (lf 5973401685) (lf 1126034055449444372) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186097745982) (lf 8560199086184591867974) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 7896044219945569435678)) (node (node (lf 67623924883483) (lf 115454224400396) (lf 67623924883483) (lf 67623924883483)) (node (lf 16980353181) (lf 11945787428) (lf 16980353181) (lf 16980353181)) (lf 3260715) (lf 9371873826633658515502))) (node (node (node (lf 50029859676187) (lf 17247535116) (lf 50029859676187) (lf 50029859676187)) (node (lf 13826064583) (lf 1098956382189158414) (lf 13826064583) (lf 13826064583)) (node (lf 132507192090799) (lf 1071954575231434794) (lf 132507192090799) (lf 132507192090799)) (lf 3539321)) (node (node (lf 32438747504683) (lf 945847192018108454) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448521) (lf 344084) (lf 14027448521) (lf 14027448521)) (node (lf 1144050661371822294) (lf 8781560004074392862770) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 8043537106642709839900)) (node (node (lf 1482805) (lf 2818736140) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 10335109146) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105585) (lf 9224471024023693590598) (lf 2105585) (lf 2105585)) (lf 6862963506918730334248)) (node (node (lf 4094124061) (lf 13556596748) (lf 4094124061) (lf 4094124061)) (node (lf 17114587343) (lf 1071965570347876388) (lf 17114587343) (lf 17114587343)) (lf 3506497) (lf 9371864823832450269238))))))
set_option maxRecDepth 524288 in
private def p23234 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x197226ec4e1085e137232dc26304be03f22c6c26304b2045a1b2c3650cb6108420e833e86cb15fc2be83650b1a19da32dc57b0af2203c2be880d100612dc1b286770cb6257233bc5790afe20241b287fd0afa203421d89568cb715fc2be858d886a113a1b2c5790afe20242be880d06ca10f4009878686cb15e42be880d0afe20242bd880f0ade1b1c3ff865b0b1a19dc73d86dd100612dc1b2850e8dbb15e42be880d1cf6255c148857f10121b1c3ff865b0b1a175c49b8e7906da1b7400d8787000a03ca73dc1b903761e1c00d86dc9cf315e42bf88090d8e1ffc32d858d0cee15f4406856f0842107428784b5067d1ffe2bc857f101215bc212841d09320bd416387fe8d8f055c0ac878700321b1a73bc0c100e91a3e348868e8ceb0cbc31786749ceb39d41374581885616043224e758c1a17340694e738b96182e31a860a8b5f164c2d74e7184d6181621586051cdf1a0432245b99236223c08888e68b2316e42c886950a9d39b625881ef02f939ae217817c9cd3246c4ad812b1205399e0ed8e389ccb07bc0454e6381660232702c2b71c0939864818e5f800a24da386c18901a50826104820103fa1c32104c70304121cb272ec40f0aba1a6431b487f818e083c116826690fb21f443f8266893f15fc24f45f98bf2091a6ecc42b1bb2041a72bce57048d396e2c986429cb3163433b462f8d2218ba31fc5910c7e103a72bc5f70d331a6c34c4e5598320e3c6084e538112394631385b18cde16c2727c1dd18e93936258817c9c97113428c48eb88d60af2474c8e911d6099a459c4a9086522c645888b304cd23be47688ef04cd392611681f09c8f195c2ef4e4588ca2bfa721c2a11c83380c0844e3b896210ca718c4790c4d1a2631a86888be71a6c2f94e0f88ce10ca2b0c5710ac116de2b983cb048e027c2fc86910b6d37762bb84970cbf091c32e865f0bf9255631388598cde1a12318c69b0c61191e323842a90ab15fc2bd857910b211cc42a493184c609442348142921f109420e82c68c2318d430848a18592382a2c5c58b0bc504ce00288a10266119c2bd8579096214ec0e6853906fa03542bf826304a2123424782c90242050416e82e11262243c4a9c465124f0a94701810a8bab162c2ea492586aa01ba450c13308ce15fc2bc848d04a204cc233857b0af2096445081f10a7d2286099892505ba0b5c450492584a204cc233857b0af2107420a8259076212bc0f8853a8c97119c30bc57f0af2123223cc66f0c2d04ce2bd857908f204cc29f85390962192a3e5ce3b1245192e12c825103e117762ee80cf0b0a171a314c3270f8917362c585cc8b0f117c6f44133826638c41be847901aa098c128894f12a6050c21984b1124a372c06a857d0af2097c12884a90962249c0d7890b085604ac32587cb0b0e18a4707831492a711e42bd8579085e37722c0c5810b86034a2ecce230bb12546193894b862624ce13789159bf2188a2d0c6810b41234604b8086914f0d0418a480b897212dc402c16d1c6a0c4a400c6350c5516262c4842a897b12f43e2c42b0626162632581498cae18a2099ce31083a10541d88589094612a429b880b11a2254c0998005126504ce4aa81a112a203540b2825104be06bc131880105b205244538133122a07643e2480192aa068406a816504a2097c0d7827f10021424148894a900315fc2be8579101a201423888009017257471d80d502ca094412f81af101538fe09581069017256c1be880b0b0e192c6e5842a901715f42bd85ed0c5205ac40583128f9715f42bc845f025610ac3e587c90c9613942c38629062938f60ec8e148ba3037421585d10d06191a71dc1a112c11626718841d082a0ec41be84790afa15ec2bc853b039a16240cd81a10a02258271cc31502de38d631586350bdd16262be857902de17bc2c4862b129e0c5471a834109fd38de07780d09c6b05bc2f785890c560c541a08961068e24dc14182d91c6700044554e3188f215ec2bc84af1bbb377429d4e2f834238562158e1502dd202e25d84bd101538b604b80609143000400288a09c5706840b74e298c9610aa713c1851c36389606985e71c471a042e14e2192ba387e70d8e1d9c2a10aa70dc18502d938666eb86169c2f10ac0b68e158c96384e32b85ec9c23376c0844e0f89d2383627587ec9c17160c1524e0988560b2c3268e079c020a926eec1cd1bba256a702c2a31bf737ec1354e038bc2380631a861a9be3160c1514ddd9b96377448d4dcf88be37723cbc5810c0a09b23c2c57f0afa15e43cc879708e61e122c1cde50c2d11e62bd8579086211ac6f8853d128a107420a83b106fa1164218842d0afe15f446b891b12b604ac70082a50c26185430d85810b06162430285d10ca6178423c8dcf03b2248c0be819b01ba0014074893708a20d544ab831d087e0c8c136892c9c030b2416589371bff0d541414dfd854609bc6fdc6131bf31a043024df78afa15e41a984fe9beb0d54140801100d537ce1ab84fe9be3073448d895b08b23772014c0970051373e48d8dcf12b537be3238ded8d06183a6f5c5dd021137a62158dd90215379e33785dc9bcb16146f1c649085537862188ddf86aa0c826eecdcf1bb710ac6ecc5dd1baf19bc3244dd58d0617426e9c12b1ba3117c0854dcf8256042a6e6c2cb0549372e22f891a9b931094210827b052d) (ReplayFast.packedGroup 6 0x4840748ec29d9b3aec069819b0b8e039c6f38121020d3b2e1c781b903b2189c71c8ec99bce3b1e0cd810b0242039a762c2c904fd3b0e2ee81069d830ca43324ebf8b9617847594ebd830a3aee712816a9d7306940734eb79bf60a8275ac1a51cd93ace06781071d6303a409080e29d5f1424323866d09e139ce19383109c9718fc350484f850a09fa34dc2c905051a4616482a08d0712c40f7817a8d03200418846678b1206e2332c9330621195e1c781d9054a05bc2f8861c8ca305fc2c0464d896205ea321c17f02f506e61c7831482af055c0dc46418aea39ca2dbc0bf0b6d01d61b380748c6b15cc42745f58afa392a287c5750a1d14362ba850c8abb15c42ae455f8ae2157a023c0c3008d142e2ba850a8a9315cc2a4404d81860132024c0c3009101ce06080728a9715cc2a5454f8ae6153a2a6c5730a9912562bb84948b7f19042df45f18bea17c22d3c5f50b4d16d631a85b48b4b18d42d245978c6a165a319c6910c65187e348861e800f1a6c003463d8cae199a2d9c6570b65168e32b85a28c771a0c32846398d021992215c64d0855103e321840e8c6f18f420745ff8c76103a2fec639081d165631b840e848f17fc12340bd8bfa091a003c595000d012e061804a816302f40584eab88b63aaa3f1c5790fc51cfe061873e90ab1b1442a40a5818e0292029c0cb00a5028e06380a2893b15fc24e449b8afe126a33cc465054515562bd85548a3315f428c456d8af215b228bc57d0a2d14562be85148a2715f428940b9818a02e22b5c5790ad515a62bc85688acf15e42b345658af215922a9c57b0aa515462bd85508bf703cc12385fb0baf19e42eb4e5b82de17b40844601848e103c72d86008bef17dc1234603848e180c3004e478002291a4acc16f021617b672385ec8d0b02cc01f466f85c20a0a324c10701ae033a315c42b1c2a193432486350cde18ac342895906293ab6230846319553aae22f8ccc9d530d1c6ebc38d0cab0a94126ce310629052e2158dd70ca905160a2824d02953a9e22e89448f93116c3e445e58d361792752c19b02dd3a8e2e180ce9c1b000c45548578afa15e4280819b1c1920de1be8e0a8d1315f42bc87bf10ae10ec41b461b8a5a1a2430d4ea1801600f2706c42b0c9a385431a89291c19214e2be857910a5029e05980a701193a7e05980929d3b116c4ad4e9b86fa073471c4853895a20d60d485009067003c033478b8afe1e2c41a8441087a20ca41ac57f0afa214c21f88349d3315ec2bc83a70a7119c632b86708d0f195c3434e97875a04ca3c5c57f0afa1e2a737c3ad0a71382622e8e088b8710ac73785c28f2b15f42bc87bf10ce10f43ca48458afe15ec3df88630a422092421c37d062921062bd8579108a210428f88429d2b116c2ac82649d2715642964de588c20e4c15242658a5a379434240a784ca107412c80a68c1f1a0c30782789d230e4472147db90ae1f6c23988529d1f04440844e8d834a01ba745c1211bd13a261648e87824212424aac52d12aa0c523ebc43d087e1f5a742c0b300dd20762398de890371b142bf8579103611cc40e468b833638522f1c5e30a5a17d43454e83868e390e2c483149c1b18ac18a4df788c637a23f2c7d10a421faa3c8c4650af615e43ef87dd0f1f148428f89268f171e3c3c8843b0f151f262ac847a8f8f15f42bc87c90fca139c27287c68fcb15e42be87c906ca13a43f24def81660112329c6830ca5193e327842a92b313ac29647cb8f96240a494c5290a4a163248fc95b059624da48ec1df1bd1243e23286c69217119472147b9825237623d7c28704d51b2e3d785210f711b1623b84750f7d1ad636286cb006e1ad246cc02f00621d32469c39308c237c203ac0bf00ae06dc03a44c5898a134421948cf8846106410980a68fc70fd42b647c98f9238343f14305860a0f3c21444978aee125a466c57b038a132c28a48c3818e029a446c4ad0641213e105854c8b37103c2cd80b08f8706140c48b0a8cbb1974136477d895637da3b4c90f055d1676320859c8e7f056417d80488b1b15ec2bc8265083a09642c6890f014e1f0c427888f004a1cfa39ec4a10b2310d4219409f817e082c1e58591013d1cbe1aa80688e1f12846f7832309b11bf6387873d0e5e020c37e470f8e1e1da403f882a8cbf22344698097118517062528dde893312642e081dd03be242a2e0c91d03b224a22c9c5930b81126646688d903b6233a0dcc43d0372197c24c470f810201f43be46c383be0422357c7b70af2098c12c888f02361c3c35780250d851c3e01080230e1d240648089590342247a740c25904a211ac0fa47bf8af215fc12c8263023e16e43df4e7f8afa15e40d384ad0a0116ae33c85aa9cfb17ec1234e7b818201d40268e798b5619e42cc4e738376142c03a867d0b5b19042d64e67835a140204fc20b013d166e2dd86368b1f163c2cd45bb8d3616ea70cc4f30bd219b6341866c9bdf15f42bd8579094213fc28084db0682066c0bf8deb862238d40b5427584ea09b2407c937129e0d1c4b0480d871a399a3c3c92312c2097c1288786901309bc401ce7301a11ffe2bf857d01f611423dbc57904c6096408f85b90f6d167e2c9859e8ffb09e46f7842a8b0b16146f54787920606bc0d083648dbb181413746458c8a10aa363c42b1c320a8233bc26b0cbb39cc06744e18b1e)) (q (ReplayFast.packedGroup 6 0x246c0318121088311942bd85790c9e10ac2c58e0102163dcc15241718af615e43278e290b1605240858f730629018e4a28063050a09fc48d846505920a041a0857b0af2039c0cd817112460d544a78e151c5207340a48f0882e3066c1a0857d0af615e473f84b112c220dc29e817109b63abc4ae406380c60a1421c857d04c60944236814312b639a422087d70cb61e12236c57f0af2119c236848c888315fc2be826304a2050c73487e880c71a24142827f02a610ec031843904c6097c07e84410afe2594344825108da050c734878288db15fc2bc826304a20b842338141091d0da62c5810a80c7018c21d846d09b2038c12c8263022e1efc1f283690afe15ec2b7841d0016230c2dc86c10f7a1e7c36d870b01860be40a783bf045206ec105860089b310ec220825904c6045c03187bf08da0f941b481530afe15ec2b78425083a0b0c2dc87bd0f021b6c3da83bf01be0304179863f0f4e1a8411284e70ab9018e031800f01c9018e142868900c60a02236c945050a246c232868908563804798415382a615fc2bd894508da1364431838d1252253c4168807109a2582403c57b0afa15fc43487bf0a360964128850909ce257440384a509b605c40f944d98af615f42bf815308da21a43df851b083a10541d7886712c21424272895d10c212947d484d890cf107420a83af109b1df4344c689126d11b64a281530f7e0bdc48d43878a3e14842be857b1ef205b44ae817f0942136a17bc51f0a4211842bf85791ee2193c6f182c90b161b140858e8712b5054e4a282850876213448d886f08c20bdc2b7842b1c023ec41e3846d12b638740a984950cc21a2449b892d051618fc1c38f308d130a1c496446d88c2146c212841508de11b4433891f05ca3dc4344486788c2146c12c82511d8a3dc4152837d071a10cc433894f096607ca7d8c46108563804327858b0d8e1244164827f123d3a262ac84ec892311842bf8579054219e416489291e5e1242426c43b128a15f42bd8425083a0b0c447884d056e24b270ec4610c9e378c2c584791c3a15fc2bc81071d120a927d7c1db0215249e232857b0af214e429d837d039a249a41cc18901a11e362bf857d10761e3421e88389f5b11944ac4fab884a108414b4fa9883a105418b83ae9f4f0c9c302453f88ca14fa7d2c53b0a7207bc1d8453f8a7e0a820a5c14b0f91219e2be857910ce24a44184fa384c6094407281429f133e2426c4e99895e3a627d0c41d04b20ea4461808c9f3f108420e833f06393e7622d842a9f37117c0834f998afe15e416b848c9f2f0a147bd45e38bc6042a7cac00d007d3e4e19381ec9f230adc7604f8f88ba3e3615b86c68d8b379c23c810b0d8a0a922eec5dd02111f962bf857b0fc91f462bd884508e61f443e74f8b8d1e17f27c4c3230c0b18141364f879efe13ca3e8c4730fa1381e70385e09edf076c70a47db9ede15fc2be85790fb53e161c683149f070e3472147eb88e21faa7c0c4ef1eff19c47144e1d925204223f3ce1d02d51f4629087e68f9b1f443e64f7d86b60a0a3e8c57f0af21f443ea4f7b86b60a0200cc01904fd1f4623887d09ef314844054f778c8e18ec2214f7580ca010a6ecc12b1bb13b9e0888ee69ee70df40e6853c9ee3147c7054f6f8d8a15fc2be85790fd211c43f64f6d82223a8a7b5c2871ce13da6245856c848b030c31b85ff0b1e16ac02582451ced3d9e1e683b49ecb3d8401d82ac81f303e40724f6382be126a0a2c145028e056c0724f61847202e244ec89b113a10a27afc4af07560c7a774c1211dd13d7609080ff0d153d6e16582a09eb3076477e4f5787fe0b927aac28505013d4e2a5868f0bf13d46191837d063d3d3e0cd80e49e9b03947a5c12103362562345c68b01cd3d261d58f189e5b0eac7964f4785c237fa445c88b1112099a7a2c37d0cf13d0e25184d50a813d060d080dc9e7f0c9c2614f3d834205aa0b0c16109350dd6033837506b9395e72b855e9e770d0413e4f39871e378c215847910023b8a34dc69b03713cde1a082829e6b0c44799c28506820a0229fc53f0c393a9675280e69e633b1415243a186aa37fc14082ff07413cbe090810a87430a0478c828d07413cb61aa8f189e5712bc18f831d06960e820e0c1c10a2916162c285c69e5304242f6c5ed02d93c9e0e68e2e9e4b0c7c191826e9e47000c51c4f21888213c278fc35505013c761648dfe9ddb0a147764f1b80aa39da1d0c399074210a278cc4af06413c5e2338f049e2b03e40d180e49e270c0424d4f1182fe1372787c2a51c6338c41894f0d827e3c2e07d80e29e13210c29e4f0786560c42782c4a30b213c0e0c18e1302d914fe2c581068a7b14fc218853c9e0304c40834eff859609e277ec1a112b13bee148827e8b7f16fc12340a9859202a40224ef985220a0277bc32303d93bd6229844f03923bce1b985149de306140b54681833603a407244c18a1213021efc0c9018a01a20f6c681085507a60f481ed04cd085e1ef821711853bbe0e681089dd70c047754eed8d2209fa775c163093d3ba60cd80e69dcf378c6f381070242191471180e31dcb03a40674ee383720a9434dc3410d353b861c7827f05020b241a082a51c6206e276fc1091dbb034c0e686429db720042e54ed9827e038a76bc2e104fd3b560c18eba9da70cac0c38dea9da3066c767c0e701ca) (q (ReplayFast.packedGroup 6 0xa94090837d01ce14f40cd81a5039a3854491463b89222594031857d0af21df432084a9129e10fc27f83410db6248c31d895d03da0c9c49646db80c61df44a7849112ca12a448d85790afa13fc1a08641087e39fc36cce6902e11246248891a8c7701942be857b0e1d124636c894508c215fc2bd8425083a0af431d87b70a3e212c6f186c71bce11e4238849112b50f0e6f1847907851b664a284611be218ec4a246c186822284141465f83be042a031ce5f0cbe019403189568cbf197c48146af9c1a24da32fc0650ffd190603284a91c1d1236414807d0e75054e0ed895880cb01944a2842d0afe15e40a9848f02421234164842f0c82249c48d465b80fe1d1a320c965123616e470e81528c7724b415b888e8b63256c4b284ef8ab22582276c1a500cd135e71180d088f7170c068415391ce16e4032843f0c8a388c7728152887f3a9c4ad43439cb217fa0a9c06512b63a9c217842d084a10541318251128a054c172891f12360bd449389650f223e8c0a1819b0296258473f8f6f12450bd609080e31cd1054e4ad815312ca0194753843f1bc5054e4ad815312c20bd40328945085e15e4210841d082a146c2ac858d068611ec26b83af0f2a255c21a833512ba12dc42d44d782a625840328945085e11ec74a81cd04be096418e84ed02f6135c0cc44ed9246076c48d447b86fa0e34190894e8687256c032894508f60e341a1447b80ca3a9c714834102920c541a1c355129d054e03289451d4e10bc2be857909fe14043be83410336253c0a98f8312c9054e4a78065085e10b42bd85790a7214ec0a9837d039a18ea17ac8e700ca256c753857d0af20bd421a8957068625847148de30ce210fc4b2855909de1e640cd80ef01ca240a21fc065128a3a9c217842d0af615e429c853b06fa0734362891a87873c7415243659efe3a221a1c43500ca3a9c217857d0af213fc3be8341129e3bdc4ab892d06860ca446343459c2605aa1a1c57f0afa15e442e885f0f2611c421f88511b921e3217ac92d12b615fc2be843712ba115c14280651d4e19146fc826d065a231a032c065085a0bd47cc895a85eb24dc032895b0af210b42bf848d05ba3832153c58d0afe15ec3f587dc80cb10bc216857d0af615e41b289650a723a5c4818e6700ca0d944b286410af215ec217842d0a7214ec0e68dcb129e25844b288d71d2e240c1be841504a238a40a483150682203c14182a705b213ac05c8e151d1a248a153c58d0f7e0df4437856f1bc638a42d88149062a0c4c1a08343068a0f0c14182a70f6e0bd42fe8087070f1a3c31a436580ca253c1b288d7070e246a1b2c46f1d3a01944a7842f06ca248c23d849910ae258224cc46f1d3a15f42bd85590c8e193c714858d0cda17c40a484ed062a0c4425b892906462574788816c88f711bc74e842f0afa15e41a084ff12c2203c2ac86470f0e0a041418653059211ec090801301c50d96032842f0cbe25842ac865b06821a2414182d911560d940d2849886cb15f42bc826304b20d9427481170b721f0232dc42f0cb6197e2be85791069196e2378e9d085e25842ac865b02fa066c7c3465b882a1084032894f08de3a744b085590cb60d7421681cd12aa246c1be82b10c8e0b2416c865308f604c4455465b92c211bc13182510c8e19b4279819b1d0a051c455891b02621f1a320c42f085a15ec2bc8e6e8c7738e449144998002240a221c55912a90e1e22f807b0af2107420a825904a2146c1c881df076607d4415881d10890c5e0988de885ef0ea415740a590361f32032c42d00ca109420e82c705590196052842d00ca0bdc18b876885ef0964128842d1d3207cc217857d04c6097c18f83a909320bdc21a8191022e16e43d587a30f6612ec4ae42f78afa15ec12f8259031e137421b40a5885e0c841d4841504a20bdc05282d9050202e40088068814b10bc18e84d7086a12d419085790afa13fc15383a9085a3a642bf826304be09641288fab03ea045c0bd8499014a03f40d785b90f4a1ec43d4877f087e2402052cfab04b2098c08b841d014a10b42bf8415070e3d9403780df0b721dfc38187b10f5210fc32f438784b2098c08b857d01c6002c00785b90d5e1e8c38187ad0db21ecc3d480bf00aa0d84272864085ef10bc7cf406580ca0d542168e99085e096412882f709ae0c7c1d481f51cd606947304065885a3a64217825904a205ec0bc81f500ca3e8217bc25f04b20662031c65b128a018c21c84250842246c4ae8465125a0a5c1c382f71f4e253a17bc57d0af21b0417b8df312c10bde360891b08ca24dc2be857b0af2142442488470c8e10cc17b8ded12ca09e4233891e870f10842128439052e196c4ae894512361194031857d0af615e420a8341070e1b0427f89610a122124423864708660bdc31d89650886119c48f80e905ca1e2a360c91b0afa096412884ab095e12cc4b0896503e6248c28481db10250e1e1a0892d12ba15f42bd8579084210744a7880f0d120cd4193864f09fe12a4491883b107e20f42f8838712c91a26429880e8cb7251448d846500c610e42be857b084a108449682970cb612947c4465b925a15f42bd8f890842107420a84a109460d744078965075e2102273c34703d9136e27287fc89b30484220891a80c7018c3444153896215ec2bc841d082a3e92031c15312ca0a144a2827f0592) (ReplayFast.packedGroup 6 0x1c3e0888e2d01a61c2e2d185c88e0703f400e46db868201a2221c45b08851b6606580c5007d0a5e21180cb084e032414b801c8d8b032c06282d9007d1abe45283a911251a2e712816c8d13060c70b4679830605b2325c0c501921cba30bc67908ca39022fac423082e109c20f889d065222922e8ce770b5639f22d8c20b0a95163621a851108a914d62538178860714d42b541c3800a220a01cc303007106f60e181bd01c915fe1c883148afb02cc74f808b023b0f4c46141198232095408e457b88ba3d6a2bcc15905f6125a2b7c1bb06da01cc73c804a8a7700b411380b08a0b06ec285450187220c4a1bbc37706de0a02277c311122a09b2276c23707f613f42b644e985b20ab2247c1ab01cd0f462d3860c80a70f442a9403982ba00e4029423b8476123a26cc53d0a86128c2aa44c784fe0a0c0cbc3f1032d12f615b826a87fb0ff47b044bb871a3c3a24ecf8b0a9512661c6831289270f7446143098612127220dc13f01cd0b161ad806a85830b1420d82c0891f0ffc7b441c7838e019a1b8c3a71e31065e1b8819688ff0cb41364429818a0324276442186de10761fc8192881b118c7b743a1891e124c77580e286f70e9c1574365896205e219cc4f903810cd61b98516860b1024205840d0a42087c7a942ef86ae12ac18e41c9839217d2153c3fb046e13f42b4426788fe126a131c49f0936097e2a9846704b33c142aa425386f61462128c4c7042a10cc233855283f30f3c1ea831e80c7018c1d041f780c63caa0f4c06303d1065e0318304832b018c43f419380c610a20c8c06304cd029e0fb824903f102960cb8253032901961a3827880c7239c0318065124606444ad8dcb014a029c2518e2080c70194491891b014a018c2bd8579039a076429e83ad11ad0646052864b00c611ac0c840a780ca018c052846b0af615e412c82510a7214ec1d681f080cb018c052846b00ca38ea052c063014a10c4053861703230b747cc86ae814f256c05280a70942259474e864f0be2258412c8251014a029c25381f3032606444b2857d0af2246c49181db093205bc2748830814f259474e80a50862018c12c825112b6029c0e681f302e612b44b0825f1d2a052c1be82c90561097e09080e71cd1029e4ae896512b6097c0c8830b1d3a029413182511236076c49184ad12c2029c153814305de255c284814b06ca0b241a082830d110bbe032857f0afa114407480df11ce05d40bf847a854f064c2c68191061615f42bc8421083a1fb425b83350fc1097e4ae857d0af2064c418858d03220c2c210841d096e0ce441041938322259474e80a50afa15ec12c82510b62128425681f31236248c4ae81db054e246c4b280a50b6212b449181db032212844ae825904a207cc74e857d04be147c40584bd03261fc2153c82f0afa15e470a864f033617c4282816d068212ec0f64191814a25940c8894f095613bc4ad4191929e163405289650afa15e412f825904a2129425981f31236248c4ae81db1062064425c87f283ab12343bd41d180fe1cb2052c06300ca02940abc4690865029634580a5014f048475c8e68814b1a2c280895b12ca246c231886f0af215bc1318251014a07340ea81d102fa066c0d2814312061f6c26c82a70a421f7c17781570ba10296345850112b6259448d8463014a39fc4b085590bc60df403280630866098c12881a502fa039c74080a7028d029603280630866256c13182510286240c0528e811bde38ca345c50112b6246c4b2825904a2248c0f981db1036246c4b289230b73076c6fb450192b6259448d846304b209442dc892303e6076c362850102421a2a280c2c90a01176e36c87d28a03246c4b281db08c615f42bc810b12b2176c0cd86530a021f244b046d98faa147c3e746c592b6018c032857b0af2098c12881431cd21f543e9851f08660aa43e845b980c60194219895b12ca15ec1318259022e1b142c6855912c239fc4988e690b721e82362c06300ca10cc12c8263022e0aa42dc89651236118c36c8ddb0d891b662bc89290a421eea362c1091235196e0748ea2854f2154153464183b6385a31dc5f102d913663f287be8923200c136446d86fa229a220c32b0f8910fe1f7822b1cb91096115855e882b061c3f342f58e621dbc03e881682e3196c38241338dc21d24040874480c718ec248896500ca05c44a784af1c1e10fc0318065095e246c707857b0af2240c73481330756105429e89230f9607344ac406382e2253c17a8063034a37d220ac57b0af20eac0f7853c85eb248c4a2806500c612444b28171129e12bc48d8e0f12b610fc17a837d0756235c0ec86c51e3a254c2f581211d490bd6032849112ca05c44a784af00c637842194171892225944a28415084a10fc21588010372235c17a817112450bd62bd857903de3c220b8c91b09222594212843f11ce19147118441082a05c417a8f5d1dc910962488965128a15fc2bc864b08ce0b24212444189222594031846d0922259420a843f0db2246a20ac063092225944a2806506820a0c16484150946383c48d86411cd2110220ac06306820a0c164849112ca25142bf8579082a119c212c4d9091d105631d806306820a0c2488965084a105412f825904a20ba436d890302663a140d781990d051b6e48d8641928a10fc24889651bc611e4031834105060b242bd85790882)))) (q (q (ReplayFast.packedGroup 6 0x9842a9855502c203f21e3c42704c2120c24d426782a201f40e980cb018a1adc02380bb018e095c213841f04c20f1c0a781590e9a1ddc133849b071611bc24284830ed61dc437e84d905f20fac2a9855f0892392a24ac54b0ef50f1e0a8807d018a12543a883430176074c0ff8e7d0b56180c34b8257083e0f1c2aa84d508e21dca24ac0bb02a201f40e981ff1cfa16ac78d834288e3015c73b43c782a201f402380c5089218d43bd438b884e0984225849e87030be417ace77043b025c02641d3818a15dc2ba87770b7e1de20a8c3430196031405d80c704ae107c37a86ad043a054439d855503a6132c264871b0e6a07ec0da805906ce21b416686ff0b7e1cdc0ac85d0859b05542e841d3883e095c06381510e76154c2aa84a3018a1bd410e8343084e098439c81bb06da074c24f8737059a14bc17a81fb0e36134c21942f5818e032c35682fb02b20db40dd8575096a105c05d824f0c0619fc331850509c615b42378494859b031c06586ad04c2109c0a8873b06861ce40dd836d03a6127c39b81590aea107c12b85530aaa128c06286f5043a011c05d85430dfa116423583ef1232073c30186a30abe11c4705894283a7031c39c8575083e095c2a98555096a031437a821d01961ab405d842704c210e478b850f093619fc39b81590c0607f408b870882c3105c127852f0e7a1df20a8c0c5018e1bd410e80cb0d5a0d0c21385450402074c39c83810a7a0bd421c82cd02a2053c0ac87090e2e1cdc2418160859b151429e836d037615cc06380cb0d5a031437a84170176093c30185f70cfe188433185e50a1a138c2b6846f09ca377439b848109061ccc38b83ed005e0b34002813485eb15140dd836d070214f42b980c701961ab420b80bb084e0984127849f0e6e056417d86030cfe0bd42868ddd09c611bc2b642f58d2e031c2138545008e031420f85490a9a14241e3895f05ea12a447585408703011c4b14245895a05f427e888c83a7151402381d303ab14f44b141d38a8a108c20b825d049e074c2b685690a2a119c251854083a7031406481d4808f105c062824f0192146c023856903a6075627b84f500d9074e023841f04ae146c2a980c5018e074c0ea80830102149437d41d58a36105c127856909c615ac06580c70a3e075412284db00fe1aa417d82f10e521204390424584860db40dd841f04ae146c2a981d10ae60e2c1c080cb0176031c2138261048a18fc21c867d093e142c2a386010a3a01fc35481590e51147606580c50d6605643b141d58a36090c20b824f0ad611bc2b484e30a3a075228fc0c5018e1d9403f872a83a3031406381d08a3b032c06384db00fe089c354871105f6120c39444db8196031435982fb05e21d8c240875a8487031406380c90d9e01fc36941d58482090c1c58381018a02ec063842704c20db4122863f0872198424f84950ec601fc39441d38a36105c12780470ad611bc20f82570aa6032c06280bb084e098406481d5093e147c0e987610d9220a436f8827104a15cc10581bb06da056417d84db0b3e16bc30180ab03af1cfc04b8e7683a7032c06280bb03a6075c1a1807d0ef21dec35b851d0eed147e06580bb018e0324393873b0e721ab4368873703a6075c28ec5730376056417d860309b7198c24a41d58a36105c12780470ad2138c2b5841f04ae154c21c84db03a9139623780cb018e1ab42bc82f10e6e120439944db83be2462224c07d07961dea1a1c0c5018e032436a807d0da109162ba81bb06da0d0c28641d588de032c06280bb018e03243b086c910521c9c36f88270ae60f2c0dd836d0a1a19ec33e84e10af22094240881907da0bc431f4047883e095c28d85530196031405d80c7084e098406486fd0ae2075428f87610d9220a439386df07de0f2c29084db02a205640aa814f0d9620943c485db02c2127c224844b090a209c408881906da0be40178637048a163c04b804689b7031c393841f04ae146c2a988290796082c062876107de08ac06486df01961b242b880bb084e09843c382470c061a8c2b084e30f16209424f84db104e111c40882f906d6180226dc0c70e4e107c12b851b0aa620a41e5851d018a1d841f780c90dbe032c3648571017613941b688230c7e0be4178881109b6206413d89348f1702ec301866301921b7c06586c90846097417d85790c0210e41b68517104d1e1e062876107de08ac06486df01961b242b8842304ba02ec0db81b1037606d43c487fb104e1fbc2df882505f61e1c28b81c509c613e440f856110460d7c72547878872113424b88110cc20dac31f45bf884e0984224849e8a43107c12b851b0aa6031406386fd03aa147c393882904161d841f7822b01961b242b8842704c211bc24d882508e6056417d85db01921b7c06586c9018a1d8405d8261049e050c0a3802b0a421fec06f8789036e02f6025858f017914860d885bf0161075606280c70a5214840ea451f818a031c28f81d183a21d9a3c2c12b1eb11e0e1bb81928f0309fc1418285068213ba3bfc0c315b20ca45f940c3864e0cac56540bf8222033a013c0bf0186009a3bec5691e2e15b20e2c1c5099e14623b7c1ad08350bfe14082ff05050bf615782fd05611da60308749810205b23a3c4030ad11d1619384c08843117c21541f985fa12bc0fc84af1e32108418f473186520c4a397c4690561) (q (ReplayFast.packedGroup 6 0x3140258075018e0274026807d07c20f943af811f0df902f6062804b008e031c12b8427083e09842bb85710ae621c43b186fd0ece127c0b08554809b031402580c70dd201d4121842304ba0d9c1b1836b0eba1d7c3ab811f0dfa01fc28e80af009a145c28c81c509f213243a7875303a2081402a81b5044a16da026c07f0a3a03143b1809d01961acc130824f087211343a081b7009a16642ce85d70cc203cc24b80d508de11cc0a1874a815f031406586b3018e1ba4213841f00420b1c3ac407f884e098403f409d818a032c359842704c20bec17c87630eae01fe223849e80fb01d406280c700961ba41e080bb0c7e103c34a85af00ea0314063804b0dd20f04121804704ae107c03e84b50aaa18d40e8407d818a031c3748257083e16c43b385550992132c3ae874f036a11c2025c0750486032c06280bb018e095c20f807f07ce1aa402586fd0ae201f439482fb015e154c2aa84d9096a11ac04e851f0992132c391871907760d9c02c85fd117e18bc1c7832e813b107c12b80af0aa6012c26c846b018e01d403f8427017a031c03a807f00fa1ca41f380c500961bf42b880cb0d520bec20f8257015e154c26c824306da246422c8047017618fc350864f013a162c239810a817b0ef415e871e815f012c02381d4815b19f428740ab84ae107c23384d880fb012c023842704c2126c24f809b03a9012e06580c700ea01fc35480c5084e0984025872909360f1c2408711008600b4454404b80ea0314064804b00fa02b428f407d8196031c03f86a90e220bec2bb83e7048602ec1b6807d0b2a16ec29d407d818e095c20f83bf0e5a02ac2a9404b80fa01d403f8417018e093c025856d0ad6138c057851f017a0efc39680ab8a5e02aa05ec07504860db40dd80cb018e01fc35482fb02b215dc03e83e70176095c20f82610c0218fc33e850b096a155408b8208815f031406480ad84ce047c036404b8196031c03f86a905f615dc1f38243017612242458721005e02ac025851f023e1c941b1859a80970db402540ab818e095c20f83bf07761cb43918099898a1552025c0cb018e1aa417d81590aee02ec207859f009501f606580c700ea01fc3548243018a090411580ab044e088c37e87110e3a0f1c13387290a3e0bec2b74075818a031c03e87610132209403a822b044e1bf41e387ce80eb031c03e8727018a1d8421382610132209424d849f0136123410583cb08de032436f8075104e0db40dd80bd01961b2402380bb015a1bf41f7855f0d421a8c31f860305e2053c40c84850f9d02b621382610936032c36480c50ec202ec1e384810f9e20640a783ed05e2180204ec3ef0849026e12b841f04bd0266064807d0dbe01d4413836d037602f4063872701961b2406287610176056417d80ad0136026404e8e7a815b032436f80cb0d9203143b080ab0add026e05682fb02b21804123809b0b5a39da056c159015e02b4123859d0b5a075a03ac0bd00fa032436f80c70e4e032c36480c50ec2011c211825d0176095c20f81d300ea06dc0d881b50f121fec3f785bf04ce209437e82fb07de03f42aa851503921234271881107960dac21f40fd81921b7c0638727018a1d8405d84b5099e132c40f848d078a0d9c24e40bd80fa03143b08047018e095c213841f04c215dc2b8857310e2209437e848d0a5e096424f407580fa07fc0e980bd01921b7c0638727018a1d8402380bb04ae107c12385f90b5a1a3c0aa878900ea207c07e8555091a0f2c31a415580fa07fc0e980bd008e05520ffc0c50ec2031c11582230dfa099c3fd41d3818e01f439380c50ec2095c20f820304161fbc254848c82ab032436f80c70e4e032c36480c50ec2108c05d82470bf216b434781511022072407e881f06ce11c20a8c5ad0b3a0dac1c040fd896a132424683cb0a9502f606586c902aa05643c485bf104901f602380cb018a02ec063834302a201f40ff86b7017a1014205840906ce0d8c1b5836d0ee61dd43b5877901fa047c37e81d30432180c0aa81590e860e2c3bb4219884603140db81b50e861d4426781c883a7108c12e80c50d461a5c2ae84e30a2a12d42648494823f108c20b825d049e13d428b877d0a2903f606280c70432087c3aa82670df902f6062815100fa032c35b81ff0686011c12e80bb018e095c07e874302aa06dc0e986fd017a1ddc2bb82fb043a08643aa82670ef210f408f8e7b009a01542cc87511cb2143c25a8198823f0314063825704c2007c08f8132843b06dc0aa8247059a167410e40bd8196031435b80bb084e098424d8481078e1dc4021874d05e2236410d886b0179074e1a181b70196031403e86b702aa07fc05d842704c215c410f82cd0c06091c04b86a30b3a013420382fb0abe1ddc237849a81fb03140a8807d01961adc1a180470176031c12b841f03a603f411f81b1037606d43aa87790ea216fc3bb82fb04ce1bf41f584e309f21dd41f4855d0d4218fc22484a9899615521f5c0c5018e01f413386fd01961adc17d81ff0846097405d88cd0a2e0704224877b0a7a10e425a89670a961a4c34a84e10c7e156c2bc42678846105c12e824f09ee145c3be81c081fb054403e80c5008e031c133821b0432087c3a687550dfa037c07e83eb0912120c20b825d049e15a40d784b10a81120e2b1896287d70984127814281fb037c12e8257083e) (ReplayFast.packedGroup 6 0x9060028a84847f0a341a782808453172c0684225879a0f54157422388ca0a9210fca9108ca298a10ec933061d08661a6831c840310ac3058203040107e626382b082a30e9c0a881f9056108261e68192840b0a143024203868207b2100cf5504d907fe1488f7a83af0cf420c833a83ab38c415141d3850e18120e8caab08c22a420e7c38d08c21f120e5c19b0aae141a0e4c1dd072238e20e2c1dd072220120cbc2d704fe0a0c1568197056106de5318463155506d615682b105660df44a541b186fa0acc157417788c6178a0b0c4650cad0566230878e82ab12cc190415188d60dea0a7c4650541052e11e87468267072c129411f86e60ce208dc4b302f903f6259817a81e706f40bc40bd877210441db40bb8272039a057c1ad01cd02ae25681a902f102761fa856a81370f2c2a74099895e10ca047c1110b01020e22f8dd880ff116c0a5407585ba1cba02cc55909e5011e06280c7011e011c46a4055886a1444228404d849a0a8a025c38d1be1012609080cb018a0b2402180311125011e211825d0196031405d80c704ae107c064804700ea012404180810d9a1a9402586f70aee056417d804d00aa11bc02c86fd0156087c2a9855f0df61a7434f8699077e080434784e10b2a152c24b836d096a10e428c86f880b30154237804d018e01d402480830196031404086a500961bdc17d85770176095c20f805900fe15e4330863f077e0eec37d86f10aa6155429784c480ff01d402480830102015402680c7018a012c37b8047090610e402c80c70196031435282fb0aee0324366842304ba145c37c81bb018e031406486cd0176109c20f80730b5617fc1de82c70dd901f644f8005112d01560238257083e01542aa81d5018e01d40248083018a020420f82570aaa1bec10083bf009a032c352804b0dee0bec2bb8047017601642fe868f0a99016606380c501921b341b1836d0de6047c37c4055809a031c03a80490106032c06280810d4a012c37b82fb02b215dc06486cd008e02ec25a80550df60efc100854b0d2a18fc1b3836306da1bc437986f9099e047c37286fd036a0c1202ac04d018e01d402480830196031404086a500961bdc17d81590aee032436680bb04ae107c2a984a300aa132c26a84d30df21bc421981bb06da0eec297863f0dfa087c12381cf1231015620f82570aa6013406380750092020c06580c501021a9402586f702b215dc06486cd008e02ec2138261049e1b940fd81b500aa1bf426c821f08d6091c301859d0d46157c23986e3028e00ac39f82c302361bb4011813280ab031c06286e5083e095c2a980c90d9a14bc26286f100b22312026c0750092020c06380c501020324366841704ae107c12783e107ca0e241c283e30de61bf4377804d0ada15ac27e84fb01e61b9c23584330a82155426884d30de21b940bb805902ce22da026c0c700ea01240408083018a095c20f804d040207ec37d86e50aaa134c128404d809201d40418081018a031c1f286fd07c61bbc24586e30436121c23780c90d9a0f84379811f0df206ec06586a500961bdc17d8159008e02ec6ee843b0dd609ec04c82a71276039c0028908809701d4024808101060314063842704c2126c02583e507c61bf424086ee809701d402480830102013402580c5018e109c130849b093e026c37d8201077e15cc06580c9008e02ec31f86950a96015403e86f90b7e007203ec4b5018a031c211841f096e0cfc3784055896a0314063842704c2126c24f809b0df6097412b807f0df212e40cc86e4809b031406480c70d9a0dac1b686eb00fe1be2025c049018a01d40418081018e109c130849b093e026c37d82010ae611bc06586a501921b3402380bb080e0bc417c86ef0dd601f4242807f0dfa1b8c37c821f029e06ec72b404980ea011c06580c50176031c12b8427083e0984121804b0dd21acc05e804d0a3e06ec024840705f60bc43b1875b093601f4242826308de1bf43a581d10452053c1058e56809301d4121804d0a3e0db40dd80bd018a031c02586e90782032c35980470176109c13080490dfa0f9431f840f0d42015424d846f0abe090404e405580ea090c026851f06da02ec06280c700961ba41e080bd00921bf41f280fc809302f403a8243009a147c1b680c5018e012c37483c101760154207859f01961acc0a8875b02aa0f1c3a5814f006202bc0244155818a012c05e80750486013428f836d018e1ba41e080bb00aa03f620781bb019603f43594151817a01d4121804d0a3e0db406280c700961ba41e080bb00aa103c0dd80cb0d6601f407ec51d013b16bc2cf82f480ab01d4026851f018a031c02586e90782090c02383e107120e141f1875f0eb601f43b1809d00aa121c07e89630133158c04c40fd818a09ec16b87570876250204cc423082e095c20f835d095e150404c831e80ab0db406280c70dd2105c12b841f049e15b42b584e309f603cc23585410866155426984b509a21d3c282875d00aa19d2079c417084e0b941a9893e813b012c062807507c61d6c03e851d07c21d7c121804d0a3e0db40dd80cb0d66031c374841704ae109c20f824f087202742b6856b09c613ec286867d02a21d5c13d8f5708d61cf42aa8540813b10e402580c50ec601d406386e90782032c359804708de026c2bc81d1070e196203ec42704c2120424d404d817a))) (q (ReplayFast.packedGroup 6 0x3854711819b0e42033a396c62d0c1a0c9c28f455f88d6157a238c46b08e10e260bf83888e57117c6b941e38be6078a394c32904e91c9e19481ce8e4b0d1c18845bd955e117454c4443868e110a2a7c5bd0d1e153a391c3910c511c8607480e08e3f0adc6f8471d83ba234213ac64503da37e413a471b8e36359c2328ca48e37118c2308c968e331c646be845f19491c66231845b193d1c5e1c88d668b130d1c2bf84610b111c465f0845b17c91c2e0008a3c8e13304422d8c0a8dff11742308d1c8dfb0fec2b246fb871e18b430e8ee28df315640bb46f78b121cc237ac46508ba31fa379c4610c9d1bc61918e2c8ddb154c5e446eb88ba119465b46e9800228ea11ec23d0ad91b9e230867a8dcb118479c434f88b63a4a147c34f051d164e22d85928dc7384c22f8e288b3f0c9c2cf85248dbf000453146d59ca22342368c329055a0ac4159837d0da11b4e22f87848b5b16b465546d192661cc2367c2b7136d1b360ee85011c6a38aa365c3b1008d1b260ed8de31d921032360c18302d617c42d746b790021cc2359c2b713451ab63568cbd08b632da356c46308be36ca354c6a3194e118465e46a388c611946c546a188c6117c6de469f8d2e3ab4666469d8d321a6e230845d1b791a666cd845b1b291a5e23184651b351a560ee8ccc887b03ec21e4617856e044430b43bb864e0eea349c4770a591a260c286728c63076c34443498c620d2233fc1830b5e17342f884570cfb03640b5467b871a1b047c1467580022a6a0e2c1870389101620280d0859b0b3422b46738586193a338c2d91e6e3a42236c39103be3a52155c46d0555198e16c82828cc30a1479d45939c5219c402c45618ac202c42c986a28cb30ca43c0465788d622ca31bc31506fa0aaa27fc51109fd18d60008a428c5f12c4707462187260a8a301c001151918062358e3a8bff0b8477d45e3846215b21edc3db058d10065dc8001148901b603680af0bc63df42008f60832f11a40cb45fb83b207745e9409988d602622fcc1871801178e7be806d007602ba2edc35b0cdd175e0958ec28ba317342d745c3885e0d6c28145bf88ca3ce22dbc46503b20e3c765834105060b240b08ee912a516c60d182fa86d3076470a864f01b60da2036c1ad06b63dec072801b00d916be19485248b5b117c6ca45ab856e28221e8c189065a0adc1e84599822216622cfc5cd0be20a9a26bc0e909ad16761968afa8b330adc0af8ebe8b1f11941a24579954210d45544577826237422b8cd71086a35d216fc2df05a2064a2b7c15f0855131e0c184c68a430e3c2904569856e09ba290c45d0ad11206240816e888b1484222456b88ba119466345698ac6200434d8e0a8ac71174215455f875a0aba2aec45f0485156e1c887c48aa7117c1a2454b86522caa08fc11f1df115260ed816e803319bc170813f08363b6400c8f748a8f2cbc21a8b288a8b0a44770453b900219ca297ce53062507e636281f88a4b18b430683ba8a430ca41df42438652090c27e451f84de06c41894243850a090a28ec1dd194913a66508435193507e627482d903f1146619583128a2f000c52344c78c9e1f9c2e684c68a1f03bc239c4730c9d14367688ed4867b119419e40a9824202a2285c2c90089141614384fd8652181227dc27304d513e6069810102d913de23284f5871e10ac705880109cb09dc0dc44e198ce10d4636425f9002097a26dccbf086a332226ccc1f086a306a254c4a91b51134e5a98435169513466c684351b2d0f461e88e2c899f000c52144cb800a2eda264c5970b95131e34084568973343c21a8d18896f2e9421a8ba8895310d46d6414d829a17ea24fc0ef017d12760888ece89370ca456a44838652120a24bc329064e2d4a24ac003144112360ec848b82221a2a244c18503062c0a241c3271605120604485b50bdd11ee0c180d288e7173422b4471875a0ac222bc18301a111460028bb2889b353c21a8d46889332545c981d919d5111e646845f1a9911160c1825e837f039c0df80e2887f0764084443d81ca3d2c071443b9d5610966de8463198d107668b845f18f9104e0778838881f06b4072440b88be170a204c32903062022203c1830fcd0fa60c4832b07d11016385805e87d73b6c41c43e980be1c2c41c43e78c9e0f962e6883887a30f4413743e388be32d21eacb2d1d2a2cc21e5c3f31ecd0f1e2e5815f8c163804776826a823f3bec07d80e301ca047c0af43c18b960efe305880107773cd413643b986aa3be21dbc4630c890e2e14384630c0907561c781d4871303a4068438781de11ea1c0c45f0c9d0dee7148e0b029209dc18a43679d9e066c72d4363885e10b427e85430a720844724430f845a0c3a1a6c42f06990a3e1478280869b0d2c1bb831c868b07641a1c64f1c2a162c763433d83b2387a19cc3391526117c52e433b83b205b219cc45d08ca2992197c2b105fa10720e3c1a3038e0392187c22f01cd0c162088413067d0bee07b80e485f303ec072415f84f6057c17c42bd857a28b40c18a7085f309ec22b8301090a126a17ac60d04dd0bc606882cd868a17220afc15f08ad0b0e2e685f104b10af60c2818914490a9e0c28258851b0d0477c426788ca10aa131c38f03b2201212fc5cb0bde096606880e91e9e05aa129c4650f8909460d28178849b11142814247839a03f2121c2030501) (q (ReplayFast.packedGroup 6 0x7de6ff8ddf06aa018c11f83f303d20bfc1cd80c682ef077c0bb40f781ea03dc06241e9863a0f2c19041c386de0d720cbc38d1c15064e23581f8832305f40bc830f041a03120b9c42f1bbe0d5403e401f803e0cba0b8c01f07e9054600f82ea8283007c3b14117803e0b7a08ac01f02a1037e00f819680c7007c03140cb803e07da064c01f03d1031e00f8192818b007c0c8407d803e0a0c1f982ff063a0d34104404d88c20e34026405783521d7a021c233008501261658de4808f03a405f40318222161405f402f88c2375a016c5b511a100960e6817f02f5008619484ee803f037c00f887b018a00b400f825d04ae098412780c900d20d04010864b110e21e443e887511121194011c32903d9008621481c3003f00b401080470846105c06580c504ae107c130824f0192007c03480670d6207c41da8429004a05cc36c803d0476050c23387650a720d7424284c5067d007e130824f052e10a40a0841f084e00b415f81170042011c0e680cb018a031c00f88951132228c44d81110c2e0adc35d879b02e2242c0468048803f0324062802d00d20d0414b8261049e10a40a0841f084e0afc08b8417003e0b9c174864b04f618f40178023086a250c20f8423066e24ac48c82b70252253424b87d8805b0084023824f04ae0314063808d03ea11ac1578427083e0b1a010c0cb018a09841278297085201f4010803d0c1200fa010c29708520084325802d000a0a5c01084290c961dd4016c715113d008606280c90db6098412782970852050403e842304ba031c12b841f01920cdc08a80230042244c452888b1182238c09481110f3a1b5c02b87008043107c21183370a6e0df4000826104ae045406580c7113221cc44a889b0bea0444010821c8047098412b8115083e108c19b825d0196031c12788ff11da21dc47a88b111b60ca40888ec100431c1c01086be803f032c06280c700461ad4016879b003e1c4a016c02d00621db203ec297082e0314063841f00fa0ec473283ae80fb0a5c214864b0ed601f4127825d04ae0a5c214826111de192c3b3407d8c960b9444182e500fa1194325837d0196031401e803f02420b24152861d0b161ddc08888de85cb001414b842910ee0a5c214807d06fa0b9436c812108ca0b24152861d0b161ddc08888da85cb0314065803c80fb0a5c214864b00fa192c2148770852f248406fc0df0a46192c49a40df8a46192c17280cb018a03243558067052e037c01e4297818a0324291806703360b94325829701d21a92172c6b90a46192c06280c907be1aac033834106160b9400188a886170e9c1d4819b0616032c06480fb0d4e00742f485ef050a37b42da80030d5e1b6416482788d5f0df4357887311221c7445646b982ca095c127804703e21ac606280c701191a9600186a4859b060c16646a59122225435282cc8d57148c0b2825d018a093c06483df00ce0d5c0d746a782d605bc0e68047074e1a9c0c188c903ba22ba353c25d04ae098412788e903ba232a352c8910306225231ec25d01960984064870281bf037c14b4523929a0314064806700d20d040cd85230c7a011c1be8e39062a18b42f8816b0d4a22bc0ec88b48d4b060c472463d82ca095c12781f08a470314063808b1d360232017c417018a031c20f864b005e02342918e0f075d00be1da862f0c79009606280c90ee5008e06580c50d56008c01780250d6200dc35c402f8196031406386a7006e1a92011c0c5018e008c01780210dc11aae35580210ddd1aae06580c70d7a0094355477788ca041a3bac003112d1dce0d480668ee3000400188f88ed724bc00288fc8e2b000447c46ef818a031c38a802d0ddd1d9e002890c8387070c43b43b5882e095c20f824f07691d9606580c505c200fa31ec41704ae107c127863c876b07d41da80468d97117c78046c59c0e041a31ec1f10d95182616e81428a6f000400288910d8a22ea08bc25704c2045a172c41701960314213803d007e04fc1724523882e0314063841f07620ebc29b808a89871834304860b0be218f4215816d0a46130a3b1c15b01ce08e40c84555856e37f22a8c5510aaa0e641eb848482b703940ad80e68ec303d409b80e282ab15b43f183fb02a91c5e0ef81db16c9092e2338f12833308cc117824b049206640c78633894e05f211ac23500d5079e0f3864c8bfb17f45ca87171ab917f62fe8d6f07262e5a2fec38f071a2e7a1cac5fd0c660e52183c307058d0cce1998758838b0cac0e2413d827a123a0bdc4a702f50fd61e683f503251d263a483128ca7194c5b78b6b071a2da2329ce5507260e4460342eb8f060baa242c4b3063d0cbe112832e86030c042428f62813f016c04f46158c2a194c3e4475d83f61d723afc4ad02f91d760d985f68eb706940704759894a0c7a197c36f065d0a8e15b82a28eaf0fdc034459d864e16722d6c2d908e10f7617e83dd058d15ce2b585ac82a311ac0a8409f8ae6027a361c4630d85197e231865e8eab11946b0443f88be0e042c5843e8ea71194765475183b23eb23a7c2c30a491d360888e5a8a3f18b4306851e8e97118c085474785b209fa3a1cbbf0002293a3a0c34704d31174165842b03da184477f82690d8d023e22f808e8e7f0014616473b86fa1cc239cc46518111cde0028bae84bf097c398473588ba13d2399c2870e5f0d1c27747218c8a) (ReplayFast.packedGroup 6 0x39cc07682f30c461684711863900c2017c3868f3f0792081c1b580730b521a3c30f854d039e0aea1a4c00508f90a7614e82d7800a27c214ec34914320fec504829d06820a0c16b807d0a62285a1fdc27108f90a7603e8a170a1210bc1938e730c4a188c336863909e213040cd81a102fe0a721a4c35b05060fec16bc42b069227fc16b89c5084228521fdc07d142e11342988a08853f0b1409985c2853b05e44eb407d931a0fec14f89d7053a27c425a801f134a060c03e842d136e03bc0d084911f2e2862216c07d03360a7c4eb829d13e22694072847d01d20f1c504407d853e275c4d2818307f60a744f884b5003e0bc4360816b141217a42f7807d0cda182c1a0835304da3c8450c43fb853a0fea14fc29d053e0fee23e8a090652263214fc98d053a27c432089b708fa2824216829f13fe13340008976853f269414e89f10c8226dc23e8a09096a007c07781cf14360a7c0bf868307f50a7e06888090b96388c4008645053e1cc21fdc9951e720d2623289c4853b269425a801f085e0a1c1fd8a09053a0d0418e8323131a09b430685cd0be200144db841708aa275a14ec005136e0a7425a83fb1412007c4d2864113ae0d244c6429d896a007c14385c50b96388c6f6860b0c8a09e414e87ae87f70fec25a801f134a0a1c32089d709560d1c50c840f01d226341948183092112ae25a801f09be263223ec17313e10d260c180d308ae10bc14380ef069211f42f485ef0c161ebc1368323063a0d04307829d856610b4164829d055a27fa23ec183082e05b408089ac8693115c077864f0be2105c4db417188c611844df409d89560c7419084350e7a095404e8511066211f41a4817089a712c40be85410a7a119c27641e78aa208540f3449383de1a0c2af83ad0926024207ac3471d21038607a80e0897314c4215444d86a601f2133c18508ca19ca00fc26709c2136c00f84d109b2113432582b708f615c425c860b1c0209ac139814e8973172c2f084b7817e12a675883b088f70adc232825902be03a42f080e302420ec2133c01f09a2113400285710c960adc26d846502be007c13384d0878f174422b425988ca0adc1e380be803f136c216801f09c200042bc81f9000a15c200fc01f096e190425c81d909b211ec2698f030b91007e12c844d003e12a4269842d0652147a12cc42d04b215e40fc85710cd60014270466b8cd6190425c466b8b9a11ee26d84d90c96134c088847a84b317c42e684d90002138432084b904b2060c269464b942e10d45084641834a03ca051c0a307a60cca2f1c5e302f107c6117824903e103de07b80e2832314247c040f382b610bc079819085b70b6c063463f90723b6c783463d871e0e44682463b83420b32304c1dd0c7517e623184651a7114862908c8e8a330a340f643eb87d614622fac21f1e71140e3a48060872f000453c4237872e031a04ec51104aa140c11b809c8bc7096c0be44ff835a01ba195c4b50655012e230804a8977118425d422b88c23aa2058c22b0161095625084fe842312bc12a40538422014a201c4ab079908f6201823c8b3b0e042c586ca8b2b06940354239847208cc033427b83b209ec085458594c61586523811112ed0fbe088808281630fbc0584523802a019a171c4650d8908c601f82e304610cae291832b065a337a29bc32909cd0b4e1698cf50f862f5a26aca9114f60adc4bb444f95aa04444c643fb800a26da1a4c293089d078e0f185f685a70b4c0c18185165d0b4e2fc8acc848b0d242ca423185a6031a0c6c3fb0bc5015e0d484ad00ae08c4219418b83160634062415587563d7c34181ef1cda13547a1853d046e119c12281548a63182c40083ba89f70e4436a8500858f1b0c0ef827a844f0adc27d86c6806f089c01b42bf858e0afc65c4523961e2c541938b088a0f0e3413240538a62014a249c2130925115625981a508a90f960c484c101de0f9433544df850e0082266c2d9036911560bc811b04b70834187815b0999058e12d8ef3085a08940b18454899b06f4062449783061da2243c42d0862137a225c42f0a0613340bc44298502006c07244279cc63a7c10788c2832f11840cb4423850a0c9c3cb43f78276123a1f9c4630c810f3e2578e0e87670fdc1f983b3017a00ec1e782ac87e70fdc7b043cd86a60dde1908303863a0a0c17f83f3079a0ddc063423188620a0c28383ff0462121c181441f800a327220bc18304b1038609b80e087eb189c23c8f3087bf024c046820f09250f2e0c281111d750ed62848f76876304443bb436d82563e6a1a8c2b71d6d0d3623584a308650cfe24781ab0472019a19bc46119ad007e21783a9003e0c82197c35706aa359200fc42f085a0ea400f831e80fb10bc03e832084ab0e9c18f403787de00dc23b85608493092412a814686170fcc174420b800a2e6204dc20b01350c260b1844b06110306060836d0c7d0bae5fe8c9d05cf04444f842e586a21d5c2e04225885a3bd20a8c2fd06aa037c16c82d5063608940a84235871a11940ed84bb0626189c6f388590d26042a05cc23501710b7e0ec8ab6858f1674644832b15e90afe2418c90852f2cf40c18d0084f717842da808684c309840c181891a2509865a781851621097658c818516bd095e08889b6849f1b8c0b6423f96da26540888b7e84770fcc141421d816601a2104c11101a5))))) (q (q (q (ReplayFast.packedGroup 6 0x2a541e580d9045103b600080ed03c6296400281b50bb2082c0fb8a5b1e5a297a0fbc15512da298415b80ef0812288a0f1c00114b2078c0028a5b00c6297a0f1c155000a296c33f8a2282d7173406c80d081db00040da8a5c81d7060c194819f0b9617bc22b80d301da03ac0b5419f8c162004137826d062207dc189416b82d605b40cf81e283ef0f841de836105e60e520f3caf715f612bc0fb415582aa079c0da85d904161a0c0bf8001043e0e1c55044d3865215a20aac15503cf0004537415583ce00040da85d90416055454d81b5043e10e453d862f003e0c9c26a86dc83cf000453181b50bb2082c553868302fe175c4bb41559e920eac0aa81ef03ce134a2ecc005000217d42a68a8682fb0d940be817f039a03442ec810a8d7f1194085467583ee358a17ac2b705e917d60028675036a00045488a87036a17d235ec62f1b1d1aee19483271679140e0c18502852f2cf414b8e2c8d5727bc1d88d5c8d4b001464c4561868208720dac0050ac206d232bc001147d186e52080df149118065e280df179d06d60da8e468ac306d423581f917f9152e000896e836b00142a581b50326037c000856101062a9a2a5c1b503261b7a2a3c3ef169906d60da861b05d634942358d7101de033c2e6854b0a3d06d6352846b1e0a10e430d85470cae06d42b845478d4a11ac782861b05d615c42a38d7519e23af40d08d768a8f11ac78284390c0206d66928547064e06d416e8d728a8f35ec16e86d10a8d1a9617580831939112e22f844a8c3704546b4800103262a6a2ebc45f02221a9406945bb81d23db22b8c001150d1546194860e88a7044408480d3071307340bf864c83fb09441c4875a83c707f40f140fd88ca044415b80fc861b131c55c4301834a178a125c1a50835058e0b1824a8417082c5c7429b88ba09a2105c30104162e842a88729157d01961438f6b05360192134c2cb04d209d41868e0a86032e642b88b8e823f03ec785811f05223bec21a830108a515c65d085510ae115962638b8a8417082c5d1425b8962069412d420b971e2e8430d820b0bae2e942dd8b990aca3daa2ebcba10c3616ec215860b06ee3c7c2e184a5050a2e0423f8ab884172e8c5c786ab04162e842dd8bad16fe175c379858b0b762e2c2268fae8baf12cc2eb46b99d16039a35ac3810d6337a42e686af839a03441acc17f02e905a623081db06b2066c0b485e70bd6388c6f380d11d623eba1acc46101ca039c074812101a217647d74247856e04446ed8109048e0d62355c61b17451a9e0d282f88c372e3c5d084af0aa2175e2d08994895b118430d822288470c9c1c684610932188c21183f486430b2c0cb42078642081a126c185064e20120d4c18302d5015e25681a906b63dec1268056889703bc2eb432186b606a42258056813b0d5c04e832084570b2c11546a58bb238fa349c19705923cdc7c2463f88c218fa347c2b702bd19ae71481490519192e1a08f84851b0a347c2463f868e3e0a30fc4a50b41183e15b86dc8ba30adc3d745c3885638046ff835505920a04111828506fa1814191831a8b7711842328b828b530d5418145a1856e37c47a886dc848f05fc123420b84162e3a2bcc34708ca3e4a105cba116ee154410585718856057c2b2c2b713291216191837d0909045e08b82808aa311945bf454d895e0dda299c0ff01b903ce0798e3a87fb019c1fe806a834f12b40d385e284530c9c0c283bf0451081e1ad820700ad09560c183291bd5027604e873d0a660952181c4a50606170208bc11704fd1476259837786aa0dda288c1db0e9513be191837d063501560718f6300a90f6e0d682f885fb04c42c342af855e0bf41ed44058306101218dc35506350ede05f8e23076d0d2e1658f8c845b08b40f9420d841a07ca08bc34b022d0ffe1ff856489c316ec05844db973a36041c88d6c840b081413f40b9817201a2260c4c109b61a545bf44db83b607645d644c198fa346c0ef8b8a84b7094412d8e4c85ef130417b42db83ba05b2167c2cf05b513362668c770a3a2df2266c4db099a077c67b44db970e076c5cf44d9812e0b1a182c3210636129418244cd83ba076465244c188620c7a25aca090222304a255c5e10b2e00a2248c0ef0c7511f6675855919c911360908f0a886f077c21b411d81663a7c045817504260472224c001189d10de231839112a910be090865e873f2a7c0008c6482f305f41068178846f0e7c11b442d889210b40ef81db170910b67278b7a80fb01f44cb412998ea29b40948c3287f7310c0008a7687f30e041f2c1110b9a162c75940fd84de39d4303817f1bce3bbc07e436b8bc20df43058f2486b3034c73a85cb064638047a284848693003c03542bb87f200fa14fc00112e10a7619683e484770d6411d420783520a7a02fc9e300be275c32082ba82030c9c397407d800225aa039c5310841017e03e84b5086e01f44c6818700be01cc4d282f903363b543f381011389017e4db805f13c501ce103829d12ee27144f180730577017c4db4073840e179c71182bb134a01cc06880e901ca038c76c819b0242285422f8958857701f425a8439086d0a762f7807d000627c423e8a090a62278a103c07d1c36269203ec9e300fa285a039c9a5030a007a02fc29d1422017c77c82d680bf01f450b8349141226941a0898d064e0624760863f09de) (ReplayFast.packedGroup 6 0x31e428e8c96824f00a40da806319f6357c6c1817319521af422f89fd02223762054c38f03b21d440b080a909010416232845d193619bc660410386be0912014c0290206009c082846504822632082c103138900a60148103820607dc6468103020a07dc0778027056e102457f410583ee018c65f4103800a049c077802701da06d40aa81890222127c7b685c50b96171c2e48dd51bce384c08281d902063d040c68d370bb634820c6c0ed036a082c40080ef004e2ce41948405062201c42b0410582de036c0824189992e176c657863b15f105560938027036a146c0aa849f07de172c2e48947129234d42d288011c262cec1948503033d049e03181b51b19009e002802681b3119406c409d81de027206ccde30c8a379c7118452813b11947b64027804e06d46468d3303ee278a042c0110439009e04e832900c606d40138c7d010a275c23282b702220362042c32919da33ec4e883c1093d009e07681b5044a0934013818d04a5009e1128027005306d44ff4027836a018c07681110106078c08883290056025c387817f03120d94326819b039a09bc077849f0cba17142e5828505120a2c6ea85970b6a3b5c06e8027005223440428949024e0ae41c2859a84df134435e424d844a03b41ca8465065206d40c687c4844b05544e2832901da06d415b894b031b0e3c0f1409d831a02740318af5163e11940778f6d1305084e0778f6c83cf3ce4105418d813a018c0c68b1115e603bc2328f6d130106364c680ed036a06340f1c1170415063615b838f1c8a37c204ec1b51671018e0768063013a058e7af83ab0233398c1ec842681af02cc7ca40cb800a321204ec005013a058c07680cb01ae27044c489d301d7060c232816a81af03ac06b8d2319122c742ff81830bae34fa06bc1f7193217fc77d82c901ad03ae66f8cef18f617fc77d82c90231032e04e816301da018c06580eb08ca063412080ed03c6113c04141e3930a17fc4c7418d81da03ac4e6898108ca0ca428c89ce81d725fc4dd824108ba26f42ff89c6819707dc06540d984de03f430640cb819631d464285ff1df60a4477c8c8f05920d0422e865501663dec1be80931e4e324a065c2b701960ca413786070c1a11e42f880d9030619f420440d998ee17fc77d86f50d21032e57b85ff1df62c041648f8e813b058c0768063036a001428d807b01d6032c4c389d1030627ec4ee809d065227b42ff83bf08422802065c51b00f603ac06c8b1b1a4233740c185ff019503660c68d5d166a33e42ff818301b1063608880b303c6020c0c641e38222027406983290b9616944008061012a1cec046418d831a060c67685ff19fd063659285ff167503ae48b8c8718f2329c48880eb15f1058e0768063022f07bc34180b30afa084c73240d98bae361a065c5d71a69027657c8b25130e17fc2eb8b3a80c7001406c80ed00c602742ff8efb05223be469e82d1095e045c1a980cb07320ccc1eb80a302c60892051c539031a150204ecd2500c703b40da820b03c60364031809d0bfe3bec1488ef90592028c08b83530ae60e6419981e703b20cf47178dbe83cf12240b540a381ae076425a85ab121502760da820b01b235a42578c9d03b2119419e8e2f1aee02746ba406383c6028c0318efb059203b42ff80d90dd6035c25a80fd0c3a16ac0a741199a16274c09582b7022214fa06bc6eb1f1a2702051c1b50416078c06c80a301ae0f3c08c824d13e1046621c89bd03ce0f4427440d79932035c59340fd8b9a162c32440d793de0a5c15b811101ae00a426480ce814706d406c81e3077a12bc051846501fa33cc4e7812b056e04441b6836b020d03f607e89f08147082c4de81e7056e025c1e88ca101460bac08c82c10e090ef606c8d68852f27bc35582b7022212aa126ccf101fb03f424283bc845311942d041e381b206d40f181b501da0a5c0da80d90452020c08889fe8453361c257867483c7329c0318c9681b3001406c81e3036a082c07683e104523c5c126833d0bfe34a2126c46503b20e3c1268f391ae908a623281d9071e08a41fa85451b9e349a1fac24d1b9e36e2114c4a303b2373c1148d7287c303640da820b01da0f842ff8c9c87c30f841fa852119090fd61c783f508ba18a42a28ca087eb333c4a882b7138d0f862518c9d0453151422c859081b300140da820b03c603640ec80ed04520a5e2ff8d608453373c50081110106365206cc1b5190e06d44df81e3036a082c1f08d6102ca1aec1df85250bde169c14b822901b23bc21f0c4a30b2211641208af886db119408882a31c060db21c3c3470ccd078e00283e1070e078c0da820b08ca151469243e1870e06d469942538652094a1c3c1b50416078c1c38005071e119437b84650a8a2caa1dec4650546184c30e8e230b16114a1c3c005036a03b41c389fe872b06d46b043878222358477d8ef905c20d042b9802301062cea1b0c2b712a10bce2b58f3883c703b40da820b15fe05540f18c75071e00141948cf10e62188c6fc826d050a3b5c37a83f483c706d41058c8d071e0ca44a582b700be18bc2b987c482ab06d465540ed81da06d40aa800103c611940fb824112d105ae327816b0fcd09060c1847301b21f9a0fbc11108ca193c7b6858b01ae1dda0f1c24103c62a3c4ba80ef043e3db20f1c1e300c62a320f1ca7512ea04440418a931e2e)) (q (ReplayFast.packedGroup 6 0xf2140c0b906aa19bc201806b1df2153414c828104150c6e5918d5b1a9612445fb42818d3610b418c86451c5e388c6a48c93093e27a20bec69b02f901a61aa8281050602e4009801101c600ec034431997e22f0c3698bf4862f00a45e1430b9bd2382c090850a860b0adc487417182e2272a181c45f08c617e406f8d5685ff1a5c06f86a0848f1194123413982721c220b4c16905fd0a261448bb685ff316422d8c5c830f07740c342fd8dfa0ffc14142ef88ca118c68242bd88ca118c6d341e383c632a215cc18d178d0a2e19b8cac84df119434c4267856e234a130cbc315ea131c63a425383be373a11bcde91c5216cc0198088830f369420a8b4082ab0b3459f40f783be15da05cc51d01ee02e40aa80df19f9055605c80df01ee055453a8a43030e094c54c8355050216a41428a9514520af4145418781ee02e406f8155148615342d481d104c1055605c80df01ee05545f48355050215342d48285182230340c38ace82ab02e41aa8281050a16a407b81550a9a08dc06f82b903b609ba11bc0df04cd05560aa80b90a360a442d480f701be32b40c2869f0ce5055607b80b902aa037c2a68237030a1a5c339426f84de000462d8e1b0bde182c23f8ae685730004614423781be16a46d2415581be153465840b981720d540aa415188b60ae205cc35506ee0bfc78f8dff08620b540a883a9017208da174c2c900fd05561bb82ff1bfe055418c828305fe0c2a168c00117610b060c182da8573076c18b42a788c63b9a14bcbd30bf60bf2148c4630d91061e0c3828b88fe0cb4261428983062b9a137c0011881099e0008c5c84c31a2454a425d88b61b22129ca530052290a126c465191909160ed8dce81ef153407b829903a203dc0be8a7a844b11942308c9483c7118466241c188c233620c6c461184104ce14c813282b3116400f8432827311742308c22826711842de40f7800201aa062c0c5027203da035c51d00d502e61bc80b881b30adc2b7406b8a9a100c035813301b216a478f8dff050a0b240a5817d19d233ac6738c750a120ed43228e0b01d218e41be80e501c60c6c0cd8121064606440ac84be829711942308c82826701ac099814b0b5232545fb82671ab1052e23085a90d922f0c3448c90826701ac2d481330296182c0be846519ae3c7c142847f160d052e2f785cb085611945e982a719ad01ae2a6840300d631cc626813388c205f2035c18d00d61184627406b81b2193c2f8818d077216a45d98c33189602942848355030a3bc40cd892500d6052c09987f909d61fda0c6c17d031311942308c3082fb10ac700860b06aa0a046ff8285059209b427782a4824f0594093415182a237fa07cc0f90a2503062ba80c082e7118431040d9877203641aa828305020b241428cc5191611841a889c282d3118422e8c7081b3147406c414f8bba03b6088805e81b303b40a7835505060b24140828502d20ee45f686b301b105a61aa828105060b241428465077205a46a58351142505a61aa830304c205a20aac30505d1053e1dc8c4508ca170a07cc515038203e2093c18304b904160888e2681ff0e6c19940ed86aa119478f8dff050a0b2477c89d506a23382075c0eb00522f7c0da81e30b7e0272075c00500522ff206ec2b71ed503666fd814e813b00a460940638a7606e2014c063036a036404e8ca9000a027406c802900c603b465984af1936270c6ef835519160df4082871e813b00140148063036a036406e8d83095e02740768d5f1bbe0d541d5866f079a082c6c786d31b21037600280d90052018c07680dd02c607dc50340dd81b202740148063036a082c0ec8da9095e03ac594898b1bbe0df430b8b1e81b3001407f80dd01b206d457c40ff81fe037406c80ed095e02740da8b251bbe0d541e683ab0cde2cfc10586d3167503fe01481b501ba036459a40dd800a03742a680d9165503760148cb5000a0364077809d005203b40da846501ba38bc323864f1baa03f407f8f4081bb03741058b47164e02161ad80851ef5013e027803c81bb11940ec85dd0222262206cc0ef013a06d40c184570922172c2d280dd01b2049c002832f1e920554105412781ba036401481b5194d036604e80ef08ae17247098491030600a407681b50816049c002832f1e920362093cd891b0e00142ed8d5c81bb027424880ef036a03742578127000a05cc10583ab1e92377c1ab8ca282e7115c2e585a5030605562a68ca305de1bc44de412781d6027206ec09d092200a407680eb000a32ec64c85db1efa3dec4e086eb05920a141a88c8881b30cec105409d800a03642a6812701b233c428e8c9d01ba02744f840dd80c635c206cc0291a12049c06e817300520364505805f0c5d0376093845d02aa03bc0be81890896044406e854d139d06260be81890a9a33c20c4c17d0a3a32720bec15501de049c22e802902e6112c08889d301bb12c4095817d033603742e785d31c46379c06883891ba505ce0148cb482ab049c22e802900c605540b984af1ae214746ef837d13aa0db4670417380c600a46d441559966326c25783551bbe0c741be8323138615546454127805203b40da812702aa05cc28e839482e700a40da8d8482ab33e46768f4719fd049e0938029036a0554077812b0896117c08889d1096205f40cd80dd0b9e174c7118de701a20e240854155994e) (q (ReplayFast.packedGroup 6 0x118c0b540f9940a2a5c6c883ef0bfe367a04ec0c1005203bc04e8085140a0edc6d340c18052068420681d6813b00a4000809f153101ae04a805d00d6027469b406b80ba0254052806b0063005c60380291b161a8c4fd81db00620fbc0778d871b0617fc30140a580ba302402e809502fa029406080f9195e07fc65440f981de0f1c59c40c18052068406080f91df21b041a08b410b262cec2ff8001145103e60d086c1166d03062488af8814b0174643409d813a07fc698409d963603bc166819b1ef60044162406b80ba2c6c0c18095005234e406a84e303423cf403585e90bde3be43368801068213cc18a85290a4e38ba04ac05d18ae0174604809500ba02742228b38813b0174699409580ba05f203bced10795017604e809500ba01dc06080a503ee0adc232860f00960ca456e40a5818200d403b805d012a0274232820b014a090404f8992818300d403b805d012a0274105811f00521194052c0d5000225ac4bd832903da02141a0832c813b025402e8077013a047c05240ad81de0962052c017013e283a04ac0a500ba025403b80ad08c205c415b80c103c63be41a08ec1160d03060c6846101de0f1c58340ad8856380405682410652073c5e940ad960e25fc1c682a2814b005c02e809513821aa406c407d8c1601f204ec0170139025603b805d006a082c00b809d0052035424d8095010a0cb41a08665056e266204ac0010052291a03ec07d09a6288202ec077014a03e402e80c108ca03540b481db037602b404a800103d20cb41a0880d005e06841648efb1a9107a6540897103421d320ddc01717d634ec4ef8ef9022204242ef835b1c2638ac6a1416988ca005c6a28d4b1df23bec000834105922a0c32a85ff06fa0d6c6ab8e9f1ab604ac0e68efc8183119404f8bf70a1e2c8a02ec0a500ee05a402e80ad83fe02141cb405d81f20894052816901f201dc0f4805d012b2fdc3358bec80bb07a46458ef91df60d04164802f0caa356c4f58b2306fa0dfc1c181a103063b4c0008f3d1bd62a0c2f485ef064a398c33685a51c02025427882a100ba06ec15a80c1015905a607c80a500ee09b40f4800102d109b603b80a501f20894714814903d210e418d8f8500020d045e180d504820cb451341e9802e32220b4cf7d010a0b240cb8a8281f301dc0148bee814b00d45c7407780ee029407c89b7023f0adc232842b121e182c164884f097903e603b8c2c816f04442ce40a5988e01de03b80b7014a03e408f8168830f0ca456d416988ca03644d2411f81f211942cc8445131903e65e6844501f211642308433023e128c583411f890605a207cc0d9098e2632026c38d056e3814799804c814b006c03b80a517de119413589e2814b047c5e1826108b210cc00b8c93044a322c2518c91030a142414780f9014902de00b81e9016e268406c8465030d02de0f480b704da1664140c017141109b600b824d81b227020f4c01717d607a400b8465191107a600b84c7163901de03b81e908ca30b42328bcd049a09b42d78e4484db17342f884171c8907a60f4805f01b2311a0f4c1e900be03645f7426b8c9e3db42c584a883d3017c06c864f0b9a162c25b8c8c80373dec20781ad00360b120c3c017179102de00b80b6806b00d40c38cfc83af1b045a041af83ba13ea0c4c1dd04c9061e0d7818703120da401a8caa830f061c0eb803519562ce42d781830b9a17c427c41d7806a34ca0c4c189035f00d46044189806a315c1a284c715f1061e01a817d802e3612013c45d0dfe2f840138c3c806b01dc01a817d1dae19bc00c8285068206e43118df9030e3ce4232826b056e27120c3cf3908ca089418b8c2482fb0bcc03b409f8b72036c2064077802e34f400b80b7002e0364504403580ee00d4021814b1e7100d60be8077030e00d479c81890002074201ac017080200d40d78461072607747be8f7b05920a141528e050c2618646fc85b31c261a1c136808705b6386c04f852a806b005c0d7846103ba00d452a8e2f153900d60ee839308c200d20d7c017073d061e03b81870d3e3ce20c3c017030e2a7c23080170d92297a0c3c1af030e11840ee80359c52382c2d98035011106be1c98187802e1aa400b8345197905f603b817d030e06bc3728a82835f3ce42308448830f005c1fd417d80ee05f41128f3882fb005c66f80171a8a11843648c8882730b4451e40b988ca2f3203bc07701720e3c09c8f3882d312243a7413988ca271415b894b06522bfa05ccce317de00a462385b7191901de00b80771a1102960eb82bf014a1fd203bc017182600a400b8c6100ee02de2328cb480ef005c034c4c71685010e68480178a3a010c05c840306aa01a41968077174202e4201854d002e01a402183550cde3be403b806b016e04e46818bd91a0233ec14e8b0c827304e46078d9f1b46369c0c2845b02d504e60b4813902fa116c6c78491167505f65a084911b2505a60d081871c5d005e03b80b906aa100c034832d002d02de62e8c3702d207741448e1680ef0d5433180b880d734dc6208d3119ba2fa42488b1a8087147405c854d06aa19bc0be806a802f153425285c1063a07a47b3827d016e0b944928077002e010c0d7406b81720d54201806b01aa0cb4337854d05022e1437f8ceb07260f0a140c0b906aa100c03580d505020cb6059821d1d0a01dc00481af0466) (ReplayFast.packedGroup 6 0x340d7c1a5016620cc072405b80b606660068145834a3ae40a2830f033205d202dc1bb00b600320bbc177030f048475c405b80e62f1c02d815d894e0c02039c1f908620c02013c1870a010036011802703760034017846b03f201cc5e48a4501ef12d42ce407380e62fbc1218ac70842126c1df407388be2f3202dcbe900e63032006c023001a009e00b8bfc801b009c5f2800d16ca2f6c1c88711159206ec5e0805b147a03dc5ea86b70bc1016e338802e804f078c01381e1035e10040f4805b02b906be0f181e1004e1bb40f4805b0aa62b1a02dc329035e266402d896a83d32b2c51f805b178507860f18027052e293a013c1bb005e0b640f18023018217ec0f081e903d63df40138c171c5e2ee2013c391004e07bc56386d315b507be19481af0d9a26a20f5cbb31efa0c620f4c2d905060d0474886ec83c3078401741e3801a2db20e7c035180d06ee0118bfc80b70e4422d80f7026217842ef827b1002384c189805b05b5061e3138859069d057656280011441009e3158bbc801b008c0068299004e2b345eb8c0517f62f1411a832917cd04e656283291765004e0c38bf4801b0034009813902ba1ba45d7415d8e86076c0a88dcf1471004e0608023002605745ed8ac904862f520aec15d0d9206ea0aecac71792090c5e1401397ae30145e2815114810036011800d039e004c16c81439bde1a140ae80090472050a0ddcc1917ee157456e401380462f5c6028bc5048a2ed2006c00d180e2b3c5f4832900462fe40f18c10801b030401181e103760b64141827f06820a140f581e903b60b6413f800d00263d3402041eb97b62b240108bd483d32b1c5e480211785078e1df8f9c8377008c0f080c1037507866028c1917ee2b740ebc2d90cb1073e0178bf883772f5c3648bc4803b01e400e41a1872638220c5c39103ba110a0afc3f1075e10641ae4023983a008c5e6414786620862011cbef00460b2c18289a4823315641c9815e81b33a7c73180b5841e0c3c0f94023816a133c05a80d917b2132c22a802281e7046418f40d9816a117c06c820b03b200141a18bb681b302d401181631822097426540b58a2e02d401180f308aa0362079c02301c2045405380d901e604b61ab81ad0692103a079c0e1022a117c0798be517c6156408a8be501c21c5c6f481211e16038c2478bdd0026159c143881481e7117c364855316dd03861d480b307be046417b40c386460df43ac40b597d202d4011845508a102d62288023022a2f5412e8bf68047008c60e40a188e200ec0be40238046304a037c45d09cd008e011829b17dd008e0118271014202d439b8bc3034a000c51d806f08b203cc06040a1804609c405080b5834e03e2050c0230142036422f80c300df069413880e100de02d4094877f04e904a60c585348187117c3948494815f02cc03740a18142069c22840a188a22fd422f80a117e6030c27340a1834a09c429a8003147e038403780b50315008e5e6802308be02840578729159102be050845f000a04b4094845f015e04846f4872905bd04b6050800508be04a43948ab715b638f40cd82f915a6126c39940a197aa2d9c2a9845080df019c037807900120aec1ae40238142117c0118729159d008e002845f00462b245d88329023a139c5f14023800a117c011811d02531ca4562411d835a02bc20781a102b6003c19f8146804700140018271004604b45de811d016618940be866d177e04a40ed819b088605a41be8411084d008e22f80230e522b6a011c45f068e06ec0118a20837709c4059817d03622b740ed844306fa3a7c2138e630822083c0b481ab03e506c622f8728828f02cc0a340a197d2000c0028a3f176602cc0be80a1034306b4419840e82fb157c1d683de81432fd45ea827117ee076c221837d1d3e109c7318411014208b40b441719bce11e4111837d1d3e07340f786bf02562ee41c68bbe82d302cc1ba8e84823b2b145de83290e49011605980450d0a05740a181eb046604720afc1df095904b60028f2282530d1c02c41238ab210da07ccbfd01b300145dd40c18182308c22f8bd28183118c22d8bce815b38a40a483290e6206c436e40a59bce197a04ec00517f90256400869280ef0444794406b842e08f429e405d92e2044403b404b9d3e02cc11d83af07a6022a01ac29902ca0172017c03119fa009e0188027006a01ac0258ef91df60d04164809d005e025477c83411f222b2204acefb05923be41a08094805f266c014802f13b5027677d82c901aa2f544e68029022233ac1c682e3025204ac2ff8ce48097119401a8017013a029415b80ad00962f94075870a815b0adc01480ad00963452052c465133600a44ed838d085620043988980813b33845ea8213139901ae018806b004d02560148f91005e2c62035c9bb006a338c15b804b178200a46414035802e337c00b8bdb0052343423080d913a5009e01a820b014a009c021ced705c2035a013c06b008600c40138031013a00c404a40a580d6119401a80430062029461988f311e229445d889af0222096415b815f0b96178406983b1021206cc091812d03f617dc2f9804b03c1029604a809d823e275a04ac46517aa09ac4e640279866009c4d7855115c101ae0188c7c8087010c018c05d1812017401a8ba1012a0294018806b0002030404e80f903fe00a459b8d930306)))) (q (q (ReplayFast.packedGroup 6 0x2c40578b01160e08ac58240af815e02d40d485ef10023e143988347192502d663f822b190102be66c8c83015e3252058ccaf15f231e464380af868e095204bc69915f2131c63c400f801e1dbc007808d8012005202acb35004f131c67c400f801e002413780670166047402b806f004e03641be8e09061601540ed808c804f01bc059804f1e2a3c2c17c8121004e0df404685b91c12342a046ce091b6501be6c38d8b166a33e40c181db049d003e08e8057016600241378067001e013e09b804e801f02cc0e3800f024201bc0b48e8501ca148c15d400f8166071c071800f01cd022e6c98da71a722d041a384de810b131c4c3406f8336009c1be808500de103404583210c7e1ca45ad408b9a0614dc586406f8116131c1948d1d1a0a01bc68f408b968209a45ae4085810a054c66e8ce904563392042cd391ab6355c16583470ca9019e01180090ede005609f81bf1db2106c3b0800f8166009c01e815f002a0872004c0671ad2004403381bb0e32003c0d38009010a2bdc2638c76810b1334008871906862c2c67b8b8707221f141948cda81030b9c1b340678022008c033800f034e0202033c0110046003c0d3800900ce021463f8b01084a131a042c1a7010a116c714806102920e44280857f06820afc250808b15e61cc463a408b9c52384c0ee816f03960992042cb0719063aac263406780ce003c0d38011010a36f423186c900a90216033800f034e002400880230056117c04284211bc616d44008de710b21b24045839103be14043618265010e0224295832b021e02c41e2854e81172e2455d8505170902160d3845f010a2c643948cea810b117c26385531585019e1ed800e80c30c345bc405b960e131c6414059889a197a01fc565157d00ee08884d8801f00240078d6900221c6401d8d7d165a2e6c1c887c50652349a01dc0110e3200ec6528b7d15ee328c2ac839104ca11040e684cd19420694319403b80221c6401d84db16621f141948d2a807735e42368b98801f003c65a8011001e1ab40048de31bce36c425a86c31745003e0088009001e10946dd803b09ce0ca46ab80f5172100ee5ae80f51581003e00880230012016c0088023001201640d285e301ce0394218800b001e00fc01d806680b33aac2738de31bce0d1c02c826100c20ca455c40599d5601642608e8e8103004403fc6ad00d2342203ecb8519d611f421b4079898e31ea02dcbab1432332c5aa8dc3012e04441c882c680b326544eb818b1435002600481a700af06940574045889e2bfa004c011001201145ff8cf31afa327c59681db030605b42f38e2301a604444f940559a1634745898c7f19ca3444194838a808b047400480231a2e36ac05980af008a066c1be8dbb1a9a0d1c12a8e391602076c5ae404183060ca426382c308b2147a008c2dd027e0102004c011016601141be839d00120b3c03c821d068211bc38c8e431ad100260598045073a002402d405393a60f9463d4039898e2d242068afa803b03ec2c6829300a90046006846f01660114004811d015e066c0d181ab003a0e741d2837d01663aac02d82c9059e191c2158079002237b4400821d0682070c19a8279062a00e426e8053042e022a01cc05700b20a1c683401d873a3c2c07d805b059e00e414a801c80b71a1418382ac80b31f9c70a812703b61222004c0b3008a0e741d2837d08de11641548def0d0a04ec028800b0012031c08e80e5043a00441b783730c8e10ac0cd8341090e19b4400831500b601646d74061885607b440083290afe2c1c2a98b18807f00fc1d982b080b734345a484151b69015e58e8cdf082a3502020c0410016038a022c093016a0232013c093032a0232008c8cf041a022a006c00d002e11bc0dd400d982601142378011004e015c22e800d158e26642a88bc2801b00342378011008a009c02b80d500b6000403e842080b7003432b8026801b11bc00681650022009c02280eb00af2f1c5f48635159e0ca4095845f08de0034258899f022e082c71485870b4607343218e2c804f11bc008804500ae11740138bb30272183c4cb405788de003412d8bb6808b11bc0068011096206ec24981b50326009c51c8baf17722d8456281390262117c1c087c51bd2169c04081cd0c860182013c46f0022096c0064013847e1672008cc1300b6004c5d780110dd1004e006805b002203040dd87431c8e04e45d98a39026201145de807f03da181416486608023016c06081bb001a00440098027158e2f4c3938bc2804f0a64329820b00ae01140ef8253177a04e4013405795ba2fdc19481d5056e26aa009c01100b603040098ac717a62d8c1c886f71785004e00981ba808b015c1034013808a02140098253156e1bdc5b3408595ba30445fb804b86520782022cbbf0272156c5b0401387222db2008c1bb008a00445e9838d158e0a640428bd117861cc43138859069e073402540118376021400880c100b601140b8812b071a050c16484bb054a185400941718272066425d4011808a06ec006805b01822b745fb832903c60d0410e801104fa0b240b88de283c70c44313817103330b240a140458376003402d8199008a2f1a0f0c2030cc506660dd808500b606ec0068199008a303a0ccc1bb00b606640068045176e04ac174814283330034608804585b2011202dc19900b60a6406081bb03ce) (q (ReplayFast.packedGroup 6 0x1ca47738980806f00ec01c801100ce00da036cd55020a2792033c4470082019a01bc4c7006e2bfa01dc03b0012004402a8b79171a2e140d88aba80cf2bfc22f8b508077002401d803880af071c064403b80aa004401d805708be2dec0208ab880af2e440208ac080ab02cc0be403b8c8a131c7118045019e03a407180a1157d00e60088023002200345ff40378c9e162c0ec8f2f0c9e1c842f88679008900b60068c14804f00345f8402183b63a3a00cc4630222193c2e6858b1dbd00560118bfa801f052c1778c788013002400c800f002a069c03982fd00422d2457d8b45168e2cd40d7820b017a009a010c0090032005400786ad00422f2475c81a507ee04dc072812901d20f9c65c40218012006400a8073001e1ab40168db3035e0084105402d8012006400a800f0d5a02bc00640278726077c2ac81190df20b2423a812104fe219418480e280433ae4090891c802b002400c800f1b560034004801900fe003e0048019001e01cc010820b004e00b400a8af8805b069c1378f39167e2cec5a08559072205da013c009001e01cc010820b0032009c01680150d3232c41c8844102ba32b2016c20b003209bc79c802d03be0e440d38eb9034a0fdc090813701ca04a432f80e90bbe0fac3438da3069e3672016c0af1b4100860d7800e802b1a6c79c400f801200bc004800f00da002400781f908b200640108015160a2ae45808af3160e15641c88188802b198c1a0801516262c5c58c812315750056331834116ae005455f402185b209fc1428663068207e422c801900420984331834105b209fc1428021005a01f4674402d868209fc1428021171e00546a9400f801e0022013c009003200340608bcf1846009c0398c0b035e082c37d858b030e197a013c009003200346118bcf01821b245f040158afe0724313819b1bce10bc073400f85b2035c13f4009801e009c0d3800917f635bc64c8b2719de060c0ed803702da04842f384d701c5002601381a7001e00245fe8015194a2bdc64b8c77071a32140c1825e802b00240078027034e2ff4271871b002a082c05e85fd014e133401c802d16662c2c45e88b908561d4c2da8e011002021c0448de502e612641e483ed05da040a016c1a700aa00ec01689ce80ab33dc0c18263065234b201ccd67164a00b46764015802a009a01bc18303b617b428840278012003c0138bfb1ade32646b68b27006e33bc01c820b0bfa077c74a824b1ad500e6007802717f635bc64c8b27006e015c67740378306076c0b685e70be2388c068838101d23b646b54027804e003c0048c9715ee32943938c84804f009c20d81a5001e002401c820b004e106c0cd8037161602a45924039811a009e004800f17fa00e4013820b0bfa077c1ea803b03be27dc74a89f2804f015c0134039804e0024007871b17fa35f459980570bfa11046bf84a704a205fc04789f8804f0024007871b004e00dc5968b3116162c942ac81db0a0d00de0138009001e1c6c5fe863119da1c9c66d402d8056060c21581c505821fbc2da85eb037a063c10a808701122164414809b0a5a138434640278012003c38d8bfd1666131c67b400f8012003c01381a7041600e40168bc9194e2bec65e8c7b058217bc70080490ede32da016c0090072003c013820b005a1dbc35481a709c6019c01b8b35168a160c02440378d5201541c9803b13a60e4c0ef82c1085617ac2da8e011bce21640448de50cbe00dc2964067834e2d242638d0c8073003c00480270416069c03380390ede01bc1c8809700f23824580407980f217bc160856318fd01e6700880109ca3792037ccb10e6a334a033c0270ede002400780270072082c137806709ea069c03786c9161901be1c8803b098e2742033c1a709ea34142638b4080731dbc0114027801e002403386a90416009c5e48ca715f632f40d08cb70836069403c40278012003c033820b0d5200b4013806f08363b64074803901163db44c4408b8726066c01d840d034a274a01cc19b034a00e4686406f81160e4c058806f168e00ec50640b1968a00ec505408b9b662d2404580af834a039c072812101d21ad2045cd0d03b2060c127406f85960462013cb3500de106c0d2802680df362c0ef806f034a1ae2016c009001e008c3298ad10836066c0d28b6b1832077c5ed85490bde00b44d04067801e0024033808b041602c420d80b5015e2c1466c8461098e069464040b5995e32c434f80f4816302c434d838719a20c8466c40b1995e32c434c80f4815f06941a381b90c5a17c40cd8589160e06a4641408b80ce003c0118b6317a22f4c20d8347033607240d28bc080cf00240078067015e092c004800f00ce02bc137808b04160e3c1c380b106422d6c01d8a1c81630e3c7048dc481172e840458da7167e0e44220815d1b45022e07a81a505f2022a057c0af08363b64105819b01d213dc05882ef1a0603d468240b183b205bc2f7880102aa0d1c2bf82cd168102be13780af09ea082a057cba1015e18f46818cff1a0a077c22140af83b210ac21e8801015e367c6d38b3f030618241c040af868e15fc0454067801e0024011841b033606941058067031a02bc5f180f517c902be0b082770ea5019e5ec8c11181e0d1c0e4400f801e00563b7811c801f015c00780670012005406c837d02be3a140cd80af0d5a2bec2038c7a815f) (ReplayFast.packedGroup 6 0x6e14c802e8027006c0098bfc8037003c01d801313e204443aa801b1d9900ee0098bfd001e004c173803f0076073400e8b98807f0b9c0ec803b8d16006e0c18b2a802700c400980171536004c52380df0026003c01d84a300360124553403b807e00ea024c5531469011622f8aa6807f117c01f845f0b3e0fe44bc403f80ba29fa01dca7d0b3e2ab2009c00f002600c201cc2b71349004e00980df002e36ac00b80f70027004c01bc0df001a3072009c0df0076128c00d8013174e0d3401f80390d0200da01fc0df088e11145a840138aa6004a00dc0df08d60eb4238801d055e0b541878539003615b201dc0df007600fc2cf89e5079601b40cd81cd03b2039c17d8b9104920eb40a08092807f037c6aa844516b100ee22f86890262161c0e681d91752007623583ad0abe0f74048400f98fa003c5e28031001a180200ac00d15ad003e00780311939003e64e8aff01be005c007844500a9003e22382608017001c0968008800f0024003800b002e33c2005c00718fa0024003800f0016119400a8ed9079e03a45ef8f6d00bd0056005800708ca275c68b834b19c5001e00a800f00160a640048017000e106c76c83cf033603a400e820b00760b3457b8465007100ee2c78bc4800f0054004800f00160a640158163041600fc01d80170056035423281d91c52193c6f48e151c26162c110816d02123a3c0c0810d110a22044fb819d000e17da01fc01701aa2f1460188e111ba2ffc4ce846503b237a470a843f000e04bc092819d022617da01dc017193900de0ec814e802b002400784af0016005409f841b1db20f3c0cd80e9003a00dc166803b08ca017c178818502b2323414382b7008a19da01dc037059a193c2e6804e807307640768e5a806f02e4785829904160d145e5899901ba2f0a00ac00f001600240b180150ad60a641058023006e193c215858b0c1600e466089c70ba2323a01cc1d91d1e285201bc4af1e160be4090819b0ea2271c2d08c8e802b0a6400481630416008c257845d1c1238a41be85a31c260c7c1918015092e00e200ac45d0689003e0058299002a003c0048017006e2f5c63b89cf1eda03a401d8ed919e500ee00b8bd7011e336c30f82d2806f002c14c8015001e014c01b8ed901d200ec63e4037806e002c14c8015001e00fc105842b0c16380402b80491a2a33ac2e889da80af34444ec85d119c9014e00a8bde806f002c00a8009002e00dc5eb8f0d0532005c63b800f19e60e041f289ce806f3c340058299002a003c01b803f04160e4c3278e090b16016463f403f81b20df4011801500160a640078e0b0c9e3824164858b18fe37bc09083b113b100de00a800b0532003c68e89db069633aa00ac037002a106c0cd800b05320074105869f0d2a385201bc00b08ca005414c801d006d00e657a834b12fd00560048017002a327400a800b0d36331c646834b13890056005869b002a00e40ed8e290c9e384c2c586790042263201cc01500161a6c2638b56802b002c0c682990012005c0dd841b0336007410585fb1c29002e01c803f0016005467e403f8016005401f841b1db2066c07482cd167100fe00580150ae6002c00a8cab0c9e131c1f289868073002c6048015822a0022005c00b002233f400580110d3e0052005c00b0d3a33f400accab0d92366a005c00b0876005463e843b0072005601f801500c2193c2f885cd098e016c0ee816f03360394074804f808a033a00ac6a1002900fe07080088073193c1f289d6802b0d1401f400b8012005c0dd40098012096c0058009032600ba005c00904b6002c65a804f0072002c00a8465096a196c76c4015802a002c6c2404f8016304a01ec3e505e900e600580151ad215cc6c28dab1a7a0d2c504400b8016005401c8cfd18fa119476c80e917be00ee7b689d68073002c678800b002a33f42b98d1704d2338a005c00b00723b64074841b03362ff41668b2a8073002c00a857317fa131c595400b802a0024005876f0836066c233813f003a082c01c84f71e160e842ab8ccb068e018c2794039803a082c20d819b08ce04fc78583a10aae32ac0ec8d9902de0d1c70c401d816604fc7508ed880170054004800b007200741058cab071e3824663401d8ae610ac40081ad016613fc0ad83411086007201cc00b002a15cc01c820b19560e3c7418e0919a100e600580150ae6002401c842b1c02331c6e6837d0166013c00e4039995e321c273832915f1007605980571d3d002e00a8573001600e401b8573007600740d680b309fe3b3c1a08111008a278c26f8a10803b3c2c17c801d0242066c32787e70b1606141d88a168077103c2dd8084807300ec00a800b0ae610ac700803d007236ec50c8d51056e15ea01cc6451bf200e46db8a150ba2353201cc6451c461d0401c8b20807b193c1f289fe807700542b980090076082c0ec843c80770be40cd803d087a073401d837d1d0638246dd403d9b323a0c70a837d039a00ee048806b0125002e5e68023002a002a01bc3450415002e09f841b03363b64005803d0166082c0548c08802b004401b8015007631ec0088d0b08be014c327403b802200dc00a80110075015665b8afb07c6131a01dc06907c636aa01cc18301a604444f140378072002401b8cf1193a0bac008872b00aa020428681d9157900de01b8011083a00dc01c8c7d19c6))) (q (ReplayFast.packedGroup 6 0x2f246038beb023e2682009c00f034e00cc0098a3f003e28cc019800f04b606945278a3b0bc6118c39184a71495007e0198013001e00ec51d8a3f149a3ad409e81a502b6293c094846314960c9c2738033002628fc01d813d001e06940ad812914963ad4527846f1482186c2118a428027000c022803b0066003c009801f027a0694020815b068204a43bf81ec808304f40d2859502b610a40948040808b000c009803b01be11a42378033180a2f9c3008463015a2b32020cc0517f22b34600838d088100fe11781f4806700cc01ec455001d00ce01f8a9b000600fc019800f0026361401e8d6f034a118464c8ecf022227ba01ec033007e004c6c2803f00661aa401e824d08f6282201fc045001e004c01f803d0082011c03681a70e4e28ba023c63f14d615e40334041807e00cc00780130081011601f800f00260114545805314b50116007803d006600fc0098041008e11940224047801e00fc009804714d600f4019804108460182023c033007e004c02a803d001e0104022c67b0972019a020c1d11d7229740d28048807f000c00781a7001e00f401f80470082004c01d8d77009a02540d28eb901ca0484022404d834a3ae402f80e5024214c4022c0e900890106023803f007a003c01d825b034e016c65181a5027a02ec09484230081011e01f8033001e011c12d81a700ae069476781111409011e01f8033001e069c657403f800600cc0078013007e011c38d81a51d9e044402989f8808f003c0ae803d0026003c01f8047009a0c9c0d28eb901ca0484074804e809b069475c80e5024203a40268329009f0efc022c5cb0bc2034402286be809b014c5af4047807e003c01e80330026057402385310b9617840d28eb901ca0484074883901a22d040bf846300b1011e0298da4807f003c019803b002600fc64b8ca5034a04f405d838d01ca04a4074804f194100fe007803d006600ec009805d00c6082c0ae803f084614c40238669034a04f42d880c50e8a07941ac403f807e335c02689c880c701a40ae806280d3108c6664063807e3ce202ec00f007a00cc01d81a5027a02ec072812901d232b41938af9078220e2019c0331536000c01d803301be35a2019c03d001e00ec009803300ba018c034806b064e01b423181d3034a069c17c8aa280db069c55a406b834a069c09e80bb02522ac2034c34700d20404143806b08c63e4a035c6a7154901a6029806782ba2aca031c063034e29a2031c06102020a1c0d282f914c101860d2813d017604a4533405f834a069c09e80bb0252371a02ec0030065016e0d38cd8808f1a9c6624041834e3352019c013007611a406f803d001e00cc5458a5b08c6069409e80bb02522a2439680df07ca25ca019c013007600f402d800f08d2037c0198041064e011c23181a501ce039409080e90d621cb2022c17f0089011e14c8939127a067c0d285cb01ca011c4fc404181be010423181a5027a02ec7678129022227d2020c15d1afd00ce06f8041064e01ec02e81df0722140429786270066029202ec1a501ce03941fe80e900e20fa4599404181be0104253864102ad01060208d7e80b700ec01e800f034a04f405d80e5025203a406f8ca108d21cb42e6883915ed013e1f58af680930124072403d807a003c12d8a83034a039c072804f14b10166022810a80af0af40e08cae807b000c01e405388c6069407280e7009303a40908048807b00f4009800f1a5a069407380e5190a013e09080e908c6012201ec03b01be00f400986a9001e35146978c890de6173475c81a5024203946f480e90d5d01160e68174807b00f43738044809319146f48e230d5d011601d80df0026003c6438303034a12744ee404188c6077c1c88236807b00ec009803d192a089413589ea807b037c69c403b828a003a009c25b001f004c0078a46806f1ce45e6401f831a0ae42318c10801f004c537800f002606dc01d400f809e003c0098041006e014c08a83cf043e00f47af85850646298c767819b1d7a074c00f403d8026010408a820b14c6087c1a240378082004c01b81151ebe0c8c53d83391522298c01e8976806f004c022820b06720d1401b4045801e004c0208a7b008a11ac1d384af06e2012417c8f0b09da07c42a1404988d612bc1b8821101320e9c02b804906c603b4767404981461314024405784220c8c0e98a608083004c537801300a6010410f803a80832a6c0208a2a80ab04cc2de845b1525014e0098a7a809f004c53740498d1228dc344834514cd01160228a62807f0a64232828a8077131c5154037898e288a018c4630075008623180208027000c007c013001e00c45eb8c05178a118c0ed8343178900c60098037005d004e009803119e100ee0ed80768063003c0098031052235e201ac4631bb60082018cc9d0027004c01a800f006229cc153896e806b00bc0098031006a037c153803b13b100d60188013001e276c088802f01be167468e403198fa004e00982910062004c00780351532037c557845f098e28c2018c0310026003c01f829101be36f201fc151002e00fc02480b7141d012622f84450c9e0f944c9403f84ba117c2638b22802700c400b8cb501be003c0098c8f088a2c02009c013088a2bfa009cc9508b6131c57a400f80262f7c007801319e1003e0098a6f0026003c00d8cfd01be345c01dc0b713ad) (q (ReplayFast.packedGroup 6 0x10e010805d01f200c401e803f050e010c0398af0808700340398b04807f31540068ca2807b00fc077806f0b9a033c021803d05d5010e003800d0d4900fe0038c6118a600f602688010c1618443d78287068e0acc13c82c90c6d00c601e8007007e003461f8031188500fe0038c850062322201ec047189900c61a3808100de01346f385cd10020014012cc3315c626c46128f0704120264011c02518d90086010800719862bf464d8cb30142322a010c00d000e01746288c6915d6317c0508c44802f060c01840138bc2172c05f8209013201f40d981fb04360532007c4b1094e31bc02a8c6c801732d4003c007008a016c055805b0086001e0058017013a001c02d80ae800f002c007800700260082007c00b002e0b5a003c00b0052016c00380170046354c6bc800f00a200f2011c035001900860068029142e00d46e04013814e0032005c05b002631bc0b1800a8027004c02d8bbb136e005c6298c2d188e02b461d802100fe1782009c05b000e315c03a83a90017016c00b8c53136e311c0078b76800f004c00580068027004c02d8c2d000e016c01f8023096600644db403f807e0a6402d8052807f016c0098c57000e008c61680ad188d004e0028007802604b4009800708aa004e00b8c9d002e35cc0558017002500ce0198a568017002c0028057187500f65bb803d1759003e03d800f007e001463784af022a08a462b407b807e115403d84af012a076408a80b0812b01ec08a809500f612bc22a803f016308a467e4095812a00fa03dc455007e003c03d84c1012a346a01fc00f199a04540138caa801f099c059851b016232ac002807b096630b40d2806f02f2046c2e6803f03fa003a059c0b108aa02a40598077177502c605a80b1001a002c61d40b1816a002c00280b1177502d6005873e8167077c04d400f801e008a01cc03913f1024e049806e814b013462b8bb300fe265a02bc057008501860248af680af008c00281650016015c14c80b300c1015e00281650016315c02b8027014a060c571405782ca002c00289b102ca002c00280b518da315c3678056816b01bc2e6818501a600140b2800b00ed02960058027014901860b2800b000a03845b8806115bd02ce02980b183b60fcc04d8183022225f2029c05318ad01f6088807c815f005c39f8c9c815b05940068247136d018e031870c8157005c629407f856e182c70084bd04e601fa054c1650019025e03b80968083037c02040a7830a0242052cc49011e3092051c1830915025e0bf801080c301bc2f8811518620b045d7401b8036314c0138c46806f025c030400d806e0032030c03700c1028601b8536804f00dc013409f806e0dea02bc03700ad026e01b8e10813300dc7474097806e1a3a04ac0370685024e01b80fc812300dc0b54065806e0192046c0370e51022e01b8f6c811300dc0c84087806e37a2042c0371f25020e01b8e28810300dc6f1407f806e0a8203ec037020d01e601b8e1480ef095c6164073806e13f2038c59d14ad01be01b864e80db008c5da406b83b62cca034c03709e9005601b81650029019e01b8e7080c7388c01b864480bf0efc026404f806e1944055404d806e10aa024c0370481004601b8580801f00440074037809e01240da8029006d012634f804d0092013a026c04d009f013c02ec00900b71154005404f985a119462b805b188e013c06f8c5308b2000c52b82dd0da22bb202dcc61185a118c029c11518dd013e616845f18d5012e0048bae808f2fd464980290072356a021c00314ad00e604f84630019009e215860b044d005620f800d801a005401c854a802b016c00a8027008600e40258981001b019c006401580720052021c039001a016c00b804319f2037c68583ef13a5010e01c805b002e09c40294039801a00e4000864f00c625da01cc05b001a009c01c864f0b9a010c06f804b05b23bec02780470426151a023c98b131e264471b80251b9d010e32780630856200430580290086129c1dd8a030d26287a021c201065210ac400802900be1a4c4c94039801a193c031828100b5009e6718027001a016c01c80290856200414f811107de084c3dc8a7d14f22a0c06f828d14e900e602d800d004e019c01489eb0c8a10ac71188010072279409580431df60a3416c89dc8087278402e80ef1bd2009406840398856200406f866f0c962772013c05b001a009c00b8d3f07de277a013c027002e00e408880468073005c4ef4027802e17fc4ef82131a750056017805a801b016c0068039004e007c06f804b0029009e06f80268073037c00b802c801b01a401c8027001a00544d38551181500e602d80431812007c76b8285007239c2021c05b00d22fa400f8f390086082a034c05b002e304a033c64f00c7044407e405b80b60272030c5e10b96044476e8e8e80bf2d0400c898680a303fc25280f301660e8c0a380c700a208c202ec9e71306104c4f0405b8c9e001417580fc80b310d40ab404d800a013202bc6dd018637c202ac38d06c1014e00d8cee809b0bfc026404f864e0812026c4631af1012621d80df083d011e3dc8a76808b005c00285708083005c0e7403d836a082a01dc0091771002e005800e800f001c00740098012003a00fca470002003c5dd401385d6020a007c033001e004c00f84551489007e0098033000600f45fd803b01be) (ReplayFast.packedGroup 5 0x5000e000c000806f0baa0024048800b019a14cc03c400b800a000c00380010122036c0b380868013000c00280930001001e001800d0001000e02e8003000b001c00280091775001600280110002001c0068041005900165f78011003e003c00080a9005d00060058c8d00022b1c1948013000e0012009c05f0025001600080050095003e041814905b21d1c142806705660aac3314001800e0024001800114c6323400a8013001e002c0eb8afe801f001c646800b0012000c007802f002100560038009000a000a008c0050025003e57f832900be001c0048015000730b40018017005e000c61d8003002e037c008800f03b631bc2d68c6b14ae04c4037858b00fa26da008c003185a30ec5bb81d9001f01dc04d4003985a26dc008800f02ca000a008c111009d003e4db8c2d0022315c0108019001e311a00cc01118ae00dc623401181be0444635807103f2064c218801918dd000e0098003002200ca00bc0130036005c61d8c57003a0234576401d804a31bc01181cd03b200745b9402583b6008e57180a31361005e62b80071872001c4da8ae90306005c245848d18de073400e8b748037006c010c00718c1006e009801b136202344be4013800e010c5fe8013193a07dc0038009136626f44ce80290071004e02e801318a6003464e4013808a004c0308bc48027004c0da8bfd004227e44c2818307e50086088809b009201aa009c9ed17f200a401a8d668023001c0158021007a00c4009800918ae008c62a8c27186a23dc47d8bb513660204088808b1bce004404d80f100fa05fc0e6821b0c9a05d40bd875d18de066c63685e5032e022423b81348047001c0098009004200f462b8031004626e4026860b0ba23132011c007068e002462b8081009a01bc6f388010b9a008c0128bb2804701343088065013d004e003803d0012004c61389b3186a2ed4088802315c9004e0038021007a002462b8027185e2ef448389051372313403f8012804f001c004803d0042315c01880690416001c004803d0042009c00380090149009e0188021007a315c01d8c33004e26ba01dc03b0c7e31ba01dc0970d0500c601e800700123182010c031004200ec06a8005007d00ee003803b0012318a01dc007001231540468af08043001c0188021007a011401d800901422b841a380070012021463684a700b201b40408de715be2bbc4be80190132023c1c48c6e8077001c004803b187230ac4da8ae90222008e00880630046026a022c00700870024629403d801a107a018c031001a032a018c0070012311a010c0070042017407c8031007a010c631800d1975))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23234 : (runProg 6 (evenMask 217) (s23234,get4 s23234 0) p23234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h66 h68 h73 h75 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23234 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5684,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1523 32),(R Z7012 u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2436 112),(R Z7536 u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3619⟩,⟨⟨Z628,(R Z6065 u70 70),Z628,Z628⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7135 u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2821,(R Z7641 u85 85),Z2821,Z2821⟩,Z3866⟩,⟨⟨Z1051,Z6428,Z1051,Z1051⟩,⟨(R u112 Z2064 112),(R (R Z7234 u74 74) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3047 u115 115),Z7709,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5088⟩,⟨⟨Z1312,(R (R Z6906 u70 70) u74 74),Z1312,Z1312⟩,⟨Z2305,(R Z7431 u85 85),Z2305,Z2305⟩,⟨Z3318,Z7796,Z3318,Z3318⟩,Z5323⟩⟩,⟨⟨⟨Z262,Z5737,Z262,Z262⟩,⟨(R u32 Z1577 32),(R (R Z7039 u74 74) u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2482 112),(R (R (R Z7560 u54 54) u82 82) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3688⟩,⟨⟨Z707,Z6136,Z707,Z707⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7158 u54 54) u118 118),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2921 113),(R Z7657 u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3885⟩,⟨⟨Z1148,(R (R Z6514 u54 54) u118 118),Z1148,Z1148⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R (R (R Z7252 u54 54) u74 74) u98 98) u118 118),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3109,(R Z7733 u98 98),Z3109,Z3109⟩,Z5140⟩,⟨⟨Z1375,(R (R Z6952 u70 70) u82 82),Z1375,Z1375⟩,⟨Z2333,(R (R Z7463 u54 54) u118 118),Z2333,Z2333⟩,⟨Z3412,Z7814,Z3412,Z3412⟩,Z5429⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5774,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1629 32),(R Z7086 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2648,(R Z7589 u98 98),Z2648,Z2648⟩,Z3763⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6206 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u118 118),(R Z7198 u74 74),(R (R (R Z1973 u70 70) u98 98) u118 118),(R (R (R Z1973 u70 70) u98 98) u118 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7674 u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4809⟩,⟨⟨(R Z1195 u85 85),Z6606,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2189,(R Z7271 u74 74),Z2189,Z2189⟩,⟨Z3156,(R Z7751 u98 98),Z3156,Z3156⟩,Z5197⟩,⟨⟨(R u96 Z1446 96),(R (R Z6975 u70 70) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2352 48),(R (R Z7501 u82 82) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3467,(R (R Z7847 u54 54) u118 118),Z3467,Z3467⟩,Z5507⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5858,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1655 96),(R Z7112 u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2698 49),(R (R Z7613 u54 54) u118 118),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3831⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6367 u82 82),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2022,(R Z7216 u74 74),Z2022,Z2022⟩,⟨Z2998,(R Z7691 u98 98),Z2998,Z2998⟩,Z5058⟩,⟨⟨(R u96 Z1242 96),(R (R Z6684 u54 54) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2247 48),(R Z7398 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3236,(R (R Z7771 u54 54) u118 118),Z3236,Z3236⟩,Z5263⟩,⟨⟨Z1489,(R (R Z6995 u70 70) u98 98),Z1489,Z1489⟩,⟨(R u48 Z2402 48),(R Z7518 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3524,Z5571⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z178 66) 68),Z5704,(R u68 (R u66 Z178 66) 68),(R u68 (R u66 Z178 66) 68)⟩,⟨(R u32 Z1534 32),(R (R (R Z7017 u54 54) u70 70) u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2461 48),(R (R (R Z7541 u54 54) u82 82) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3637⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6074 u70 70),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1830,Z7142,Z1830,Z1830⟩,⟨Z2828,(R (R Z7645 u85 85) u98 98),Z2828,Z2828⟩,Z3871⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6446,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u112 Z2073 112),(R (R Z7238 u74 74) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3054,(R (R Z7713 u54 54) u118 118),Z3054,Z3054⟩,Z5097⟩,⟨⟨Z1327,(R (R Z6910 u70 70) u74 74),Z1327,Z1327⟩,⟨Z2310,Z7438,Z2310,Z2310⟩,⟨Z3326,Z7801,Z3326,Z3326⟩,Z5368⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5745,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1581 32),(R Z7045 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2487 112),(R Z7570 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3703⟩,⟨⟨Z724,(R (R Z6150 u54 54) u118 118),Z724,Z724⟩,⟨Z1911,(R (R Z7164 u54 54) u118 118),Z1911,Z1911⟩,⟨(R u113 Z2930 113),(R Z7661 u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4757⟩,⟨⟨Z1160,Z6532,Z1160,Z1160⟩,⟨Z2145,(R Z7259 u74 74),Z2145,Z2145⟩,⟨Z3121,(R Z7738 u98 98),Z3121,Z3121⟩,Z5144⟩,⟨⟨(R u75 Z1402 75),(R (R Z6957 u70 70) u82 82),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2339,(R (R Z7480 u54 54) u118 118),Z2339,Z2339⟩,⟨Z3433,(R (R Z7818 u54 54) u118 118),Z3433,Z3433⟩,Z5454⟩⟩,⟨⟨⟨Z377,Z5787,Z377,Z377⟩,⟨(R u96 Z1643 96),(R Z7091 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2672,(R Z7593 u98 98),Z2672,Z2672⟩,Z3769⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6230 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1977,(R (R Z7204 u74 74) u82 82),Z1977,Z1977⟩,⟨Z2984,(R (R (R Z7679 u54 54) u85 85) u118 118),Z2984,Z2984⟩,Z4854⟩,⟨⟨Z1199,Z6615,Z1199,Z1199⟩,⟨(R Z2214 u11 11),(R Z7277 u74 74),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3180 u54 54),(R Z7757 u98 98),(R Z3180 u54 54),(R Z3180 u54 54)⟩,Z5217⟩,⟨⟨(R u96 Z1457 96),(R (R Z6979 u70 70) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2363 48),(R (R Z7505 u82 82) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3493,Z5529⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5869,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1723,(R Z7116 u85 85),Z1723,Z1723⟩,⟨(R u113 Z2719 113),Z7621,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3848⟩,⟨⟨Z989,(R Z6398 u82 82),Z989,Z989⟩,⟨Z2027,(R Z7220 u74 74),Z2027,Z2027⟩,⟨Z3009,(R Z7695 u98 98),Z3009,Z3009⟩,Z5062⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R Z6884 u70 70) u74 74),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2259 48),(R Z7403 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3260,(R (R Z7777 u54 54) u118 118),Z3260,Z3260⟩,Z5267⟩,⟨⟨Z1502,(R (R Z6999 u70 70) u98 98),Z1502,Z1502⟩,⟨(R u48 Z2407 48),(R (R Z7523 u82 82) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3555,Z5581⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z182 66) 68),Z5712,(R u68 (R u66 Z182 66) 68),(R u68 (R u66 Z182 66) 68)⟩,⟨(R u96 Z1549 96),(R (R (R Z7022 u54 54) u70 70) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2472 112),(R Z7545 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3649⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6102 u74 74),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u68 Z1854 68),(R (R Z7147 u54 54) u118 118),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2838 u115 115),(R (R Z7649 u85 85) u98 98),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3875⟩,⟨⟨Z1101,(R Z6463 u85 85),Z1101,Z1101⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7242 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3080,Z7719,Z3080,Z3080⟩,Z5104⟩,⟨⟨(R Z1355 u82 82),(R (R Z6914 u70 70) u74 74),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2314,(R Z7449 u98 98),Z2314,Z2314⟩,⟨Z3337,Z7806,Z3337,Z3337⟩,Z5394⟩⟩,⟨⟨⟨Z310,Z5751,Z310,Z310⟩,⟨(R u96 Z1602 96),(R Z7052 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2515 113),(R Z7577 u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3716⟩,⟨⟨(R Z749 u11 11),(R Z6182 u74 74),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1923 u69 69) u97 97),Z7170,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2937 113),(R Z7666 u85 85),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4769⟩,⟨⟨Z1164,Z6572,Z1164,Z1164⟩,⟨Z2165,(R Z7263 u74 74),Z2165,Z2165⟩,⟨Z3141,(R Z7742 u98 98),Z3141,Z3141⟩,Z5160⟩,⟨⟨(R u32 Z1419 32),(R (R Z6961 u70 70) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2343,(R Z7490 u82 82),Z2343,Z2343⟩,⟨Z3445,(R (R Z7826 u54 54) u118 118),Z3445,Z3445⟩,Z5460⟩⟩,⟨⟨⟨(R u68 Z386 68),Z5820,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1647 96),Z7096,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2676 u115 115),Z7599,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3794⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6324,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2010,(R (R Z7208 u74 74) u82 82),Z2010,Z2010⟩,⟨Z2989,(R Z7683 u85 85),Z2989,Z2989⟩,Z4916⟩,⟨⟨(R u32 Z1215 32),Z6640,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2226,(R (R (R Z7283 u54 54) u74 74) u118 118),Z2226,Z2226⟩,⟨(R Z3206 u118 118),(R (R (R Z7761 u54 54) u98 98) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩,Z5242⟩,⟨⟨Z1475,(R Z6984 u70 70),Z1475,Z1475⟩,⟨(R u112 Z2377 112),(R (R Z7510 u82 82) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3500,Z5538⟩⟩,⟨⟨⟨Z565,Z5951,Z565,Z565⟩,⟨Z1765,Z7125,Z1765,Z1765⟩,⟨Z2795,Z7629,Z2795,Z2795⟩,Z3855⟩,⟨⟨Z1002,Z6405,Z1002,Z1002⟩,⟨(R u48 Z2039 48),(R Z7225 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7700 u54 54) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z5066⟩,⟨⟨Z1281,(R (R Z6891 u70 70) u98 98),Z1281,Z1281⟩,⟨(R u112 Z2273 112),(R Z7411 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7782 u54 54) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5287⟩,⟨⟨(R Z1513 u85 85),(R (R (R Z7004 u54 54) u70 70) u118 118),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2428 112),(R (R Z7527 u82 82) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3561,Z5605⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5727,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1573 32),(R (R (R Z7029 u54 54) u70 70) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2477 112),(R Z7551 u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3666⟩,⟨⟨Z677,(R Z6122 u85 85),Z677,Z677⟩,⟨Z1871,Z7151,Z1871,Z1871⟩,⟨(R Z2866 u54 54),(R Z7653 u85 85),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3880⟩,⟨⟨(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),(R (R (R Z6474 u54 54) u85 85) u118 118),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118)⟩,⟨Z2121,(R Z7247 u74 74),Z2121,Z2121⟩,⟨Z3104,(R (R Z7724 u54 54) u118 118),Z3104,Z3104⟩,Z5116⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R (R (R Z6947 u70 70) u82 82) u85 85),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2327,(R (R Z7456 u54 54) u118 118),Z2327,Z2327⟩,⟨Z3394,(R (R Z7810 u54 54) u118 118),Z3394,Z3394⟩,Z5416⟩⟩,⟨⟨⟨Z336,Z5770,Z336,Z336⟩,⟨(R u96 Z1606 96),(R Z7082 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2628,Z7581,Z2628,Z2628⟩,Z3759⟩,⟨⟨Z774,(R Z6197 u74 74),Z774,Z774⟩,⟨Z1942,(R (R Z7190 u74 74) u85 85),Z1942,Z1942⟩,⟨Z2959,(R Z7670 u85 85),Z2959,Z2959⟩,Z4799⟩,⟨⟨Z1181,Z6597,Z1181,Z1181⟩,⟨(R Z2185 u74 74),(R (R (R Z7267 u54 54) u74 74) u118 118),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3152,(R Z7747 u98 98),Z3152,Z3152⟩,Z5184⟩,⟨⟨(R u32 Z1431 32),(R Z6969 u70 70),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2347,(R Z7494 u82 82),Z2347,Z2347⟩,⟨Z3456,(R (R Z7843 u54 54) u118 118),Z3456,Z3456⟩,Z5501⟩⟩,⟨⟨⟨Z475,Z5837,Z475,Z475⟩,⟨(R u96 Z1651 96),(R (R Z7108 u85 85) u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2681,Z7608,Z2681,Z2681⟩,Z3827⟩,⟨⟨(R u3 Z944 3),Z6348,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z2016,(R (R Z7212 u74 74) u82 82),Z2016,Z2016⟩,⟨Z2993,(R Z7687 u85 85),Z2993,Z2993⟩,Z4955⟩,⟨⟨(R u32 Z1221 32),Z6668,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u75 Z2233 75),(R Z7287 u74 74),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3222,(R Z7767 u98 98),Z3222,Z3222⟩,Z5259⟩,⟨⟨Z1483,(R Z6988 u70 70),Z1483,Z1483⟩,⟨(R u112 Z2387 112),(R Z7514 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3517,Z5552⟩⟩,⟨⟨⟨(R u75 (R u68 Z600 68) 75),(R (R Z6054 u70 70) u85 85),(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7131 u98 98),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R Z2810 u51 51),(R Z7635 u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3861⟩,⟨⟨Z1024,Z6414,Z1024,Z1024⟩,⟨(R u48 Z2048 48),(R (R Z7230 u74 74) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3035,Z7705,Z3035,Z3035⟩,Z5070⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z6898 u70 70),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2286 112),(R Z7423 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7790 u54 54) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5304⟩,⟨⟨(R Z1518 u85 85),(R Z7008 u70 70),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2432 112),(R Z7531 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3615,Z5651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5692,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1531 32),(R Z7013 u70 70),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2437 112),(R Z7537 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3620⟩,⟨⟨Z634,(R Z6066 u70 70),Z634,Z634⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7136 u98 98),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2822,(R Z7642 u85 85),Z2822,Z2822⟩,Z3868⟩,⟨⟨Z1057,(R (R Z6432 u54 54) u118 118),Z1057,Z1057⟩,⟨(R u112 Z2065 112),(R (R Z7235 u74 74) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3049 u115 115),Z7710,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5091⟩,⟨⟨Z1315,(R (R (R Z6907 u70 70) u74 74) u98 98),Z1315,Z1315⟩,⟨Z2306,(R Z7433 u85 85),Z2306,Z2306⟩,⟨Z3320,Z7797,Z3320,Z3320⟩,Z5336⟩⟩,⟨⟨⟨Z263,Z5738,Z263,Z263⟩,⟨(R u32 Z1578 32),(R (R Z7041 u74 74) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2483 112),(R Z7563 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3697⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z6138,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7161,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2924 113),(R Z7658 u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3886⟩,⟨⟨Z1151,(R (R Z6516 u54 54) u118 118),Z1151,Z1151⟩,⟨Z2136,(R (R Z7256 u74 74) u98 98),Z2136,Z2136⟩,⟨Z3114,(R Z7734 u98 98),Z3114,Z3114⟩,Z5141⟩,⟨⟨(R u75 Z1394 75),(R (R Z6953 u70 70) u82 82),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2334,(R (R Z7469 u54 54) u118 118),Z2334,Z2334⟩,⟨Z3417,Z7815,Z3417,Z3417⟩,Z5432⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5777,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1631 32),(R Z7087 u82 82),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7590 u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3764⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6212 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1974 u70 70) u118 118),(R Z7201 u74 74),(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7676 u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4812⟩,⟨⟨(R Z1196 u85 85),(R (R Z6610 u54 54) u118 118),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2192,(R (R (R Z7273 u54 54) u74 74) u118 118),Z2192,Z2192⟩,⟨Z3157,(R Z7752 u98 98),Z3157,Z3157⟩,Z5203⟩,⟨⟨(R u96 Z1450 96),(R (R Z6976 u70 70) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z7502 u82 82) u85 85) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3488,(R (R Z7848 u54 54) u118 118),Z3488,Z3488⟩,Z5508⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5864,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1656 96),(R (R (R Z7113 u54 54) u85 85) u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2699 49),Z7616,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3832⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6374 u82 82),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2023,(R (R Z7217 u74 74) u98 98),Z2023,Z2023⟩,⟨Z2999,(R (R (R Z7692 u54 54) u98 98) u118 118),Z2999,Z2999⟩,Z5059⟩,⟨⟨(R u96 Z1245 96),(R (R Z6686 u54 54) u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2249 48),(R (R Z7399 u82 82) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3248,Z7772,Z3248,Z3248⟩,Z5264⟩,⟨⟨Z1490,(R (R (R (R Z6996 u54 54) u70 70) u98 98) u118 118),Z1490,Z1490⟩,⟨(R u48 Z2403 48),(R Z7520 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3525,Z5574⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z179 66) 68),Z5705,(R u68 (R u66 Z179 66) 68),(R u68 (R u66 Z179 66) 68)⟩,⟨(R u32 Z1535 32),(R Z7018 u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2466 48),(R Z7542 u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3639⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6076 u70 70),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1832,Z7144,Z1832,Z1832⟩,⟨Z2833,(R (R Z7646 u85 85) u98 98),Z2833,Z2833⟩,Z3872⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6452 u85 85),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2083,(R Z7239 u74 74),Z2083,Z2083⟩,⟨Z3075,Z7714,Z3075,Z3075⟩,Z5098⟩,⟨⟨Z1337,(R (R Z6911 u70 70) u74 74),Z1337,Z1337⟩,⟨Z2311,(R (R Z7439 u54 54) u118 118),Z2311,Z2311⟩,⟨Z3328,Z7802,Z3328,Z3328⟩,Z5374⟩⟩,⟨⟨⟨Z300,Z5746,Z300,Z300⟩,⟨(R u32 Z1582 32),(R (R (R Z7048 u54 54) u74 74) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7571 u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3704⟩,⟨⟨Z738,(R (R Z6152 u54 54) u118 118),Z738,Z738⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7166 u54 54) u118 118),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2933 113),(R (R (R Z7662 u54 54) u85 85) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4760⟩,⟨⟨Z1161,(R (R (R Z6550 u54 54) u98 98) u118 118),Z1161,Z1161⟩,⟨Z2146,(R (R (R Z7260 u54 54) u74 74) u118 118),Z2146,Z2146⟩,⟨(R Z3130 u57 57),(R Z7739 u98 98),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z5145⟩,⟨⟨(R u75 Z1403 75),(R (R Z6958 u70 70) u82 82),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2340,(R (R Z7481 u54 54) u118 118),Z2340,Z2340⟩,⟨Z3434,(R (R Z7823 u54 54) u118 118),Z3434,Z3434⟩,Z5457⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5812,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1644 96),(R Z7092 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2673,(R Z7594 u98 98),Z2673,Z2673⟩,Z3771⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6294 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1989,(R (R (R Z7205 u74 74) u82 82) u98 98),Z1989,Z1989⟩,⟨Z2985,(R (R (R Z7680 u54 54) u85 85) u118 118),Z2985,Z2985⟩,Z4868⟩,⟨⟨(R Z1200 u85 85),Z6632,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2217,(R (R (R Z7278 u54 54) u74 74) u118 118),Z2217,Z2217⟩,⟨Z3181,(R Z7758 u98 98),Z3181,Z3181⟩,Z5224⟩,⟨⟨(R u96 Z1458 96),(R (R Z6981 u70 70) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2364 48),(R (R Z7506 u82 82) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3495,Z5531⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5883,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7117 u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2724 113),(R (R Z7623 u54 54) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3849⟩,⟨⟨Z990,(R Z6400 u82 82),Z990,Z990⟩,⟨Z2028,(R Z7221 u74 74),Z2028,Z2028⟩,⟨Z3018,(R Z7696 u98 98),Z3018,Z3018⟩,Z5063⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6887 u70 70) u82 82),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2260 48),(R Z7404 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3261,Z7778,Z3261,Z3261⟩,Z5272⟩,⟨⟨Z1504,(R (R Z7000 u70 70) u98 98),Z1504,Z1504⟩,⟨(R u48 Z2409 48),(R (R Z7524 u82 82) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3557,Z5582⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),Z5714,(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,⟨(R u96 Z1557 96),(R Z7026 u70 70),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7547 u54 54) u82 82) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3661⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6110,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u68 Z1863 68),Z7148,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2839 u115 115),(R (R Z7650 u85 85) u98 98),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3877⟩,⟨⟨Z1103,(R Z6466 u85 85),Z1103,Z1103⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7244 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3099,Z7720,Z3099,Z3099⟩,Z5106⟩,⟨⟨(R Z1356 u74 74),(R (R Z6916 u70 70) u74 74),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2315,(R Z7452 u98 98),Z2315,Z2315⟩,⟨Z3339,Z7807,Z3339,Z3339⟩,Z5400⟩⟩,⟨⟨⟨(R u3 Z317 3),Z5764,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u96 Z1603 96),(R Z7068 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7578 u98 98),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3735⟩,⟨⟨(R u75 Z761 75),(R Z6184 u74 74),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1924,Z7171,Z1924,Z1924⟩,⟨(R u113 Z2939 113),(R Z7667 u85 85),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4773⟩,⟨⟨Z1167,Z6576,Z1167,Z1167⟩,⟨Z2168,(R Z7264 u74 74),Z2168,Z2168⟩,⟨Z3145,(R (R (R Z7743 u54 54) u98 98) u118 118),Z3145,Z3145⟩,Z5167⟩,⟨⟨(R u32 Z1424 32),(R Z6962 u70 70),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2344,(R (R Z7491 u82 82) u98 98),Z2344,Z2344⟩,⟨Z3446,Z7829,Z3446,Z3446⟩,Z5461⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5832,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1648 96),Z7099,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2677 u115 115),(R (R Z7600 u54 54) u118 118),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3820⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6328,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2013,(R (R Z7209 u74 74) u82 82),Z2013,Z2013⟩,⟨Z2990,(R Z7684 u85 85),Z2990,Z2990⟩,Z4926⟩,⟨⟨(R u32 Z1216 32),Z6644,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2229,(R (R (R Z7284 u54 54) u74 74) u118 118),Z2229,Z2229⟩,⟨(R Z3208 u118 118),(R (R (R Z7762 u54 54) u98 98) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z5247⟩,⟨⟨Z1476,(R Z6985 u70 70),Z1476,Z1476⟩,⟨(R u112 Z2378 112),(R (R Z7511 u82 82) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3501,Z5540⟩⟩,⟨⟨⟨(R (R Z590 u4 4) u11 11),(R Z6030 u70 70),(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u3 Z1772 3),Z7127,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2796,Z7632,Z2796,Z2796⟩,Z3856⟩,⟨⟨(R Z1014 u4 4),Z6407,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u48 Z2041 48),(R (R Z7227 u74 74) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7701,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z5067⟩,⟨⟨Z1293,(R Z6892 u70 70),Z1293,Z1293⟩,⟨(R u112 Z2274 112),(R Z7413 u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7787 u54 54) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5293⟩,⟨⟨(R Z1514 u85 85),(R Z7005 u70 70),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2429 112),(R (R Z7528 u82 82) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3589,Z5607⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5728,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1574 32),(R (R (R Z7030 u54 54) u70 70) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2478 112),(R (R (R Z7552 u54 54) u82 82) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3668⟩,⟨⟨Z678,(R Z6130 u98 98),Z678,Z678⟩,⟨Z1873,(R (R Z7153 u54 54) u118 118),Z1873,Z1873⟩,⟨(R Z2890 u118 118),(R Z7654 u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3881⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z6476 u54 54) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7249 u74 74) u98 98),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3105,(R (R Z7726 u54 54) u118 118),Z3105,Z3105⟩,Z5122⟩,⟨⟨Z1360,(R (R Z6948 u70 70) u82 82),Z1360,Z1360⟩,⟨Z2328,Z7457,Z2328,Z2328⟩,⟨Z3395,(R (R Z7811 u54 54) u118 118),Z3395,Z3395⟩,Z5422⟩⟩,⟨⟨⟨Z346,Z5771,Z346,Z346⟩,⟨(R u96 Z1607 96),(R (R Z7083 u82 82) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2645,(R (R Z7583 u54 54) u118 118),Z2645,Z2645⟩,Z3760⟩,⟨⟨Z777,(R Z6198 u74 74),Z777,Z777⟩,⟨(R Z1948 u54 54),(R Z7191 u74 74),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2962,(R Z7671 u85 85),Z2962,Z2962⟩,Z4804⟩,⟨⟨Z1191,Z6598,Z1191,Z1191⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z7268 u74 74),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3153,(R Z7748 u98 98),Z3153,Z3153⟩,Z5185⟩,⟨⟨(R u32 Z1432 32),(R (R Z6971 u70 70) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z7496 u54 54) u82 82) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3460,(R (R Z7844 u54 54) u118 118),Z3460,Z3460⟩,Z5502⟩⟩,⟨⟨⟨Z478,Z5846,Z478,Z478⟩,⟨(R u96 Z1652 96),(R Z7109 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2692 49),Z7609,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3828⟩,⟨⟨(R u3 Z953 3),(R Z6350 u82 82),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z2018,(R (R Z7213 u74 74) u82 82),Z2018,Z2018⟩,⟨Z2994,(R Z7688 u98 98),Z2994,Z2994⟩,Z4962⟩,⟨⟨(R u96 Z1232 96),(R (R Z6676 u54 54) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u75 Z2235 75),(R Z7288 u74 74),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3228,(R Z7768 u98 98),Z3228,Z3228⟩,Z5260⟩,⟨⟨Z1484,(R Z6991 u70 70),Z1484,Z1484⟩,⟨(R u112 Z2388 112),(R Z7515 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3519,Z5563⟩⟩,⟨⟨⟨Z618,(R Z6058 u70 70),Z618,Z618⟩,⟨Z1796,(R (R (R Z7132 u54 54) u98 98) u118 118),Z1796,Z1796⟩,⟨(R Z2813 u51 51),(R Z7636 u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3862⟩,⟨⟨(R u68 Z1025 68),Z6415,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u48 Z2050 48),(R (R Z7231 u74 74) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3037,Z7706,Z3037,Z3037⟩,Z5071⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R (R Z6903 u70 70) u74 74) u82 82),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2287 112),(R (R Z7424 u85 85) u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7791,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5305⟩,⟨⟨(R u32 Z1520 32),(R Z7009 u70 70),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2433 112),(R Z7532 u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3616,Z5658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5702,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1532 32),(R Z7014 u70 70),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2457 48),(R Z7538 u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3632⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6067 u70 70),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1818,Z7137,Z1818,Z1818⟩,⟨Z2823,(R (R Z7643 u85 85) u98 98),Z2823,Z2823⟩,Z3869⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6441,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u112 Z2067 112),(R (R Z7236 u74 74) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3050 u115 115),Z7711,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5093⟩,⟨⟨Z1316,(R (R Z6908 u70 70) u74 74),Z1316,Z1316⟩,⟨Z2308,(R Z7434 u98 98),Z2308,Z2308⟩,⟨Z3322,(R (R Z7798 u54 54) u118 118),Z3322,Z3322⟩,Z5337⟩⟩,⟨⟨⟨Z267,Z5743,Z267,Z267⟩,⟨(R u32 Z1579 32),(R Z7042 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2484 112),(R (R Z7568 u85 85) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3699⟩,⟨⟨(R Z720 u74 74),Z6142,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1897 u5 5) u33 33),Z7162,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2927 113),(R Z7659 u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4751⟩,⟨⟨Z1152,Z6520,Z1152,Z1152⟩,⟨Z2140,(R Z7257 u74 74),Z2140,Z2140⟩,⟨Z3115,(R (R (R Z7736 u54 54) u98 98) u118 118),Z3115,Z3115⟩,Z5142⟩,⟨⟨(R u75 Z1400 75),(R (R (R (R Z6954 u54 54) u70 70) u82 82) u118 118),(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2336,(R (R Z7474 u54 54) u118 118),Z2336,Z2336⟩,⟨Z3418,Z7816,Z3418,Z3418⟩,Z5443⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5778,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1636 32),(R Z7088 u82 82),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2668,(R Z7591 u98 98),Z2668,Z2668⟩,Z3765⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z6214 u54 54) u74 74) u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R Z7202 u74 74) u82 82),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨Z2978,(R Z7677 u85 85),Z2978,Z2978⟩,Z4817⟩,⟨⟨(R Z1197 u85 85),(R (R Z6612 u54 54) u118 118),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2201,(R Z7274 u74 74),Z2201,Z2201⟩,⟨Z3158,(R Z7753 u98 98),Z3158,Z3158⟩,Z5211⟩,⟨⟨(R u96 Z1452 96),(R (R (R (R Z6977 u54 54) u70 70) u85 85) u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2361 48),(R (R Z7503 u82 82) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3489,Z7851,Z3489,Z3489⟩,Z5521⟩⟩,⟨⟨⟨(R u75 Z557 75),Z5865,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1657 96),(R Z7114 u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 Z2700 49),Z7617,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3842⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z6382 u54 54) u82 82) u118 118),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2024,(R Z7218 u74 74),Z2024,Z2024⟩,⟨Z3005,(R Z7693 u98 98),Z3005,Z3005⟩,Z5060⟩,⟨⟨Z1254,(R (R Z6688 u54 54) u118 118),Z1254,Z1254⟩,⟨(R u48 Z2254 48),(R Z7400 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3258,Z7774,Z3258,Z3258⟩,Z5265⟩,⟨⟨Z1498,(R (R Z6997 u70 70) u98 98),Z1498,Z1498⟩,⟨(R u48 Z2404 48),(R Z7521 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3536,Z5576⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z180 66) 68),Z5706,(R u68 (R u66 Z180 66) 68),(R u68 (R u66 Z180 66) 68)⟩,⟨(R u96 Z1546 96),(R Z7020 u70 70),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2467 48),(R Z7543 u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3641⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6080 u70 70),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1852,Z7145,Z1852,Z1852⟩,⟨(R Z2834 u115 115),(R (R (R (R Z7647 u54 54) u85 85) u98 98) u118 118),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3873⟩,⟨⟨Z1096,(R Z6458 u85 85),Z1096,Z1096⟩,⟨Z2084,(R Z7240 u74 74),Z2084,Z2084⟩,⟨Z3077,Z7717,Z3077,Z3077⟩,Z5100⟩,⟨⟨Z1340,(R (R (R (R Z6912 u54 54) u70 70) u74 74) u118 118),Z1340,Z1340⟩,⟨Z2312,Z7440,Z2312,Z2312⟩,⟨Z3333,(R (R Z7803 u54 54) u118 118),Z3333,Z3333⟩,Z5375⟩⟩,⟨⟨⟨Z308,Z5748,Z308,Z308⟩,⟨(R u96 Z1599 96),(R Z7050 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2507 113),(R (R (R Z7573 u54 54) u85 85) u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3706⟩,⟨⟨Z739,Z6166,Z739,Z739⟩,⟨(R (R Z1920 u69 69) u97 97),Z7167,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2934 113),(R Z7664 u85 85),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4763⟩,⟨⟨Z1162,(R (R (R Z6552 u54 54) u98 98) u118 118),Z1162,Z1162⟩,⟨Z2156,(R Z7261 u74 74),Z2156,Z2156⟩,⟨(R Z3131 u57 57),(R Z7740 u98 98),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z5146⟩,⟨⟨(R u75 Z1406 75),(R (R Z6959 u70 70) u85 85),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2341,(R (R Z7482 u54 54) u118 118),Z2341,Z2341⟩,⟨Z3437,(R (R Z7824 u54 54) u118 118),Z3437,Z3437⟩,Z5458⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5814,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1645 96),(R Z7093 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2674,(R Z7595 u98 98),Z2674,Z2674⟩,Z3773⟩,⟨⟨Z894,(R Z6304 u85 85),Z894,Z894⟩,⟨Z2002,(R (R Z7206 u74 74) u82 82),Z2002,Z2002⟩,⟨Z2987,(R (R (R Z7681 u54 54) u85 85) u118 118),Z2987,Z2987⟩,Z4904⟩,⟨⟨(R u32 Z1206 32),(R (R Z6634 u54 54) u118 118),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u75 Z2219 75),(R Z7279 u74 74),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3182 u54 54),(R (R (R Z7759 u54 54) u98 98) u118 118),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z5230⟩,⟨⟨Z1466,(R (R Z6982 u70 70) u98 98),Z1466,Z1466⟩,⟨(R u112 Z2375 112),(R (R (R (R Z7507 u54 54) u82 82) u85 85) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3496,Z5534⟩⟩,⟨⟨⟨(R u75 (R Z563 u67 67) 75),(R Z5887 u74 74),(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7118 u98 98),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z7624 u54 54) u118 118),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3852⟩,⟨⟨Z991,(R Z6402 u85 85),Z991,Z991⟩,⟨(R u48 Z2032 48),(R (R (R Z7222 u54 54) u74 74) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7697,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z5064⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6889 u70 70) u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2261 48),(R (R (R Z7406 u54 54) u82 82) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3262,Z7780,Z3262,Z3262⟩,Z5277⟩,⟨⟨Z1508,(R Z7001 u70 70),Z1508,Z1508⟩,⟨(R u48 Z2410 48),(R (R Z7525 u82 82) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3559,Z5585⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5716,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1558 96),(R (R (R Z7027 u54 54) u70 70) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2475 112),(R Z7548 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3663⟩,⟨⟨Z671,(R Z6114 u82 82),Z671,Z671⟩,⟨(R u68 Z1864 68),Z7149,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2864 u54 54),(R (R Z7651 u85 85) u98 98),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3878⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R Z6468 u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7245 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3101,Z7722,Z3101,Z3101⟩,Z5107⟩,⟨⟨(R (R Z1357 u74 74) u82 82),(R (R (R Z6941 u54 54) u70 70) u118 118),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2319,Z7453,Z2319,Z2319⟩,⟨Z3340,(R (R Z7808 u54 54) u118 118),Z3340,Z3340⟩,Z5411⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5765,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1604 96),(R (R Z7077 u54 54) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2550 113),Z7579,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩,⟨⟨(R u75 Z767 75),(R (R Z6186 u74 74) u85 85),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1928,Z7172,Z1928,Z1928⟩,⟨Z2946,(R (R (R Z7668 u54 54) u85 85) u118 118),Z2946,Z2946⟩,Z4775⟩,⟨⟨Z1173,(R (R Z6582 u54 54) u118 118),Z1173,Z1173⟩,⟨(R Z2183 u98 98),(R Z7265 u74 74),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3146,(R Z7744 u98 98),Z3146,Z3146⟩,Z5173⟩,⟨⟨(R u32 Z1425 32),(R Z6964 u70 70),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2345,(R Z7492 u82 82),Z2345,Z2345⟩,⟨Z3447,Z7831,Z3447,Z3447⟩,Z5477⟩⟩,⟨⟨⟨Z471,Z5833,Z471,Z471⟩,⟨(R u96 Z1649 96),Z7100,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2678 u115 115),Z7603,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3821⟩,⟨⟨Z936,(R (R Z6330 u54 54) u118 118),Z936,Z936⟩,⟨Z2014,(R (R (R (R Z7210 u54 54) u74 74) u82 82) u118 118),Z2014,Z2014⟩,⟨Z2991,(R Z7685 u85 85),Z2991,Z2991⟩,Z4932⟩,⟨⟨(R u32 Z1218 32),Z6648,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u75 Z2230 75),(R (R (R Z7285 u54 54) u74 74) u118 118),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3210 u118 118),(R Z7763 u98 98),(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z5253⟩,⟨⟨Z1481,(R Z6986 u70 70),Z1481,Z1481⟩,⟨(R u112 Z2385 112),(R (R Z7512 u82 82) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3506,Z5541⟩⟩,⟨⟨⟨(R Z591 u4 4),(R (R Z6034 u70 70) u74 74),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u3 Z1774 3),(R Z7129 u98 98),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2797,(R (R Z7633 u85 85) u98 98),Z2797,Z2797⟩,Z3859⟩,⟨⟨(R u68 Z1021 68),(R Z6410 u98 98),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u48 Z2044 48),(R (R (R Z7228 u74 74) u85 85) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3031,Z7702,Z3031,Z3031⟩,Z5068⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z6893 u70 70),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2275 112),Z7416,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7788 u54 54) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5298⟩,⟨⟨(R Z1516 u85 85),(R Z7006 u70 70),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2430 112),(R (R Z7529 u82 82) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3613,Z5635⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5731,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u32 Z1575 32),(R Z7032 u70 70),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2479 112),(R (R (R Z7557 u54 54) u82 82) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3670⟩,⟨⟨Z679,(R Z6132 u98 98),Z679,Z679⟩,⟨Z1874,Z7156,Z1874,Z1874⟩,⟨Z2891,(R (R (R Z7655 u54 54) u85 85) u118 118),Z2891,Z2891⟩,Z3882⟩,⟨⟨(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),(R Z6492 u85 85),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z7250 u74 74) u98 98),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3107,Z7729,Z3107,Z3107⟩,Z5127⟩,⟨⟨Z1364,(R (R Z6950 u70 70) u82 82),Z1364,Z1364⟩,⟨Z2330,Z7459,Z2330,Z2330⟩,⟨Z3397,Z7812,Z3397,Z3397⟩,Z5424⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5772,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1608 96),(R Z7084 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2646,Z7584,Z2646,Z2646⟩,Z3761⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6199 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z7193 u74 74),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2965,(R Z7672 u85 85),Z2965,Z2965⟩,Z4805⟩,⟨⟨Z1192,Z6599,Z1192,Z1192⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z7269 u74 74),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3154,(R (R (R Z7749 u54 54) u98 98) u118 118),Z3154,Z3154⟩,Z5186⟩,⟨⟨(R u96 Z1440 96),(R (R Z6973 u70 70) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2350 48),(R Z7499 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3462,(R (R Z7845 u54 54) u118 118),Z3462,Z3462⟩,Z5504⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5847,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1653 96),(R Z7110 u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2693 49),Z7611,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3829⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6365 u82 82),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2019,(R (R Z7214 u74 74) u82 82),Z2019,Z2019⟩,⟨Z2995,(R Z7689 u98 98),Z2995,Z2995⟩,Z5001⟩,⟨⟨(R u96 Z1235 96),(R (R Z6680 u54 54) u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2236,(R Z7289 u74 74),Z2236,Z2236⟩,⟨Z3234,Z7769,Z3234,Z3234⟩,Z5261⟩,⟨⟨Z1485,(R (R Z6993 u70 70) u98 98),Z1485,Z1485⟩,⟨(R u112 Z2389 112),(R Z7516 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3521,Z5564⟩⟩,⟨⟨⟨Z621,(R (R Z6062 u70 70) u98 98),Z621,Z621⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7133 u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2815,(R (R (R Z7638 u54 54) u85 85) u118 118),Z2815,Z2815⟩,Z3863⟩,⟨⟨(R Z1037 u82 82),Z6418,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u112 Z2058 112),(R (R Z7232 u74 74) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3044,(R (R Z7707 u54 54) u118 118),Z3044,Z3044⟩,Z5072⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z6904 u70 70) u74 74),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2295,(R Z7425 u85 85),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7793,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5306⟩,⟨⟨(R u32 Z1521 32),(R Z7010 u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2434 112),(R (R (R Z7534 u54 54) u82 82) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3617,Z5671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u11 11),Z5703,(R (R (R u3 Z113 3) u4 4) u11 11),(R (R (R u3 Z113 3) u4 4) u11 11)⟩,⟨(R u32 Z1533 32),(R Z7016 u70 70),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2458 48),(R Z7539 u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3635⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6070 u70 70),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1821,(R (R Z7140 u54 54) u118 118),Z1821,Z1821⟩,⟨Z2827,(R (R Z7644 u85 85) u98 98),Z2827,Z2827⟩,Z3870⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z6443,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u112 Z2071 112),(R (R Z7237 u74 74) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3051 u115 115),Z7712,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5095⟩,⟨⟨Z1317,(R (R Z6909 u70 70) u74 74),Z1317,Z1317⟩,⟨Z2309,Z7435,Z2309,Z2309⟩,⟨Z3324,Z7799,Z3324,Z3324⟩,Z5362⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5744,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1580 32),(R (R Z7043 u74 74) u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2485 112),(R Z7569 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3701⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z6144,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1899,(R (R Z7163 u54 54) u118 118),Z1899,Z1899⟩,⟨(R u113 Z2928 113),(R Z7660 u85 85),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4754⟩,⟨⟨Z1159,Z6528,Z1159,Z1159⟩,⟨Z2144,(R Z7258 u74 74),Z2144,Z2144⟩,⟨Z3119,(R Z7737 u98 98),Z3119,Z3119⟩,Z5143⟩,⟨⟨Z1401,(R (R Z6955 u70 70) u82 82),Z1401,Z1401⟩,⟨Z2338,(R (R Z7479 u54 54) u118 118),Z2338,Z2338⟩,⟨Z3420,Z7817,Z3420,Z3420⟩,Z5450⟩⟩,⟨⟨⟨(R Z375 u4 4),Z5786,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 Z1642 32),(R (R (R Z7090 u54 54) u82 82) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2671,(R (R (R Z7592 u54 54) u98 98) u118 118),Z2671,Z2671⟩,Z3767⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z6216 u54 54) u74 74) u118 118),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R (R Z7203 u74 74) u82 82) u85 85),(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R (R Z1976 u70 70) u98 98) u118 118)⟩,⟨Z2979,(R (R (R Z7678 u54 54) u85 85) u118 118),Z2979,Z2979⟩,Z4848⟩,⟨⟨(R Z1198 u85 85),Z6613,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2203,(R Z7276 u74 74),Z2203,Z2203⟩,⟨Z3165,(R (R (R Z7754 u54 54) u98 98) u118 118),Z3165,Z3165⟩,Z5213⟩,⟨⟨(R u96 Z1456 96),(R (R Z6978 u70 70) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2362 48),(R (R Z7504 u82 82) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3491,Z7852,Z3491,Z3491⟩,Z5526⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5867,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1658 96),(R Z7115 u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2718 113),(R (R Z7618 u54 54) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3847⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z6384 u54 54) u82 82) u118 118),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2025,(R Z7219 u74 74),Z2025,Z2025⟩,⟨Z3006,(R Z7694 u98 98),Z3006,Z3006⟩,Z5061⟩,⟨⟨Z1255,Z6710,Z1255,Z1255⟩,⟨(R u48 Z2255 48),(R (R Z7401 u82 82) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3259,Z7775,Z3259,Z3259⟩,Z5266⟩,⟨⟨Z1499,(R (R Z6998 u70 70) u98 98),Z1499,Z1499⟩,⟨(R u48 Z2405 48),(R (R Z7522 u82 82) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3553,Z5579⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z181 66) 68),Z5707,(R u68 (R u66 Z181 66) 68),(R u68 (R u66 Z181 66) 68)⟩,⟨(R u96 Z1548 96),(R Z7021 u70 70),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2471 48),(R Z7544 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3644⟩,⟨⟨(R Z667 u73 73),(R (R (R Z6084 u54 54) u70 70) u118 118),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u68 Z1853 68),Z7146,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2835 u115 115),(R (R Z7648 u85 85) u98 98),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3874⟩,⟨⟨Z1100,(R Z6460 u85 85),Z1100,Z1100⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7241 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3078,(R (R Z7718 u54 54) u118 118),Z3078,Z3078⟩,Z5101⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R (R Z6913 u70 70) u74 74),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2313,(R (R (R Z7448 u54 54) u98 98) u118 118),Z2313,Z2313⟩,⟨Z3335,Z7804,Z3335,Z3335⟩,Z5393⟩⟩,⟨⟨⟨Z309,Z5750,Z309,Z309⟩,⟨(R u96 Z1600 96),(R Z7051 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2508 113),(R Z7576 u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3708⟩,⟨⟨Z740,(R Z6174 u74 74),Z740,Z740⟩,⟨(R (R Z1922 u69 69) u97 97),Z7169,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2936 113),(R Z7665 u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4767⟩,⟨⟨Z1163,Z6570,Z1163,Z1163⟩,⟨Z2159,(R Z7262 u74 74),Z2159,Z2159⟩,⟨Z3133,(R Z7741 u98 98),Z3133,Z3133⟩,Z5147⟩,⟨⟨Z1408,(R Z6960 u70 70),Z1408,Z1408⟩,⟨Z2342,(R (R Z7489 u82 82) u85 85),Z2342,Z2342⟩,⟨Z3439,(R (R Z7825 u54 54) u118 118),Z3439,Z3439⟩,Z5459⟩⟩,⟨⟨⟨(R u68 Z385 68),Z5816,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1646 96),(R Z7094 u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2675 u115 115),(R Z7596 u98 98),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3774⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6308,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2007,(R (R Z7207 u74 74) u82 82),Z2007,Z2007⟩,⟨Z2988,(R Z7682 u85 85),Z2988,Z2988⟩,Z4910⟩,⟨⟨(R u32 Z1209 32),(R (R Z6636 u54 54) u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u75 Z2224 75),(R Z7280 u74 74),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3184 u54 54),(R (R (R Z7760 u54 54) u98 98) u118 118),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z5236⟩,⟨⟨Z1474,(R Z6983 u70 70),Z1474,Z1474⟩,⟨(R u112 Z2376 112),(R (R Z7508 u82 82) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3498,Z5537⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R (R Z5934 u54 54) u118 118),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7123 u54 54) u118 118),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2787,(R (R Z7626 u54 54) u118 118),Z2787,Z2787⟩,Z3854⟩,⟨⟨Z993,(R Z6404 u85 85),Z993,Z993⟩,⟨(R u48 Z2038 48),(R Z7223 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7698,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z5065⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6890 u70 70),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2269 112),(R Z7410 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3264,Z7781,Z3264,Z3264⟩,Z5280⟩,⟨⟨Z1511,(R Z7002 u70 70),Z1511,Z1511⟩,⟨(R u48 Z2411 48),(R (R (R (R Z7526 u54 54) u82 82) u98 98) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3560,Z5603⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5720,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1561 96),(R (R (R Z7028 u54 54) u70 70) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2476 112),(R Z7550 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3665⟩,⟨⟨Z676,Z6118,Z676,Z676⟩,⟨(R Z1865 u98 98),Z7150,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2865,(R Z7652 u85 85),Z2865,Z2865⟩,Z3879⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z6473 u54 54) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2110,(R Z7246 u74 74),Z2110,Z2110⟩,⟨Z3103,(R (R Z7723 u54 54) u118 118),Z3103,Z3103⟩,Z5110⟩,⟨⟨(R (R Z1358 u74 74) u82 82),(R (R Z6946 u70 70) u82 82),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2326,Z7454,Z2326,Z2326⟩,⟨Z3378,(R (R Z7809 u54 54) u118 118),Z3378,Z3378⟩,Z5412⟩⟩,⟨⟨⟨Z320,Z5767,Z320,Z320⟩,⟨(R u96 Z1605 96),Z7079,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R (R Z2574 u82 82) u98 98) u118 118),Z7580,(R (R (R Z2574 u82 82) u98 98) u118 118),(R (R (R Z2574 u82 82) u98 98) u118 118)⟩,Z3758⟩,⟨⟨(R u75 Z768 75),(R Z6190 u74 74),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1931,(R (R Z7188 u74 74) u82 82),Z1931,Z1931⟩,⟨Z2958,(R Z7669 u85 85),Z2958,Z2958⟩,Z4779⟩,⟨⟨Z1180,(R (R Z6584 u54 54) u118 118),Z1180,Z1180⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z7266 u74 74),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3150,(R Z7746 u98 98),Z3150,Z3150⟩,Z5183⟩,⟨⟨(R u32 Z1430 32),(R (R (R Z6966 u54 54) u70 70) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2346,(R Z7493 u82 82),Z2346,Z2346⟩,⟨Z3452,(R (R Z7833 u54 54) u118 118),Z3452,Z3452⟩,Z5480⟩⟩,⟨⟨⟨Z472,Z5836,Z472,Z472⟩,⟨(R u96 Z1650 96),(R (R Z7102 u54 54) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2679 u115 115),(R (R Z7607 u54 54) u118 118),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3823⟩,⟨⟨(R u3 Z942 3),(R (R Z6332 u54 54) u118 118),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z2015,(R (R Z7211 u74 74) u82 82),Z2015,Z2015⟩,⟨Z2992,(R Z7686 u85 85),Z2992,Z2992⟩,Z4952⟩,⟨⟨(R u32 Z1219 32),(R (R Z6656 u54 54) u118 118),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u75 Z2231 75),(R (R (R Z7286 u54 54) u74 74) u118 118),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3211,(R Z7765 u98 98),Z3211,Z3211⟩,Z5258⟩,⟨⟨Z1482,(R (R (R Z6987 u54 54) u70 70) u118 118),Z1482,Z1482⟩,⟨(R u112 Z2386 112),(R Z7513 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3510,Z5548⟩⟩,⟨⟨⟨(R u75 (R u68 Z599 68) 75),(R Z6050 u70 70),(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u3 Z1783 3),(R Z7130 u98 98),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2807,(R Z7634 u85 85),Z2807,Z2807⟩,Z3860⟩,⟨⟨(R u68 Z1023 68),Z6413,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u48 Z2047 48),(R (R Z7229 u74 74) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3032,Z7704,Z3032,Z3032⟩,Z5069⟩,⟨⟨(R Z1302 u81 81),(R (R (R Z6896 u54 54) u70 70) u118 118),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2279 112),(R (R Z7418 u54 54) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7789 u54 54) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5303⟩,⟨⟨(R Z1517 u85 85),(R Z7007 u70 70),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2431 112),(R (R Z7530 u82 82) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3614,Z5640⟩⟩⟩,⟨⟨⟨⟨Z261,Z5733,Z261,Z261⟩,⟨(R u32 Z1576 32),(R Z7035 u70 70),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2480 112),(R (R (R Z7558 u54 54) u82 82) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3672⟩,⟨⟨Z697,Z6134,Z697,Z697⟩,⟨Z1879,Z7157,Z1879,Z1879⟩,⟨(R Z2892 u118 118),(R Z7656 u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3884⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u118 118),Z6512,(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7251 u74 74) u98 98),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3108,Z7732,Z3108,Z3108⟩,Z5139⟩,⟨⟨Z1371,(R (R Z6951 u70 70) u82 82),Z1371,Z1371⟩,⟨Z2332,Z7460,Z2332,Z2332⟩,⟨Z3399,Z7813,Z3399,Z3399⟩,Z5427⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5773,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1628 32),(R (R Z7085 u82 82) u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2647,(R Z7588 u98 98),Z2647,Z2647⟩,Z3762⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6202 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R (R Z7197 u54 54) u74 74) u118 118),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z7673 u54 54) u85 85) u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4806⟩,⟨⟨Z1193,Z6602,Z1193,Z1193⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z7270 u74 74),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3155,(R Z7750 u98 98),Z3155,Z3155⟩,Z5192⟩,⟨⟨(R u96 Z1444 96),(R (R Z6974 u70 70) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2351 48),(R Z7500 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3465,(R (R Z7846 u54 54) u118 118),Z3465,Z3465⟩,Z5505⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5851,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1654 96),(R Z7111 u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2694 49),Z7612,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3830⟩,⟨⟨Z967,(R Z6366 u82 82),Z967,Z967⟩,⟨Z2021,(R (R Z7215 u74 74) u85 85),Z2021,Z2021⟩,⟨Z2996,(R Z7690 u98 98),Z2996,Z2996⟩,Z5007⟩,⟨⟨(R u96 Z1236 96),(R (R Z6682 u54 54) u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2243 48),(R Z7291 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3235,Z7770,Z3235,Z3235⟩,Z5262⟩,⟨⟨Z1486,(R (R Z6994 u70 70) u98 98),Z1486,Z1486⟩,⟨(R u112 Z2390 112),(R (R (R Z7517 u54 54) u82 82) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3522,Z5565⟩⟩,⟨⟨⟨Z622,(R (R Z6064 u70 70) u98 98),Z622,Z622⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7134 u98 98),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2817,(R Z7639 u85 85),Z2817,Z2817⟩,Z3864⟩,⟨⟨Z1044,Z6422,Z1044,Z1044⟩,⟨(R u112 Z2061 112),(R (R (R (R Z7233 u54 54) u74 74) u85 85) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3046 u115 115),Z7708,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5083⟩,⟨⟨Z1307,(R (R (R Z6905 u70 70) u74 74) u85 85),Z1307,Z1307⟩,⟨Z2300,(R (R (R Z7429 u54 54) u85 85) u118 118),Z2300,Z2300⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7795,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5316⟩,⟨⟨(R u32 Z1522 32),(R (R (R Z7011 u54 54) u70 70) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2435 112),(R Z7535 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3618,Z5679⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23234 ok23234)
