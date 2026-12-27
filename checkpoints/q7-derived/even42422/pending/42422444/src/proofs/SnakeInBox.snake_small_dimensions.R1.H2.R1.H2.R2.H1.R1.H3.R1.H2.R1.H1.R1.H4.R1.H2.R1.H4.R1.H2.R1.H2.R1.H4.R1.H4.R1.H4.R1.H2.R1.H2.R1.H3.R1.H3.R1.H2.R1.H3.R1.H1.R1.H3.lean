import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s43549 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3522833) (lf 1062964968028782642) (lf 1106053)) (node (lf 97318121824421) (lf 8043591150937750011934) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829174317131) (lf 1107962482805096460) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925349) (lf 8707556834106585333772) (lf 1925349) (lf 1925349))) (node (node (lf 112710479126669) (lf 3457353) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703057) (lf 7822239238048180518958) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378695822) (lf 891802896977936420) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104127639757) (lf 7305649321597894688782) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14295670941) (lf 3375481) (lf 14295670941) (lf 14295670941)) (node (lf 67624193450035) (lf 9298077849736501100602) (lf 67624193450035) (lf 67624193450035)) (node (lf 119311441748167) (lf 1157554859894734918) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 9002758790178584969242) (lf 2023543) (lf 2023543))) (node (node (lf 121508719730843) (lf 9298140877041540218896) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515681) (lf 9371927891819419615318) (lf 1515681) (lf 1515681)) (node (lf 9224362949183415074970) (lf 738665109035188232) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 68727329366077) (lf 9002902910864219226148) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1171591) (lf 3440927) (lf 7748542345840383574084) (lf 1171591)) (node (lf 15772115117) (lf 8855364983772758523934) (lf 15772115117) (lf 15772115117)) (node (lf 42336231399437) (lf 1157536164438687758) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023655) (lf 7305658327697637818380) (lf 2023655) (lf 2023655))) (node (node (lf 1216014782356914191) (lf 3424597) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 31339638579237) (lf 9371873826633658515502) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448465) (lf 891803996489564198) (lf 14027448465) (lf 14027448465)) (node (lf 8523751531) (lf 909805195020877838) (lf 8523751531) (lf 8523751531))) (node (node (lf 100066162573446) (lf 3441021) (lf 100066162573446) (lf 100066162573446)) (node (lf 8389107765) (lf 8855355999663247949896) (lf 8389107765) (lf 8389107765)) (node (lf 8120901719) (lf 1157554860700041298) (lf 8120901719) (lf 8120901719)) (node (lf 9372063017957968363734) (lf 9076680874462378754074) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 122608365592731) (lf 9371765728147973521432) (lf 122608365592731) (lf 122608365592731)) (node (lf 117111478853765) (lf 88521021857818) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832804045) (lf 891787497708077064) (lf 14832804045) (lf 14832804045)) (node (lf 8523800671) (lf 909818389160411174) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 110510650499207) (lf 3457321) (lf 9002920943954426413126) (lf 110510650499207)) (node (lf 12684992677) (lf 8043618178033072422952) (lf 12684992677) (lf 12684992677)) (node (lf 130305886871693) (lf 747682203089248282) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117024664420122824) (lf 9002893890470824935436) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 9346855575561) (lf 3195235) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638307680295) (lf 8855355988668131672116) (lf 34638307680295) (lf 34638307680295)) (node (lf 133605361377491) (lf 111061479538738) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175177937) (lf 9076689875064563744782) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269787) (lf 7600770206279531741200) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 9371909871923351961676) (lf 8523341883) (lf 8523341883)) (node (lf 14564270233) (lf 6051162634893771505672) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812229816) (lf 9224317877447106904090) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1315079681447624741) (lf 8043492070646436053020) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127007486189767) (lf 891787501667663880) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114587355) (lf 8707754990291166740488) (lf 17114587355) (lf 17114587355)) (node (lf 2105593) (lf 9002902911963730853926) (lf 2105593) (lf 2105593)))) (node (node (node (lf 7379454317793297612932) (lf 3473729) (lf 9224317903835385970762) (lf 7379454317793297612932)) (node (lf 11879702695) (lf 7527172396562072010796) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 945840592800858138) (lf 6375989323) (lf 6375989323)) (node (lf 16846250187) (lf 9003074034455920082956) (lf 16846250187) (lf 16846250187))) (node (node (lf 7674566190327676371080) (lf 3309935) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639541) (lf 9371864823832450269238) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206611) (lf 945863682545041476) (lf 134705007206611) (lf 134705007206611)) (node (lf 1675407239156768820) (lf 6125057707475405668378) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 119857371906203) (lf 7379535378184181071888) (lf 119857371906203) (lf 119857371906203)) (node (lf 516157) (lf 8855419053356566134862) (lf 516157) (lf 516157)) (node (lf 121510733373595) (lf 8707502788712033533960) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067163867) (lf 909817289648783396) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 161631296618535) (lf 9371873816738053865500) (lf 161631296618535) (lf 161631296618535)) (node (lf 12101460473106039095304) (lf 1157509776025010188) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827033) (lf 9224479997138087886856) (lf 1827033) (lf 1827033)) (node (lf 3326217) (lf 945863679390810162) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 11074084997) (lf 3408153) (lf 1099008059235991602) (lf 11074084997)) (node (lf 11879653543) (lf 9297978755151535980574) (lf 11879653543) (lf 11879653543)) (node (lf 1486246157188956235) (lf 738678859104550926) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1990891) (lf 6125057699778824273932) (lf 1990891) (lf 1990891))) (node (node (lf 774704907479523460) (lf 3244363) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16174686383) (lf 9371765740242601426990) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 945846090358997028) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091565) (lf 9002749776382260445198) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 116560313417880) (lf 3473785) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685107355) (lf 9371873833230728282170) (lf 12685107355) (lf 12685107355)) (node (lf 16577667287) (lf 1126008769299300422) (lf 16577667287) (lf 16577667287)) (node (lf 69826975031351) (lf 891797393312727066) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302559) (lf 9372080975723843518480) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 9372062999808240975958) (lf 2105505) (lf 2105505)) (node (lf 8389369947) (lf 8707601867903835865096) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245805) (lf 8707773020082839044132) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1630343) (lf 3178789) (lf 9224281871739832057924) (lf 1630343)) (node (lf 15704899756) (lf 9371900839435329765406) (lf 15704899756) (lf 15704899756)) (node (lf 59929625468941) (lf 1062927584633036814) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577781927) (lf 9002758782482003574796) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431687) (lf 3539287) (lf 113809185431687) (lf 113809185431687)) (node (lf 93091568025198314593337380) (lf 9150548926545760272430) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948553) (lf 945847192018108454) (lf 16174948553) (lf 16174948553)) (node (lf 7583948847) (lf 1107963581577969678) (lf 7583948847) (lf 7583948847))) (node (node (lf 117659959279750) (lf 3359103) (lf 117659959279750) (lf 117659959279750)) (node (lf 12685107381) (lf 9372026963314640552008) (lf 12685107381) (lf 12685107381)) (node (lf 5973385241) (lf 1157560358258262098) (lf 5973385241) (lf 5973385241)) (node (lf 9372063017957162926262) (lf 8707755000186771390490) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1318945) (lf 8043681219631762702360) (lf 1318945) (lf 1318945)) (node (lf 954875284611965060) (lf 725156514947497992) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14832738461) (lf 1098953083654127624) (lf 14832738461) (lf 14832738461)) (node (lf 1153061709118619870) (lf 1107976775717503014) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 84122371432581) (lf 3195187) (lf 9002956972751445442630) (lf 84122371432581)) (node (lf 15906349229) (lf 9371864816135868874792) (lf 15906349229) (lf 15906349229)) (node (lf 8707854109071898132676) (lf 84665751052314) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117024664419893416) (lf 8707754992490189996044) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 44531361898505) (lf 3342691) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639143) (lf 8043735278220454035508) (lf 12416639143) (lf 12416639143)) (node (lf 133055538446547) (lf 129753177489458) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846332147) (lf 9002920913168100835342) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959660571) (lf 7379454313390888255504) (lf 3959660571) (lf 3959660571)) (node (lf 8523341855) (lf 9150666036628746534988) (lf 8523341855) (lf 8523341855)) (node (lf 67626341195859) (lf 7305541231908302716936) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727732002875) (lf 9076897047244492931098) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 99517413531813) (lf 8043537106642709839900) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007083520135) (lf 945844441561317384) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967038111) (lf 7748542312855034740744) (lf 14967038111) (lf 14967038111)) (node (lf 3252619) (lf 8707773021182350671910) (lf 3252619) (lf 3252619)))) (node (node (node (lf 24740957921293) (lf 3178821) (lf 9076897073632771997770) (lf 24740957921293)) (node (lf 11745419407) (lf 9150503889449974857772) (lf 11745419407) (lf 11745419407)) (node (lf 6375989263) (lf 1098966830100152346) (lf 6375989263) (lf 6375989263)) (node (lf 68727060930667) (lf 6125012664882062114830) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 417819) (lf 3457393) (lf 417819) (lf 417819)) (node (lf 12416639157) (lf 9371873831031705026614) (lf 12416639157) (lf 12416639157)) (node (lf 16443416787) (lf 1098986069875916868) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028053) (lf 7453223280784909303834) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1286173) (lf 9371783738148436525072) (lf 1286173) (lf 1286173)) (node (lf 466993) (lf 9298239990318203011150) (lf 466993) (lf 466993)) (node (lf 122610245066907) (lf 6051225685288554807304) (lf 122610245066907) (lf 122610245066907)) (node (lf 138005018534075) (lf 1107975676205875236) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 96218610196615) (lf 9298140883638609985564) (lf 96218610196615) (lf 96218610196615)) (node (lf 13490512069) (lf 1157516373094875148) (lf 13490512069) (lf 13490512069)) (node (lf 1810649) (lf 7231763265011608305676) (lf 1810649) (lf 1810649)) (node (lf 3293453) (lf 1126007667169984562) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 13221601413) (lf 3375389) (lf 1126034055449444402) (lf 13221601413)) (node (lf 11879653541) (lf 9297996769550045495326) (lf 11879653541) (lf 11879653541)) (node (lf 119860593524939) (lf 88520215904270) (lf 119860593524939) (lf 119860593524939)) (node (lf 1876165) (lf 7453223273088327909388) (lf 1876165) (lf 1876165))) (node (node (lf 918828892453707908) (lf 3391821) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879653521) (lf 9150503890549486485550) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 1157560355171254308) (lf 7583965261) (lf 7583965261)) (node (lf 130307497500845) (lf 7305658328797149446158) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12282224793) (lf 3195259) (lf 12282224793) (lf 12282224793)) (node (lf 16845889723) (lf 9298122885732774887482) (lf 16845889723) (lf 16845889723)) (node (lf 135804116164807) (lf 1098989367538040865) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684415537855774774) (lf 1098962979258777626) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10551960966121102983182) (lf 9371648634557661675544) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1459212463857270853) (lf 9372063002007264231514) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241820701) (lf 7231871349203642138632) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345131196) (lf 8707809048879858073636) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 40133852274697) (lf 3309861) (lf 9224317900536851087428) (lf 40133852274697)) (node (lf 59926672416781) (lf 9298140884738121613342) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082885) (lf 1098966829294845966) (lf 114912724082885) (lf 114912724082885)) (node (lf 16711999657) (lf 909804095509250060) (lf 16711999657) (lf 16711999657))) (node (node (lf 113811198697607) (lf 3375457) (lf 113811198697607) (lf 113811198697607)) (node (lf 16443187381) (lf 9372062977818008420398) (lf 16443187381) (lf 16443187381)) (node (lf 50033618231379) (lf 1157560355305472038) (lf 50033618231379) (lf 50033618231379)) (node (lf 1648386740367212622) (lf 7748515294555805351950) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 10330573028833030774792) (lf 7600743184681767469072) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685058221) (lf 8043708269816829296716) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 1157560360003092588) (lf 14564384981) (lf 14564384981)) (node (lf 13872528070710259515448) (lf 7748542322750639390746) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 270353) (lf 9371864807339775852568) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 1157515273314795528) (lf 1630279) (lf 1630279)) (node (lf 6376054863) (lf 7453367386077380771848) (lf 6376054863) (lf 6376054863)) (node (lf 1153061708849987774) (lf 7748515307749944885286) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 110511187370117) (lf 3391797) (lf 9076861042636729712710) (lf 110511187370117)) (node (lf 130304812884133) (lf 9372080988917983051816) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 882794047985975322) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8255283307) (lf 7748542315054057996300) (lf 8255283307) (lf 8255283307))) (node (node (lf 82209907429036952849072140) (lf 3260781) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802505322663) (lf 9372026952319524274228) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327672045637) (lf 135250735710258) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 9002956941965119864846) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107160603) (lf 7379481334988652527632) (lf 6107160603) (lf 6107160603)) (node (lf 17114325179) (lf 9372062994310682837068) (lf 17114325179) (lf 17114325179)) (node (lf 67626072694811) (lf 9002641686692668473352) (lf 67626072694811) (lf 67626072694811)) (node (lf 13946306041455445885018) (lf 7231871364596804927524) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 125906229502117) (lf 7527109337371195686940) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575865442438) (lf 1157559253780561928) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 778333) (lf 9224281838754483224584) (lf 778333) (lf 778333)) (node (lf 3449251) (lf 8707809049979369701414) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1206988891270283277) (lf 3293509) (lf 9076861049233799479378) (lf 1206988891270283277)) (node (lf 3288719405) (lf 9371873825534146887724) (lf 3288719405) (lf 3288719405)) (node (lf 122609439695047) (lf 1125988427864424474) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727060930637) (lf 7453178238191565750286) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10537345157) (lf 3277173) (lf 10537345157) (lf 10537345157)) (node (lf 12416622761) (lf 9371909859828724056118) (lf 12416622761) (lf 12416622761)) (node (lf 16443416773) (lf 1126007669787672644) (lf 16443416773) (lf 16443416773)) (node (lf 139104664330421) (lf 9076536759274302636058) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164982626875817996) (lf 7600977371862391160848) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564849) (lf 9372081009808703979598) (lf 1564849) (lf 1564849)) (node (lf 138003407855819) (lf 7305604282303086018568) (lf 138003407855819) (lf 138003407855819)) (node (lf 9372081034554964132026) (lf 7748515306650433257508) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1035927981128999046) (lf 9372080982320913285148) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13490512009) (lf 1157532865769537548) (lf 13490512009) (lf 13490512009)) (node (lf 1777873) (lf 9224011624975863758860) (lf 1777873) (lf 1777873)) (node (lf 3244303) (lf 1098987168514752562) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 9597689991) (lf 3490077) (lf 8707755023276515573828) (lf 9597689991)) (node (lf 11879653513) (lf 8043699237328807100446) (lf 11879653513) (lf 11879653513)) (node (lf 1679437) (lf 891790796242821134) (lf 1679437) (lf 1679437)) (node (lf 15906676901) (lf 9076536751577721241612) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789811215) (lf 3227987) (lf 43432789811215) (lf 43432789811215)) (node (lf 3959857203) (lf 8043708253324154880046) (lf 3959857203) (lf 3959857203)) (node (lf 7583965201) (lf 141298384650278) (lf 7583965201) (lf 7583965201)) (node (lf 8855504637150434525356) (lf 9002758783581515202574) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429905049) (lf 3309947) (lf 14429905049) (lf 14429905049)) (node (lf 4094124061) (lf 9298140900131284402234) (lf 4094124061) (lf 4094124061)) (node (lf 16577650887) (lf 1107996567665557578) (lf 16577650887) (lf 16577650887)) (node (lf 136905775308983) (lf 7453367395972985421850) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10671579279) (lf 7379454317788934766616) (lf 10671579279) (lf 10671579279)) (node (lf 178126521466949) (lf 9372081028500401651824) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832853205) (lf 8707610875103090622472) (lf 14832853205) (lf 14832853205)) (node (lf 2089087) (lf 9224434976534976888868) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1188989886728896521) (lf 3227943) (lf 9224471022924181962820) (lf 1188989886728896521)) (node (lf 11068532865974057410572) (lf 9298275992726942973982) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130305886871749) (lf 1125988427059118094) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712081609) (lf 1107962482066341900) (lf 16712081609) (lf 16712081609))) (node (node (lf 927837190414786694) (lf 3490145) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1098981675520925860) (lf 8043618184630142189620) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1522266157846528083) (lf 107760797122610) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1974385) (lf 7453376396575170412558) (lf 1974385) (lf 1974385))) (node (node (lf 1777817) (lf 7600761199080276983824) (lf 1777817) (lf 1777817)) (node (lf 16980091053) (lf 8855392030659290234956) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 1126035157578367094) (lf 14564368585) (lf 14564368585)) (node (lf 16712130805) (lf 9224281848650087874586) (lf 16712130805) (lf 16712130805))) (node (node (lf 1319057) (lf 9372080980121890029592) (lf 1319057) (lf 1319057)) (node (lf 179225630408775) (lf 74775448141832) (lf 179225630408775) (lf 179225630408775)) (node (lf 6375989279) (lf 9076680864566774104072) (lf 6375989279) (lf 6375989279)) (node (lf 1056889) (lf 9224254833649393369126) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 9224480031222948347974) (lf 110512261243017)) (node (lf 3288719399) (lf 9297978762848117375020) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 909815645750247450) (lf 5436465227) (lf 5436465227)) (node (lf 8255266891) (lf 8707809035685718540300) (lf 8255266891) (lf 8255266891))) (node (node (lf 97316511015053) (lf 3211631) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655833) (lf 8043618185729653817398) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 1157533969039278148) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867061) (lf 9076861011850404134926) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407194837147) (lf 7379508356586416799760) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819226783) (lf 8855401038958056620110) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439179) (lf 639585917232857096) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140467) (lf 8707610890496253411364) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1026919682362613892) (lf 8043699236229295472668) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 40136939708425) (lf 1157562552315494408) (lf 40136939708425) (lf 40136939708425)) (node (lf 729169) (lf 9224317867551502254088) (lf 729169) (lf 729169)) (node (lf 3383707) (lf 9224434977634488516646) (lf 3383707) (lf 3383707)))) (node (node (node (lf 86321394720901) (lf 3227975) (lf 9224480037820018114642) (lf 86321394720901)) (node (lf 3288702993) (lf 9372062976718496792620) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378728646) (lf 90170758414372) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 13429788193594314408012) (lf 9076491716680959082510) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 14295441541) (lf 3252619) (lf 14295441541) (lf 14295441541)) (node (lf 16711622825) (lf 9372062982216054931510) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003847) (lf 945864778902454305) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618382004) (lf 7305658335394219212826) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10537361549) (lf 8043708236831480463376) (lf 10537361549) (lf 10537361549)) (node (lf 1548465) (lf 9372026969911710318676) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675210) (lf 9002704737087451774984) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 9224254832549881741348) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31338833174565) (lf 8043555122140730982430) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027399305) (lf 945844441829752844) (lf 14027399305) (lf 14027399305)) (node (lf 1712289) (lf 7231817308207136849932) (lf 1712289) (lf 1712289)) (node (lf 3408145) (lf 1062960569982206002) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 1097860) (lf 3358995) (lf 1098993765584617522) (lf 1097860)) (node (lf 101716168335525) (lf 7379517371482252951582) (lf 101716168335525) (lf 101716168335525)) (node (lf 12175328519692063703115) (lf 1157560353560641548) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1990885) (lf 9002704739286475030540) (lf 1990885) (lf 1990885))) (node (node (lf 112711552868493) (lf 3539273) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 7896026214343152943150) (lf 11879702701) (lf 11879702701)) (node (lf 999912930287337614) (lf 1157536165915082788) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 130307900154029) (lf 7453223274187839537166) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295670917) (lf 3408249) (lf 14295670917) (lf 14295670917)) (node (lf 67624193450011) (lf 9371864826031473524794) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804250415315) (lf 1157559257941311558) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827109511255) (lf 9076545766473557393434) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12684861581) (lf 9371927853336512643088) (lf 12684861581) (lf 12684861581)) (node (lf 2105529) (lf 9150666042126304673878) (lf 2105529) (lf 2105529)) (node (lf 9224371956382669815962) (lf 7305649318299359805448) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 9076689887159191650340) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208351879) (lf 3473695) (lf 8707773037675025088580) (lf 11208351879)) (node (lf 15772115119) (lf 9150512888952648220702) (lf 15772115119) (lf 15772115119)) (node (lf 59928551710733) (lf 945844441963970574) (lf 59928551710733) (lf 59928551710733)) (node (lf 1892551) (lf 7453232280287582666764) (lf 1892551) (lf 1892551))) (node (node (lf 1216014783430656015) (lf 3539285) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 33538661834789) (lf 8855392014166615818286) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 1157533967026012198) (lf 14027432137) (lf 14027432137)) (node (lf 7584178255) (lf 945833992576712718) (lf 7584178255) (lf 7584178255))) (node (node (lf 117658348617862) (lf 3473789) (lf 117658348617862) (lf 117658348617862)) (node (lf 4094009373) (lf 9298077857433082495048) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 1098993768604794962) (lf 5973401625) (lf 5973401625)) (node (lf 9372063017957968363702) (lf 9224254827052323602458) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12819095695) (lf 7379535382582227583000) (lf 12819095695) (lf 12819095695)) (node (lf 125908377247941) (lf 141301337702433) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353237) (lf 909801896485994504) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634616894) (lf 945847186716246054) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 92919001325703) (lf 3522857) (lf 9076707920249398837318) (lf 92919001325703)) (node (lf 11611185293) (lf 9371846801737359360040) (lf 11611185293) (lf 11611185293)) (node (lf 114912724033677) (lf 747686059164614682) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117024664420122792) (lf 9224254819355742208012) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 26939175854093) (lf 3228003) (lf 26939175854093) (lf 26939175854093)) (node (lf 65425170161715) (lf 9298077846437966217268) (lf 65425170161715) (lf 65425170161715)) (node (lf 119861130461395) (lf 141300800766002) (lf 119861130461395) (lf 119861130461395)) (node (lf 16175177905) (lf 9224263827654508593166) (lf 16175177905) (lf 16175177905))) (node (node (lf 2080612379) (lf 8043492064049366286352) (lf 2080612379) (lf 2080612379)) (node (lf 4228309039) (lf 8855419052257054507084) (lf 4228309039) (lf 4228309039)) (node (lf 16711884953) (lf 6124949611188743929864) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 9003074042152501477402) (lf 2056315) (lf 2056315))) (node (node (lf 160531650773029) (lf 9297870667660967264284) (lf 160531650773029) (lf 160531650773029)) (node (lf 113812943986823) (lf 1157533965012746248) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967070879) (lf 9002902895471056437256) (lf 14967070879) (lf 14967070879)) (node (lf 2105585) (lf 9076689888258703278118) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7379454317793767399558) (lf 3506497) (lf 9003074068540780544074) (lf 7379454317793767399558)) (node (lf 11879702671) (lf 7600977387255553949740) (lf 11879702671) (lf 11879702671)) (node (lf 5302214671) (lf 1157540563290570778) (lf 5302214671) (lf 5302214671)) (node (lf 2056427) (lf 9076861010750892507148) (lf 2056427) (lf 2056427))) (node (node (lf 7674638256168252850316) (lf 3375473) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 7896134305132256542774) (lf 3825541145) (lf 3825541145)) (node (lf 14832804051) (lf 1157540566109143108) (lf 14832804051) (lf 14832804051)) (node (lf 1675405039931916340) (lf 738675004639838234) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 981886983952629915) (lf 7527109330774125920272) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516153) (lf 9298140911126400680014) (lf 516153) (lf 516153)) (node (lf 138003542139035) (lf 9002650693891923230728) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067032763) (lf 945846087204618276) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 161631833489447) (lf 9371900838335818137628) (lf 161631833489447) (lf 161631833489447)) (node (lf 12101460473106039078920) (lf 738678858970333196) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1827025) (lf 6051171644292049518604) (lf 1827025) (lf 1827025)) (node (lf 3178765) (lf 1062957271447273522) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 13221568645) (lf 3424537) (lf 1108015258624950322) (lf 13221568645)) (node (lf 12416524455) (lf 9371765731446508404766) (lf 12416524455) (lf 12416524455)) (node (lf 1486246157188972619) (lf 1157515273717448718) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 133056612319460) (lf 738667308058443788) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 918820095555379332) (lf 3260747) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879686313) (lf 7600959373956556062766) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 1157540563961659428) (lf 7583965263) (lf 7583965263)) (node (lf 132507057627309) (lf 9224110705267177717774) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 116560313385092) (lf 3506553) (lf 116560313385092) (lf 116560313385092)) (node (lf 16845873339) (lf 8043735281518988918842) (lf 16845873339) (lf 16845873339)) (node (lf 122609976631495) (lf 1157562556476244038) (lf 122609976631495) (lf 122609976631495)) (node (lf 1684415537923154006) (lf 909811792090644506) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 34636696870927) (lf 7379400274593406222360) (lf 34636696870927) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 9372081014206750490710) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869853) (lf 9076536749378697986056) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245757) (lf 9002920925262728740900) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 8707809066472044118084) (lf 13356032135)) (node (lf 15704998060) (lf 8043744273325080887326) (lf 15704998060) (lf 15704998060)) (node (lf 100344237589254090412032012) (lf 1062938032275816462) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 9224119711366920847372) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198713999) (lf 3359067) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363716799950966136882) (lf 9371909855430677545006) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027399313) (lf 1157540564095877158) (lf 14027399313) (lf 14027399313)) (node (lf 8523702319) (lf 1125977980355887118) (lf 8523702319) (lf 8523702319))) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 9372062992111659581512) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 1126015366369067090) (lf 8120901705) (lf 8120901705)) (node (lf 9372058511608756486326) (lf 9002902905366661087258) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 270367) (lf 9371846792941266337816) (lf 270367) (lf 270367)) (node (lf 1026932878649892996) (lf 1157502079175065608) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6376087639) (lf 1107960283043086344) (lf 6376087639) (lf 6376087639)) (node (lf 1153061709118619838) (lf 1125991174495420454) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 92918464454789) (lf 3277107) (lf 9076743949046417866822) (lf 92918464454789)) (node (lf 15906218125) (lf 8855392010868080934952) (lf 15906218125) (lf 15906218125)) (node (lf 8117504253868195217548) (lf 88521021210650) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117024664285675688) (lf 9002902897670079692812) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 26939175837705) (lf 3178861) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802102669479) (lf 9371900851529957670964) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 141303082745906) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 9076707889463073259534) (lf 16443662547) (lf 16443662547))) (node (node (lf 6107144219) (lf 8855193839290336739344) (lf 6107144219) (lf 6107144219)) (node (lf 12819325111) (lf 9298239989218691383372) (lf 12819325111) (lf 12819325111)) (node (lf 67626341195851) (lf 7453115184498247565320) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727731871803) (lf 9224470999834437779482) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 95119098552453) (lf 7379472334386467536924) (lf 95119098552453) (lf 95119098552453)) (node (lf 963883583378350214) (lf 945830697196208136) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 17114587343) (lf 8707773004689676255240) (lf 17114587343) (lf 17114587343)) (node (lf 3318163) (lf 9002920926362240368678) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42333143965709) (lf 3195205) (lf 9224471026222716846154) (lf 42333143965709)) (node (lf 12819226767) (lf 9298077842039919706156) (lf 12819226767) (lf 12819226767)) (node (lf 114912858300615) (lf 1157559254988521498) (lf 114912858300615) (lf 114912858300615)) (node (lf 68726792478797) (lf 693632411296284686) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 679963) (lf 3482023) (lf 679963) (lf 679963)) (node (lf 12416639145) (lf 8855392018564662329398) (lf 12416639145) (lf 12416639145)) (node (lf 14564368581) (lf 1157559257807093828) (lf 14564368581) (lf 14564368581)) (node (lf 139104933028021) (lf 7748371185964799000602) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 33537051025421) (lf 7600959357463881646096) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 9372026966613175435342) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356811) (lf 6125012661583527231496) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034555501134042) (lf 1125990074983792676) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 819750800968704134) (lf 9371927859933582409756) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 110514274869385) (lf 88520081686540) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810641) (lf 7305550241306580729868) (lf 1810641) (lf 1810641)) (node (lf 3326221) (lf 909835981346619442) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1351813) (lf 3391773) (lf 1126035154961088562) (lf 1351813)) (node (lf 101716168319113) (lf 9371783745845017919518) (lf 101716168319113) (lf 101716168319113)) (node (lf 128656686547147) (lf 141296774037518) (lf 128656686547147) (lf 128656686547147)) (node (lf 1876133) (lf 7748371178268217606156) (lf 1876133) (lf 1876133))) (node (node (lf 7527046286980976582788) (lf 3457357) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686377) (lf 9298077843139431333934) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 1125990077601628196) (lf 5436448785) (lf 5436448785)) (node (lf 139104127393965) (lf 7453232281387094294542) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429708441) (lf 3219847) (lf 14429708441) (lf 14429708441)) (node (lf 138001528610971) (lf 9371909862027747311674) (lf 138001528610971) (lf 138001528610971)) (node (lf 14430134471) (lf 1098989368410800202) (lf 14430134471) (lf 14430134471)) (node (lf 136905775538391) (lf 1107970178647736346) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10551960982613844549658) (lf 7379409281792660979736) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1459212463857270853) (lf 9372081016405773746266) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369933) (lf 7305658325498614562824) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345000124) (lf 9076743930354720194596) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40134926016521) (lf 3326245) (lf 9003074065242245660740) (lf 40134926016521)) (node (lf 59927477723173) (lf 9371927861033094037534) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323595) (lf 1098956383061966862) (lf 130306155323595) (lf 130306155323595)) (node (lf 15503794345) (lf 945832893065084940) (lf 15503794345) (lf 15503794345))) (node (node (lf 113811198828687) (lf 3408225) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058213) (lf 9372080992216517935150) (lf 12685058213) (lf 12685058213)) (node (lf 5839167571) (lf 1157562554328760358) (lf 5839167571) (lf 5839167571)) (node (lf 1648386740367212590) (lf 8707745986390446866446) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 10330573028833030774792) (lf 9371630615761105649680) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685058205) (lf 8855365009061525962828) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 1157562559026380908) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950812216) (lf 8707773014585280905242) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319071) (lf 9371900836136794882072) (lf 1319071) (lf 1319071)) (node (lf 47834058006599) (lf 747686057956655112) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604055) (lf 7748515291257270468616) (lf 8523604055) (lf 8523604055)) (node (lf 2105473) (lf 8707745999584586399782) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261111941) (lf 3424565) (lf 9224434995226674561094) (lf 110512261111941)) (node (lf 130303739076749) (lf 7527082324569524437036) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 1157532866709061658) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742795) (lf 9002920912068589207564) (lf 7315742795) (lf 7315742795))) (node (node (lf 82209907429036952849072136) (lf 3309933) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577454263) (lf 9372062981116543303732) (lf 16577454263) (lf 16577454263)) (node (lf 12544200349672429731908) (lf 141303753916466) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1126035163149394130) (lf 9076743918260092289038) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 50031738740763) (lf 7527055287578597376016) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 9372081008709192351820) (lf 12819292335) (lf 12819292335)) (node (lf 67626072629275) (lf 5682236760618164142088) (lf 67626072629275) (lf 67626072629275)) (node (lf 13946306041455445884986) (lf 7305658340891777351716) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 810742502202318980) (lf 8043618171436002656284) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1646665) (lf 1107974028146950152) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 8707809033486695284744) (lf 778329) (lf 778329)) (node (lf 3482023) (lf 9002956955159259398182) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1207006483456327693) (lf 3342661) (lf 9224435001823744327762) (lf 1207006483456327693)) (node (lf 3288719377) (lf 8855419034664868462636) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 1157562553523453978) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930605) (lf 7748326143371455447054) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12147990681) (lf 3309941) (lf 12147990681) (lf 12147990681)) (node (lf 12416622745) (lf 9371927874227233570870) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 1157562556342026308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134705544077493) (lf 9224110711864247484442) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10478164998020239958042) (lf 8043699229632225706000) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564833) (lf 9371909876321398472788) (lf 1564833) (lf 1564833)) (node (lf 120410684874907) (lf 7453178234893030866952) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 8707745998485074772004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1035927981531652230) (lf 7379454321087469649950) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027399365) (lf 891801246301208588) (lf 14027399365) (lf 14027399365)) (node (lf 2105561) (lf 6051225687487578062860) (lf 2105561) (lf 2105561)) (node (lf 3293455) (lf 1107994367903711282) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1122439) (lf 3522845) (lf 9002902928456405270596) (lf 1122439)) (node (lf 12416524425) (lf 9298077834343338311710) (lf 12416524425) (lf 12416524425)) (node (lf 44535388921925) (lf 891801246435426318) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547845) (lf 9224110704167666089996) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863553039) (lf 3277139) (lf 43433863553039) (lf 43433863553039)) (node (lf 3959873587) (lf 8855364992568851546158) (lf 3959873587) (lf 3959873587)) (node (lf 14027448525) (lf 882796790993436705) (lf 14027448525) (lf 14027448525)) (node (lf 9298240007368015970476) (lf 9224119712466432475150) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429708423) (lf 3375485) (lf 14429708423) (lf 14429708423)) (node (lf 8389107771) (lf 9371927876426256826426) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571270) (lf 1157560357721391178) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805995245751) (lf 7748515301152875118618) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12819095707) (lf 7379481339386699038744) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 9372081032898448162936) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853197) (lf 9002758780282980319240) (lf 14832853197) (lf 14832853197)) (node (lf 8523833463) (lf 9224480012531250675748) (lf 8523833463) (lf 8523833463)))) (node (node (node (lf 1188989886728962057) (lf 3309863) (lf 9224480030123436720196) (lf 1188989886728962057)) (node (lf 11879686309) (lf 9372062969021915398174) (lf 11879686309) (lf 11879686309)) (node (lf 112713566560397) (lf 1157562552718147598) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712081577) (lf 1125976880844259340) (lf 16712081577) (lf 16712081577))) (node (node (lf 927837191354318991) (lf 3514795) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1499191) (lf 7527172400960118521908) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 141300398063666) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584194641) (lf 7748524301755060109326) (lf 7584194641) (lf 7584194641))) (node (node (lf 12416393353) (lf 9371648630159615164432) (lf 12416393353) (lf 12416393353)) (node (lf 16980091037) (lf 9371900864724097204300) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 1157562559697469558) (lf 16711885013) (lf 16711885013)) (node (lf 16712130777) (lf 8707809043382299934746) (lf 16712130777) (lf 16712130777))) (node (node (lf 1351717) (lf 6346391615862070296604) (lf 1351717) (lf 1351717)) (node (lf 179226167279687) (lf 141296371384328) (lf 179226167279687) (lf 179226167279687)) (node (lf 8523603999) (lf 9224254817156718952456) (lf 8523603999) (lf 8523603999)) (node (lf 1056881) (lf 7453376409769309945894) (lf 1056881) (lf 1056881)))) (node (node (node (lf 6198790635083801870468) (lf 3375425) (lf 8707809069770579001418) (lf 6198790635083801870468)) (node (lf 3288719375) (lf 9371765739143089799212) (lf 3288719375) (lf 3288719375)) (node (lf 52232104534087) (lf 1157536165243994138) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846266603) (lf 9002956940865608237068) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316511015049) (lf 3244399) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639543) (lf 9298059833138968330294) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771155) (lf 1157536168062566468) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528305913909) (lf 9224434964440348983310) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120409073885339) (lf 9371756716550672252944) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 9150548944137946316878) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139091) (lf 7231763262812585050120) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140459) (lf 9224119724561060380708) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1026919682631049348) (lf 9298077833243826683932) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120453641) (lf 725157614727577612) (lf 44535120453641) (lf 44535120453641)) (node (lf 663585) (lf 9003074032256896827400) (lf 663585) (lf 663585)) (node (lf 3178761) (lf 9224471006431507546150) (lf 3178761) (lf 3178761)))) (node (node (node (lf 95117487743109) (lf 3260743) (lf 9224471044914414518380) (lf 95117487743109)) (node (lf 7583703085) (lf 9372080991117006307372) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 141298250432548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788193594314407980) (lf 9224065669270903930894) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14295670937) (lf 3277175) (lf 14295670937) (lf 14295670937)) (node (lf 16711622809) (lf 9372080996614564446262) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907527) (lf 945864784204152902) (lf 65427317907527) (lf 65427317907527)) (node (lf 9150688575524852891828) (lf 7453232287984164061210) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12684861595) (lf 9150512881256066826256) (lf 12684861595) (lf 12684861595)) (node (lf 1548449) (lf 9372062998708729348180) (lf 1548449) (lf 1548449)) (node (lf 8191345281055680184474) (lf 9076491713382424199176) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084829) (lf 7453376408669798318116) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 22542605918217) (lf 7379481342685233922078) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 1157540562351046668) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9445732885817342951584) (lf 7305604284502109274124) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440913) (lf 1098989367538040882) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 9463472261) (lf 3522835) (lf 1108000964973576242) (lf 9463472261)) (node (lf 92919941079177) (lf 7527091324072197799966) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486237360290627659) (lf 1157562552583929868) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1925351) (lf 9076491715581447454732) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3162443) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702697) (lf 9150404811357684154414) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 945846087204503585) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 7748371179367729233934) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 98966516727940) (lf 3424633) (lf 98966516727940) (lf 98966516727940)) (node (lf 67623924949019) (lf 8043708259921224646714) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384979) (lf 1107994370789785670) (lf 14564384979) (lf 14564384979)) (node (lf 69827109511223) (lf 9224119719063502241818) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14832345229) (lf 9372026932528314974224) (lf 14832345229) (lf 14832345229)) (node (lf 1450145) (lf 9298239994716249522262) (lf 1450145) (lf 1450145)) (node (lf 6241869909) (lf 7453223270889304653832) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672121417788) (lf 9224263839749136498724) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 9002920942854914785348) (lf 13355835527)) (node (lf 12483674284) (lf 9371873817837565493278) (lf 12483674284) (lf 12483674284)) (node (lf 59929625468997) (lf 945833995731091470) (lf 59929625468997) (lf 59929625468997)) (node (lf 1892519) (lf 7748380185467472363532) (lf 1892519) (lf 1892519))) (node (node (lf 1216014783430770703) (lf 3359063) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 64324987412517) (lf 9298113871936450363438) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 909818394999078950) (lf 16174948557) (lf 16174948557)) (node (lf 8523751503) (lf 1062927584633176078) (lf 8523751503) (lf 8523751503))) (node (node (lf 117659959279768) (lf 3506557) (lf 117659959279768) (lf 117659959279768)) (node (lf 8389107757) (lf 9371864833728054919240) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 1157559258746617938) (lf 5973385289) (lf 5973385289)) (node (lf 9372063017957968232630) (lf 7453376403172240179226) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14966579343) (lf 7527109335172172431384) (lf 14966579343) (lf 14966579343)) (node (lf 117111747289221) (lf 141303082745889) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832803997) (lf 945830694041829384) (lf 14832803997) (lf 14832803997)) (node (lf 140204578889919) (lf 1062940778772709414) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 110511187370119) (lf 3391789) (lf 9224281872839343685702) (lf 110511187370119)) (node (lf 15906218149) (lf 8855355982071061905448) (lf 15906218149) (lf 15906218149)) (node (lf 130306960629957) (lf 747682209196195866) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080990369708572840) (lf 7453376395475658784780) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 44531361898509) (lf 3260771) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258023) (lf 9371864822732938641460) (lf 65424633258023) (lf 65424633258023)) (node (lf 133055269994707) (lf 115459526115378) (lf 133055269994707) (lf 133055269994707)) (node (lf 1153054011597390000) (lf 7748542316153569624078) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 32437673631771) (lf 8855148803294062952464) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309023) (lf 9298140910026889052236) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 630578717978099720) (lf 1794139) (lf 1794139)) (node (lf 69827377979483) (lf 9076861018447473901594) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 160532187643941) (lf 9371657643955939688476) (lf 160532187643941) (lf 160532187643941)) (node (lf 127008023060679) (lf 1157536164036034568) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967038159) (lf 9076689871766028861448) (lf 14967038159) (lf 14967038159)) (node (lf 3187075) (lf 9224263840848648126502) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7379454317793767399556) (lf 3522881) (lf 9076861044835752968266) (lf 7379454317793767399556)) (node (lf 97318524477583) (lf 8043699245025388494892) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989319) (lf 1062938033081122842) (lf 6375989319) (lf 6375989319)) (node (lf 1925323) (lf 9224434963340837355532) (lf 1925323) (lf 1925323))) (node (node (lf 7674638256168252850312) (lf 3408241) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 8855364996966898057270) (lf 8120639529) (lf 8120639529)) (node (lf 134704470319301) (lf 1157554859760517188) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675407238955171892) (lf 7231862351899992031258) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 119859250954395) (lf 8043618164838932889616) (lf 119859250954395) (lf 119859250954395)) (node (lf 516145) (lf 9371927887421373104206) (lf 516145) (lf 516145)) (node (lf 122610245066955) (lf 9076437670186895654920) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578791643) (lf 1062939679261081636) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 161631833538599) (lf 8855419025868775440412) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912455614661) (lf 1157515273583230988) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105567) (lf 6124958620587021942796) (lf 2105567) (lf 2105567)) (node (lf 3195149) (lf 1098986069003108402) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1155205) (lf 3473689) (lf 1126029657402867762) (lf 1155205)) (node (lf 11342766217) (lf 8043618172535514284062) (lf 11342766217) (lf 11342766217)) (node (lf 120410416455883) (lf 1157516373229092878) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941733) (lf 7231862344203410636812) (lf 1941733) (lf 1941733))) (node (node (lf 918828891648401540) (lf 3293515) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686289) (lf 7600977388355065577518) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 1157554857613033508) (lf 5436465169) (lf 5436465169)) (node (lf 139104127590605) (lf 747675606824828942) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 116560313417860) (lf 3539321) (lf 116560313417860) (lf 116560313417860)) (node (lf 138001394393243) (lf 9371900854828492554298) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804653068499) (lf 1157540566511796298) (lf 135804653068499) (lf 135804653068499)) (node (lf 1684415537923153974) (lf 945840589646479386) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 52228882915343) (lf 7526974227183351070744) (lf 52228882915343) (lf 52228882915343)) (node (lf 1613893) (lf 9298239996915272777818) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 9224110701968642834440) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527037) (lf 9076707901557701165092) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1122313) (lf 3227941) (lf 9002956971651933814852) (lf 1122313)) (node (lf 15704998062) (lf 8855419026968287068190) (lf 15704998062) (lf 15704998062)) (node (lf 100344827939109294114947084) (lf 1157554856136638478) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712081639) (lf 882782497342373900) (lf 16712081639) (lf 16712081639))) (node (node (lf 96217938911367) (lf 3539291) (lf 96217938911367) (lf 96217938911367)) (node (lf 11363716799950966136868) (lf 9298239972726016966702) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 1157554857747251238) (lf 16174948497) (lf 16174948497)) (node (lf 7181295663) (lf 7305793436785970806798) (lf 7181295663) (lf 7181295663))) (node (node (lf 1261038684137005064) (lf 3539327) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12685107357) (lf 9372081006510169096264) (lf 12685107357) (lf 12685107357)) (node (lf 5973286937) (lf 1157562557281550418) (lf 5973286937) (lf 5973286937)) (node (lf 2039929) (lf 9076689881661633511450) (lf 2039929) (lf 2039929))) (node (node (lf 270365) (lf 8043699234030272217112) (lf 270365) (lf 270365)) (node (lf 1026937276696404100) (lf 1157503178686709768) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6376087631) (lf 1125974681821003784) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099733975230) (lf 7305793449980110340134) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110510650499205) (lf 3309875) (lf 9224317901636362715206) (lf 110510650499205)) (node (lf 130304007577765) (lf 9298239969427482083368) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 84671052791834) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 9076689873965052117004) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398537) (lf 3195245) (lf 44533509398537) (lf 44533509398537)) (node (lf 16577405111) (lf 9371909858729212428340) (lf 16577405111) (lf 16577405111)) (node (lf 64327135158341) (lf 134151224066098) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846348531) (lf 9224281842053018107918) (lf 16846348531) (lf 16846348531))) (node (node (lf 50031738724379) (lf 7379472327789397770256) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 9372026965513663807564) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694859) (lf 7748263089678137262088) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243630651) (lf 9224480007033692536858) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 125905692598437) (lf 7379481341585722294300) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035941177416278150) (lf 1157540562082611208) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 14966972575) (lf 9002920909869565952008) (lf 14966972575) (lf 14966972575)) (node (lf 3350935) (lf 9076707902657212792870) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217707533) (lf 3227973) (lf 9224480033421971603530) (lf 42334217707533)) (node (lf 105015105872015) (lf 9371864818334892130348) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 1107974029354909722) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792478765) (lf 7231817309306648477710) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 679987) (lf 3539313) (lf 679987) (lf 679987)) (node (lf 12416639129) (lf 9371900852629469298742) (lf 12416639129) (lf 12416639129)) (node (lf 16443449557) (lf 1107993271278157892) (lf 16443449557) (lf 16443449557)) (node (lf 136905641074869) (lf 8707601877799440515098) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 51129237069837) (lf 7822320286348798918672) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564861) (lf 9298276019115222040654) (lf 1564861) (lf 1564861)) (node (lf 122610245001371) (lf 693629112761401352) (lf 122610245001371) (lf 122610245001371)) (node (lf 9372081034555501134010) (lf 7305793448880598712356) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1035927981531660455) (lf 9372026939125384740892) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027399367) (lf 141296639819788) (lf 14027399367) (lf 14027399367)) (node (lf 2105565) (lf 7748272099076415275020) (lf 2105565) (lf 2105565)) (node (lf 3162383) (lf 945864778902454322) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1613957) (lf 3440925) (lf 7453376426261984362564) (lf 1613957)) (node (lf 12416524453) (lf 7600959365160463040542) (lf 12416524453) (lf 12416524453)) (node (lf 128657491853515) (lf 882794047180668942) (lf 128657491853515) (lf 128657491853515)) (node (lf 16443613413) (lf 8707601870102859120652) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3162451) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 7822347324439237607470) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 1157562554194542628) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368016167116) (lf 7748380186566983991310) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12282175623) (lf 3244411) (lf 12282175623) (lf 12282175623)) (node (lf 16845856923) (lf 8855419042361449857082) (lf 16845856923) (lf 16845856923)) (node (lf 16577650899) (lf 1157559258209747018) (lf 16577650899) (lf 16577650899)) (node (lf 140204444672215) (lf 1125984577425653786) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664369572614550798350) (lf 8043492068447412797464) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178125984563269) (lf 9298276037806919712880) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241755165) (lf 7453232278088559411208) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513899808129212) (lf 9224317882944665042980) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 40134926082057) (lf 3162407) (lf 9076861041537218084932) (lf 40134926082057)) (node (lf 59926403915789) (lf 9298239963929923944478) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 1157559254183215118) (lf 114912724082829) (lf 114912724082829)) (node (lf 16711983273) (lf 1062926485121548300) (lf 16711983273) (lf 16711983273))) (node (node (lf 783713206245908614) (lf 3440993) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16443220149) (lf 9371765743541136310324) (lf 16443220149) (lf 16443220149)) (node (lf 6107603027) (lf 107756703334433) (lf 6107603027) (lf 6107603027)) (node (lf 1648379043382935598) (lf 9002893891570336563214) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 1253513) (lf 7379400270195359711248) (lf 1253513) (lf 1253513)) (node (lf 16980091061) (lf 9150512914241415659596) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 1157560360539963508) (lf 16711885015) (lf 16711885015)) (node (lf 13872528070710259286072) (lf 9002920919765170602010) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1319069) (lf 9372026936926361485336) (lf 1319069) (lf 1319069)) (node (lf 1468220762757857351) (lf 74770146402312) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376054815) (lf 8707745983091911983112) (lf 6376054815) (lf 6376054815)) (node (lf 1056895) (lf 9002893904764476096550) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110511187435657) (lf 3359035) (lf 9076897071433748742214) (lf 110511187435657)) (node (lf 8707709976289488437388) (lf 8855247897879028072492) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 891801247240732698) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 9076707888363561631756) (lf 1007723) (lf 1007723))) (node (node (lf 82209907429036952849055752) (lf 3342701) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16577388711) (lf 9372080995515052818484) (lf 16577388711) (lf 16577388711)) (node (lf 12544308438262711230546) (lf 137449758998578) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2007157) (lf 9224317870850037137422) (lf 2007157) (lf 2007157))) (node (node (lf 6107389979) (lf 7600842263873569800208) (lf 6107389979) (lf 6107389979)) (node (lf 12819292319) (lf 8855392031758801862734) (lf 12819292319) (lf 12819292319)) (node (lf 104575551798932480008470554) (lf 6051171642093026263048) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13946297033705294348346) (lf 7453232293481722200100) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1026919682631073957) (lf 9297996768450533867548) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 44535120453701) (lf 1157560353292206088) (lf 44535120453701) (lf 44535120453701)) (node (lf 778321) (lf 9002956938666584981512) (lf 778321) (lf 778321)) (node (lf 3514795) (lf 9224317884044176670758) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1207006484530069517) (lf 3162439) (lf 9076897078030818508882) (lf 1207006484530069517)) (node (lf 7583703087) (lf 9298140892434703007788) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 747687708901818404) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722466349) (lf 8707556835206096961550) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295474329) (lf 3342709) (lf 14295474329) (lf 14295474329)) (node (lf 16711622837) (lf 9150666024534118629430) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 909835987185123398) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 747682203894595610) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85837127663781805736280076) (lf 9298077826646756917264) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105535) (lf 9371927890719907987540) (lf 2105535) (lf 2105535)) (node (lf 138003407855771) (lf 7748326140072920563720) (lf 138003407855771) (lf 138003407855771)) (node (lf 9372076526007534436538) (lf 9002893903664964468772) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1384489) (lf 8043537107742221467678) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 1157533965281181708) (lf 14564270277) (lf 14564270277)) (node (lf 1777825) (lf 6125012663782550487052) (lf 1777825) (lf 1777825)) (node (lf 3326223) (lf 1126008766681628722) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 11208302727) (lf 3359007) (lf 9076689904751377694788) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 9371864810638310735902) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535388921869) (lf 891790800202547214) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443547813) (lf 747674507313201164) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863667727) (lf 3293523) (lf 43433863667727) (lf 43433863667727)) (node (lf 1378133375436881971) (lf 9150512897748741242926) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448521) (lf 882796795087323174) (lf 14027448521) (lf 14027448521)) (node (lf 9298226494919463764140) (lf 882783596854001678) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429905055) (lf 3391869) (lf 14429905055) (lf 14429905055)) (node (lf 4094074925) (lf 9372062984415078187066) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 1157562556744679498) (lf 5973401685) (lf 5973401685)) (node (lf 140204310323383) (lf 8707745992987516633114) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14966579355) (lf 7379517368183718068248) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 88520082333708) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353243) (lf 9224119709167897591816) (lf 16980353243) (lf 16980353243)) (node (lf 8523833439) (lf 882796790993535014) (lf 8523833439) (lf 8523833439)))) (node (node (node (lf 84122371432583) (lf 3326247) (lf 7748542346939895201862) (lf 84122371432583)) (node (lf 11879686285) (lf 9372080983420424912926) (lf 11879686285) (lf 11879686285)) (node (lf 130306960629963) (lf 738678859909857306) (lf 130306960629963) (lf 130306960629963)) (node (lf 16174882985) (lf 7305793435686459179020) (lf 16174882985) (lf 16174882985))) (node (node (lf 927837191354310790) (lf 3539297) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 65424767508531) (lf 7600977391653600460852) (lf 65424767508531) (lf 65424767508531)) (node (lf 133605092925651) (lf 108862456250418) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584194609) (lf 8707754993589701623822) (lf 7584194609) (lf 7584194609))) (node (node (lf 14564139161) (lf 7379409277394614468624) (lf 14564139161) (lf 14564139161)) (node (lf 4228341815) (lf 8855401037858544992332) (lf 4228341815) (lf 4228341815)) (node (lf 14564368537) (lf 5239505895649074839560) (lf 14564368537) (lf 14564368537)) (node (lf 16712130745) (lf 9002956948562189631514) (lf 16712130745) (lf 16712130745))) (node (node (lf 29140078370853) (lf 6862900449926877265948) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167328839) (lf 1157532865501102088) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967070935) (lf 7453376393276635529224) (lf 14967070935) (lf 14967070935)) (node (lf 2105599) (lf 7748524314949199642662) (lf 2105599) (lf 2105599)))) (node (node (node (lf 7379382255801213173892) (lf 3408193) (lf 9002956974950468698186) (lf 7379382255801213173892)) (node (lf 3154436111) (lf 7527109346167288709164) (lf 3154436111) (lf 3154436111)) (node (lf 5302214727) (lf 945840589646340122) (lf 5302214727) (lf 5302214727)) (node (lf 15906726091) (lf 9076743917160580661260) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 3260783) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825639465) (lf 9371846809433940754486) (lf 3825639465) (lf 3825639465)) (node (lf 14564368595) (lf 945863679390810145) (lf 14564368595) (lf 14564368595)) (node (lf 68727329169461) (lf 9076897040647423164430) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073901723) (lf 7600878292670588829712) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 9298122896727891165262) (lf 17114325151) (lf 17114325151)) (node (lf 121510733439131) (lf 7453124191697502322696) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067229403) (lf 882795691481907236) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1368103) (lf 9371864809538799108124) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1157503178955145228) (lf 44535120437257) (lf 44535120437257)) (node (lf 106390194915959185433296928) (lf 9224434961141814099976) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211529) (lf 891820483057057842) (lf 3211529) (lf 3211529)))) (node (node (node (lf 112709673787525) (lf 3293511) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288670225) (lf 9371756733043346669614) (lf 3288670225) (lf 3288670225)) (node (lf 936862535504150670) (lf 882795697723179044) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13429788191944845393964) (lf 738668407570071566) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 12147990661) (lf 3309943) (lf 12147990661) (lf 12147990661)) (node (lf 1531963) (lf 8043681238323460374586) (lf 1531963) (lf 1531963)) (node (lf 12617996333166656897094) (lf 945864782056669254) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9298262528114529304756) (lf 7748380193164053757978) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14832345243) (lf 9371873810140984098832) (lf 14832345243) (lf 14832345243)) (node (lf 2105533) (lf 9372081013107238862932) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029675162) (lf 9224065665972369047560) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084797) (lf 7748524313849688014884) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10920724719606218145800) (lf 7600842271570151194654) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1663051) (lf 1157554856002420748) (lf 1663051) (lf 1663051)) (node (lf 2900074) (lf 7453178237092054122508) (lf 2900074) (lf 2900074)) (node (lf 3457297) (lf 1107996566926999602) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 1122437) (lf 3375385) (lf 1126015363751493682) (lf 1122437)) (node (lf 11342766245) (lf 8043600158137004769310) (lf 11342766245) (lf 11342766245)) (node (lf 1486246156383649867) (lf 725164211931660302) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1990887) (lf 9224065668171392303116) (lf 1990887) (lf 1990887))) (node (node (lf 112711552966797) (lf 3195211) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702673) (lf 9297978763947629002798) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 945846092506480676) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091597) (lf 8707601871202370748430) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 116558702772356) (lf 3449251) (lf 116558702772356) (lf 116558702772356)) (node (lf 11585104751533025091610) (lf 9298086856935755857978) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384967) (lf 1157560357452955718) (lf 14564384967) (lf 14564384967)) (node (lf 66528440148023) (lf 882790193923768346) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8117414157133615939724) (lf 9372062961325334003728) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105521) (lf 9372026971011221946454) (lf 2105521) (lf 2105521)) (node (lf 6241869901) (lf 7748371176069194350600) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792886373586534460) (lf 7748542328248197529636) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1368199) (lf 3522847) (lf 9076707919149887209540) (lf 1368199)) (node (lf 128655344124076) (lf 8043735266125826129950) (lf 128655344124076) (lf 128655344124076)) (node (lf 59928551661581) (lf 1157540562485264398) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781959) (lf 8707610877302113878028) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387271) (lf 3424599) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864357) (lf 9371900848231422787630) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432081) (lf 1157536166049300518) (lf 14027432081) (lf 14027432081)) (node (lf 8523751471) (lf 1098956382189010958) (lf 8523751471) (lf 8523751471))) (node (node (lf 117659959230598) (lf 3539325) (lf 117659959230598) (lf 117659959230598)) (node (lf 8389107741) (lf 7896161336625625464904) (lf 8389107741) (lf 8389107741)) (node (lf 8120901717) (lf 1108000967859552338) (lf 8120901717) (lf 8120901717)) (node (lf 9150697582724241866934) (lf 7748524308352129875994) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8191210140627843104910) (lf 8043618169236979400728) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026937276964864197) (lf 141303619682337) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16980353229) (lf 1062924286098292744) (lf 16980353229) (lf 16980353229)) (node (lf 140204578693311) (lf 1098969576328544294) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 110512261111943) (lf 3162419) (lf 8707809067571555745862) (lf 110512261111943)) (node (lf 12684992653) (lf 9298077839840896450600) (lf 12684992653) (lf 12684992653)) (node (lf 130305886822541) (lf 1157516374034399258) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117019166727536808) (lf 7748524300655548481548) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 26939175854089) (lf 3309923) (lf 26939175854089) (lf 26939175854089)) (node (lf 65425170161703) (lf 9371873829932193398836) (lf 65425170161703) (lf 65425170161703)) (node (lf 133055538430163) (lf 141301337702450) (lf 133055538430163) (lf 133055538430163)) (node (lf 16577896691) (lf 8707773007988211138574) (lf 16577896691) (lf 16577896691))) (node (node (lf 50029859676187) (lf 9297870661063897497616) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341879) (lf 9371927886321861476428) (lf 8523341879) (lf 8523341879)) (node (lf 67626206978123) (lf 7231754255613330292744) (lf 67626206978123) (lf 67626206978123)) (node (lf 69827377979451) (lf 9224434971037418749978) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 160532187676709) (lf 7379454319987958022172) (lf 160532187676709) (lf 160532187676709)) (node (lf 118210990497927) (lf 945830694041690120) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587351) (lf 9224263824355973709832) (lf 17114587351) (lf 17114587351)) (node (lf 3219847) (lf 7748542329347709157414) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155085) (lf 3547567) (lf 9224434997425697816650) (lf 1155085)) (node (lf 12819226791) (lf 8855355984270085161004) (lf 12819226791) (lf 12819226791)) (node (lf 5302181903) (lf 1157554856941944858) (lf 5302181903) (lf 5302181903)) (node (lf 1941613) (lf 6051225688587089690638) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252833928) (lf 3441009) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 9150512902146787754038) (lf 8120639513) (lf 8120639513)) (node (lf 14295916741) (lf 1098986069003108385) (lf 14295916741) (lf 14295916741)) (node (lf 134706483601589) (lf 7305649328194964455450) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 119859250970779) (lf 9297996761853464100880) (lf 119859250970779) (lf 119859250970779)) (node (lf 499769) (lf 9150666037728258162766) (lf 499769) (lf 499769)) (node (lf 138003676356819) (lf 9224011622776840503304) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578660539) (lf 1098968476816916516) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100617059377319) (lf 9150566931048665137180) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125765) (lf 747686058225090572) (lf 119310502125765) (lf 119310502125765)) (node (lf 1826977) (lf 639588116256112652) (lf 1826977) (lf 1826977)) (node (lf 3244301) (lf 1107993268392067122) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 11074117765) (lf 3490073) (lf 1108019656671526962) (lf 11074117765)) (node (lf 97318121808009) (lf 8855274911780210950174) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053962173398221003) (lf 78068681285646) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2007269) (lf 7305649320498383061004) (lf 2007269) (lf 2007269))) (node (node (lf 918828892453732493) (lf 3342667) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686381) (lf 8043699246124900122670) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 1157559255659610148) (lf 5436448841) (lf 5436448841)) (node (lf 139104127590573) (lf 7231871352502177021966) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671562887) (lf 3187075) (lf 10671562887) (lf 10671562887)) (node (lf 12819325083) (lf 8043744288718243676218) (lf 12819325083) (lf 12819325083)) (node (lf 14967038163) (lf 1157554860163170378) (lf 14967038163) (lf 14967038163)) (node (lf 1684412239320891446) (lf 1062934181702942746) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 52231030431771) (lf 8043483061248158040088) (lf 52231030431771) (lf 52231030431771)) (node (lf 46734412161093) (lf 9372026973210245202010) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 747672308289945608) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131228) (lf 9224281854147646013476) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 22541666230281) (lf 3260709) (lf 9076743947946906239044) (lf 22541666230281)) (node (lf 1417261) (lf 9150566932148176764958) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 1098956382188871694) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175128745) (lf 891789696731332620) (lf 16175128745) (lf 16175128745))) (node (node (lf 113810124955783) (lf 3318163) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416622757) (lf 9372026949020989390894) (lf 12416622757) (lf 12416622757)) (node (lf 1728595) (lf 1157559255793827878) (lf 1728595) (lf 1728595)) (node (lf 8523472943) (lf 7453367389375915655182) (lf 8523472943) (lf 8523472943))) (node (node (lf 1261056277933719577) (lf 7379382255796850196496) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16980091067) (lf 7822347340931912024140) (lf 16980091067) (lf 16980091067)) (node (lf 8120901657) (lf 1157559260491448428) (lf 8120901657) (lf 8120901657)) (node (lf 66528305946681) (lf 9224263834251578359834) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 270361) (lf 9298077831044803428376) (lf 270361) (lf 270361)) (node (lf 1026937276964839556) (lf 725164211529007112) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6376087583) (lf 7305793433487435923464) (lf 6376087583) (lf 6376087583)) (node (lf 1153061709118423230) (lf 7453367402570055188518) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 92919001325701) (lf 3326259) (lf 9003074066341757288518) (lf 92919001325701)) (node (lf 130304007577741) (lf 9372026945722454507560) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 141297579343898) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893035) (lf 9224263826554996965388) (lf 893035) (lf 893035))) (node (node (lf 82208726765350394861289480) (lf 3244397) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12819292327) (lf 9298239976024551850036) (lf 12819292327) (lf 12819292327)) (node (lf 64327403610181) (lf 141303619682354) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 8707809036785230168078) (lf 16577880275) (lf 16577880275))) (node (node (lf 3959676955) (lf 7527046280379342618640) (lf 3959676955) (lf 3959676955)) (node (lf 12819325087) (lf 9298276018015710412876) (lf 12819325087) (lf 12819325087)) (node (lf 50033349713947) (lf 8707493781512778776584) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243499579) (lf 747687701452734500) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99517145063557) (lf 9371765730346996776988) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575462789254) (lf 1157554855733985288) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 17114587295) (lf 9076707886164538376200) (lf 17114587295) (lf 17114587295)) (node (lf 3416479) (lf 9224281855247157641254) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217805837) (lf 3260741) (lf 9003074072938827055186) (lf 42334217805837)) (node (lf 855780697969049742) (lf 8043708252224643252268) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858267791) (lf 1157560354500165658) (lf 114912858267791) (lf 114912858267791)) (node (lf 59930564993069) (lf 7305604285601620901902) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 150638596341786) (lf 3178869) (lf 150638596341786) (lf 150638596341786)) (node (lf 16711622839) (lf 8855401025763917086774) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 1157560357318737988) (lf 14832804037) (lf 14832804037)) (node (lf 139104664461493) (lf 9002749782979330211866) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478020867438799962124) (lf 8043681215233716191248) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564857) (lf 9372062995410194464846) (lf 1564857) (lf 1564857)) (node (lf 138003676356763) (lf 7231817306008113594376) (lf 138003676356763) (lf 138003676356763)) (node (lf 9372081034555501002938) (lf 7453367401470543560740) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1035923583082487942) (lf 9372062967922403770396) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270279) (lf 882794047046451212) (lf 14564270279) (lf 14564270279)) (node (lf 1810593) (lf 9002650696090946486284) (lf 1810593) (lf 1810593)) (node (lf 3211535) (lf 1062958370958917682) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 13221798021) (lf 3473693) (lf 7748524331441874059332) (lf 13221798021)) (node (lf 11342749833) (lf 8043681222930297585694) (lf 11342749833) (lf 11342749833)) (node (lf 128657491869899) (lf 1157532865903755278) (lf 128657491869899) (lf 128657491869899)) (node (lf 15906676933) (lf 9002749775282748817420) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 3195219) (lf 25840603766799) (lf 25840603766799)) (node (lf 3691421747) (lf 7896134300734210031662) (lf 3691421747) (lf 3691421747)) (node (lf 5436416017) (lf 91270270042150) (lf 5436416017) (lf 5436416017)) (node (lf 9298240007368016167084) (lf 8707610878401625505806) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429659271) (lf 3277179) (lf 14429659271) (lf 14429659271)) (node (lf 1126004373065261210) (lf 9150566947541339553850) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967038151) (lf 1107996566926999585) (lf 14967038151) (lf 14967038151)) (node (lf 140204444672183) (lf 7305793443383040573466) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10551960982613844549646) (lf 9297870665461944008728) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 178126521434181) (lf 9372063014101892137072) (lf 178126521434181) (lf 178126521434181)) (node (lf 8389369885) (lf 7748380183268449107976) (lf 8389369885) (lf 8389369885)) (node (lf 9445872510601273245884) (lf 9076861023945032040484) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1188989885655154697) (lf 3211559) (lf 9076897070334237114436) (lf 1188989885655154697)) (node (lf 59927477723149) (lf 9372026940224896368670) (lf 59927477723149) (lf 59927477723149)) (node (lf 121509793849541) (lf 1157560353694859278) (lf 121509793849541) (lf 121509793849541)) (node (lf 15369576617) (lf 1098955282677383180) (lf 15369576617) (lf 15369576617))) (node (node (lf 927828394321764486) (lf 3473761) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16443154597) (lf 7600896326860307644468) (lf 16443154597) (lf 16443154597)) (node (lf 6107619411) (lf 107762944606258) (lf 6107619411) (lf 6107619411)) (node (lf 1648386739964330030) (lf 9224254820455253835790) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 1515673) (lf 7526974222785304559632) (lf 1515673) (lf 1515673)) (node (lf 12684992669) (lf 9298086866831360507980) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 1157562559563251828) (lf 14564384921) (lf 14564384921)) (node (lf 13872528070710125068344) (lf 9076707896060143026202) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1319065) (lf 9372062965723380514840) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 88519813251080) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604047) (lf 9002893888271801679880) (lf 8523604047) (lf 8523604047)) (node (lf 1056893) (lf 9076680881059448520742) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110512261177481) (lf 3506491) (lf 9224471024023693590598) (lf 110512261177481)) (node (lf 1433647) (lf 9297969755648862617644) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 1157533966220705818) (lf 44535523139655) (lf 44535523139655)) (node (lf 876619) (lf 9224281840953506480140) (lf 876619) (lf 876619))) (node (node (lf 79724190736521) (lf 3162479) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287311014) (lf 7527109351664846848054) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12544308438262711230532) (lf 141304022384690) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727597867093) (lf 9003074035555431710734) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102815008792731) (lf 6862999522521609830416) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325175) (lf 8043744299713359953998) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608357357961242) (lf 6124958618387998687240) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13946306040904549089338) (lf 7748380198661611896868) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1026915284316102788) (lf 9371783744745506291740) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 48933166964805) (lf 1125988426656464904) (lf 48933166964805) (lf 48933166964805)) (node (lf 761945) (lf 9076743914961557405704) (lf 761945) (lf 761945)) (node (lf 3547567) (lf 9003074048749571244070) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1207006484530167821) (lf 3211591) (lf 9224471030620763357266) (lf 1207006484530167821)) (node (lf 3288703017) (lf 9372026947921477763116) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 1157516374705487908) (lf 122609439662223) (lf 122609439662223)) (node (lf 68726792233005) (lf 9002704740385986658318) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147957893) (lf 3211639) (lf 12147957893) (lf 12147957893)) (node (lf 12416524441) (lf 9372026953419035902006) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254343) (lf 1157536168196784198) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298276040563618513076) (lf 7231871359099246788634) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10478164998020239958028) (lf 9371864802941729341456) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548473) (lf 9298239993616737894484) (lf 1548473) (lf 1548473)) (node (lf 138003407790235) (lf 8707556831907562078216) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 9076680879959936892964) (lf 2072701) (lf 2072701))) (node (node (lf 26940786663461) (lf 6862963501421172195358) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490495625) (lf 1157536164304470028) (lf 13490495625) (lf 13490495625)) (node (lf 2105553) (lf 693631311784656908) (lf 2105553) (lf 2105553)) (node (lf 3375377) (lf 945866977925742642) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 13355786375) (lf 3408159) (lf 9224263857341322543172) (lf 13355786375)) (node (lf 12550791341) (lf 8043708244528061857822) (lf 12550791341) (lf 12550791341)) (node (lf 59928551710789) (lf 1157533965415399438) (lf 59928551710789) (lf 59928551710789)) (node (lf 15369543845) (lf 7231871351402665394188) (lf 15369543845) (lf 15369543845))) (node (node (lf 1215997190170869775) (lf 3391829) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1482805) (lf 9298086850338686091310) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 1157532867514368038) (lf 16174948559) (lf 16174948559)) (node (lf 9298240007367613317292) (lf 891790796242960398) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14429905031) (lf 3416479) (lf 14429905031) (lf 14429905031)) (node (lf 4094074909) (lf 9372080998813587701818) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 1062964971585765458) (lf 5973401673) (lf 5973401673)) (node (lf 135805189939383) (lf 9002893898167406329882) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 105014032031887) (lf 7527091320773662916632) (lf 105014032031887) (lf 105014032031887)) (node (lf 112713432342661) (lf 141296773898254) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853149) (lf 882780298319118344) (lf 14832853149) (lf 14832853149)) (node (lf 8523833407) (lf 891803990382493734) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 92918464454791) (lf 3424553) (lf 8707773038774536716358) (lf 92918464454791)) (node (lf 15906250925) (lf 9371765736944066543656) (lf 15906250925) (lf 15906250925)) (node (lf 121509793849485) (lf 1157515274522755098) (lf 121509793849485) (lf 121509793849485)) (node (lf 16711753897) (lf 7748515293456293724172) (lf 16711753897) (lf 16711753897))) (node (node (lf 1187857) (lf 3162467) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 7822338320538517733428) (lf 65424767508519) (lf 65424767508519)) (node (lf 133605361361107) (lf 141300532297778) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132188794928) (lf 9002902898769591320590) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 12416393353) (lf 7526983229984559317008) (lf 12416393353) (lf 12416393353)) (node (lf 4228341791) (lf 9298122895628379537484) (lf 4228341791) (lf 4228341791)) (node (lf 16711885001) (lf 5682227753418909384712) (lf 16711885001) (lf 16711885001)) (node (lf 16712114393) (lf 9076743924857162055706) (lf 16712114393) (lf 16712114393))) (node (node (lf 1315079681447624741) (lf 7379409283991684235292) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118211393167559) (lf 891787497707937800) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070927) (lf 7748524298456525225992) (lf 14967070927) (lf 14967070927)) (node (lf 2105597) (lf 8707755006783841157158) (lf 2105597) (lf 2105597)))) (node (node (node (lf 7379454313395251101828) (lf 3440961) (lf 9076743951245441122378) (lf 7379454313395251101828)) (node (lf 4228243471) (lf 8043618180232095678508) (lf 4228243471) (lf 4228243471)) (node (lf 43435743043599) (lf 945844442769276954) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941739) (lf 9224317869750525509644) (lf 1941739) (lf 1941739))) (node (node (lf 6493974569610265067656) (lf 3285391) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825639449) (lf 9298077847537477845046) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 945863684692525124) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675407239156768852) (lf 9224470993237368012814) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 102265185861787) (lf 9371765723749927010320) (lf 102265185861787) (lf 102265185861787)) (node (lf 9371806279240076607646) (lf 9371909873022863589454) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003542139083) (lf 7748272096877392019464) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067229371) (lf 891802890870865956) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1324087980348211239) (lf 8043708243428550230044) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 48933166948361) (lf 725164211797442572) (lf 48933166948361) (lf 48933166948361)) (node (lf 1827037) (lf 9224470989938833129480) (lf 1827037) (lf 1827037)) (node (lf 3293449) (lf 909834881834975282) (lf 3293449) (lf 3293449)))) (node (node (node (lf 95118293082253) (lf 3342663) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703081) (lf 7600878309163263246382) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378728590) (lf 1157532867380150308) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507057873069) (lf 7231862345302922264590) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295474309) (lf 3342711) (lf 14295474309) (lf 14295474309)) (node (lf 67624059232307) (lf 8043699252721969889338) (lf 67624059232307) (lf 67624059232307)) (node (lf 12618104422856315822162) (lf 1157540566243360838) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9298276040562678857908) (lf 8707610884998695272474) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 103914386186381) (lf 9371900831738748370960) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515697) (lf 9298140915524447191126) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029609626) (lf 6125057697579801018376) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 8707755005684329529380) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10920724719606218129416) (lf 8855220868584682405918) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 50033081294923) (lf 1157559254048997388) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892581) (lf 7748326142271943819276) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 1126010965704917042) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p43549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x465654486a915d1463e8c78d030f7a17dc2f98003000e00545e88ceb07f60f6456e518f800646545ff87bd0bda0df41c48187139e17dc1c38007002a039c8c9895f00d62b842258473017209a48c7519582821ef43e18af70f7e2bec5d387b3070e0df48ca89cf0b2e0c9c0b988190faa24943c386670ce6296c87b8254a32b1ef40bc8bff232a000c07889a117fe1ef42fb8389070e0e0c003801317a2039c8c9895f005e28fc10e826922bd465600f8025232730d43de85f707120e1c5e880e50182257a8c8c37d06ea0f2418b518f802632bc3de83870706323c0038bd1043a07ec51f51878da2461a8c6c45d1a15462e69080ed199546260cc8160a183108486047db921e1f6a8c3c7bf0f7a1dac2ba83c890ff20f443f83baa30b144c1e8518380520f428c0c2b70ded45fe4148869038e1b741cc517d8f861efc32f8694a2f70a2c0e4821ca2f31ee429085ab0bb90d0e29087b905b60d0c383836b0e6a455442f5169894645a28bbc58502ed45d62f28480a2e70dd42f281a6a2e318441d7516f8bba1e8c49488b0a2db21441564a8b951615ea8b5c61303b145a61cd83faa2b712742df916522b617ec2068539075d459e5f78bf1071545962cc859b075d458e206847aa2c321741b5515b893a456c2fd4a8b89861314368857e942b285404d809913f5285650a80971515457e10e915d8c4a07ca8adc3e708f545661e180028e4b1c943038728a2af1f5c45e51558fa224122c2c5dd1026247c45944b18b0a12c289dd13b02dd211648f8844896316ac2585153836a16a404381868963147425885dd09a622cc8a8c91f113d22e63ea88b90bb924a64958928a29f0dac428891f10b9453601583fa98fb31fc63e838aa29718441d6514989e20ae25f1cbe517c60e2a649cc93192a0e2a8a3c177055a20544838852a28b1b3430551438cc6182a8a0c1c906620ae289fc6250c1544f6306860aa27720641b587d510c544e62d38796a26f00ac0015135855e080c0ec4919915e246283ec5fd20fa0782899c7f110f144c68418886a24f0c9c893512f814a44b641c87f191f21fc2895c665082d21564958854a2531ce439351278f6e165c1b5817710ba449648f8812a2470dac47488eb10c1448627384c6a23f247c472511d91f2245288dc2430111446630e860aa22f24ac45248cb921e232a88ac2b703b5444e2fb85ed0036000c005800508a544461c3837d002e004412a47c98d9e1f22887d0fb077121f6457887ca21b07840e2910ba1b220d2884c00b09ce441e09a8106a20b102c881d0b107711f363e6883ca20320f41de887f8f9a21fa3f7c9130fdd31be6378cd2a1ff144c014812898df03a463750f388be43ca87ec7c30f82190432183d303ea0ee40f090fb90fa22bc41d50f98016000a87bc013000543d60059096a1e7194c862d0c50bf9222647c888887931efc3de866307921dac36890eda1da43c663190ef81d2331a876c0ed21c143ae32785fca1d3330c2a78c4e90671f3441950e781d630fa633c7c30f7e319a872c01108760eba871c6210c4634d427c8d02a1bf13341cc43c9a1be0f2466390e181d6313a852c7c30f7e429286fc3c918ad4376081800295cb1abc3538ae4a1b7006c001489d915e227286bc06d17f9226e46f889aa14b091434b4af58f861f043de8af915ea1a94573509d87d21902840c5fd20fb20dc48988c098cf10e434a4c5781da41f252ac25d03c90f262a281dd07060dd4368857107921f2416b8a55214a436c32b90bb01d241fc62b4a5583ba0dd41c187c905ae15146618657214a42ec8404a538022000a3e4c7c10f7a42721e4c6630f7e15c42a287c30bfe294c66186570792332c34a841921a10f2666186570bfe151452a85fd1186434c3e48419083e222465d908100220eac1e4800294ab330c32b8bed08464342529c6630da215c42a281dd18ce199c5298a5501d2316c8658be0a1ab004c08650cb8846434a533c5ff0f861f042fb85f30c460fec3254a57a106212252ac5ff0bee17b486b800f048611240eb85ff09ce18cc1d64a538bfe0e0c1be90cd0572294c86d90d30bfe106420f80e92196314a529c5ed07120df40c38a5714a629548694a578cce0df41c382550bda17dc22787c30f7a179468a8c8f17fe08d42118a6d14ce1a94531862308f12956211841f21aa2fc2529c66706fa0e1c12a85ed0bee113c3e187bf19062fdc11a82a514a629543388a5698cf319c86dc0e918b54366487882898cf17fc3e187bf0cae434420c869518cd435e1c38375001e090c046822904de029c0014c6781d2319a3f1c90f0fc5435600a84e70219434e32990d1a1761022867d085111143363e087bf09d21bd2425c8df1095432e00884e7075d43263848ab0a18f1c1c5b750c5918e42f420550c3883e430620490bfa1560e5285ec8af111942ee44685fd0f96231a85cc025000542de22e90b5881642ce1de90b1a11e221a857c41f215b10241cc90ab910a42a64878868a14f1f043de85110e414296014851321471314850c127213f03e4001509d8a2a1c8284dc0210005426600290978032000a84ac41f0731424e2fe83bd21232304847c91310ed42363e4908b918617f25b0cb650d4e2d82844c5130991421e33a86771719421647c88c2a107244c41b5081998632fc32b907f88ba102a83ec0e918c5) (q (ReplayFast.packedGroup 6 0xb412c85f70be60e241c383fb0052475c0738bfd12be01ac00180ff139d475e0068ba5005a17cc2fb91c307f50e4e5d2802d04b217dc2f985ed07260e6c8b4845315e300348e143938f7a1f0c57b87c115f20e4c51f82e5174a00b412c87bf15f61ecc2fb85f30bda2bb436b85270b1e1cdc48187cf113e2bc43398a5b09ae0e3422983fb23ab02148e1c02900052bc63df87bd15f61f0457c8aed0dae0964697860f23a90e4e5788259238634bc2fb85ed0c6e47541cd839308a5475612c87c10f7e2ba637a86cb23150e4e12c8af103ea10645d2802d07a617cc265839b22d233941c9886910d61f143e388350fba2ba48e9c00d00052ba65d283d304b21ef4012802b078600e46168cad15d2026c0ef51c3974a00b412c87bd0f822be43df8afb0bee17cc2f68389070e0e0c36b86d915da2ad41cd91690202114c0068003004a00ac072917b01112bc65d2802d04b21ef43e08af90f862bdc3df8afb0bee17cc2f683830ce6470c52d91b312be474c22983fb00ce021404389cf15e2063436c8ab5226e45ea578c7bd0f822be42908af1078f0f1c001418d8f7e1ef457d83270b2e1f0c57b8499050206c43e08af90f660e240c64a0b8f7e1ef457d83270b2e1f0c57b8499050206c43e08af90f660e2436b8527031b1cdc48189050f9e1f4440987fb116a05d406885dd0282063404a91731415474e3de87bf15f6470c3e08af90f660e341cd8aed0dae149c2c791d18e6e240c3e7889f09ad473e06a91cd8ff646fe3e891b7901604c25d2c2590f7a1f0c57b87bf15f617dc2f68ba50ce619c452d8ae1238646fc8db845300ce020c043895f139e06c41408597064e0da43fc87cf102605da8e1c7bd0f862bdc3df8afb0ce6296c3e08af907060b9417382e1238628fc4d08ab522f603dc8e0c027000546fe3de87c115f22bb429387bf15f61b5c3e18af7174a19c4570867314b609643d9838706fa1cdc48287d10ff646fc8d98bd112be183c14086ff0dea0da430382550392190a8dfc7bd0f822be457685270f7e2bec36b87b30e6e24143e887fb0f862bdc5d2867115c219cc52d82590bee17b48df836907ee114a1b4c0670106257c0d88368974b09643de87c115f21f0c57b87bf15f61ecc5e783f107ee46fc8e088e70fa224148e18ba515da1b5c8e5c5270e6d2e963de87c115f209645e791c307e20fdc6728d0107a6132c5d2852123930eec8e3c397238b42a443a51c385ca0b9c51f805913412e9612c8bcf07e20fdc3de87c315ee46fc8e088e70fa224144058ba50f822be43df8afb0f661cdc36c8ab5026246d28e0c2590f7a1f0c57b87b30bee17b42f286bf0922122c24c8ae115d2257c22980d7090146fe13f8281147e015c4af51b784b21ef43e18af70f7e2bec1cd8ae10ce20fdc5e743698932035212cc60d0cbe199c3de87c115f21f0c57b87bf15f61ecc2f985ed0d2e1a5412c83690bae1764293852b0a5e2bb456e89a1073613cc36a80f5139e0c9c3c3891d026a1f3c8d988e512be2bce14086be86d309643e187bf0cbe1a5433387bd0f822be457d87b30be617b42f283690daa1b5c36c8aed156a13cc07d8101087226844e781af0b2e0c9c8db87cf102624740b98785028215ec57991bd8aa246ee2a98d0ca36f1ef43e08af905ce06bc420c809025d0da633387bd0f822be43e18af70f7e2bec3d985f707120e1c42089cf035a165c19385db0f0e0da417282e7123a249451f89a10f9e1f5447288190d7e05dc24a849900ce2b744af805901cd21063e187bf0cbe1a5434b86670f7a1f0457c8af70f66210439b8903120a242c3e787d10faa2474473880f236e26840d78133005a46cc4af91b98502126435f51b78f7e1ef457d87b301ea03cc5768ab50b1e4676190878690830b9c17089a101e62ad22edc3270b2e1cdc3c38903078b247c48e42598f7a1f0457c8259147e0b9425787bf15f61ecc8a88aed233a0f142ed8840a36b03ec4d051b38bee0e241c391b290831f0c3e084e7101b299c32145db8f7a1f0c57b827f0f822be417286670f6600b40ff883f10821f443e988e7101a1afc2ed8495093204cc56e895f00aa26821e2c7b30f7e1ef457d87c115f212bc12c8a3f05ca45448ce8aed0f862bdc13f865f0d2a199c2fb85f30bb2148429586bf15e22b7447384bd07361f44305883f078a07fc01683faa367020c07351518dae149c2c7873709aa4544481519d84b21f0c3df865f0d2a1a5c117919ca35f46b41cc519d8f7a2bb43e08af908321efc57d87c30c861894325860707a60e6c8d7829f0db21bdc65791871a6e19548ce51afa35e327c8c38cf30caa46c62fe88bf0f8a20a40e351af872246b643991ab9066071a12cc25923531b2c86651a7a216078a8c9c831231f22bc43842598f7a464c3e187bf0cbe1a5c1c191a90f7a1f0457c8add0a561f0c57b84950f7e197c34a86970cce2bec3d9838706ea1b6419082e10e6e19043128903120a32bc3e787d1123a239c3c386bf0b2e096414089cf1512257c043826f014e463a8c9c7c30f7e197c34b87bd0f822be457d8383234e450455a86d90cbe1f0c3df8697070e0e0c852824b231e2ffc0239193004608728d4d1411569469e36591a58c66182a8d1c9071241014e02380530005468627886f4a33f165c0bb519d99d6466e1ca91998bfa21a48cbc90f117d) (ReplayFast.packedGroup 6 0x17dc1c4838706fa003412a80e714da25dc3398c8d17fa06f40348ac501fa2772420c01d01270014001407f8126003c03f88410c26075a4d8c3b510a742442fe48418486024a40ac6410317181c37b407f8126003c3de87c116a21efc5a9807f0db21b5c5628b3b03920404048407f8126003c03381bb0f821ef45a887bf16a6062c4bb807f13ba02442cb832703922b1417081ad228d01fe049800f12121ef43df8b530f862d3403f8a6d0ce634bc156c61d2229062e48487bd0f7e2d4c3e18b4d031607245368673056e34ba0c5c7c30f7a2d3424c82810362024c03381bb0f822d443df8b530f662b1419082e1108226c4156885110a61f3c3e887f910ba2054068836b0316467c4ee418b812a1f043df87bd071205e407a917304ea28740c58c6a90831f043de8b510a5e0b843df8b53064206c40dd82ad10a21f3c4204a5b8c3a0adc00981da855317dc1c4838700ae039a049c9090f821ef45a887bf16a61f0c5a682a9158a296c55a81c9012629b44ee86731a5e040436b8b3a956b18cc3de861312121f045a887bf16a61f0c5a683690c860f4c30286070c422ad436b8b3b07060dd416b818d15da2b7465682c51a612b7636b86690ef217f445f87c510d20e4456e8c9f09ce2bde0768caa95bb1efc3de82c515ba34ea576c7bf0f7a332c64c877919ae2b763b6831507912ad63e186130f82190c52d8a89199d296e3de82a9056e2b12049c7bd05522b1448487bf16a61f0c5a685f707120e1c0e481cf042e29b4073809312ed18ce30987c30f82189410386428553184c48487c10f7a2d443df8b530f860e0c1ba829f0db20aa469786f71996181c36386431a62081c1a1ca5b19590aa63e087bd0f7e2d4c14f86130f862d341c183750cd20aa437b86070d8e190c320820705ae06342fe83d3053e1efc3e08275099622fc3e2886907220a5c2788cba85531ef43e18b4d0f7e2d4c33487c116a20b8419086d9053e184c0dd87b3156a0aa442887cf12061cdc2958b25002617f40ec863306852ad63e087bd16a21efc5a986d90f862d343348a89068617f2544c38306ea18943108caf1a6a296e16b87c7858a06321a1c8c10f8e21dc41b88bf0f8a21a43e087bd16a21efc5a986d9174e0c8430987c3169a17dc1c483870c8619040fa8217040e0f4c0738caf12ee07840f18281072a0d0c67583bb07d2340a51fc6d91589273e2fe90cf080d268630a917c92bf008c00149098c1a45f2440c3950dff464c0e146f98f861f043df86150dee182434a469f9026247c404469b8fa623a2325c02301c9176e581874b168d10be34f86010d35024e0b4822f0ce601a40498bfc87271f0c3e0864300b219021b4c64b0bfe192213ac6ff0c061be212cc009212d06363de87c315ee0e4c56e84950f822be43df8afb04b2296c33987b304f61afc47387d1101606344d082e7035e14ac09742598f7a06344d0842f0f822be41c98add04b21efc57d85f707120e1c1c1837d0bb61b6455a836915c20f8c12a8103020209d4001808b005a00d40728a3f004645ea1f1c7c30f8207440e4864a84eb09643de87c315ee1efc57d8671179e1f0457c839315ba06344d082e70a5612543d9838706ea0f8c35f827504fe0a045448a3f12be083406b826e87c706bc8df88e686d31ef43e08af9031a268417381af07262b7429587c315ee273c1f1808312be0a048e6836887c7273c3de87c115f21efc57d85db0db22ad40c689a105ce1f0c57b839315ba14ac24a82590bee17b41c3837d08a609541c681bb03920f8c51f888304fe07fc421c7d71085176e3de87c115f206344d082e715da1f0c57b839315ba14ac24a82590f7e2bec3d985f70bda34bc39b867112122b843e98881139e0f8c2ed838d08a5273e3de818d13420e4c56e802d006246cc4af418d885e1ef43e08af907262b7429582590f7e2bec3d9838706fa475c8da80fb01ea2ad44e7832105c21cdc0c6890304aa1f3c0dd916ca36b10bc3de87c115f21efc8da8afaa3af2bb421787bd0f862bdc3e08af904b21efc57d8a5b0ce634bc8dac6d901f62ad2576c42f0f7a1f0c57b87c107262b7424a87bf15f61ecc36a860f0c82181c37b8aed14b609ec33983250d7e23943e7891d0f0e165c08089ce95db183c3e087bf0f860e4c32086070dee189432586d5085e09643de838707060df48bd81c9005a09548da85db80ce1ef43e18af70f822be41c98add0a5612543d982e70e6e24143e8818d035e1fec4e7807f12be0a0406a418d80ce1ef43e18af70f822be41c98add0a561efc57d87b30bb60634338895f01062b82217c393085e282e00a914a885f1efc3de8afb0f822be457686d70f862bdc1c98add04b217dc2f68383085e2b842298067232a34bc3398a5b01060214043895f139e282c17282e705c228fc4d08ab50006010c013917aa32b1f0c3e087bf0c1e1bd4574c6070c8110be338838f19c90e4e12c87bd0f822be43e18af70f7e2bec1c98ae10ce210bc57686d71a5e183c5744ba58c36124600a83ae885f1ef43e18af707262b8424887bf15f619c42c982590f822be43d991d7071a476c5d2895f05021afc47287cf112210bc03589cf020213c455a86d91a5d2e963de87c315ee2e9401685f707120e1c07280a7015246528edd1d723b30e8400151d78f7a1f0c57b87bf15f60e4c5708671174a))) (q (ReplayFast.packedGroup 6 0x17cc13a8ceb1a06043400383fb17a20f6459545d98f821ef40788b3b01e62b4c36e80030bab340c67585f70be6175402283fa8bab1f0c3e087bd16560f645e8804380860da22a4c7c10f7a06b40d789ef136e2cec0798ba706371b7456940559212132c3e087bd0bee0e241c380150c2e111c1d690cf063606bc0d889b7130e0154073431b8f821ef48678909088e0c6c2e985d90a3a14a45c489b70baa05043de87c10f862e5c3d985f707120e1c09a81190226039c0c68a3b130e0d142a445d58f7a433c3e0831b0a3a2e2429489b70bb2174c3e18b971212111c21c858f0f6617dc2f685e507120e1c1be818713de0c9c2ea857b0afe1d0c3c2891d0f9e239488480e715e6261a2eac7c10f7a2e443de87c10f862e5c3d985f707120e1c09a81190226039c0c68a3b130e0d140a3854985021afc0c988e3096324ac40e431ba19e242421c8015071a163c3d9831b0a9212c48a385dc896324241c680150872433c18d84cb088e17b41c4837d0baa45240c384b0a2931f043de85f70bca45245c8914d147616e423c8b6ea29b0564001810f020d45263e087bd0bee17942d685af16de28ec23d80af000512c62c787c10f7a1ecc2f685e509622e442bd857f095e1d0c269878523462282258c4cb0f821ef43d984b10b5e2e2451d8113020d451e88a80028a93163c3e087bd0f6617b42f288b1116622d43ec87cf0fa22074409889f123a202c26b84d30f0a1b74257874315a615e45c8874b0aa215342a48b1d02e6316c4f7815701e628ec4db819306c604ba18dc7c10f7a163c3d9837d06c20c9c18d832513de2c7453c91530282056c0ab8003172228ec2d791150bba22c43ec881d032544563de87c10f862e5c2fb85e5091612645b78987015211ea867c38d0b1e1ecc36b852709ae227c45087cf0fa2240c490878706ce1cda616c007003a000a5f6c61709212f3e00a917091ef244c47b48158f821ef440a4b038f821ef41c1837505ae1b1c31388158a321c823e5c135024d06fe0038002831728fc0df80070316000a0dfc1bf0df317cc2fb83fb0f861f043df860f06d219045628607230106fe0c5803f0f861f043df838306ea183c31186430c820f4c0df86f90f96205437b86c719de2c0c31982d70f8e327a581cbcf19c9205601f818b0c1e188c3e187c10c8619041e981bf0df21f2c67282b7179d011e3e187bf0f7a011c40a8b988f97183c0c587c10f7e1f2c37b90dd0de91f2e0c5803f0d961f2c15b8b03179f474c438c38706fa0954023880c8f971b2c0fa818b0f821efc13a84cb160600fc3e187bf0f7a109c5f6839710e21f2c4188bcf03852fb68e990f717c91be665d818b0df200fa5e7c6750cee2e6237ccccb084e474c5f641bf83ea1f0c3e087bf085e1be434a822f053e0adc30490cd0dea132c5e78c7b037e32ea5e7cba5037e03b46454ba581da338a0dfc1bf16a3464c1cb4343999634c41c1837506852d3607b8002968f18740ec4b4199de107c68d4b3b8f821efc07a80f304e92be63e087bf0f7a2e6c3838b8a93bb177439b91551169205633a8a7a901b1efc3de87c3173217dc1c4838706fa039c12a898914f601b433a8bfc831728fc2fb85f30316006c01483fb2329062e51f818b00362032023c7c30f7a011a406c7c30f821efc2fb85f300520fec3078814831728fc15b86f30036009c0c546698f861f042f985f707f60da20c5c7c30f820e1c1c1821d101901fe3e187c106d1011e338867714ed00fe3e187c10f7e01fc4ee89770cd2183c51f8003007e0da4321860714ce1bdc37a80410202022a01fc5f70be60e1c1c1803f0116062c023914d0439062e30787c30f821efc8ca86410202062a562c7c30f8217dc2f98387070608741fd86250c8128fe2788ba48c970c5c116403f8bee0e241c38383007e192c10e48518db20c84155873710a2247c48146698f861ef45a687bf16a628fc339807f0f822d443d9838306fa0ae456286d905c2323c33481f515f212bc8a88b3b09ce33ac37f839895f31f043de8b510f7e2d4c03f838306fa0ae456286d90f8b333c0768d248cd31ef403f838306fa0ae456287c116a21efc5a986d90f860da41e98b4d147e333c54486430c2233ac1ca88690f8a22fc33485fc947f01fc48487c10f7a2d443df8b5307060df457c82b9147e34ba57ccaf903ea24243e187c10f7a17cc2f2860f0c86181c3118621219a340428d8d311a4213e45a04af9921201fc64687bd0f822d443df8b5315f22cec36b8d2f04ea2e948ca829f19ca0f4c592ca6d07292be64848ccb00fe32343de87c116a21efc5a984cb15f2339455a86d91a5e13a4581c0ed1a412be6484807f0f821ef45a887bf16a62be456286d909e234ba57cc38306fa452256ec3f707552ad61cc8a6da3260712524c7c30f821894106864292ef2774001801b13ba01fc48487c30f7a2d343df8b5306fa0e1c12a8a6d0ce62ad44bb800317fa32341c18bcf018230b4011821d195a07ec5244ab5870e27742fb8389143b039c84b80e293bb01fc48487bd0f7e2d4c3e18b4d070e0df44ee800d04aa29b43398007179d2776006802d07060e1c03f87bd143a292410e800112121efc5a987c3169a17dc2f6838906fa09540738a6d12ee19cc5fe806901822774616818704d208940ab80b4943b00b403f89090f7a1efc5a987c3169a) (q (ReplayFast.packedGroup 6 0x1ecc2fb8389070e0b8445689b51212174c2908b870226046451b818d068a0dac0cb809501c626140618058818f045c00140c38f861ef41b280c3032e044c51b40598f7a1f0c3e08b97121214ac5948521170e174c40488ad136a0b8442e881f0f7e2e6419381ad019a1ecc0898119146e06341a2836b032e09f40638a4f00b22eaa484c7bd0f821f0c5cb82e10f7e2e6436c87b312061cda471c02721ed22b617081ad0a5e04ba428c7bf0f7a1f0c5cc85970b1e27b40808b78901f0c9c1b347d38f821efc27286cb0de9164e1b5813110be125e483880a88cb217c1b540cd819a474a139c6110c8103360668021019f17dc1c4838700360392066c01b0f7a1f0c4c280cd136a00a40678b29006200845d68bc30f861ef42fb85e50902119c5b540cf804200a42f985f707f6125c8ba80cf0f7a1f0c4c287c1172e03344da852f035e019c3df8b990f662dac3ea8aaf013609cc60f80d108ca11743fe8c210fa610ec45b803f0b2617723eac38706ea07a60f4826e819f1ef43e18985000203344da81af00ce293c017827d003601fc3ea87d10ff60354067848d012a2dac8ac84968fab00bc3de87c10f862e5c173852f035e46da398c1af239d1cbe5bc810115a119a62fb85ed0316433430a861b089117662a98b8e892f1ef43e185f7070e0e2407289850be61794246849709262dac594803f08f610ec1fd40cd80ce1efc3de87c317321f045cb87b30bee0e241c391d3021e006c08a811700420f8c51b818d0e4a2e1c07289ed03560b6c1a285210b6a1c1c4c28597064e449c8bb80cd17a916263df87bd0f862e643e08b970dae1b645bc80fb15a10f8e3df87bd0f862e643e08b9701ea2cec5bc86d70f7a1f043e18b97022a045c0c68725170e1c1c69a43678f6617dc2f68813123a09ec3c380670cce114a040c90b00ab22ec40740438f861f042fb85f300860fec30683690102091456240438c2e1f0c3e083870706010c32083690c0a1894852821c8087185c02187c10f7a17cc02a858916f5015602187c30f7a1ecc2fb85f307120e1c02a8909088e45a40738b7916e625fc0d8849905021afc47288e711d21f3c3e887d3123a202c482886107c62b2c1b386690bb20b9c16d89b3023206322ecc7bd0f6604bc2ec46698f7a1ecc297872f0bb326cc07981130232278c514818d064e0d141b543678f7a1ecc1f18acb0cd21e1c1b383270e6e278c29785d88cd31ef43d985d70b2e1cdc4f182e70bb303cc4d943e38db20b842a485d70e6d09ee193817680ab010c02a83e30c2e17cc13d8589a2d245f213dc4f50f861efc3de87b30bee17b42f28389070e2de45f68439088e039c4bf81b109320a0435f88e511d21f3c3e98813116e09ec5ba84c50af215ec32d876d0282056c4f18597064e05ca1f1c6170f861f043df87bd0f6617cc30386090c861a5434b916923662de44bf849905021afc47288e70f9e1f4448e89050b120f8c5b945898f7a1ecc2f985e50706162428d87010e3645040c68acb05b61b6439845898f7a1ecc1c184c116ea45042c48acb0a931b648ce43e38f7a1ecc1c1852122822b2c36c82e10e6d09ee2c4917880ab010c3e187c10f7e1ef43d985f70be617b42f28389070e062c30a86f909e210e42238b7916f61bd407386c70d921b2c4bf851b0af206c424c82810d7e2dcc5ba88e90b121f4c45b91788087015402186d704f60f8c37c85f30bee0fec3de8bd119d6340c1ec90f70a92290c3068ac48a931f0c3e0848b83ea0da21f1c27b037d0c6e32f869684f7006c02a85f70be60fec04085f700aa17cc1fd80431212132c348827b004e045c08a818d05b6149c36b84cb0f861f043de87b307064654320836922a22a24871917b10a22b3213dc5f30bee0fec00087c30f82042c1b483e3158902063e187c10f7e183432086050d2d010e02a89090b1e132c3e187c10f7a17dc2f98b970a92010c4db852906360004083810b091619a40338441010e02040bc8a79130e09ec3ea80190bb20fec30086050c811f563e087bd0f6617dc2f2838922e611ec51d8b6f0b7202642ee80d1008a22da334c48b0f821ef43d985f70bda0e241c3837d0896061c32e81410bb219a4071841716de261c0ac815b14762c742dc8099067e17740ca84b1116119a62fb91748bb31f0c3df83830032008c334917b0c1a1a5a245c7bd0f821f0c5cb85f707120e1c2458499222a2dbc4c384410152038a18dc1bf06351756405890711690c6e3de87c1136e1f0c48484cb0f7e17dc2f985ed07120e1c1fd86691656474c22580e70cba261c018860d232a1a5c5628bd107c60c6a2aac4cb020d010e2a487c10f7a0154484858f0bb227bc19385d50dba2b4c07b8043000501163e987fc80871f043de89ef0f862e5c3d985f70be6043c51d804307f62cac08b8525092a2e242da917700ce15542fb85ed08961f043de8189008a05842068b6e8aab17dc2f6844b07fa1f043de810f147601145b7840d1722051c2d78c5302e6133440d85550fae22b2022c7c10f7a17dc2f98389070e010c1fd80e71656261c08b802101322e241d98c1e80871f043e18045008517563e087bd00aa17644f783270a92163c26587bf0f6617b42f2837d06ea1e1c49287d5103205cc0a088e301ee000c2ea86150dea1b2436583170afa2c740a68b9091c71f043df87bd0bee) (ReplayFast.packedGroup 6 0x466a2ecccd309af03b469443438c460f420a9c7c30f82188c321405986fa0dd402c8153062d0c6e1d2845282a70164364818b0c4617dc2f680af0636113c22986650207186c30540af8e5e088430540598bda0df41c481870f7a1a0c05780590c06181c304822b045a08bc0c5841909ae03241a182450205032606489eb13ae054c4e244d78bee17b41c49173016617641e6844b073e000a1a1c7c30f8230fc321864103ea0f4c1f4888118a5040e34180af00b218240c5822d045617dc2f6838706fa0dd422782550bb218cc13740c98206284c0a38b1a80b317b42fb80590cbe199426b40598d0602bc2f6837d0712061c02187c10f7e1ef42fb838706ea08ac116872f0dea182c313862b04de176402c8245089e0d0c01f8671019227c45c9814d163d01662f685f700b213c4225472f870e0df430e861504a91a0e3df87bd0d92198c3b640af8bee17b42f2857f0afa1994365822b045a1a0c397861b015d1cbe2f685e5235215f2341c38706ea0164209861d08e6182c315826e8bb31f043df85f70bda11cc20884170c021814304865d079a1bd41cd8452808f1efc3de80468b131f5c41345498f861efc30a869689af113c0c5431b8f861efc30a831a87c7448c35f4103829a051451940cd8aa62d9202cc38706fa268412a40438086006c0df8042808f196c3b840438b120334021810317fd010e02380cd0f7a1f0c02c89ed0bda1efc5cc87c10bee03f41f1827509e2114c8e1804287c71ef43e1805913da03f48e187c30f7a03342f6805913da04045bc88510f822e5c59d89b505ce14bc02385890f7e2e643d985f70086114c1c691d081fb1f043df80fd01fe09d2081c0470f7a1f0c2fb83870712033407389850b1217b41be805913da061c2f98bd1018230d408189b500622ca484d8001002a112c22983fb0cba11cc20b8159016d040e3de87c300b2040c4f640478f7a1f0c2fb83870712033407389850b1201644f6818b17a2011c527802f136a040e07883e30005011e06683890f7a1f0c0c5858917fe17dc1c380e7130a2f440608c35008e1efc5cc81031652152402184d68b131ef43e1805913da1efc5cc87c1172e1b5c36c872e8a931ef43e185f7070e0e2406680e7130a01644f68bd1006203044da8c3501e242e2081c7bd0f8617dc1c38389019a039c4c2804703161efc5cc87c1172e040c56886d917a22ffc0608c3509ae18dc8be44d7819a0df41c382550857004c84d4047807e03343e187bf0f7a29dc217804721ad09ee217804717f9040e1c3837d039218dc8be82548193316c2118be0818b21a41cc40438cce010a057c61508a501663df87bd0f862e641938597035a1f045cb87b30be617b402c87cf1026247426b80c50cce15243c3878515a21b5436b8b790b12040c0b989b50a5e0b9c097880710161f643e888a5116a032453b86830d22000c13d8c6709e612bc057840d09762dac5c385b10bba13f42468489076226145948041008502be26b87bf0f7a1f0c5cc832700b21f3c48e85970f66031433387850f822e5c2a48ad10f0e1b5c5bc81ad102605cc13d81030282032453b80030d060e245c78417028e28dc057917284f705043a180cd0f861ef42fb85ed0bca112c2bf84e7237a2e3a064c7bf0f7a1f0c5cc8597035a01643e788130f661f045cb891d018a199c2a48ad1064e1e1c13d86d716f2040c06685f707120e1c034842a818b01643e7881301921ef43e180cd06fa0e1c062825514ee17dc26b838900d2261488980e689af031406687c30f7a0e1c1be803f09ae095453b804700de2ff226bc03f00b21f3c48e88130f7e1ef43e18b99064e165c0d680cd0f822e5c3d985f707120e1c33385490f0e2b4436b8b79020609ec035842b943a2612062c0c506cb002486d42db8c3e0eb20cbc047007d031602c87cf10261efc3de87c31732165c0d680cd0f822e5c2fb8389070e039c4c282db0db22b4413d806914ee072403f87bd0f8601643e78197018a2de216dc7c30f7a01643e7819716f2247440987bf17320c9c2cb87b30f061e1c33387430f7a1f0c2fb83870712033407389850f7e2e641938597035a17b42f2827b02e601ac0a0897708a613c4273857d1a4a15445c741978f7a1f0c2fb8387071203340738985123a227c40987bf17320c9c2cb81ad0f822e5c3d985ed0dae149c3c3866704f6135c035838d08a625da064c7bd0f861efc5cc83270b2e030a062c6330f7a1f0c2fb838707120334073898500b21f3c44888130f7e2e641938597035a17b42f280c5071a0e6c01f806b092605d45f4842b02820f241fe8c050afe1762062c6130f7a1f0c2fb838707120334073898500b21f3c48e88130f7e2e6419385970f822e5c3d985f30bda0fec3118643018601a40358a7712ee07242298ad10cce1522061c1ad02ed01663de87c3035a1f045cb880900b226d429782e7025d016606687bd0f8617dc1c4838700b2261409a80e680b31ef43e087c3172e030c5c385211166207c3df8b990b2e06b406687b300b20d8c16d818d022204d451b85b50bba065c06480c51755016648187bd0f86016456887c1172e030c5c385210f66162407b87330e0e063408a800281871ef43e1805915a2240c3e08b970f6604640c682db0b1203ec8e58b7880b3217440f88090f7e1ef43e18b99064e06b406687c1172e)))) (q (q (ReplayFast.packedGroup 6 0x1d1457f48718d4a2c6a354c6af0d52010a434c95312e2027449f485d870e0e0c1be83751a1634cc649845f084608d453148518f861ef45128a210d4e27f240fcb45168619cc532481d8bfa42441dc4819807e1f0c3df8b330d4a298c3398b36902f2c8c53086731641019650a896a80c701940008062826706b4171813284ff1eec13f86be90270a34071480f8b821ec2405ca8521922aa2403c4ad052a0392400c49b22c51ffe251859b0bf51bc637885a30f251fee3df82f50dd61d023fbc3270f091cde005861115b91bfe30b83ae8de7177c2f1844e8bab14cc2e2849d0bf516e601080b485c3004c8b54177836201ac2ca817684f71b2c27484c682230b9c29785dd0baa04ba040c1110102034e00c81be81031efc3de87c117360e242fb83870de6039c4c481b1010226e4173852f01a6241c405812e810317dc37f811100421ef43df838707121bcc073898901021f045cd80430f6617b45a68ad500060b8407880f913e22df429386db17fe1cdc035890516a6241c22988e70b71034e3de87bf0bee0e1c1c486f301ce262437f804309320a040d88111012a1ecc2f985ed0ff6239c06991b9006200bc3338b2d14a2114c1fd8b5304f6009443881cb00051bce00686f28fb31b343b6427b8f7a1efc5a98a7b00da09ea3ebc87f03c51bfe00a86f380060084088436184d208b2088c6f3022209ce3e187c10c4607a61f4827282231bcc3df87bd071217dc1c381111312039401683f11001044e31387d88223044c1b084cb0fee04446058c170f7e1ef4003800d01f203fc5d68bdd137227c4018802f00d21bfc1cb41138102044461a87f70f7e1ef43e08b9b07060df45be86db05722b52088c6f303d21efc3de87c1071217dc1c387d707e203944c488070ffe044c0888afb0e4a2be45ea80c1101b474c60147ff8de61f5c1f883890f7a1efc2fb838701ca26241ba8a3d012e2acc13787bf0f7a28f43eb86f30bee0e1c1c483f101ca262404c8b71077e1fdc1c1880703d204a404b8ab301020df40f382b902a62b54301909f0de61f5c1f883e907121ef43df85f7070e03944c481e901021f045cd8b7d098a1b6c3ff80c123a62ffa403c7f707061bcc3eb83e9100e02041be85ed0be613cc15c880c900f1efc3de87c1173626e429782e70de61f5c1f885f7070e0e2407289890362188c1d881e90bca0dd42578513230a04bc5c58123100e069c49588a509fa16ac5c9857308fd20363de87bf15aa1bcc3eb83f10bee0e1c1c480e5131202043e08b9b16fa1b6c5e880c117fe2026006810a8faf1f5c400c7c10f861bcc31186410c2207a41e78513037e1ffa3ebc7bf0f7a1bcc0f480810f821f0c1c485f70be617b41c3802d01ca26240608623079e1904289861109e62df43eb8bf117fe13345fd47ff977a02045e887bf0f7a17cc2f68bcd09e613345be47fd8cbe1fe630c90a48fef004c1b047d98d9e429a379c3610fae1bcc00a80130be617dc1fd87c30f821efc3de85ed06d22b143068453101a2d4a3ebc1e923a51cbe21d808a8df3200443388828de707a40df45b98cce46e21b0c00303d300a42fb838706c21f0c3e085e506ea0da424081e90f7e1ef45b880430d522aca1b0c3610b711b9e5e180c117e916e63de87bf0b722dc2334c8bb0ffd16e63df87bd00860e1c1ba86a91566009c13743618bee17941e1848083170a0424c80d0826306bc09840818316001c0408002855b13c400a83ac831702043eb87d30df1020604087bf00020ab40c587c1003600a430791a10df1062e3e187c1070e0e0c30386030036009c10e864281031f043df80810e5e062c1b082750dea181c3e187c10706006c013917b0c850d860c5802909e2062c00d86f88317020402c8003002a001c37c4081801a020400141718d8e183c0b7c6210c1502060c5808100861ef43df808313121264140808713e2003403387c117360d84021849903621efc3de87c11736043c51e816f16e210345c9858b028e05c440d8867117a45e408b8b8a82df010c24c82810f7e1ef40b78145163e1aa410f8ab286c326e4082810705ce14bc37986e70e6200bc018866514a24694596408180861ef43df818b0106262424c8281010e27c400680670daa1f045cd87b30cd205048e9802106c22dc40b78a3d021e02044dc43618bee179423f416f836202642dc80d10fee1ff449588eb103a205c0ca836102dd19a63df87bd0cd22e4c1c485e506ea000c3ec8a3d0042069a334c5ed0bca15fc2bd86c90cd11f660218499050206c43df87bd0bee17942c5814702e2316c409891f0ff20344231809508fe2dc23ebd1d300b10d9e30486f680b301640c583670fa7005400147cf8a26048a13dc7c30f7e09ec01f43eb80160fac1d543678bee17b422584530cba152207ec61b0fa503de035803e80b301640a086d50bee0e241c3837d0316000c00980fd000e005412a80e70cce03dc1b34081835e0b9c297812f01021cda1b3c7cf06cd03de3e087bf01f203dc13a47cf80861f043df87bd0f6606bc3eb878717361f3c4c447d780861f043de87b313de24ec3e7c2e70f9e46e23c3c597064e1e1c0b989250fa322ec40c47cf835e1f043df87bd11ca239c3e787d1101604bc2eb852f1736203c4f7436780861efc3de87b3126626444dc81b109320a042cb83270d7e447c1b347338caa) (q (ReplayFast.packedGroup 6 0x33404a8375070e09bc11682290bca17dc2408a9b15da181c1c18b09153a0c544bd80cf02ba132408d8b2892f71884066809506ea0e1c1378a9b03ea1efc3de8a251962346c69d8aa1153e078432a8745107b20f42058859111d033e06683750706188416b8095070e09bc54d87c30f821ef41c485f714fe033c10b80e512f5033e1ba83830c420b5c0668095070e09bc53f8a9b0f861f043de821d019e25ee511897b0e0a2b92067ca9b019a0254067804b00052c261ba83830c420b5c30280cd012a0e1c137822d0bca17dc2409191194632c45848ae72165289612e8cb09447289404b897c92f7288c04b897a9653000c0e58b1f800e0872573c7c10f7a2b9c863818c95cf1c0c3848ae6963b0e242fb838701ca00140714a9b8c4a2a6a588c01d21f12a6e0668095070e0dd41378a9a961b2c4449f4a9b8c462c7458f8b0d163a18141168aed019a02543e187c10f7e1ef42fb85e5230e46442408a9d159a2a8454f8a9b0c420da46838d3b1a360f4c350874522092c8627a82bb0e492c7e3108cb0963b2c3458e8b1f0e020e0c1ba82d6963f2bb4289880a963b2c3438080cd012a17dc2f2838306ea2c742408ad305ae29fa58ecb0d0e0218141168aed019a02542fb85e507060dd416b9191090229fc5668a9d8ae6105a53fca9d14fd2c6e36b8aa6953b1f043de8aa10e0a2a72586c605045a03343e187c10c460da41e98b0d19462b4c1dc88771226221c4608b09062a27ac6594b098c0e18143df87bd06fa0dd418b876b161215146538b138cae102a588c70315cd2c3e08c8108961b09740664b0995da181c3028b078f7e1ef42b8876a91f7237c47d491791be245a57dc00301f2048a576c62315d92be60768cd295ef15dc1e44af380122bbe00f800295db189457649ef93de2d7a576c621019a02541ba838704de17941c182d70be6146c5768ae315a2097440585d895db1814066809506ea0e1c1378ad504592b8e04a8375070e09bc2f285f7090217cc28d80f708ce25aa56ec5770ed52abe6858aaf1a752b465688cb095ab0c548c8819095a7119c6514ad1994613e46554acd88c6119c67b4acb8ef2340a559c41f21a52abe27c8d2c9557048c02480b4819b18940664aa980f60952414c5fd232e20a2066c62301992a660cc80b70092048254bc0f102bd2a2654491bb18c52a262a8854d18b5261e3e187bf00862e343a38b14819b181c30287bf0f7a03343b683150792261a541c64f118929ee5318878918719543bc90eb0eaa44744614a79843e1a5a53bc7bf0f7a2d745af874516ad299e88781e4923f1efc3de891f12062c4c3a28b1094c723e446d4a618a9e2d5a50ec7c30f7a346c694845d0a9a2872528cd2d01d631ca527c6550f3627f218dc5f70bda0c6a521c79b0ead28ee338803e946f46641cc41979a36343c3cd819689170f4c2454a298aa64312510c6590aa6102a50ecb611531247e3df87bd123e2c3a4fec757122b423448a40cd8c4203324f8ccbf01da33fa4f5c6550bf9275e57b8c98934319548494049801a0e242fb83870091064662b8c98819b06442f985e507060dd416b80cd0a3626844dcc021136526862f985e50a3603dc3de85ed0afa209c38f89b9058a32cc65589a1188d26e62f285ed0afa1ef466b8c4f198e26863cd84f90aa22e0238fcc5719a503361ba838305ae03341c383830042066400181210e3e013c4c2d0f704391c7e3e187c106d2014400a8a66819b03dc1ba838305ae181c0668021214503de1ba838305ae342c6838ca3136a32fa066c5e50042000c27a837d06ea0c5c38f82570f7a0e242fb85ed104e31bc066845508f202cc055800d030e22a46598c99188e2fa43cd83050192275c4b4840d01ed22a616283bd19ae21e4428c6550f3623e446d86b6819b0df41ba83170c0e17fc3e087bf0f7a03346598c99188e1e6c1828081163a2c2422e8ca7225612ec37a8b0d0dae2a22066c6050f7a0b1466b8c4f0caa1e6c0408851082e330c22e80cc90a318141be8375062e08ac11786070bfe1f043df85ed0bca15fc25d84130dea10646678aed08721fe465d8c7b22fe465c2fe482786ea0e0c16b818d18de1e6c4c2471f86ea0e0c16b860506fa08b418b83890bee0e1c01081990242000c4d080b4832318142fb85e5070e0df41ba8c1f182626dc1378481045a0c5c4f581410c0a08b43808b9f0c0e1f0c3e087bd095e27c438f89b9099230840ae845d10a225ac2da8191104e219c45484ff0a422dbc54e86a716cd25ae3e187bd12d62a5a4f8c7c10f7a145439249b7936e30ea4f7cae30e0a2d6a4f6c7c30f822e0c3828aee93d703b461349e3984e03b460949c590fa0ef24dcc6070ae613224dbc37507060b5c6068c37182626d63cd87c69367066409448c5918a17f24d0c00d00930124073499199ae03b46964987988e03a464c498598e603a466b497f8016436a4bbd08103c5202e3e087bd101525c612b895292d72d7c3538b589017202c4b587050e062a0a4b5c7bd0f82202c0c687071555254e01081990179236648988d8927f44040f24933858a331a48fcb7f0e8e2e0248ec2c5121742040f248c9919217f2484c8c10bf9241627a83bc92071d3c3a5808091cf06640b348ad91222d943a38b62914b001486d489f80220eaa448c7bf0f7a2c145848745160d220e3df803f1602) (ReplayFast.packedGroup 6 0x32fc6838ca3058a0f240c68aed08f2246457a86a50e0627b2028c05100920e4c57b857703210e4e33187bf0f7a2b543b840518092198c1ba838305ae17cc2f2851b0e860e1c5be8a51062a2d32024c9f1019a1f043de80490c1201443908723023e03343e087c30c02190c32085f70be6014c001801507f5014602880490cca176402880490cca2dd42f985e50a3617b42bc85f708f21804066838706ea09bc4b58ad1155e43f450e825d09f2309a028c5f70bca01243328479019a1f043e186010c86190430487bd0be601443908723023a047c02980b700060fec00882a880a317dc2f280490cca11e406687c10f861804321864100a218cc524826900460e4c56240518bca17b402486651369012606687c30f821ef42fb85e500a201243e484810e52104c16a80270e4607c40018603165a19023fcc25504511ca64c880cd0f821f0c02887bd00920b5439186030c820f4c39484f50f9219545ba89b08f9303345bf43938172294c15440499322014402485f70bca0e4c2408413019e07d432a87c908ce1aa483e8c0c8f9320dc4eb43938092014406687c30f820e1c1c180210f9211543fc8199000601ec12b8ad3157e180c45686430726261203dc0cd0f861f041c485f7070e08a42dc807b01ce012c02686488ff3014402487c908aa0df41ba8317045a095c56989d68f9300841c485f70bda17941c38413082e15f40cc8003019e02dc03e8b6e8093014402487c9196630ec5ba88708f930dd41c3804904de17b42f285790bee11e402880cd0f861f041c1822d16ea05c43e486030c82190c029821d0ff22e040768cab184e21c612e8ad2809317dc2f2847900a20df41ba8049196634748c68ad304ae08b44a98316809301442fb85e508f20df41ba8871062e01243e4c0cd157e1f2430540518bee17944d9848100a217642098933019a1f0c3e085f70bda009c00180cf165a1904308800d08a517664c88b750bda17942bc85f7090217cc28d891f171a009c0018b1d0bb21ef43d985f70bda1e6c27c84fb09ee02040218b6512fa2e8c2a384990bba22dc47588e92372199c339867114e200fc8888448926703343e187c10bee17cc30684390c8229241fd40518bca17dc4d984810be6146c1c3837d06ea09bc5ac89b715c6119c1168ad1062e09740288932936717cc2f2851b15560dd41c182d70be6179428d8b610bda0df401089b30afa0c5c1168b3b22552c2620a8021019e000c5968b090c812cb62fb85f300a62cb25b0c5f70bca0df41ba847916c20d845b5831696c317b42f289b58af217dc23c838306ea0b5c4da8ae59966335c69d82c515c926d61ba838305ae2d845c7845d1a3626d46614b8f8be6179428d8891137246425c6cd1b09f234325c5c2fd171308bc1154b879052070a45fc8bf0bf92e0e134802301792e063df8cc7199e330c665854d0ef22d8a5bfc2d516192dce20b815d01792aae134822d06fa0dd4555831694c317dc2f28479019a0e241c38269004602e45b581ef14c2198c5b9822894c317dc2f284791a3a46342f285ed0af617cc28d8d1d1a5a2abc5308c7296fb17dc2f284790f7e1ef42f9838306ea32c46538cb30cae117433182d71232146c3688b7b8ed627be2a290c492332b9c3e087bd13dd22363ab891911192de632f824b04552dd6566845d18412dce001807b16df012c0734aab84d2008c0cc8aab000529de858840a923f17dc2f284790e860df41ba8a77123e2b3422e831718422dae134895296c317b42f287430af217cc28d8ad1194e117453b4b5f804e04a2586c269004607ca572c18d0f861f042fb85e508f23474572918d16192d7657683c896b70c541164b59955e2b8c4db4a5187922942062c90f01892a268e383b893c747141ca47c98c061f043de80cd0e421c8c3e4811d023e17b42f287430af219542fb847907120e1c8c8816100062a2456689e3016e01e400380e69513033430187c10f7a1c844c3c4f5212501260cc8048920723044f54837819a1f242fe88c1122620dc12e89e28093008400180b7009222b6090871b02451f661e483150f7e1ef43ec48718bda17943a185790bee11e44488acd08ba330c61088e70bda17943a185790f7a2a2462d8987060a21c2448c891120622b25abcd0d01da330a456c7bf0f7a22b25a6c22d137209ba499c5ed0bca15e40ee837507060b5c50e879b10160634354893312d52cee05880b302512cb61cf83fa965703343e44b21899a0e5a41bc7c10f7a21dc41b83bd16420792594c18901492c263098a7f8c1a29fa028c0cd21fa184c30680510ae629fc20a4051819a43f4309861115360dd41c182d70f861f042f985e50a36006c0018127009e01443244aed8f7e1ef418a8af70ee124ce27c8932957f05c465780cd0f9232ac64c87c10f7a17cc2f6838306fa182c39187210c261834308811f18ee0ae46568a9b193e13cc0018a7f054a13340028abf084e2fa2569c0cd21fa180c56941c1854a0702569c0cd0f821ef43918721057613d449f47f590b21fd2550d12f03c91fce45787f2953703343e187c10bee17cc1c38383043a0fec3244a7f870e0e0c0679113043925ee00390da819f03343e187c10bee17cc32486430c1a184488983fa819b188c3128aed019a025430285f70bca0e1c1ba848104de08b40678acd15a62a748c840cf8c0a))) (q (ReplayFast.packedGroup 6 0x21643f547e190b21f823f4c8af0fd11f7e45787de90e323ac4494865920e229a431c907114103be49580ee90c324ac455485f91be23c242ec8f9119d1f9e47c87e68fbb244c3ee485b921e23ba2fec8c70bf9177645e85dc907f22d42ee483791661772413c8b10bb90dae431836a900721841b540ef900603ba402c80501dd12563cd86550d6d064e0d58192832b06ac0ca427f892a09fa400c5bf1001203e3de880e8de31efc37848138372204a397c0110e5d0b6e00b82da831706c40c5481d8f7646e240ac0292309201e06688148fb314e48b447d585e245ea3e5c00f22351f263df91388f630bc48a047af802644d2073c1b901cd03860dc80e081bf06e406f40e583720392071c1b901c5061e0da81868d8b1f0c36247ad8cba319a3cbc7bf0f2d1eae3de87b08e831f043a041a78366069a3d4c7bd0f5d1e563de87ac8f271ef43d547918f7a1ea23c7c7bf0f291ca63df87928e3f1efc3c846e78f7e1e3a341c1b9100d192619b91528bb3006c3e5448383fa0dac42f847d920e20fa1e4c36b0bba455c43243b581da3d3a1d0c85b06d50e261b5886710c9065e0cc80b6832300941e8418d81ae023207ec65909f2153485a40cf8bfa421446d404f8906178c23e404980922cac0274051883e0e52027c049019a1efc3de804f0cc61b443b5860b0a8a15c4306861100a233dc6808ab319b101460278663019a0124368860b0c261ef43df876b0ae217dc2f284790c1a461c3a18b7d004e01445ba807b1212244c43b890500921ef433187bf0da21dac2ba85e506ea0e240d38afb098901ee32b864f1a1d01461c3837d04d2000c1148aa90171013e02487c30f7e1ef41c485f70bca0e1c027807b0902033c60f8d0b1a0e1e6c040805114920f2407280fd1a061de4680865f0d2a319c2238acd0dce25f2067c049019e182433280cd0f821f0c3008641009e0f24013819709ea190c1e9865f0c9a18cc2f285f700f612040018b2d0742004488884c7031a06420cbd1d9098906362a28b75032e29dc1da40cf8bca17dc03d8481009e01241be8375031a2a742098317045a17640f380ce8bb3013c0c680490bca17dc03d848108260e1c319893306fa0dd454e83170456095421d8085045a17643ea80028bb303343e187c10bee17cc32481f1003a0fea1e4c633019a1f0c3e0864314922b120c6c04f0c6617942fb807b090206345ba85d909ea0f2430686110c1e26841be8383057217b42fb8449070e0dd466b8d1d192633cc69b8d33054a107c55e464b8cae101a2ecc027009218cc2f685e5070e0df41e486030c1a1324262857f23a62bec12a815d04550f2601380030c6603343e187c1070e0df4320864314922b1459681e7002245f43fc418d819a013c01381f1041a18cc03d85f70bda0e1c1c1837d06ea000c0c684f516ea0f2430686110c1e18dc22482b91342335c68e8c9319e634dc5ec8d33054a0f6420f8aba879301ec02780cd004e07c40018633041a063427a8b750bca17dc24087c30f82190456283d3165a00441da917d10ee244c46089eb03230e1c1be82551a3a30ec42e8c04831b0124093801501f22b1407bc603098901ee02785f70bda17941348023000601ec332819108f2254c2bf407b819a2c341348aab023a01ea027c04f01ed0146306860f15963402027c0490bee17941c3837d06ea0144332804f090209bc54e864a809f01443328049019a0df41ba818d153a104c20b83170456013c2608021019e182c00181cb14fd013e0248051031a199454e841306fa0dd418b822b07060b5c1c38021019e049c001804f039608720c6c37507060b5c0288665009203341c3837d031a15cc18b822d045602c4059800302520034260860b0c26183412a418d80a2199406687c30f822c22028c0cd0f861f040c6864d0c0219041e98051136e2b3440e4191819a1f043e186010c86190430480490bee17cc263802100a6000c1d083fa831b01444db8acd031a19544c385f70bca11e41ba838300a20b5c4db8acd031a01241c3826f032217b42bf822d02ba033448c8cb1144a04a487e801b0c26184454d41918caa0dd41c182d7130e033426489190c0632c451290fc831b0dd41c182d715c901462fb85e508f217b41c1837505ae0634028857e831b0dd41c182d70bee179423c80510bee179423c818d06ea0df418b83c9104e0b146598191194d0f2669d8d1b03231174448418d86ea0e0c16b837d19ae32646698cc30f3611740c68ae7112222a44b8831680a3008454c8002809303343e087bd0092198c02886cd0fb21c8c16a8abe80a327c40c880490cc617942fb80510902105c2bb90ec80a30644024866300a217cc2f2851b019a17b4134802306c207bc1148315041a0f243b4860b0c22183c31b871f09e643c427c80ed1776333c65d84cd07b22c9a1e4c20d0c661efc3de838706fa1dac20a860312662b141c9c43b04a9064602886330be6179428d80490cc61d0c06687c30f821efc3de85f70bda11e45308b75032215ec18a876d0d0608b41158603045e190432183d303ea079c48c8cd31a6a32440e083b9211e20aa0c8c05100921d0c3318a6116ea17dc2f284790be6146c06687c30f821efc3de838906ea1dc43b583150c06069c32180270252079c4b590f109f22be2028c5f30bca146c02486630bee0e0c1ba82d700a2) (q (ReplayFast.packedGroup 6 0x2a1436b8a868e3709cc024439f80a60124066838306ea202c581871b05ae044c01483d1079e0e7c540cba519750e7e30187bf0f86182434a85f70bca0e7a405c0530092202c28c8513150209cc679480b809200a402986030f7e1f0c3048695019a1f043de85f70bca0f444058725079e33bc1cfc39f0872426c23f4a819a520e463cd8af880a70124014805286cf2bac3538a8085531f0c3de8aa715461a9454a41538a320f42029c6030f7e1f0c304869506ce11040a98697045e106402480cd223e0aa41c8824522361c6c1e781f507a6014c1ca886d10e61f9c41981c317ca302c4788bb08e371c6c28986d28723012488f80cd0d9a448c85a85ed071a17cc0a986d109e6180c3df87c30c121a5434b804906ce11043d881f5045e1064066837d048a08b418a818707220f4c58783ce872331ec1c890f098f722046474391899a0e444398833038603b463d51238f861efc30186090d2e01241c1837505ae091488d42a9819a11cc05c82a90799447e8718048a23703343e187c1070e0e0c8af83f10c8134a6694879b1a590d9e1c687c30f7e180c30486970d2a17dc2f6844b010a000a0a9c38d0f861efc30186090d2e1a5402485f70bda054c8ea844a82a7180c3df87c30c121a5422080490ffa00a402486c90c121f0c3df86030d8e1a5420c80cd0f82000c003911b03de07d432083d3072a21cc419836702a6325288dc3870706087487146a18d4217f20a9c0cd0f861f041c383831922054c320879b07e2016488cc02b043944568d381c2a227117432b9103a206101a888c02314a5443e20c89ce86cf1f0c3e087bf03860714117829f06ce1a5a57bc4f515ed442632e84410825441600e81ee8f5b185c3d650fda38a0ee287cc5e500421202875c65d0825438e3068152a1af061c199810aa1a716642bf50cf845a433620990c98166305a863c017075542fe14486c4a16b00ac0f94c1786b2069a60acc15182e17ea5c6c6d1171942ce1e98644a1630a1c07350a789f20ef2852cf1b214703a47f0509f88ba101a848c3d3079d42363f5888ea10b03b47394d3b8c7e1bea68dc2c503c5342e27a8d0789961312681c4f51a0315d45ac4cff81d239b267bcf9d19b303a477b4b99883e2e62667c33105060e2a631c01303ad2fee5fd8bf90715317e6318c5f0715332e26686e49987108c20f8e1e851f0a3c3624cbfa11617f4444887d1151311e3128c469967048429b851a99573a741ec8d58994703b474f4c998576078a639c0e91d4531be22f840698cf13e41dd4c5b81d23c6a627c49f0799311e10381ee987f03b46f34c3b82d201da61bd0a9212930d62538812984f03b47d34c2187a613d41e74c1f85ae0482609c4070cea1ad2606c6230799300e01580251d292fd62a28b5917e313d454d4be989964252554c3f715512e3e20f8b8e8ab7144c40a83cf093a156a5f0c4cb098d2f760748f5e8ab70f3c5ac83ef0ab52f663b9876d06ae203a5e8c7750ed60cbc3cb4bcd81d23f725e1c2ef0e812eee28984c49153117c45483b8975b03a47754bab883e2e8e84585fd1112463c5ccc4090a8a2e625cfc4e722952e6e27a83ba9733131c5cbc4cb0731236e22a88da9727144c5ac4b918c220fa41d54b8f944a17f422a918f11b52e362ba84c69703115440a4b7f89c6131a456c3d311592df636884c696eb0be43a04567919622fa2adc55b0ace17ea5b7c4e509892d86205854509912d6636884c8896b422c2fe8889231e12d206cc0d901112cee3128b3a969b17f422f89c49677082c16481f0965b11744e74b2b894a1b12593c49f0d892c7620c8a70920f422c4448906961303b473e4af790fa0eea57ac20903dd2bb63a0836895cf1b24572c60f0c152b8e3a0864295ab095c0fa8ad3804e07ba568c0eb159b03b47844acb80562982562c395157f01d455ec7eb10e51dc631183e907991dbe3b886090edd2aee2508478955f07ec0e14aab90a62a6a554c00b229529863118a60953711741de4a998a8a102a53fc3d30996452a42bc193104b209442b4a71802a0eaa530c3e9079d294642983ba9493132c1d74a25883e273a50ed19900a127c6322864105f227b629a874093d703b47ce49d7854a071a4dbc6110c1526d609a89b3800e01824d8c1fb20f912d61cc84b50811261e0fa81f0930b03b47ee497d88be42cc203496b833216e248cc30d123124ce22a89ce9157187c455492b8846273a48fc4a701c92466189838a9227150c085490f8566076a3acc7590c15241e25b840a91f3108c478c0c100e923be1ec83ba91d703b47ae48ad915a0f32474c0ed1ebd237e0fa81ee91b70f34467c3d30729231e19c87969183107c45ed0bf080d22ee436885d0cf9040e3648102916f03b47d248b581d63bd2459c7770d7219e2458c61f075d22be30f8017075d22b622a84069157005c0ed48a9880e0f4c20c83aa914f1b2488c48a182f20592449c423080d2246007800290ef0a7c0e3486788be0ef20d7c179001a04320d6c1ad227502be06680ae822306bc0884787835a1e1a42cc7b722a104ce29481328fef1edc3fb47358f721cd20bac1ad02e905ce0d681728f471ed43d140d583620352068c1b101a11afe3dd86be825f06bc097412d835e04b23c1c7b70f051e163db8784900b219c402481b90ce206a412c8bb1049213e42c884e8fd7) (ReplayFast.packedGroup 6 0x1f0c3e087bf07060df45ff808115021a942a48b95079a0f4c308860f1a2a2a545bb86db05722b3a54ac0c519b6011c03d8a9497ff18445ff4a3b8d4a28ea5ffc0c50c26320c66d8047078e01ec3e187c10c1e34541b483d3233619dc5aec8c9117e20cc85481c70dba0e5a1e3c3c70091033e0678494953f43c40f743c78c22183c1e3470b805607c21b3c3670e150f1e0238ce50f861f04697836907a6011c0628d0f00f6180c45f90a9072e0e5426584cd084234845fe84c5001a0f1a4c8d0bb080524563e187c116921b5c59c480782f202423fcc41f0e670e548c786530bf9159e1c38383003e4462245c5670cf903163fc915113220314245877916b9122e062848b045e26443a191510c9e1fe43018601019a1f043de80811a521c8c15d860f1a4a201c33a86110c26338c11582fd0e65201e4c88807091608bc8a8864f0c0219e420c89150456105417e85450ea903164c8848b045e4544300860f0c2603143bc8c8f046a2ffc02482290a92474a062c99101021e6c2f6860f0be61fe430884f30916454432787c30f7e2a7c69a8cef099a2ddc45f867501892a7e6358048950302043e187bf15022a7a5aec60f1a492a960bc810c900f21748a8864f2115122e3018807132245443fc86010916106420a8743091643b4694879b019a1f0c3df85f30bda15143078d350ef2184467784f3099a2ddc35086a700922d742a48aa4a1db010c33880808917193c3e187c115ba1e6c04087790c22183c3098ceb191e22fc86c90a90386122c1ca4add8c9e22fc465867d0c1e1de469a4807900e012243bc22f10ed26463fc90ed0ff22b744c85151808e1fe48c5514da102295256ec6030c021efc3de8adca29307ec3eb51478fe602928a0c5730829284e3a28a128ff303343fc8815009143e621d84128ff31fe42898048a19b13a426247f98c06132487c8003081a15cc2628601008e17941c3837d15f6004c00690cd0ff143e62fb802921f144ee22f9102a27300ac1e751378026095289ac243001e075a897c0cd224f1b448a15123819a450c368918aa23f0024001511b812a11fa878c5f70bca09a423f4d1d9a3a107c67950e79022438e25881928b1316242ee4d2d80520f32385c79b0e15335e42d88be99a7003489b4cbb858a24fa411c0451045324e00b8002808f1c6c02387c30f7e17dc2f6865f0c1a1a5c34a8c7b8496112a635c603100d314e0e18bb1a21607823fec6150c151eb618a8b7880a7007c049404780921ff43d680530cba011c679865518fe1f0c3df88c910662ec43018697045e324a5d8c60d0cba2ec2583c6d1160d29f64eb8cba808f1eb4029865d008e15dc2b88c5301d6338a399c8c50bfa212c8c78399099a322c53e8cc680a7183402940af8caa17f2029c7fd015e1ccc3e187bf0cba1a5c11786950832014c2a480cd18d631ec1ca839907a613341e68d2d081a011a63dcc7b0cba1efc3e18697045e21cc4198c93838607d48714c7b815e19743df87c30d2a106434b822f0e660df41c38c6b07060dd46458c93008e15dc8734c6b8caa17f445f918f21b20e642668c8b13ae331a399c7c30f7e197434b822f0d2a106405780530a9203343fe860b0da2144c1e783d30e66325466b82a5184346b41ca4a7987a2130489544d791023242057c0af09ae014c53c80490caa115412b908b14c612543e2c7c51a69302e43e83b894f3014c53c8549009129e605784d70caa1eb467580cd14f243aa5f2c22f038529e620c8049079a0f4c8cd47c582261f1226bc0490cba1efc3e186150d2a1104029854900b21e6c26b404d8bee17b42f28387082e15f484d8199009a02da2a4c38706ea0094015826e89af2f943638cd30d96135a057c65d0f861efc53c86150a921a5422080af17ca1b2c4c84be58cba18545d8c0cd0c1502be3df87bd0d9202bc3b64a799a6e19740238a79081a2ec253cc0530f861efc3de842f0d2a087c301876c808f014c3e187bf0f7a1dac023860314f12ec689585770ae231ac0758d24974b17cc2f684bb09e52dce12e81e096bb22748c784cd163630841cb4b1b899a12e2587c01f037d014e029865f019a44f2581c65f049608a257cc65715d710844e74ab18c32182a556c47f1029013602680e6954f0f1441b4aa382be01e405a4a9589962a1e8cc8396950b0d9c3884a818d4a2ab2405c77d07910d9e47d88c480a7012413980cd00920d9c01581ef03ea42d415d880b00a61f0c3df86030c121a5c117824518fe08b40e182fd105e32ec4258a7d854a0a721b3c36700a61f0c3df86030c121a5c34a80490bee17cc2f685e506fa0dd438d8c9f049609742258c1516ba11cc012822d16e60c5a405c80b00a6012413986cb1501202e30187bf0f86182434a805319d610e468a83670d5210643e3c657139d0d9e38d804900a60d9c40587c719dd202e0898a808f8f1e6c67986d115010e7e0768cba86cf03340248367005607bc02987c30f7e180c30486970f821ef40408ab1073e33ac1258058873f1b5436c87b114f90d9e02980490f821ef42f985ed06ce0204558839f02261b1c38d87c6873f014c024839f04e633ba1cfc36700a60124139839e8f8f33ac2798b1a873f327c1c1837505ae1f1c65d436780a61f0c3e087bf0be617b41c18375073e1b2436886cd05ae1c6c64f8cbb19de13cc67582c506ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc3d9838706ea151c2a9874516962d3c35386bb0d4a2a4c59b826f01660efc04a8a1b167e06ac0ca85210b1101462fb85ed008e0124139844908c21e6c02187c3019a1f0432083d30e860f842f286330316324463f8113083e01442bc8c8b231e15343508b4288c343b401f439f8f861efc36d8a6514ea19c4539418b8df218cc2fb85ed008e0124139844907c21184062841f1682044c1cf8548818b1f0c01f80c503162d0c10f86a7151d118638180430f8603343e0864107a6190c0fa804904e61d0c1f085ed0bca15e423081130846135c67747038df217dc2f68047009209cc224823508c21b6a37cc5f70bda011c02482730892010c3e180cd0f8219041e983e10f7e153438181130a92338c02886f9007d1c0e2fb85ed008e0124139844900861f0c06687c10c820f4c3df8b4119de00fc1ca86f98e8a463c3508b4a88c317b4024874308c217942bc811310191b6e11787c30f7e421c06246bd8e8a2b7a33ac043235117ce00b81d68b1f00342b3c461000515260238d21083e338a230c02900910f86024827319b60f843198c8300861f0c06687c10c820f4c32181f5008e343c32787bf119217f4419918f038607141ca8397053e19d433b84cb04ea2e5436d8d1487c30f840238d0f0c9e095c6538043019a1f0c3e0907d03ea190a1f0c049194e011c6878043019a1f0c3e0864f0c8607d446487cd19320f843e087c3019a010c32181f50c820f4c1f88bc5004a1f8401d8039025602fc05c83bf024d11663318b5a87c3012406685f70bca2ab45ab43c78a320b5a1cecb19028a27a2154c00d011903e607c8126831b011c68e8d3283171efc01f8b450e8e220a062c7c30f7e207a03fc653139d01ee1c3838306fa0dd403f842322ce107c03f4043808618dc03d407f808e33942108bfc80f7010c0fa80c5008e01ec687864f00fe08bc0e68b87190501fe06280470bee17b422c80c5008e01ec687864f008607d403f8bf70c26320c040c235170d01fe0248043018a180406685f70bca0e1c1c182290a920f3423f90f1015601fc046800f043901fe002818c80f70e743098611018a01ec02181f50c0203342fb85e5070e0e0c0248567079a11fc04a83c70452095c13480ab043a00b403f907d193d01fe300822904ae183c03f907d195d01fe2fb80c50bda011c3088449083e1804114825700920ec430987bf00fe1aec040818b20fa31da0c5c2a914d62c8c4ba82350a56062c37c83e0878f031430980430092159c06683cd073a01ec1c38383045e06fc10e84550c2601242b380c50c22183c0fa90f1078e289467543c78c2618441c3838306fa0dd41e38b8718f90f1e2fb80c50bda011c3088449083e00fc03f86a7078d01fe2fb80c50bda011c30884490f861efc03f8b4b21ba24521e3c41f0f821efc5498a91117e1b5c61b439d8c26031403d804303ea011c646839d045e2e1a1cec0430c26011c2fb80c500f607d430080cd0bca01242b383cd08fe08a412b826920fa32b2172d0d903890aa636c86d7156908ce41481c481031f043df8b4f0ce629a203fc7c30f821efc5a58b490db22b0203dc04700f5010e3e187c106d20f1c230807f0cea184c021841f0c22183c63f8ceb083e011c062807b119220cc53e404387a60f1c230807f0cea010c15480490c26011c062807b0c061f043df8c830c22183c66d8d15152a17f4464918f10660e5c0e384cd0db634345b683bf098901fe021808108c21a9c1e386bd0552012430980c50c0603343e087bf0f7a1ecc2fb85e500fe0e7459b8a93148e2d3c23f83bf01660b943908b3f14361c0c29085b303560d2464887351202243449483890f4608cc56e439d818a011c2fb85ed073a1122230c0430552012430180cd0f861f043df87bd16d2118439083bf06d111863df87c300860aa45b48049078e1f0c3df8461169618443df87c10f862e5404080c516820da438183bf1709118606280470bee17b422cc6110891010e1548049078e184c0628603008e03343e187c10bee17b4308844917fe183c1b483f108b2010c2c784611692291459983bf07862cf43818c9117aa07ec54f8cb088c3011c062807b16821e6c2308d1c8b1f03343e187c10f7a17cc2f6872102260efc2798b6716662d5420f86d719d511661e985f7018a17b402384490c06180406687c10f7e1ef42f98671007e1a9c22c872102260efc2798a8d10322cd4597821f0dae1db42c78d3688b319cc33885f7018a17b40238449007e01ec3e284591a6e33cc5ae8c9488b3180c30087bf0f7a11623e2c047018a01ec3cd8745168226422c7c79b0f8911863de87bf0c0618045bd44598ed615144c842a98c2217dc06285ed008e11245678049078e184c3e187c10c1e0da41f883d3149a28ec062804708c6116423086a908aa01ec1c3838306fa0dd41548a1d18f90aa62fb80c50bda011c224807b0f86163c1548a451496107c540458f943a180c30080cd0f7e1ef42fb85f30bda17946758c150ef2009467983d1174a1daa154c7c30bee17cc2f685e50b1e2ce4154841f16ed163e3e187c10f66163c540841f169224541728527174e27725ded155107d2a0667589150dba19dc8d84a4d88c61aa422a87c30f7e17dc2f985ed0bca020454086a5149a2d2c20f8c7f16ef30545de81fb04d2327a567c6a908aa012430980c5019a) (q (ReplayFast.packedGroup 6 0x273404b8bda885f1104217876308292f5617681f0978b0bc417481f0974f0fc400f83cc9027016c03084ab10252b162108ac4974b018402d85330956072a5cac657213d2e1e249858d107d2e1600d812896f70d3c0d3850f0b8613225bbc5390a620f3a5b6c62b005616042bf85bf0a160f425b4c5df0bd611fa128c59f0af90936128824d01991bc619a86f096cf11cc2094b5d8c4a19125adc62922892d5e01382cf03e52d562508b4f8b7e12025a5c62503e12d26007844104a602325a1c1f106a60ba401f4b418c3e076259fc243045529165228b3d88c6119c7f54b398b3a1e3a59bc4a101cd073e00081cf03dd286e10182f305da074c0ea800114351756130821f0ba92a3e115822d048208ec13380cc948b3a7c22e8ea08bab081c3098229045629142ea826705d22a3a591c24316452cd612286190d312cce3098b2f8c42062a591c2290456156c5364ac18b4e2b0258cc243048a114a3b3c5c10ece1e52583c66515bb0d6c1a8822c8f7f19941a987be959f0d6c4ee4a758ede1dd4364879694d3005c30f866514d2076c0eb822b065229d2560c06f0f1e2ab6197822a954f1994458c413002e187c4588415218e14e42df8599093a072a54fc665082644ac1e683d106fb16f41be4a9588420e52549c2450c321a72548c5c9182d29b60078243226a293453681da951f0ca40664a8d8ef21b92540caa70f0529f612b822894e70004115822903ae076c534832914e529b61948a6c94f30c540b24a758cca1f141148a73869a29b614280cc94d3076c17881d68fdb1f8c3f642138012084c0ec4a4d8486003c89a82f103b51b6e01586da93ef27dc01c4a4b8b42072a523c519024d2916103862503ae00040f84a3b80560f4250dc5ff03e1114624d847e889b11442f5844c93f3172c3d449f78fc221ca0bfc24702fe023a1c9c439072527a61ec839493bb172c3d549d585ee04824e5c62b216926ee2df85c5099126462b88b58923308b41958228922b0834882437d8a660df2486c4630815240632f860a91eb092444fc30b04550aa612582a8910710dc1f381ca903f199440cc62b005608b40f7880d84520d2c17587c28fff08b43e182288f8b199411547c385160cac06647c1840e189432347bf869608b23cfc0230f3d1ef60dc81b7003a0024102805a8f6706e40d9879f84d202d20a9c62702a51da620c83988e670f4c031471b802a041a384c1b5036e041a381c6970d320cd437cc5a70e511b6e31583cc8d7714c4354c5c503951a9e2b884148d4b039c14382288d3f1c645e146758a2a1b3c2624637908a08e2319c43921d501be19c86930f1d01b6036806b00de2532036c9cb00da24d22fdc637234917de0c185ed801a04120a9c02902a5179634f812e8bab184c0ea458f888e227a2adc229069a08aa2a4c59b0b42131a1c8c09101160a34072438b8cb644f201fc03f199d0e1e01f855a870700fc48c437d807e1ffa1bac03f0ba90c6e01f915a839700fc2fd40cd807e0e2a02cc23f0451010e01f822903de07cc11f82eb071500fe01f80430cc22c1c1c3838306fa0dd402c80cd21de317a066c0ed00b2438203ec7090d6d0166021803f0f7e1ef42bb83150edd014600e90f6809b106422a84128093335c370404785fa08b2021c03f0092152430480cd0bda17940218473004a44ac20983cd14f215f484d8199009a01f405b40438a9218241c38375008601241378229008e0df401490f723a60952021c0490056000c2a4860900860df4024802b019a08a40f78047070e072c2c74043809200ac001800d009200ac00180150a920144024803f0c12010c02380cd0f861f043de85f70bda114c20980590e4a079c3214059808603343e187c1077e1902028c049005600fc2a480030c12011c1be83750c6608ac18b80510da615cc28991410986474c18d4051809200ac001800d00b219d4694839100a118ce0018047070e0df4009858f801a09522c4c39d1461159e0a389d48a9300fc02180cd09af19943054461a31e23ca1f0c29f0dc90f0e37291ab11e90e7e536839684e711541dc418d88e6105a028c049007e199402884190826011c6998043019a1f0c3e0864104e60f0c679842723a63012028c0471a6601243278043019a1f0c3e0864104e60f4c8cd8cf2807f01241cf803f00a209cc0c6405189ae1c6c01f839f07a633cc028873307c10e7e2b3854908c20e7a2a4c0470bee17b4227801108910e7e2b3800d0ace011c1c3837d226e0e7c331822b198e0c5462b439f80a2010c06691430cc608ac18a8769073e315c87445218b760d248b744d7808603343e187c10c811186021912e83171b348a1414d93b228640a28afe822726ec4fc814d13ed01ee331831504550146021803f008e448c699403f80920f8402385f70bda1964139844900a201ec01f879b1a62044c69080c58a9a434203dc3e1009209cc2c7807a80a317dc2f68047009209cc22480430f8603343e0864107e20e1c1c186430e860f842f284610f36014410e80c5168201ec08985790a921534121839e818b01442fb85ed008e0124139844908c21e6c02187c3019a1f0432083d30c8607d41f086590e8617940c580c50af2044c6778cb1072a21ac4369083111207843548402831701442fb85ed008e0124139844908c21e7c3ce80430f8603343e0864107c2) (ReplayFast.packedGroup 6 0xdcc0b589c30e9631c40d6c76f031f32bc3d5416b86f617bc3c78797194e05263318a748267026c60340558266055402a413380aa06cc0da8133029626f2099c15100ab05242fc8385026606dc0a489a700aa2c5c29782e703fe06d44e981b912ca06cc50681a906f617bc1408499031e0e743c787970d9209f40d6831f064605ac55c8a5f0e621bbc016802f14821f54312914284fb06cc50681b50692329c06441ad850206b20c7c2810a5e0b9c193827d031e06b213ec5970932044202ac1ff029206dc4d381b513a606e44b281b3141a159c2fa838103520dec2f78bc300aa0b8c16c82df14822b6455c863b0e2e2c5406484990b7609f43cb87410c7e0e743808afd0b2e14b4290427d836e269c0da89d3036628340d486d50dda1bac585839d0b2214a454041ff829217e41c287bb02671b1458a405582920d145e1827d036e269c0da89d3037225940d98a0d0ace06a41bd85ef070a0dac8b084650cd2015401883c508fa2bf46678a41005e04cc58587830f2e0e7431c85970fee07fc58a81bb093219cc06a8a5f00ce0952667c149068a2f0c13e8cce868b06cc50681b506920d14064871715b12f0e0da814913a606cc506837b0bde0c7c1938ab917860e72667c1b7134e06e44b281a906d600c431f8afc8063015429680308f071b54374839d0b2e1e0a13ec1b912ca09f41408a410c762c52496c1b305c618fc4fa48658bea0e040d9892d124e1e8c38087410daa1ba443247158bce0dcc38a87aa998f06cc0da833d0682281c38b80c88b270b8c2c94bc38dd61e5a3d0c1b3036a051438b80c90372250c24c83190bea06a43fd8bc3132a28c43b786d51a721e0c49287a111711c5e2f383730e2e1eaa658c5e706e61eac3d48caf8d9a32b6331877290cb1e0c5184031806204c20a4c14910c9164e017827d0b25329e2f383730eb605c43d54865836606d40a7c14f138113fe41f886509fd28be2f383730f51159e3a185e706e61ea42b349e793ce05145174995828a165c518498f836606d40db8995028a263a2b3c1b3036a03242f7837b0e861e3c64f8567036628340da814313a5327e0d981b50e9e1d1c2c44567836606d43a28567142132660dc81b506f60e1412a80110115325662c8bdf08463192648c02703e1223632b83050aa628843cd888c991f2ddc0e54c8d86b609bc645c6290f55320e141825498ff09a40f7415982b231f62cf818698ef19942094c6b851a039a62bc53d09e530de21c8414982b0f3c24e83d08cdb19b43724c058d8e1ff25ffc6cd0cb61dd25fec4150936105a5fcc43322812fce32d86c90f121dca5f7c59b089d2f9e30f84e709212f8e2e7879497632a742b98ba98c12132258fc26b04c60332583c2fd0455280e32f861914e527ee3308bd087cf0f9c1d646bb89361b442a486d116b21aec26349f7872a100620083b893e713648a549cd8c9e22fa4e3c4dd0a0a130a3f6c0c101461fb403849bf8c6616fc20a49b78c4226da407c6c90cc61e243b9876d06b6203a4d5c66506da0c445838a74904b009405b4195867e0c1c41281949353188c1f486110c89268e11a81c2933b442c0f2499b84ae12521e3c38103660dcc0db802902420f1c09149998caa41f24c9c121024a00a428d498b804202da4b6c1b3036e009c16a8120929b253467d4961837206cc0128473016d25666118573180d25362b98c54929307ec5d88aae910307ec440493598aa0f645d7409787b2025a3e7c1b3036e1f3a497c1b9036e001402d85fb00b9211e39c86f68ecf1de424545e5a1ce05ca16ec1b3036a000c0b0801b175d025e0068096835b04bc24b8464818708bc0e34097837206cc061893d12922c7c501809705ba27cc0f389fb000202d45ed809b002a2fbc3b3908f06e60e141c0837b000206cc0db85e4818724bc000838103660dec1c28373036e001c5d489bf139a030c0d685e582462fac27a83b717e6144c0768bfa8187001c5d489bf163e004c04b80010372258449a895921ba25b42c8852917d60dcc1c2838106f62f8c14e8849108e1f7486c8039038e0b8c19185e5018524d60038ba9129200545f78013000206d40db829f0212132c49a89f7072d24d61b9838507020dec5f181b903ea18940f781bd043e2532497c097002a2fbc0dc81b5036e21d443d90a9109624bc16e8935163e27341cb84cb02120a7c14e8bea925f423c00a8bef0ecf0e041bd838506e6004c4e38be285bb06e40db81f5005e018c5d44097836e252458f899d05aa025a0d6c001037206cc22a8099016e2f6a04bc1b7036a262c0d98993139a268c0dc892f12922c7c4ce80971336079c4cc827d17d626a45ce800106e6048c27a80ed0ece2fe44d5851306922fcc1dd887b10960a74074831f05ba06b24e6c1b3036a0bf40a2815f17bd271e0da81b7105621ac5fe4949802a2fbc0008381037206cc1bd838506e606dc5f389c700c62ea40098be303f625244f9809717fe27340ef4bff836a06dc41d8835231e43645fec397038a2fde265829f0211025e00081b90366025a4d4c1b70366264c0da81611352051c5ef4b1f800206cc0db89cd8576048204bc257012e02d45ed49c787020e140098b1e937f00b41c081b9036a0e140db8935131600bc4e389bf139a079c009821c939b06dc0d98001024126fe0da81b3137e06e449a8001016a))) (q (ReplayFast.packedGroup 6 0x13cc62582b9099a0a94564431f836606d40b185e706e61ea4193834508aa31c432a831f04ae102c44390bd11b21adc35086b4868b06cc0da816300aa2de45ef8c71037244ac62c8345078b118c22e8c07104a31521a2c055037206d44bc8b65160a277c3a3806900d62d8c537869316610c9e1b981b3036a058c18f825718e20e040dc837b070a0c9c603834518b2153462f898b0bce17e423c80b10f9d0d160d981b502c6015432f822b048a30f41b08c4318e21954895847308aa31540dc81b7121241f484781f503f60ee43998bae864f06cc0da816318e2179c1b987a9063e01545bc8bdf0cbe0e040dc837b0bde0e1404a826f0c523014625872918d204cc0608baf0f7a30f415c82a5064e31643e28415186e08bc20c869118a2071c30588310d9e463c86f8c5e864f02542f385f907fa118c23f8ac70e9e2ada18fc0550603197c11642dd8d9e1454264427d8d9e144426442378f361c420cac65d088210520b5c4e502931b2c263413382661d2c3a289688267259c3a789888133085c0eb405581320c7c0d981b502c601540b5827d03720dec2f7822f011e2f7c099806913b227440a487430e961e3c4ed4149836606d40b18055045e31c4331822a826706cc0da816300aa319418f81b9045e023c5ef823702d609f40a485e70bf2258c4b985af05ba065488d813285bb06e41bd85ef0e861d2c3c78974826705240d981b502c601540b5827d063e06e44b985af12c63194117808f17be08d461e82370602179c1bd85ef070a31c40ca866314ea32b404a8869068a1e5a04cc301036606d40b1805518ca05ac62c865304fa05240dc8327187a1f2c5ef82dd078a31c465687770cfa233446990830fd242f4203807508aa06cc04c8133180e2e0c0f08c42878b06cc0da816300aa0c7c0b5827d0bce0dec2f783730e861e3c1e287a907c22d143a78b52878b1d0c2f3837316021ea41f04345991a229a16ec055036606d40b1816b03720c7c13e814900260d1416e893712c625cc2c58319067e16bc2f24345863e06cc0da816300aa05ac13e8149036e26944d6898d067e162c1a2831902e60c1c42a8810868b0dec2f781b70e861d2c3c789ae85bb00bc16e4327863e0c040d981b502c60154632816b18b2194c13e8149174206e40d4837b0bde06dc0dd83270f2e31a46568c710ef219f458089db12ea26bc53588d311aa0cfc18c8c99231e20cc6288395038614b42c9432783760c7c18081b3036a058c02a816b04fa0c9c6568c71068a314464c8a6514d61d2c52e434580aa06cc0da816306020c9c6568c71063e31940b58c590ca609f41a283c50cfa0f862ed87450e8e2bfa1e2c301064e32b4517439d8c1e1ce4320434591a623548c78833212a071c265829f0c1e1bf2193c1bb063e06cc0da816300aa31940b58c590ca609f41bd85ef036e1ddc3c7867d11a623548c78833064e314484a8bf7038d0c9e3318c9904550c7e18081b3036a058c02a837b0bde0c7c1938c710cc629d46538cac864f17bc0b585f908920c7c0da844f002206e4044822f0366058c02a8c650f9630f41808c590ca60dec3a1878f2362186c14f84f10df90c7e0da85f90bde05ac2278449002206e4044822f0366058c02a8c6506023164329827d06f606dc3cb8c69195a31c43bc867d11a2217c38484cb07c20412180c1b3036a058c02a838106f60e141b9830103ff1b440ff4301836606d40b180550c1231c41808c69036606d40b1805518ca05ac13e8b89031d0c061b98055036606d40b1837b07020e1436581fe82d706cc0da816300aa0e041bd85ef070a0dcc8958665045a1f1422a841504ae08bc20c816b0f2e31a4180831f0d9e07fa18fc1b3036a058c02a8c650c9e179c1bd85ef06e631b43d580cf14ea31c2180c1b3036a058c02a8c650ee6063c638416b98ca193c332822d04ae11542f385f902d6310c13484810c562b9436486c718e2033c636416b8bf20e1420c8665045a095c22a87c50bde0dcc0ee826f12c202c462a816b0602324c58c4301845e06e40da837b070a30f412a872f125e31445d782e3926a22020c7c6510ecd05ae1c0837b070a0dcc36386cb18da317c62584f9197505262f7837b031e1e5c0a48ca702d509f662c8c65037206d420c8c95083e023c3e58c9918a1063e0a4816b0bce0dcc0c741ff98be03b46254149829205ae02a81b3036a058c2f3837318e205ac0d6c7a902eb05d43a58747146505d65098a0c82d706cc0da816300aa319463886510bde0dec3c781ad02d62e845188a110b161d3c18c8a3d03fe05d41808c4a82eb06cc0dc8947050206a41b587d102ea01a4035848a83ff06dc0d9899705b20b9c5048717147104ce12b81b90366115409941ad80aa06cc0da816306f617e42f78385035a1e3c63886c5141e28b43a58a34835b05240d6816b00aa06cc0da81630bce0dcc3d586cd03fe1ddc65641ff98ca193c0d981b90bf20e1436289450f3206d435888d7119619e433d841900d608bc0478bde82930dec2f78148835b05ac02a81b3036a058c1bd85ef035a05242fc83850d8a11540dc81b3128a28d43ad81ff13fe04ce05d813283ff06cc0dc8945145a1e64632825708aa06e40da864f0d66235c46586790cf6106403583ff045e103c0478dfc835b179c1b98777035905ae0d981b5138226f40b180550bce) (q (ReplayFast.packedGroup 6 0x3a473346a5862a1dd2350c2a5038919a6334867e8cdb0a941e1c69f078619ae1cc887310de20cc42f866d038d0f0e337866b07851a7e46288c9146e217c41986e50cee071a34dc2a51d411a3615d829c8d0f3a0c33f8e868d0b19bc33581c71996217c417467f8ca6107c51b467b8cf619643288ec68cf73b343298eda8cf303a473746739daa19447674669899619d231dc6490c7308ac31bc55b062d179607685db81d639aa2ebc0ed1d4d17561ec81fb073d174e0768e8c8297091c0a545d1887e072a2d9c57d005d165e1be84168b2b15c41b58195087e27ea021c65f0085164e3298c1286cf19541b3458f80022a8a2c4c65314490e1e31183868b0706c45c3442f8cb610ba2c0c2230ba9159e1a68a6c87cb0f94441452f9032272a296c665219d04463dc81108a531b2c5b74521887226fa24ccc6b0d49124e40f89ca88fb1edc3c344658cbe11921cec621073910b60118c7e8803197461b42ad8c360ab21f1c3f513e50f861228a02878319745fc43bf801a201a1c4c66311e90dae33086a686c7184c3e043418cca1052067c027019d01ae30c806a867b00a43e743038c5628ea173c623174d09e61ae8be284a718ac89c42398a6a1a7a0d6c6170b1d01be2d3806e8353199411641778c3e431a0bac027167505b62a2815589ea13220a7c3390b461e3a0a6c62b0c15052e331889e8263119c12e893e8227160c2ef858081a3298c41c40cf8c520b540f940c98b3a1ca2047c32f0ebe1ca2035c00f04a6075a02ac5c10f5101163cb838b0e5100c62f383730c421eaa017c0cf005e055401780cf0296033c01781b3036a05444de402f836a00bc4e980cf0366053a017c0cf00aa199c0d98589131e0514068806b008a0d8c1818cc7080214bc047847d132a1fdc49084970262033c2c48145036606e44a1898f01a201ac022836300aa199c181808f132a11f43fb89250062285c491869b005e27d431e881d0acd023e0678589028a03440358045036606d41a080c9067a281c0dc894306320154333808f0ace0534089868f0bce0dcc3d487ab0e3a062a0a6c49900d208e442288e50d7d023e2f383730d0a1ea459787aa80d706e40d980cf0b1205144a18055036a1eec3db856714621a1c3448a19011e01ac5ce40d1837206cc0678589028a250c02a85e7036a0dcc13c82810226159c33f868901a21ea43d586cd0ee503460dc81b3019e16240a289430502159c02a81b504f2044c3458a190d12265423e83190cce05d43fb89250fa205da022c1b3019e16240a28319131e06a40da837b0bde01142e985d70a4614a4297852d1456289c2008a170e2a24b4064838910ca1d0c64f86e90e5101160d980cf0b1205144c780550cce06d402282d905ce0b7c503840114021c5c06480d108fa26543b78c9f0fee249448d8929029a16cc51587190a421e842b3414d837206cc0678589028a250c0d488b909321e8c2b387010a41034602a85f506f617bc3fd86eb17fe1ca2022c1b90366033c2c4814512860c644c780550cce06a40da880322c20dac43880310926011406883c9132a16540a6868707c6159a068c0cf0b1205140d98a170ba202540d980cf0b1205140dc894300aa199c2f381b50bf20dcc2348a1f08fe12041fe865d077e0f0451585b301921ea43d586cd0ee60f8450c806b085901160d48589063245842498389124e200c02281b90366033c0a2894300aa199c2f381b506e605b406885d100d201ac089814d0d2611f43c287430359124e0dc81b3019e16240a289430632015433381b5092612640a685670d16044c034863682db200c1e4804502da03422c4c0cf0366050c50643e3850212641f14567836606d44f28145145914860d981b5019e179c1b987950192263c0dc81b70c7618e403185670a4200bc01a896e8acf06cc0da89c9028a27d2290cbd70f362f4a200c0cf08022c5a23ec0cf036606d42c44465848a089a200c1b3036a279a067c055036606d40b180cf16f22f7a1ffc1b5036e132c0844327917e216c372431f836606dc000812283ff009c09140cf836606d40b180cf07020dec1c2837303fe033c02a865b0eea179c1b987ab019e015432d81b3036a058c1ff8c59063e2fcc63486290c16195c30b8c5108420c9c51b43ff80aa033c32d8415063e06cc0da8163019e0e041bd838506e607fc02a865b0ee61dd42f3837319160f8632d868d0eb10f16314860a867f1dcc3b786cd13b90c7e02a80cf0cb60c7c3e284150d2632c43b7432787020dec1c28373099613345be8c5e863f06cc0da816318b20154067865b063e10846288c43045608bc00a84190e6e2ebc30b83ab07a60fa462a8327187a2abc41590d9211e100445f4327848a075c31e8698863f06cc0da816318b2195c4e781b9036611541e24307867e215c18340cf836606d40b1831f019e310a18fc0550cbe0c7c12b822c863f015432f8361036606d40b18c07064e06cc0da8163063e31b41a28c70864f1154231912b18b1033e0d981b502c606e41938c07019e11544c540cf836606d40b180550cbe31c418f8c6d0caa08b412b80ce868b19540674327812a07741b980550cbe0e14137822c863f01540d981b502c6197c193822b048a0c7c62c8415186e1a4431081b3036a058c6288c3d00aa197c2fa838106f617bc1c28373180a182c63486cf18be) (ReplayFast.packedGroup 6 0x132c0fc8b8d068e1d643298718868f1ed40fc829f117e43640e3822f0c0208a42ad814b05720dfc13741f989a2133c30184cb098e151426284f5053e180433d88bf118a23242fe90d9122e1f3443e81c7038a0eec11781f703f20f541a348d5811221a62538448868f0ef433d822b04520bf412b81e5068e2a6c76647d18ef21d523dac6030996131c2a2860d124d1df62db86030996131c2a28e930e97195c34fc45d21891a1630184c70ce71514559466b838e19f442e882c8b6f180c26584c509ea131c2a285710cd6183430184cb098e15c445c829f0c06131c2b98571117e43640e3822f0c021f142ad8329062d0d1e3ab87550ef21ed42db83470efa30a41e4466b9d123a0474588d50ca21de446285fd122e21f43aa83bb05fa0e3c0c7822f0f890ffe046866b0c1a00341ff84cb0d0a3a544a3869f0ce6052c15c82f301d2041c0bc8e728d3f1f443a5468581da251a335c60d011a0a7c434866b1d9e0f0c768466b853e03b47538ea50d3e1a143354965830a02424b1c00d0306091c04449479d461334753494590a623ba4a1c5f1126f11241c8492f8122129c044492d869603322e8c4350ba1142e238850b0685140630185ff0a01237e419825711be0712494c763125114062808b77098924a61978728924f3a1c5598e82924b194c1ec8a1c9247193c20f8b2c9243154c86846a9882e2ff4354491b81d2235a483c027059227540f848f5803a07c2472c603098d235e738845d1cdd22e632786551db5215e22e888c908b193c2fe481f801a138c0c2810c903b06dc40e475b8eb63b7240ec1b502091fee14380e48dcf167437347cf8a2a1c9a3dec6570bf9023604687a1804e474a39ac54f08111a1e4c381c48b2b219427940c7841a0182046c08d018e1a1c2ca84cb0e6a195c0d787188e6b132c42285fd10fa180c26284f510122a6c1dd83d9026a3572343c0c709960ffc3d084cb099a3a543e78af11d750ffe74484cd1d09031e06383ff0b2b132c3018bba87ff16541ff864f0caa183476d43ff8996180c26284f509960ffc2fe887d0c06180426385590aca15cc28281cb086a104c22a8687077a39ba343c0e909ea11541de8e9e818f031c34387bd15e21cd23e8c8c9106618040fd8aaf0e6241f23dec64f103a13343e84735899617f43ef87350f411e760fd803a8e6b132c26687bd1d751a1e1ff84cb0c06180474c8857099a3a5400684c51012043426384f50a6e06142b281cb086a104c22a846b21263a42063c4cb0c063a242668e85018e341a046c08d0d0e195c32786551d8e3b34125807b0e3339c4376c0e91d411a1e376881f084910be28986be884b023445c86ed011a1a1c306842f084a1c6234dc45d0a572a6c27a8b60885f3ae433f8ebc884b17f443e86030d363b1c22e836b95360c1627a89ef099102363768305011a193c32a860d0c0230ac35d8eda811b023430085ff0bfa28dc8c78419072e105420983d30ab21594235836b1862072c28086be86d70234845911d0c1a180451b8419082611ac20a85650ab215141b585ff084a30ac44f81ca884b28dc2fe918f072e123c462885f0c061a7c21282a5054e10bc3bc87510dbe1ed43cd879d0a561cd46078bbc885f30e4217408d811a1654327865511063b6a2cac6030c0216542b8841717fa172c240408d8c0618042fe8a37119221f48c7841910660e5c20a841307a6159422a848109420aa43fd8ebf07b20ef40468d628ff7180451b8419082611542fe918f072e0f4c464883310fa180c3fd8ebd07b20ef46b0808d89ea0014046808b045e070c0fa84c501ea018a3fdc601146e106420984550bfa463c1cb83d3119220cc43e86030d3e0a9474f83d9077a13d4262800d011a022c11780f5038607d40318d58885f072c28087fa860b1bb43008e89085e17f48c7839908320c1446ac60d1d0d0c1620a914106d615147338e8b11860c1473e48d187b20e5a376c6ed11a23b1433f881c91a32bc445c860d11a217f443e8ebd1d8e11744838a9a91a317f48c783970cfe3ae41ec88a51ab922e632b864f0c1a3b1a343c60d0d0d1bb657886ec913f00a41f78507079d21c641881c48ddb1bb4438889f0c9e220c767489f8bfa463c1cb83d9114a357a438c8710c9e1c5c441c441221206542df848109420aa2438c5fd231e03b41cb83d9114a3562434cb091d0910be32786551d0e10bc74548658b32168420a48578c9e195474b8e9b085f2de41258b03062210bc144826e90ab107c20147a18f423b42422c4cb001a04340bc8e6f104b03a474f481f8a26207a09fc13f00c1207e2ff85fd231e0e5c0149090903b1834767481981da39aa2e9c5d31d291bb63768eba900714143fdc4dd09891fde32987d18c1a3b5a3e7cec5101204ac09a8d5f07b207ec01d87dd0fb621ac484887513ed031e00680c68f8315c426347bd8e9600341ec81fb02161eee095803a8f47141426240c7818e042a3d0c00d01d62a9473b47879cd21e160748e8c8f07095c5814767872e4714633475b854a3aa23accea501d239d43a7c3150aea228234dc67f0d361a7a3a5c97b1abd1cce0fd8aaf03c21cc61178a7c8d7715c41b586bb082d1c762cc81ca8e333b2433f8ed68e2f03b47524715803e0fc41e74709845e1bbe583829c8ddb03b45788e9e8dd703b475046e98a321afe01483ce8d4f)))) (q (q (ReplayFast.packedGroup 6 0x34763328a8e99cb21946724d15893e42fa549c65f152523762cd840d0afd1d5e332822884031d5c48b88dc82270804089428f8d160a3a0e7c261039d343e44388d9092923b6476815e86032c6463b42018afa166c63b41cf8402073a14ac30104a907ae01181ea83db07b43028228839f08ec68786050c02073a071c29501c5343e11d82610451343636584c50002186c6634cf381161284054839099df05a40af45a38d321a5419c85a30e5133ae3038605082a131c26485a119cb14c43544cc7998e0eb2671c59909d215f266dc4210811333e17482ef0ded332e05f807286fb0df421b8375082d331e1d7837d098d32c62e2847e94970eb41d58531149532be15286572361313e1f68c4f0c81329e11a81c699170a0c64546a58d4a26fa5a3c2b7168d32960bc87b493130f648a446a58cc61a92421c84313110e1e0148386993f0ff4598473f8c461cfa35dc6610d75031e00e80c6908f183c4234c298c1e30a2487c013121d148632e8520913f188c44f47158c461c52374c6270dd1326600280d70032017a5ccc653173132560608c9384ae028a646c2fd02cd322e0b3835904dd31fe0bc815e946b0bcc15c414d8d92196c30a814c8f6700ac3d98a3485971e243b5426d8c52008c13487b3059609b20eac24514b5073e0ea81cf03ad203601187b3101914ce254853307f528c614f812b0215225644b8895211e42a41db8a31072928f63098a3c91eb189410688f48f87198c31287c298e3184c3068f9898db085c00481d884db10b4134826d0ffd2eee327903e8b2f11cc0128596832311cc0c849f5804a27d2423c6c7108d2e865d08bba9473198c51c4bbba11e420c1dc8bbb03c11f0e3d9826906c210b4114831104161f0a501c661140526fe33089be98d7195c7bd4c69848a01ea632c4cb0df9317e314818a98b3193c8284c478c42451261cc3d316971cb432342d1840e2d2a136c2d104da07ca149c4a5052530de323829385261b12618c6571d9928f63128a3c98531b1c39c86f48fa319443e843c58d8e0f12609c625041a10b2607c6551ed52ffe32a8faa8d4b1a9422c4bf9959e1dd25fbc6551f1d2f8e3cd875097a3197c124830904552f1620c869c97870a440724bbd8b8e1e4258ac65d16292eee0fa90b286bb0d743d546ab8d561c425d3c6c922852b2632a8ac897431ae435a4b9d8d920e2a1a8c78906a22fca5c4c7890df92e1e48787af01992df61628a548ebf1d7c34e4b6f8842389a5b2c1f503c52d8e32a8fd896c3197c6024b539f0e19647ca4b458bea17bc2798a009687195c32a90669677195473d4b318cae195479c4b178caa35f258ac46b08e2072c21e856108292c2e1f88d748b670dcc2f7837b062e16ca582c43d0ac20d02580c83b03c52bfe5f2822493df11544cd473f87de1cfc3204597879a165c1e8472193de1c824d7c29f135d2bf66528b231c452b660c3810895932314563c8fb046d2ae63308416921f09044874aa58d8e2a9255bc66122892a9639c86fa8b2f2584239859716cd2a8e12b82fd03512a0612b907c94fb090c52d4a778486076a537c7390e4129b6331822c94d7115463b4a658aa6102252fc73903b6053e37d814f0ded29760668b1f061e0892520c4f5046d28f6623820703b22d0c0eb4a3b978a00fa453c663114d0d463b583510f5528e659182430e3128d6134852e923f198448f4a3387a60f2a518c455083231da517c60d207d28b630690469457184c7be4a278ca642ba512c22f00f5287e3098ef093f30d6c4fc4a1d84ba029250cc65520e5285e32b88c89427107c32988ac80d308bc034822904ae027a508c60d0c1e413a507c47708de072a456d18f217a22b41ca4a0d8aee0652504c2a51f3d281e32b84632189280e2bb8414940306dc1bd81b507020ae408446a5959e1a924ffc68f19591a962bb86a493f70a94827494785060db4137491f923e15ac2af8946923f105c48f841493eb11cc4b08a9e93e71cb43cc872093df1c9c1ab89f893cf18347fc49e588be29dc43349df8c0618045e849dd8c1e184481249db8c26183c77749d98c1a183c7eb48638c1a184c7c444d590c613524eac60d1e65274e306860f20c527463f488309397183c79a490588aa24124e4c5711e95270e3078e5a9313180c300807b062a11642bb8c8306721dca476c3370455210e30e86190c0618042bb807b062a1054120898883fb07f442188ec931b132c4c649c18fde027a4dfc577082d26f61ec89a6935f1ddc33549ad8ad612020e9c2af03a50b2e16581f2901b18042ff8269161a10b44068360934f43f44f449a584d2033a4cbc64f0caa3e624cac3d9077109ce8478272931f177c2f58478931b0f6454449898f921dca4c3c23d045525d620c8a3692df16fc869496989ea0c0a046caf10119259e0bc8106928f17440e5846b082524be2f585a10721249e20b84130b7a166c2be491f88e217423fbc2870f6b022448f8090811b1e84046477d85720ccc08347598cae2aaa38cc1b503720222342c333066224bc1bc833306620394044467b838a00ec3ef88308b6f104c2df857c884b071c33789e887ff07d40e241f986620ca43e2408d811a0ffc21284cb0b6e07e475c86850c1a3af20fcc5b70c0607e476487f70c1a22fc2fe8ed7215242f45cc41f98efa16dc30681f8868f0bcc08341f98f6a) (q (ReplayFast.packedGroup 6 0xe141b9802f15c60c5c3688b590cc614545d9805b0f5625642aa80310ed609bc114837b0bde09ec40e87970f621a222aac66307020dec8a18ae70aa91eae0a68b590a2a1b4433185e70bde0dcc312914307162b9c3d589de80b70e040dc81b306e606dc00d8e9505ae0834003805a97670e040dc81b306e606dc010879f183d15563098554843b17d40dc85f9036e08741fd4aed8e360532571c1b3036a058238dc1b5036e139c38d499389ce19d24acc14d070206cc1b981b700020c7c2d9c1210a2a0b5a1d2c3a5098d05361c0837b029a264c57680ed12da32a45588015103a2b8c15c8bb3179216cc84d8c2312b203b41c0899306f62ac400a881d057205345768ae30b66426c61181b7036a041c1e9839b17b621e488e81bf1a4606cc0da837b0bde280c0af81610e5234ac17e854515261f4468f4bdb88ce0ee24acc38106f60ae469181b9036a0e141b9817712b207d43d8808917f603045ed846717a52f6e12b8757037d2f4e051912d03c1256620c862103ae191411789590d1634ac0c78d1e8b6718842d94bb3837206dc00d8009042e016a571c38106f62074558861f057116ce0c585b292b31b342fc838512b21b124c9c14d076217d42f381b3036e264c57181b3036a057c18a81b3036a2b8c0b085e70bde15e43328170968b07ec0f04aed829a0ec42fa85e7036606dc4c94ae3829a0ec42fa85e7036606dc571899383fe264a571c6210c1e2e9c2d941ff8bea179c1c081b306e606dc28d81ff05ad0536076814c93171f94478494f87d2452a0a6c1b3036e33ec1e3814d057634920a6c3c7131600a40d981b7142a048c27a8003156225446938381037206cc1bd838506e600340038bfb17921e7c61180c1129e0534571494f86e60e041bd838517f6321c66f81b90bf217bc68f825508a6109c11a894e95c72b246954ab18bea17bc27981b5036e041c0098b44942b00a43e945b38bce16ca3ebc007037206dc02d805d03ea0f4c3eb4817867a1454682406d97a614545e4406580ca06e40da8bdb185601b440b498b805606cc0db851902452206233888119e9258600d805c92b3196c558488188ba118c60d46898f121a2450a4555857220721c9c123044312ec083421d841a016a0dfc5e7036606d42f7816102be0c542bc40bb804e06fc0138003010a02ec00a8c5101d232da05dc027000606cc0da816102be0c5405d8573002a2bb205dc0850bce17bc66f80bb0af106fe04280ed0fa632da05dc37b070a0e4a042c085037e006c042cc7b071a17e42f78b19083206cc1bd8385036e0884206808504aa1a4434580bb01d2155410e888101d6331401384c1024522063128900843b31e41c28381043a02ec1bd82550bea24d444089010d9e1b2c571493581d63312440c623192e08bc44083d9197915561c685f90bde2c6463d8221081a02141bd838504aa1a44345841921ba02ea171c1b90366262a05dc665017630f454e8c8701da31e205dc22f0aaa02ec5ef8c4b05c6301c07688f112b21f9c436833d126a0e52171c1b9036625843cf82e28177199411781b9036606d454e815f043e02ec4ac80ed17d6304447887e7105a21b455781c3072a2ecc64b495987020dec1c2837317f6256447887e7105a21b455781c3072a32a45d9c1f507a62d722aac66518e9021663d8221081a0e342fc85ef163210640428003005215525d7c4cb1569155600180210aa90b8e6218baf05c630f22aac665176615546048c75a1ce2eba604c5f9071a17d41fd822f181243844404c09836606d46408c09187a0f640af821f00c9155686e855501d231e22aad0df036a06dc0fd855515692ece0018c751765439e54e8bc901da2eda870c3d9129a03b465e4c75800608bc0138ca113d221cc4198c75038e437e14f881c98f70e34576c5f90bde31ec2244221836606d40b08221010a2bb486e8bae9767009c5d950dd81d22eda576c419036606d40b08003225600a422a89bd18aa03a465e4221805e088410f838d0bf217bc58c837b070a0954348869315da0084576912b0bce17e4014848095db06cc0da8161005e0e340dc837b06e602d418b8aed0d921b445a24aeda256179c2fc837309ae1dac3d58627090125460098950942b17d41c085f9142901960dc81b300c92856311862107f62bb24a8c2b7103924f68c789e8813b17d40da85ef036e207408382b709e5019650a806512a2027449e4065837206cc03240b78bce06e40d985f9004611e405b50cf87b2440a863c13909da041a85fc4eb09de072a523c029148d31b63098c6c922714ec4895091a12207cc1ac80cca16b1084856509f8a7a04924f1c3d911de109c4f1509388ce1ada848c1f1050a07ca5ecc65b17b1138638f8b3909c21e3a843c5370a7a1312831c29101cd3f5e749845d1d2107360e481cd0df90266309809886ab0d540934ed7866a1ca2763c021024d3a5600d81209d1318640eb4e758bfe181434a4e278d961bf2071c4ad01c5083e11d820f03ad34e619b80cd05160a3402d44e189c20522496c2e912592fce3c4865b17e61db42e085990af5080624a879b040134de3ef918f00760e5c09584cb0215204e00d8007026a204a69ac2d5192134ce082810b0b4a061a698c6230c1534be0fd910c9a53198c3ba4c8f991e1202692c02702412d0600b8b409a433f247d784271c45) (ReplayFast.packedGroup 6 0x277e210865908be273a4e8c623005220548448513070e227c2df8961182a15740e540bb85aa146405d48ed861223b20f9c655229902ee313830304a600ac0f9870b0c7e02ec4fc8724931b19542318d0f081525e609a812292df0b140f28a57053925b624d83f307552586262896f09912566365895589ca00ba4a8c6d1071525361bb82f11a6525062a690c4927316247c8493581da3c1a498c6610b2d24b622f8867218a13d42a284c2805f00bc262491fa2020782017c02f198d24460178a3a916300bc5254899805e42fa44bc02f19c91aa601786a8912b00bc6864881805e33aa43fc02f1a392126017892c86fb00bc1be481d805e323a40bc02f21211ffe0178d388faf00bc5c347ab805e28f23b5c02f16291c760178a5c8e3700bc5914719805e283a378c02f123d1aee01786ba8ba300bc2e84689805e2a3a126c02f04990f8601783e08c6b00bc5d245f9805e2c7a2c0c02f0b0117d601787fe8be700bc5394567805e159a2f7c02f14d1179e0178aa687cb00bc1f245b3805e2a7a249c02f092514be017852e8aab00bc4584043805e010a01fc02f007d0e1e0178386870700bc1c14375805e0dd218dc02f0635072e01781ca819b00bc0664501899a42b2063c135018d112e01483c7805e17fc1e885bf182a1314280871c872717fc3288779118a217c48b86df13e61d421c2c5ff004e0b540f886350e4d0e06218841286f710e430b80010c6645641d543738872185c1f483a6867b13e44be431f93a223c2171c65b16b5088e30f85f2844319442fe421d88ba28820ffc4390cba1a520dfc54d081102660048098837308d40c741b7800e041a0dac60d0c8d06ce26590ac829b09744aa41478142050c03840bb8d9a1c9a05bc2451d1102163138b6080db194c449403584ba0d12018c1fb038900be018897b176e01b465e803506f60dcc042802f15c644ac18b8c4b08aa03ac662871b0da232dc4c684c6812f132c5444085806201b465e897b176e00d433285e7037206cc1bd85f906e6025c66285730ae21c6c18b8cb7045a08ac1ec8257010a104c22a80b70576299c64b879f090102de0d981b5036e049409084bb013b000408340978a8a00c40368cbd12f62edc01a81b3036a06dc25780eb189615dc0af8cd505fa025c27a84b3063e0494091881d020e009c14f86f1192e02dc65b809d0baa31e205bc031006a426c60881b7036a041c40e838106f613c415c8ccd016e24443e88cc908722a4a05bc2bb0445025e0d981b5006a00c40758c4b02be0bf40368cbd036e025c65b8015020e132c27884b9199a225c44c908f223a0ef43e884550c66332204bc035095e00c44bd8bb700da32f42fa85e7036606d40db838d07b22ac44a88c79112a12e4265810700020c7c090851b057625b44c48c9680db00d401881b3036e0cf40148cc50246048427a8519057633440758c4b15c615dc5648cd480b721fc0f24035806200d44bd8bb6806b00c401a8beb037206d404b8cbd00da022c20c8cc100b6304422f8719049633243298407110a43643e58c79045e2abc05d8c9680db2fac0028011176e01b465b4097806200d45788bea80b706e40d9805a806b00c40dc81b3006a304402dc79f078e02da01ac05b0a8a00c466085e7037206cc0da85f9036e02540a38c4b02be06fc18a833d19aa32f423d865908be025c20581250246221c15d80270036423c8418c97176e078c06080350771051e02d8545006233042f381b30bde06dc0a0857b067a32f422f8657012e102c0928123110e0aec013908314aa325a02dc03115c6312c02d833d1269016e0db81b30062053464b802703721e7c6088d2505aa2b8c6258cc10bce17e465e81ff08f6117c0a380c1176e001c38d821d00b505360188ae3189633042f381b30bf206dc0ee83c7197a02dc608847b08be051c0608bb700363a5409182bb09ea1f5a0a3c1b9036606d449c8941028e25e205bc5e70bf211e41714035806a24c204bc4f500620cf44f28cbc80db17d42fc83b107f6025a018c031029a0cf40d981b700da349416a81b3036a02dc0748c5504420bf40af422181d2315404a8d05095e179c0dc81b30bf20dcc5718545129a15d467a847b1a121e5432c88810f36288c10040b7837206cc3cf8c1a80db053419e8031194201b405b8021183608844248223a1062952110c14d067a00c4650806d12b206cc0da80e918aa20740af829f05fa0a7205bc14d070206cc1b981b70b66048a036c031029a06cc0db82bb058a205c092406588be2a2202dc1b9036e2582018c05b000e053419e8aed0062016c4ac81b3036e0004090831f09ea145425d84c10726179c2fc80b708f60aec31285450bea06d41bd85ef070a0fec006844b04422804084860f053e182c331857f1202057c36284e104aa0bf41118065053a212447b806d19e208dc676406d895e0f640368a4f17ad0e4e00386250bea17e41fd82211402183c26b42218c4a184c103855516b9016e018814d036606d40db8393006205340d981b5036e088402d45558bf20e1448086c48443009c110814d00620e041b982bb05ae19d431086cf07020dec274881d053e0ae4309860b0cca19342f785e7036606d42bf815f05fa0a7442588c4844305343688555029a00c41c081b3036a0dcc0db86250c420b5c02dc221024900c6576814d06f6))) (q (ReplayFast.packedGroup 6 0x18340768419086a0f748398f951cbe41dc11a82a512f630841ec8dd887bb19541d1c8bf0bfa436445183d912f6184c306860f01da0e8c6c38d4d194e374a1a3c97b03760e348e9800d02f2008410084cb10ca13cc2f881390722041420c829f0d0a0e6415c887306fe20cc06187b4840305e40068201035d0c8e00681af02f20084100c685068d01a64bd808901da03a44e18a2b0052474c30680290bfe18042cb8613191232147c88d871d0a384c62a864f018222fc46487e321521fd403988f1072a0e64191859102e608bc1e9852507ba449411487c5108616cc03486e9106e095c17e8f9508aa3e4c2d78200938725ec044860f0c0217fc07681bb14f2149c15283a30b2e00a476891d30c1a270c837842718eb08d463a4c43846a308253cc97b01da29e4516860d005217fc30085971ba63b3c44f91d31cb2030442185b314321154238846b1192072c3fa856102fa02840c4816094f3180432788bf119243643e681c7045e08d453c91d30052009c6df87331f7929e63008d4d0e6608a43e28e25061e0c2466449dd8c9e32f2481c4191405228e300804d90fa463c1dc804d072920b62bb8a788dc300a487b45279efa0a9482444d392f63752214c995211e240a1d1cd87054a37520a2c00118850226309808901da05143088cd4828b022407681450c223dc20a2c0890c1e03b4308902d054a25ec6d981451f6207ec0e2882b21b2420c45f81e10ca2095c22c9030828b022407683a312f636cc307902d054a199c01391d31c7e08d40e388310fd210a48188651028910a671f897b1b6618042bb8a0317fa106422988f102fa4624758414581da183c81682a5046a071c417885f105a447441887e910561fbc30087790cd61b9437084190852149c40684150826134c758854508aa228c06087d1103601c405083190289207e62881c68747022440f860f01da4174810861f0c2e3e1c82d82a50c9e46c430b905b0c3e3e1c117823507463942044c61101122fc440f860f0c0618344ee4a0b92f636c24eed0230ca2335c81440898c1a207c5f88c8713ba183c50586110c263dbc15288290111321e308844b2029282e5f8881f0c06408c2738a0b09892fc63018573190e132240fc611103e03b466a865717e1335e18a8b8d0aea01ec27188c719590dae2fe887d0c060daa5f8ccd70bfa21f45f885fd217a180c264854520fd337e4bd8d9099af207c3088cd70896183480c4cd78c22207c0768cd58c1a40aa46aca15208d207e46a881f21b2194c45f4cd1804224b60cc8afa870b180c28a838491ab184c308860f0c060ff40768f7113a23db47ba8653117e17f4845885b10fa447446a84cb125a132427a88671cfe333684d80ff231124b60768f710a8a15d47bc87790fa20a6437248d58ca617f443e8603098e24b42a28e7f21a2008421191d31c19112e289844a903f183c0768ccd053e0a94308865307fa180c81689d12036207c46a8e41084622fc86889cf0fc6151422f80771d6a05a48c448d5801a22948e08db7155e3ed240fc667045e08d4720800d02f20efc40f88d4999b199c1fe860f0113071c0e2822f046a0222664c175147b098406640898c2206ec664800d114a05e41df909b01121ed4253837906fe112415c8a3c99931844300822b045225ec1a683091a8e07ec70f817504c2459a1d1c015213622940bc83bf0f6a0e8c1bc837f05720432663c443077d33162ae8b7e9983335c37143c7878e13224ffc07b062a15d44ff4cbd846a46c2339c67304f532de4bd8d7c995313a45c64ca18ca6180c5d54c97a17a2e62647d0d7020d321e30186010ae6225c2634c8192f6374a63dc537020d31e64bd8db298eb2734633c7e311e1026e0f0809b007131563008419084e104c6258e1298a343644e64c4b801a474c621c17919e51fde3fb8088987b00340bc8088985725ec6df4ad9872a202643688891729112e301844b099120064048ad888f716fc000880107520ebc24e860308f6292e262855906e90cee0648ed70676043213fc661149505160a28172808312ac02080e483fb09fc01981fc955b17c429a8253090123962df847e8e3f1c7c19c8aac89bf137c24884df11c9308e308894f213a26a400082f913da298260fc5c10af1306e17c80cc9823320c22c4c098656301e18880cc97f70c5c1a68b0297d71b2c8664bdf87ea452a5ebc3fb08ee0d0a5e4c02123a52ede28984c29767170c0d34ba583961c6428b83428a87168425181ca85f7150c17d87408ebb1b3c28684c8808b01143ae80c8970f0ca41a680cc96b703b40758f0a96a303b40758f10964719944df8577062a0cfa58fc1cf019a0c3c43f4b1590a6319a26cc00109b21504843860307592256272889495db12848314ae386f20db413782249563068c0cc80b3045a246418b4aa791022ff4289802908e611c4261886510392a7e233825d17a529ce5398d8e951f06640904a739b360a946bf49eb93d63ec2534cb51038d0d561aa81a694bb03ac7714a57899a401a525c55f08290fc61f886e8947b16840864a3b9fc610847fc483f8332057a1a3c3470571135626a883e805f0054273802e941713d42fe887d07760f4c4bd8dcb07b2282c8114a2387b22a1a507c02705aa14548508674940316fc1a149f98c560c0c60a85bf039527ce01081990245161626785ad0b09) (q (ReplayFast.packedGroup 6 0x3e0c28a872b1a0213243cc8f850a8a19644fe4231914a01a422580890c1e0b7c11891d3001a05e42c280210f6a32841258f7e85bf02240348ca100ca01a422582df06431e843068fbe85bf22940d581bda34e07120d5c1fb0c1a3702065c8a51f020f748e9800d238200847e0820103f6132c55a841f14210196034844b0112183c301829f052e032c0d580650c2606f411882a523a600340bc81af020a132c08b8d010992415c2a28659215e2842118c44b23a600340bc91c1004204147a98e81022e34040f98f84837b383c1528e4a80cb184c0d580cb00d202243078065054a06f40d987bc837b06f43068ca11cc106f61ec88a50c1a32846ed40658356032c14f80690112183c03283d9037a22943068ca11b1106f63068ca11c2901960328603194206cc70a85fd0cb227fc70d4065a3a606bc01084cb00ca02320d5c0cb052e0a7c0348bf10112183c0d58613037a0a9470888a523a600340bc8d85020a0f6408b81b31a0217f443186511f1d06f65f88e531f1622948e98dcd004e0f647e581b303f62c020d5c06908962fc430781aa819701a42258bf10c1e032c0de81ab8c2606aa0dec0cb00d22fc4044860f0c0206f4152897b1b9a0f640d98831107617f43998fcb2382123432a906a837b184c0de41b38c0621f48c781b30775077e6e582211ba106f65f8897b1b0a0f64431842713d221ac8c7908f04420eec6818f8e836713d46838396835741041528f7a81970224210829705320a7c034844b17e2183c301860101d2105c00080210036009c2d680cb0b160a940d58117021604142658169073221ac43690830fce01dc11781bd0452095c0ef89d883571324262854509960e64856886b10e6196484188331fb61ccc6ef40cb8b5a1084033838d0cce194c226871f01961324096c4c50a8a06ca065c4210a1e145408b811f02362b5c5028adf133e0c3c0d587b706420b7c3ca8ae10b760d240c988210962125c1d0812d025e032c11883df1589162e2c58c708b5b34042ba83150236059a2c5c6130c1a3dfc4ef8e86882f022421080690006105c23e86530cb21234638447d8c062e8a20bc00301120a5c034844b0c1e03b407482a50546105c2d784210c0611f426385578a8a434223ec48d0842019c5f8838d0c06132c27180ff073242b443685450fce2224264816502c201dc20385150612047413c858b0b5a1ca40b9881110c2155c347844d0d22199c23e8a588d1f1af457045af8ca61964306907b091b2e342ba831501fe059220bc60d046a1084827897b0746376a1eec97b1b850e8e1ec8ad880d3022430780ed00d2105c1ee802907460a9482e91d31cb6108430685af20dd0e8e1ee80ed0112105c1d880290d1e12343c083a31066285a1d1c6010bfe07140e381f503f608bc46183a28f0300a42ff84210f0220c48c790bd115a0e54329865907a634b43748455080a151446d860d20e5236e301860108b20c545fc47818c0217fc0e281c703ea07ec11782350f02230e0f882c9112708ac114830f061228f23c0c60d1fa11a3e24683dd0052022407691d312f6353421087bd0052180c30085ff231e22b41ca86530cb20f4c6e98dd91a5a1ba403d8459062a2b3c347876c8b0b0de41bf82b8891b0f74014841700d203b48e98e5113ba183482d43dd882e01a4044860f01da0f7482e903d054a183482d897b1b920f640bf8e5123a616140138419091a3f1a3bfc97b1b9116160dd88a523a60efc010822f0402132c53443dd811203b41ee841f084228b430684170112183c076906f1cb20a942c243dd8c1a0f72246c3d903f62c921eec08901da1234823845d07b916160dd88a523a6374c010802704023f44293c4cb0ba9123604485851246194c20b81bb0112183c07680e919fa33e42939049091a06ec45291d31b7e00840fd8baf0401161632984170376022430780ed01d2230c67e8cf90a4e41247de802723a612367238235038e19ac41887810efe1fa48c790bd00ee01d484a8893081205cc24685849187248c04445af8ca617fc4e788bf08aa42a44678d2c882f01a404484170b5d228e20f913a9087118c75d483788ba302c3de45af81da28ac3098f8708ba183449c441780d202240768029082e43dc7c34417a3a617fc32b88bf215243dc709842111b6273a1d1cfbd15e238921a3c3d902ff109c6214069882e0e8c0bf86130c1a02241c6860f0c0203b44bd806909a6361c1a384531a9a280c2138235031e1642034c417074605fc309860d00d202241c6860f0c0203b41ec88a30b5e106422989bd068e11544df82211f2916be044806907b2228c418897b082e184c307860101da280c20984550bfa26f43288c550cde275c83b4417874605fc309860d00d202241c6860f0c0203b47c8897b068e374c22983d91406228c05790728747183403480890c0203b42b08415082e106422a83a307bb25ec4de8dd2874715843008415082e115421f84190c26183403480890c1e03b44de84d312f6361c6a68235031e210c6ec417f8c1a01a4044860101da2ff42bb83dd082611542928909211e265464080ed0c022ff42bb808900d20f7420984550c1e18342928909211e26542c884d30bfa228c45f885b09421b9c2a2861311861de414d82990dca0e3c1d18ac315be05fc17482b88b2325ec6ec45258c9e28621eec60f0c26) (ReplayFast.packedGroup 6 0x463c4bd8d75068e0f4c1ca8039238600346ff842101823cc42cb8e72868f019407680e90dd2078c1628f3e864707ec585842480c3105c07680650c1e03a40468f3d1dd63bf41a384d1099e132c1528c6118ba018419181fb08fb25ec6ba4323882e03b40e2882b1062423c841918f03c60b14191442583ea07ec1fccd7507bf006c4da406187a60182191c3bb07720e542d8848709fd01861ec8d750036001c09a80610216041c10d8322868f03b4032860f01d23cf415284170c1a0f0c79d411f852e0712046c44b082e0194307860301d218341a384f50a2a023408f8f2b1e523be479682a5058a0f0c65084cb1e4a1f045648f2e823f02342c283470a2a141428784f50c1a105c032860f0c061804074811f003604d419984cb09c612ec0e5863507f207d402e84a70942103c258841700ca183c07483df038a0a947a1867f13950f7e03280e91056436484181e3058a22fc7a286531e6d047e20b80650c1e180c30080e907be1094242811f1af20a94650847d1ae6132c2e887c1082635f422a89c50441047e20b83d903f626240d9829710e102362c283470a2a141428784f50c1a112c20b80650c1e180407489db1dda3b847738a1f058a3284774858b0ba225ec00186bb011a104c6b4811f1de61b9c2ac837507b21de456d458b9dda37cc213858b21b635a22c5c8ef238a27a22c2c3470a2a13d4306844b082e01940748007001a10947768ee71ad2278c6f944258896019407483df084a3ca46b88dfb1e5a07ec11a848d858a4452212c41700ca183c074848d1af210947a4448d81d2019420b84850c1e180c152847d05be2f82242cd771e8a1096162898885bf151455982df1a7e35cc21382350ae2063c6be43df8896105c032860f01d23c0477f8d6b1df20a9416f43478c1a112c20b80650c1e03a42128007001a12341ef8f011dfe35ac77c8df5054a0d1a1efc603098a132c264841700ca183c0748485054a3d0c1ef8e030a4f109c51b448d8896105c03280e90a4d109630184c509ba13242cc860d0896105c03280e9084a1234293cd691dda3b9c1ec806903663ba411089911de5123630184c50996105c032860f01d21234258cf010cda3bfa246c6030992112c20b80650c1e03a4242829f054a3d0c79583df1af217f41ec81fb1a6d121630184c50996112c20b80650c1e03a423e8f2b07863ca223ec5d51aee11361e18d78884b006c09a89790b860d540e580dd07f2017220bc611082d030e0fd80c2882f019430780ed01d23c7c78d860d0c263c747728417054a20a40e281c7046a37e48e9801b004e35bc0fd8ef6882f194c3288f190d763c8a199c135000e006c26384c50216041c28783330b3e0ae4178863487bf194c32889c91e690e863be810a86470ccc15c420192f635aa0efc015238104460fa8c510389030e16281bc811b180c3008b7f0d51022621382350cd501a630184c9098a15142658a2680cb25ec046806917e2044406186131b0a0804307808d00d22fc46e680650112180c30086670786132c2638b8d0a8a37440ef86510366422c1c7911d031e2e2c3e840c3822201a406184f5011a2fc404483d906460eec0d9887521520e5c1ca84cb08322e344318221084e3e3c72b80130486201a191c08902220f64046806500d22fc419181b31062071c0e2822f03f618043068fc9069305d444943238222030c27a806500d2022416fc3d911de06cc43a88310bfa42a4212411180d20234032844b17e202246de82df208a2e343a784cb1c8a28bc21383990c2621cc7bd883302210b7e2258bf11b7a0b7c3098f7a85bf28bc32888290223071c0e2823503f639143d08fba81870234032806908962fc4044860f0c06340426284cb022241048228a2f0ef21b9442f882f10de0e6420c84271c8a184c1df80c31ef50446307806917e202346808603098a132c032808905be044432a8dd0822301a45f8808d1a02180c26284cb00ca02241ec839703662a24435884d11e6423c1dd811106460f7c1d0806917e2023430184c50996019432889d30dc61b9439687490d1a0d221efd06d1f9a19442ea90650c323e32191c06917e202346808603098a132c032808906460e867e785d50c263e3a088c5b100d2180c26284cb01120f641cb886b0fba183c5f8808d1a0213242b4855d09ba072c2428cd100ca009c1c291d302220c8c2338ecc864719444e986e30dca1c1c3a4829c822341a48368ecb1caa1b8c372877b0182044401b42df8bfa23140d9885f07b20b7c6e68a8d1ba10b7e1ec82018c1a372a065c45f06d5023616f80cb00ca01a4044860f064622948e9874f004208042fe836b0366117c1ec8d610c320232100d1d3004e008445286010cb205e400682010fee08a2100c243049608046ee8f990a4e3f62191c45d06d619641d0860d06450e861ec860d0cb225ec1908ddc86472a241dc84cb10ea2e348548a951cc9032e034844b0112032c1918ca10c1a3922191c44b0842328423e8659064218348294321891a16b400142df80d232840444231845e224a0d5c603231e325a065c6130c1e0224034844b00ca032c11882df194201a422583210576229403280690896183c16281ab038a20bc42f83a109960c8c8e943a18dc61cb41a4860d20a10d2630185ff0f9d0b7e118829b057601a422586030bfe474c0138f53058a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e92022c59d008929be5f9833094d3195c85b4a598ca6430a29fc53f15591af612086bc818b196406243518cb60d4228dc5e30a3527e632a8be290ab194c42a47d7805627e2291c0130fad0df62b9837c825f148c09745c98d8e17222d7c6110b5d28e61f0800292f3006c4bc41ff8c2e07fa46ec5bf11b9083e004820e8f87008c3e14a2f801e28e2494c60f1549150e29c8542922b167449445cf8c4a24521aec5cf06b90d4636483508faf073c3eb4a2d8e721b1c30786f5066a2a92515c26100b1015e25580571785271600b89c502ed1a3e311868e944f199487c4a1f846a2aba50cc2870ab609ba50bc35906a60482508cc370c81146e2f882d30a3528162988c7a93ff13cc08649f781ea057a4f1c35b069a1db2486c5c3069e05740d3462d8ee617043b643318d921e2448686150dea0bd431683310cb608fc06683110eda29b41ad803e93bf166c2de81ca8c5b196c30a86c90c161b2430a87890dea196c316869693bb16fc2af846b0395268623389a0916730a4459839c93b715a40e549d987ee2aa4636821701f6018a4e9c029182915762ae84e30985103e3308571081d272e30b84390c6614841bd428f894a0a3a40ec6cf09910dee2488a71093a22621b9c9f50cba0dec1c084010a4218cc1b985991039159e30c8b790ace2c0a4e4c2b721a914ee29d8bde938b197c05b863d16691cfe015862b03dd1cee01387aa8e3f188c1f486110c821cfc39d853b18450f9638f8494847311c42358015113208e41f283ae918f08ac3b785a7118d1a3e1f4868e92b3186c4ac48f9846a23e24e1c0ed1b6526d60768d8686ab0d5409149b39cfe07ec6ad4049854a01224cfcf5d01da3dc2340c5a70d021e3a4b6c6d109892506443908f1535248621881ca921b1b2430a8b8881f3000416a80f891e70394055829115a50b2e364865b0595142e28c86270d9e142c33a437d802a0df21c0c46b07010f1e30183c68bdb184401744bb82f217b2084c4bb02b6042246dc61b11871b2c01748bd908a119c4e248b188da104a347c611079e0f344b686110d1d142e0148c15102a274484481910a16156440e48a38da200ba1d2c61b09ca1b2c1d383a5075921c627a8870876f0f644fb83b7081613d42a2839710e3132c261486d8d521322431c1351d29218655e8398909b439421d86010825212607b83ac828b051420948238cb22502410c02114a520462d081ca900f108c03f47f78cb2117c4a040ab894202aa3e7c5a509e51f066b9841f1aed1e5632b8d848f03154c559477d8b7a15fa3bdc0ed1ab11d3e32988a28d071a0c07284a70d311ca610881d68e3f29ec1de470b88be443c1d746e78cae24321e8c5c3182d0b6631385110327132426283d1182a16fc2cc8b770395035606a8823032504be16c812e80b3197c02c46e38652212227ec827222e13f22e3c7910b82171c26146bd84762b7406646918a7e1d02347c5c511610fae308800b0e2a2aa41f582e70a6216842e2896d03951a36309913e8b93188453745bb88be0ee22d7ca610ee20fa42e282388a071b3c26384c50ab2140c0e545ad80020df627391210c12180c20a837d0759162e2e485cd17610df61cd84c7098618241be4585884e27a2055c0ab0ff512c623186570842101a242c2e905ae0db415c444d8cb22482212c013121e07640ed828b0199105e315870a8667004c5a343238f5e243c58f411f921222fc84190d9023e078a16fc421117908e600a83ab075a126c44c417f82160ba41d040c7a13639ca046c64f1212423c5ed406988ba0ee2030c61300c1019615d8b6480c3105c032860f01d202342258069018e003403082391e563b9c6fd82a502fd08e603080c7001a03a43078065011a105c4bd8069036632842fe865105be08e44e586bb1e950b7e77486bb1de508e60748065082e180c33682a50996131c26284f505bd0186074860f00ca018404680690c1a112c01384170c0217fc7948eed1e860a9411c40c7a3820182034c06107a6031c046860306661314265860d0896105c032860f01d20c8c212844d082e0234034844b00c2009c03280e91dce3c942c289911e5d0cce306808d08960184013841700ca183c30180e9090a131c1998545064610942588ee70b0a3cbc2b88ab31e491616032860f01d23cac20b87790ca202248e98dfa896303a43078065082e02342258603090a0ccc212860d0646131c27a8061004e0f646b48d7923a60b7a242c60f00c2105c3068175011a0e144f685050a1e0f4c225802700ca18042ff80e90996138c25d81cb090a07c41b48119094a127c4d9840f064612c46508f248963105c03280e907b232846b9448583ea08341918425090a11361ec844d1ad112167738ab50832107c20a8f24884b10941ec8f2b054a3b9a212cd69054a35e21a3c5b915da02f2191cf2907b235da11cc1b3106221340e281c703ea08bc0f882bb0ddd0236030841700ca183c07680e91e7a3bac152808d1e4e0c8c3068eeb004e3cec11c83d91aea031e00380c68647009c1e9860d1e7608e60bf91d31bfd023677580270bfe0c8c0fa81f103de08e41e9808d02fe2bc46ff423983ea17fc69686bf0472183468a836886473bac0e290d9139a02363068f3a80c3105c032860f0c0217fc07680e9011a3cf47758efd054a01847938323038a20ac41887dd2106) (q (ReplayFast.packedGroup 6 0x1a1c15d805b004e0b42343cee90d0e3c6402d83c71e4a18944ea8f3505763c2c15284f51e62009c0f881f50d5f0714415908f0d5e0eea4eac6871e32262646d8f308d0f3ba415d8f0b00b613d41e38f250c4a23d46b9866f1e6a0a9415d88ef10ea009c86c86868cdf016c47a8d730c4a13d41e38f251e621b2c307860b0c9a2512098c3c71e4a0f644778875211e43648548909038e0e54326866f13aa182a02dcefb1e62016c78c8d2b0262181c2f641318262184461c46af87a62a92355c4e7155104c679889891e15016e77d83c71e4a13d479886af1e16262469686211e6e04c4738805b04b235ca02dc3d911de016c43d908f11f61aac4844d2d9e6214547988f0b1312184c61cc4f51e6e3cc456491271e7126261628d248d5f3bec3578f3509ea0f1c7928ee91312188479b8f0b054a0b1406181311ae6034c73849899e6234947748efb0d5e3cd427a8f0b058a262217ac2fb05ea042a4c4c3c71e4a26246b98f3102622b247388f39213225446fe8f33084e08d43278a83091628dc47d86d70e1d1abe61c86211e6e13d479884e9078e3c9478582c515923ce41988f330c9e2a0c422890911f621f48418711077a1abc0f24d2b8a2a3cc2693c2b718d930e67988c391a4b145479b4d238bda3c6261cc60f1e621b2c305864d078e3c9427a8f0b058a232446289090f9a23ec84781e30e1e0eec0fa8c38956f181c01741938a2600a40c94a6f89960f4c54343c79e160f1c3708ee88a17095c1a243c79e62144c79883c70a163cda1e3cf3114de0a9438a8d7301863bec1e385998c1216621e3c7151ae60a940618efb00560f1c18184550c4634c43688f3911bf19541a288df119129be7988f350dc71b2c4e8439d8c1e34c2194c4cb0a8a2eda109c2af04250bc631089510c1a2adc36687890e720e7453788470c8e1b0c371832905e21c8c3d280cc9a3f17646b44d1d97c63baa68ac0611dc5343e2318588933309744cc4d0d8ca62312408c41907a6444a24dc49b1021342622e8aea9a0b353c6da84211b952bde57b883a9a0744040f14cfd81da3cfa67dce7908be3cda45ac8b51f45172e2a685531e190d4636784c7112e2072096c6cf02590b2e16585cb06a133e6122822a99eb02ac63b4cf18a3204a2676c60d0d3933ae1bc826e994b32948a045038d9e140c2b284c697532ea48a04ad7893e18ca1bac61b09ca14a41ba83a68753005407b84e706ea0ea20ffc6170cba07fc2008ceb0d3126ee1d483af093a26ea236c46d15ad1a5634c869519d70ce40644ce58a2603de00a84e701ee0eba1e6c001082618141e64cd78c220eaa26fc55909bd2d9e63b831b06811e3e3c78b6699ab187c89a4cd19ffe1de47fc4849802a139c4244cc994c2139c2cd85bf151532f600b8a38832f00840cb4ca78b36168426147fb894e1fea3c7c60503210cd6037878f066a22aa530c4e7098514ee5308c89000214ea652c609098d325e1b8825493db08bc47842f585ea27b2644c62307d218445084381870214d40e585bd0d510e961f483a4990f320c5364c858c462b9a490c4371241320663b89dd068131ee638865d0ed6104a638c65d087a10cc4ef86a898b731dc1a0846b116531563cd8fe898a3188c4a849f18c1a188c36089f0988710640624c158c3e228a576c2451155250630b88a2911f42242898607230514464a08b9484fb223c576412d8a2204b413e4a3d88b2198c4768a3c97631b3c01745998c5613142cc84c8879f188c60a8bb1079d30de2b98880986b36b43288da6984703a477e4c21a00203a479d48b38aca22ca60fc43d0866072a60dc0611f45305e0768fe6981703b478847298e5203325fccf5d01d23b925f9c0eb17c703b47714be181d23b825edce17099a38325eacbd517af3f840758f0697ab03b462d48b7916e3f425d8c3ef03952ebe01187d2852b0d4c1a5837106da0a541124ba58cbe1eca5cfc1f508592a7e0608a9e935f24a44d78c288cfb107c33e4b8b8066070a5c4c3f30c2229c25c3c531213d1bde364878b0ded2dfe1458c1a8c930cdc0438c110c912d0e27c88669497193c5a149bb8c0618044dd847916fe292c26349bb8c0626ea5bfc8650a72072a131c26304d600fc5c3822a8b3300ac2cc4b7787a60f7a0dbc135036d2d9632c88c88ecf13343b3497183ca11544b84b5f899647225a3c4f517d522ee3299095083e22ea59ac6cf09922c963108054963f117c07e470b802a139c38547b989ea15144f244cf80c2133a3dbc3d91641133e3068e3487af133c1eb83968dbf1edc3dc86de961720c441d8732960300346524aed90e62e6229bc53713bd2b8601080bc95bf0bc45c34083810630d2349c3390d26320a27ec5b10766147c27e40e1894e038237ec6150dfa1a743b4c4cb0ed12b762138235063e268a56dc59f183d2b665fe8415087a072a56bc47503952b1605f80708aa30bdc5ea454f8a9e401c2a98ff68a9f153c2a88ffe957b095c297464182ea099c06642938c8e0a4c3204ab586fe0ddc12a8638916715640e54727883e42541ca84cb07a622ca1abcd1b058a07d4386872d06d1015639c85c90e4e0d5c02a4a7b83f606f22a1c59b0de615fa1cdc54307361f640128a7a8faf0b545af45998b322ddc3eb4aad8c8e12a41fd4aa5802a2e7a19dc59d06750d1e010834694f7178c5eb4a79804a) (ReplayFast.packedGroup 6 0xbf4117822698a33c246b6845f00362bac0498df6876f07ec68d8f0908be0eda5d9c8c910662424841873318a22eca648c22f04513146162884f12f6011e6bc81e5054a095c023829c976739ac0698d6c8f3b016c64f805b121217f43ee8bb30a2600a435f8715024e284c1e9812b0f3a35da5d9cbb3012a30e640a90ff0a2617344e9847e9767183448086cb176639ac73b82a50186354c605c5130e292ece32f8ba3902a2ac487f4b418d963c547a582a50186144c38a8d7c955b016c7758ef3155a2d047734b8197323bb25a0c6591212423c77182c51592117427a89951a3d2ab602d8ef31313262432c8aad03e6399a556c02523a637cc2108b81139d2a4620f839507a610ba545ca8709962eda53dcb810b11292679d85fd0052284a4eac45d06892146428883893130b14771496d88422e8a4b4ce6f1ae242646fd470fa24e23d432988bf0bfa42a485e873f0e1d23d60308f0e8e6325447768ca1224d06ae02d81ab0e623cb447a8f2092ab1abc79f48f58d5e3cfc4a889231e891cc60d5805b0e623bdc47a891f8e763bf247ac6d112a23bfc3298baa90e707143eac1f507bd1cc63ea873090df133433f482f9052194c343482989f22aaa3eac05b159a1eee27c87588ecf0b1478647318e623c6c3b2c73f1e0d1cc602d87650ece1ab439886531e761cfc78747318cc622fc2fe90a9217a1c3c39f87311e791c3e786870f1e1d1d9e3b289511e1a25445ce8f3d0cb6016c32b8731854a0b1445f890921b2420c0e3873103c91d96775875f9a2a449a357c0ed1e2506ae02d86ad035624d4357874d8e9a1334605474d8cae22fc85490950d0d1abe1c5860d0d5d1cee0768ef48d5f195c5a884cd146e1064210867b01da37da33dc65b04961d7c5bc41ab83563cfc89380611e2506ae35681ab00b519be0308f06835719ec32b86af0cde06ac2fe801f0e763bf43a4cef50e7f0184893401f883e007c456473b8cae27342fe90d9215242f43878f3d1aea3c3415280308e1f1b445cc41ab8cae1abc3378eeb0bfa06ac89346af98a23bf47758f3d1e1a0a940618b0f1ae91ab63318ae68d0f03b4787467b870e3c6a337c3871e7518f60fd85d5858a25da2e0c1fb12ed14ce2658330897b04845488126882f049c0fa87ba878f00ac2d743c3958e21ea0f3c62903cd0e863148d34873f1cfc20b825705760d14564845512d10e160c7877908322924372436395da02dc122863d0e050bd61f486e885a300a4347420988ce097448f42079052287a02dcb5b00b505be1ec876680b725ec02d41198c521b3c33a82d5070a207439582050c15016e02d81191ae605bc30f8bb11e6108162e0820482df05bc78c42058eca434a0b7cf3100b619d426583c71e4a0f643678119072e463c2fe864d0263184c0b7405b82320d94098805b1df6046400b873a80b73cc40988119002e3cdc02d8f0b0a520f8c30f85ed17ce228c3038f39040a07d468d908316622422102c4191e6a187c5a08223055e08bc3a0818f0c861a2c79941318262238c08c41319e323c2c79b8efb058a35cc1e38f2507b204c42658a89072e21ac8c790830bfa1ab40f241318232004c78c81311e62184c77d8d73078e3c941ec8f0b1e6e016c26284c312da0cec30386091e72081410381f51a3620ec841918f1a6e24241ca87d50ca2106434e8f32840f184c17082af0e820b42102c5e90bc22a2a08cc97b023235cc79886cf00b6131426581190c423c2c79886cf1dd2016c1e38f2517d617b479a8f19054a0f642ea839f1df6079e0fa8d3482ff2cd40b887650b9104660f38f191312046402d817f1e6104666b9811902ea3cc40f38f190c22189477483c71e4a3c2c79b89891e6a0a9402d84e7002a228c42483a11e720f4c095820503ea19ea102c027085a39c40f8c46711bd079e0f38c2d0231079e02d8f311dd20f1c7928f0b1ae604640988f350c4a0f6415281f10576081426584c50c120b3c0ba896d1e72081c0fa820903ce0714066882f21b2212c45f829d0ca20bf47998249044d081e02d8f311dd20f1c7928f0b1ae604640988f350c4a0f6415281f10576081426584c50c06130c167838d040e0bec09c82d1955a190a103c027024610b45d94205854a0f1c79283d91e62234454383c310e621bc799884f10be254414e86e50e923ce20f8c02703e2049c0fa812b0cf505fe09a85d909ce05fa08ccee91e6e3bec4bd811882633cc402d8bea823335cc08c8f0b00b63cc45f58f35054a29ea08cc2c51e15016e7988515023204c478c80170e76016a098c11900b60144102838d0232016c27a83c71e4a35cc1ec91c90996004c17a86130261081608c8f310d9618741028f19002e2552102c11900b6081c1028332840f0e3408c861d078e3c9479b82d100b613d46b988ef10f623ec387872d0263189410386430a660d8a08ccf310a2a016c6168ee90cde3cc46b981190d0e04c478c85ed097a05fe00a817e82631a1c79a8f0b054a3cdc1e38f250262016a343c3c71e4a016c31284f51e621b2c307860b0c9a2514691466f9e62349402d86250cde07d4648466f8d0e3c641e38f250cde3cd478582a509ea1abc7984687878e3c943378f351e160a9402d88f51ae604c631282d109ea3cc409888ef128a1b4443d8f39109623ec14e874d0e2119be79886cb0c1e19bc0178f1885a3))) (q (ReplayFast.packedGroup 6 0x11e0d5891f0356011c02d81bd1e0a0aac77c86590c22005455284e7075e0f4c20c8a5121a213d42a28a608557011c1f48aa4837b011c30891268357011c0d581bd1de23c4c67e8f4d00b6196446d8f49054a0aac3558d7a855707ec11941bd8356011c19e81bd00b6327c17f84d10556005417f854d118a226c484908303f6346c2418a151e1113466218736890713e45288a7f097106f619e81ab037a011a1d3cce50a26332440a41bd80b628541d381bd1e823c3432c82c50b8225dc6ba81f507ef0fdc1ef41bd80b606f424186591212423c55283d307ee01a46b844838d5635f20dec1fb002a2a9427383d3037a2d943f08833007628c40e241bd83f63c547a582c5054a06f21d3c05b11b63d0478686590c7a35d41fb82ac874b0fa4308889509ca0e943b888dd074d0cf65f1833c83d326a40f4871f16e9100e01285ae81fb117407e43cf8c2e240219eceeb00b606ac7798659008e0cf4776822110fa139c00a8aa5179e253c1e984191dce44ec1dd8e6709ea20842a18a60867b3bac2738015154a2fb44a783d30832444c77341ab808e06ac18e89548357011c0d5805b079e100c50a848300161cdc20c86870ca603b4784833d212e39aa241c663055603b4787865307d5100e20180ed0e6e106450a8f0909f21442201c2ab0cb6195c1f5c9091192420c4198732879f016c18e83cf1aea002c1f587371e4e10642018f3b0ca617f485e8c6f212e39ca201c3f7173a3cf478682c5054a1f540de43cf879e3cec32987670b810f3e5ce8f3d1e1a0ede15280c2871f151427a8a68863b184445141ab8ebe3472023c0470356016c77b8f211e4619647728f07058a17046b78b650f9a2df40698e6c84e319643cd845d13f21ac43388402808f011c13886ae85cf15345594271808e1cec0d5804704e2016c17f8acd04ef1964462889b0a9a13e458a84b9071e0312138c277035609c402342c7884222b2138c05b05fe19642a688bf16ca43643e682e7058e0c740fd8d1b1e1e21bc138431d956635da163c4af0cb20b9c5b287cd117e436468f86d30daa09c4155c0ed1ad909c60fd85c100622abc68d907d057e0b1c18e82ab04e23134624914e85cf0b9c22a882285ff03b478a427797c6011e0d5805b008e3d347788f3f04ee3cb479f86591de20bfc7a2841f1e7e196445f85fd215242f44f48c6f1af639e484c83251c0a1b2c11a818f1e910c964b690991c090bfe7818ef11a3e1b2c4648f491e2620cc152803112f635ea13bcf4d04ee3c0a161c0611a610af633e91d3046a381213bc05b0cb2274436588c91e923c4c41982a50062302c6bd41a78e8e0a72023c0471dfa06ac782805b0cb23b840d382771df217f48c790bd057a3bfc20f89e918de35ac734909905860a543048ab505ad0af67828659121223645b2884f10660aec32f8d1f0d961e6c22e8f011dea1f0435b42779dc20aec782805b0cb22d944848833109e236413b8eff057a3bd213bc2bb1e0a197c68f86cb1e023bd4152881513de32820d3c0471dfa06ac782805b0cb23b8413b8eff083e069c77c85fd231e42f44f48c6f1ad6034c73442c3a13225b46fa41a78356069a15ec05b083e19645b288bf0bfa213c85490bd057a18243658f01054a1c240c742bd9732016a0d3cee104ee3bfc02d841f1e0a3bd44e8881521fe144c01486090d96173455881a71e020f3c1b6836f0ef20a9465384e105722b0a13bcf0500b619646228c410cbe347c3658f011dea0a941db8ef9117e2d9486c884f038e08bc37782a50cb222fc86c81c7038a09dc4628917057a0b0c2688483064a0bfc02487050ea5134616182bd054a196445f90d9038e071413b85fd231e0f5c43e88ef11a2265427d870709a2115c4058048876f197c5d18c38808f06ac02d83b70576011c7758f410cb217046ba85fd217a22fc854890911ee2d943e68a491e4e078c0fa879d1e76107c63783951ce60f4c64c8dff15d6434411a83b309161d1438840478356016c64f805b0356262415d8715119e25ec464884f1212420c2e0805b1ada348c30486cb008d233e464884f1066242484182bb0b82197c68f86cb119e078c0f281f504ae2c0c4ea84211bee380c1528ca093ab22fc8548b770729233e6b88d6d13aa35e43e0c2a504ae328238ac8bf21520aec2e0805b1682144c38a86bf0f82233a5a0c90911b20aec2e08d1f1682205428984550e2a2bac69f87830929262677986590bfa42f445f90a916ca1f3415d89891dce079412b8b810c121b2c7778d2b1dda107c648818e9a573bcc32c8b031a1237ca5c0cb811a3f18344804c51883e31ba5d9c6590ca63d1a556c61512010ede0d5805b155a0edc7a0865916ca22fc3e690a914923c9c5d98f3b083e27a423e4bb39e4e3c34162879d83ca095c22e8b030f3929265b287cd106619645d9865914912ece306865f0bfa00a45d988ad083210846ff824b1606156c34c86c304dd2ece3998d7505ce426422a879d95d637fa1dbc05b193e2ab43ce805b076e24248418d1f18a2348c30486cb1765348e48490831a3e17f485e88bf215225b4691801b173234968e98e009a4717f485e88bf21522e646bb4d1f83f6346c78489251e1d27564ea8d7c9a2b354c5e48d3e876f197c306860b0d96197c2fe90bd117e42a44849083211e2ecc1db8c5196fa3142650c29d038e) (q (ReplayFast.packedGroup 6 0x2b9c02d86570056016c2fe918f115a10845a88b2101da0f4c6fb800d0db6094c4f890b91961011e02385431e36007c02d80bb1e4e19c4161805b01763c9c7a08c6118ba1c0432f826d1ce62d8479e845f0cb2268445f90c5139e42a42a3854b08360f5c27f42c380b61b3478686630f8639cc1618f2707163cec329841f18de221485489e91aea083469a438b8d9a0e2a2a1c0470232007a286ca890772132c43c84c711122a62268c45f1342431427a854510390ffe84789948233145408c42f588423492096c0270cbe09a45ab89190085044685e8ba507fd011e00f805b025a04440238f3f1e363c9c7a086590bfa463c85e82f51e76107c4f48c6f0a9235d217acf4109a23c9a023c111025a011c00f805b05ea3c5c791850d1e3a196401385fd217a117403691d31bf114367908f231a3e1b2c78f8f07054a009c22e88de89cb0a9446f42f5822204b4023801f00b60bd47968f4d0cb213947a2841f0a1a39e463790bd1089143620f82690b9e11744de8d7a89cb016c7a686591e5a347c3658f131e920a9400f89091192423c41981c503ea10b467d8995185a35ea1cec45d13290bd602d82f5176613941ce85fd10fa463c85e850d083e27a4637805b0a1a150c2a4c20d0b9e10b412b88d70689150e22e806d1a29143622e8345132a095c2e78d76873b3ca42fe918f217a009c1ce86cb173113965d98f471e5e107c2fe918f217a27a46378d7d182639ea17ac05b1a3e1b2c17a8027073a134632c85fd10fa11741a28aeb132a095c2e78b031a7d0e767848f2b054a2d9446f883308c607145cf8e6e85eb016c78a8c9f1e960a942fe88bf217a43640e281f5004e10b473d84b123a6381a15ec45f13290446096801f00b600ac0888f1b1e82196415e8f3b083e22b405742bd9e82196479f8ba51ce6118c1a28aeb0a85044600f812d008e044479082f51e8a016c7a686590056284c46986e31e921de415e42f580b63d3432c8ba51cf2016c231802b085e0f4c16f91d31c09044600f812d008e0bd4791839d1e3a1b8c78f8f07054a04441cf439d9e46007c015805b174a197c736839d1e3e3c1c230c2a508c6237a17ac01f025a011c230805b0dc62ecc2fe88c9231e20cc5488f471e860bd4787439d8d960e72230c01f025a2e945988513102a10bc4e988e507a62a2a1ffcf151cd6118c25883450f0637da17ac39f054a0ffa096c01f00b60bd42308f1b1e4e04b479d8653083e17f485e87c318de39ca096c60d00b604b400f44618eca2544387805a85eb007c02d802b070e3c6c17a8f3b07d3194c5c742f58c1a04b61c587c31ce6195c2318aeb139e37fc20c867a808f007c02d8ee51de23bac0238ef30cb204b477385fd10fa11741a2899504ae173c6b4412d9dca04b402d8a7b1dd904b600f8ee5008e3bcc778805b174a399c0578463217a0d142588257160637ca023cee50e62016a00fc01f0e76134400f873b008d015622e8822808f007c7708ef700b601547828659008e3bf436784fb1dfe107c0968ef905ea3c043bc8ef5054a19ac044822f1bea0fa4265800d098a131c286857f0a9225921f4d09508c21b9217ac4fb1dfe0fa4847866e825b016c20f8f050cb204b202ac055003e1cea02ac01f1dfa1d2400fc4e5003e011c02d805505ea03b433ec6111e2a3c2432c89090bfa005484790bd1152426c735451982e228fc2788a2d0d0230a2272c01f09a31844023805b00aa264c7a08659121217f484790bd05ea3c9c063c0151152031a02ac6110315007e02a8935003e0154023805b09a20bfc272805b0a9a19645a882191599139602d854d0cb203b45a885010052474c2108df689a30bfc32c860f0d8e22fc85488cb0e4e03b44808f0e85571b1c39c81530a321c8210cc5fd231e227459090c507662c6a02ac01f008e0aac02d8f230cb23c6c3678ee509f63c7478382191e2e422c2fe888910fa01546b7845d153601b427a8df909a2132202ac8c9106607ec0e282a500aa3c7a268d0990a8a43cc73642ab80b6007c2688bb3008e13947758f3b083e0aac7938f0d0bfa22fc8c790d9119627a41ca87271aea0f4c79e82a510e50aae79d8bb31e1a0aac1f88f3c8557422c15585fc89cb134400f80470cfa139202ac6cf0a2a0154264467d8432016c334805b17663ca478788bf21b219f47a182a5006225ec6bb467d80b62ecc2fe887d0cdf2a6c27a8b3489cb1b3c02d8bb309c9134600f804700b6134427d866f1e4d13ee3678d1e89a3183432f8d310d9e3d0432c81530dd200a422a83d323a60b7c6ff43f1854a22fc86c803107e235d210cc6cf13a1007e00f821912690bc600690b88433011c00f8be304321ab43a6805a8433016c32b83890cb6016c2fe890911920bc48c7908310661ccc5a884cd01da2c8451b8d6d07a610841ef8df704360864125855b01990bc61988a6f05e108ce1528232803f011c02d84d109f63c6c7758f3d003e3c9c337867192463cea337c60d0cae11744848aeb0356150e3c18dfe803f1b3402d838b1e763c3415286530bfa2324419801f006235d227dc04712a2449c47a866f0cd2016a272c8bf0bfa42a485e8b8089a3011c307818a87d3194c43588cd0e4d0cf620f8653135e132c45d91af0eee0a7c423417f8a2a05fc26442ab90ba463c39341bd8c1e311c274827b0ec230a20d5c8d91741) (ReplayFast.packedGroup 6 0x15c45c9440f9322103c282850f183d1cee35d8f0c81670c5422c807b0166021c0b1473189f222f2385ca03087e15dc5068661062a11644d5898704dd1c1e38587070e2b280c416808700f51c1e3838be30e16198438a843b21f210542b5861106f51c56383870b0e62198407687148e6303b45788f088e2326f46c0470b8d261c1c5f187110d561c2a393c64f1e891c7e0fd91148e231a4c38f870b0e0e24d433080d301da1c4238fc7070e1619842cb8acc8e171a4c38580ed0e0e37da385c6930e1603b438386611cd625fc4e580151ada3c3c0fd80c1046a2c2c3ef87e9007223c41e9841919ad1c2e076870b0e0e198434987159e0e25ec388c53b1ad91c3e22983f98bbe12021b9c3f90cc20dca385c0ed12f61c1c38586938aee280c18a845900f6059c349819b16451c2e7358f091ada37dc01481fb018209745e984550e13188c2d94707895e1bc202cc389019a17e402c46f181d21bc2337ca6d04560a0c137836d190d0fe633783f88de30804378470587b201322cbc6230b2d1bc60758f6287f32484640420184022f241fc46ef9baa05c46eb43f981d203ac10083f90d76198418d8fe10a7619f2371c87d16151abe4bd8d648403080435580eb04020fe433086bb01d21abc069853b1b491a6e71c81711c6d080634d820101d203ac35d8e328403080407480eb0d763a8a100c61101d203ac35d897b13961b8c6d29001105620c40fd80c1046a1f743f48039040223c2371c9cb12f6400450f8da48d371a6c357c0e901d61aec7f046ad81d23a7234dc3f912f603ac330853b0d761a1e0748da48a770f640268b0a813707ec4ca83d901350fe607583f88703286411443738c4617c42f4837319120e0429d45ff8c9e23221fac661032a11045bc824b0ec633b213fc661002210ec308827e8637004421d90f9082a184418d83aa84ff22c41a0827f075615ac1fa81ca87f30fe431185fe8cfb25ec6d2448585ae12141bb88008cdf11c42b5912a8bff1aec19243f98d760c9449883f901d23a8c719825d161e36940fd80c117a6115401485b287f3227c378438b81d23fba192c0e91fd908061e98b1c8233151426290c5099611545198a86818f007c31286210c46031c08c8f031df2016c3dd8efc8233007c0638d1d0c422554311811900b6195c22e85fd121221f48418a9b077213e41e98f0d058a346c2e081f507f1031e00f86230c4a181c2ff805b064a031c77c8f0508ba02bc43e8201005e3bda100c9950401031e1c5801f064a181c2ff802f00b6031c64f85fd217a21f4303869a818f327c31186211e5a3cbc78b8f09058a07cc063452b90fa42f4295452984ba1252230c06f0c710e2e192801f0c461884312860700b63b847798ef11dce1174057834510fa095c12e8a9b1cce13d40108961098a132405e81a521a50c9600f86230c4a181c2ff805b064a3be4017845d0cae3bdc57585fd1bea21f44ca88a51ad50c9600f86070bfe0e2c017862100b63c8431186211e5a117432b86070bfa21f485e8a9b132a13d46bd8b59064a15143738e7882d714a41c7816a874b09ec1c78bea8717016c00f838b0c46032c30385ff074a00bc78b43a58cae24248418f09058a2df4063c5c10c0e031a1c5c6231dce032e32b80ca82332b3479340cb88ba17f4862887d17e9031e4b68968808f0f64286401f808e007c1d280cb00b604641c584610d5e327c30889092116423c44480ed018d1186065805b003e0e941c5867d008d0e961d280cb008e016c34386ad08c2184464f866e8d5f03b479344618d5a1a1c02380cb00b611847968e791e9a1964308870a88c3007c01380cb074a1abc3568687008e184402d8c9f11b611843858e7b1cee235c27244619e5e3cac2308e6e8d5f1ab434380470c22032c02d8ef31dce399c32c870a8d5b011c5d7801e8d57005484d4687808e0f1c00f468186d622a21d2c01f008e032c1d2861100b61a0478a8f131e1239ac32c8b1f0e163c32340c01f008e032c1d2805b0d023c547898f0901fa3c32340c6710a9318242f643a59622016c0158acb0d1e1dc42e28011177a3c547898d6d1bee1e6c340854916d211fc73583a516da128406085cb13051a062168b0d08de418c08e879e8197032c02385578d9a198c4db40cb8206011c00f805b0aae032a338c42d161a09a416482cf0be9032e06587c30cae1844337c0ed1e4e39cc2fe801510fa42f4454455780b6007c02381030e7e032e0658f091e263c343e18e6b16860f3e84786571211032e89383cf101a194c73580cb1e11040e00f838b02050f3e36883cf1e1d040e00f80470cc6040c3d98549805607a45658771093e32c22a1c4e7098a0e3c890438b819e0b54013815319e2173486441118832155c53040558a6a1bd2023c047126a016c08880470a8603b402a8f148223150c023805b022203b44918f0e82230e2c0884543808e044400f80ed01763c22088c0470a860442021c65f004609a45868b0312320a540214543803e016c2a1882f0d5d0996011826515e9150e02d86af0cae17f443e812d16862062088c047159a011c088893485eb07d420d42c388c6208a088c2c3003e016c08882f48837293c45f82fd21b22bfa17acbb300560bd2088c0470586007c02d86af05fe03b408880ae85eb17f44568a1305e90b0e023801f0cc6016c573874d0cc6)))) (q (q (ReplayFast.packedGroup 6 0x19bc0598669018e03b40fb8459064225fc6af8257136107de32b83211d8900fe01f80050cde02cc33480c70c2203b40fb8b2f063a116403d897f04ae08bc4a48dd683ef18440fb825d08be0b1430881e514ce2a8441d83d3031242f418a81670a8a2c7420241f79146116403d897f04ae08bc4a48dc88383097423380a58356242201fc005007e19bc0598669018e03b450a80a50c22198c1908c472095029650a82c50e020c5422c807b0642095c11781e5106a1f3486c876112fe411c6df880f03f60704824403f800a19bc05980ed0c22228c50a903c800b07dc052866f016619a40638005064203b47584005816619a406382c1007e116403d83210f5a095c1178ecf1292107c6af800502f2441c09a84cb09760a7c8d7403f88b201ec1908257045e252401f8d5e858303b433741f7814a19bc0598669018e0c8406ac0ed1d8902960598669018e123433780a501aa0c543d6832101da40ac00688a10a8a470c879901681ab198c18a845900f6052c4c38321045e095c00688a118fe158c1ac80cd026e12ec4b3894905d20ac46d884f30a621762052c48d0cde02cc33480c70c6a198c18a845900f61eb40a589870642095c11780ed00c202940e381c3155e0a7c14b81f501aa117c533858907a60f7c6e940d580f608bc22c82570642198c37684bb026a36fa052c25700ce20ac418908f0fde420c3ff845f129207840f285bb10ce028c05281f705820f542da80d48fff463c0068c7f06b203348e18137208e2fa44b34767833631fa31ac0b30cd2031c246866f01da198c18a845900f6052c4c38321001a228463f8257045e158c2b78359019a252409b8dc90976086c00d82e90c6a049a246c66f016619a4063848d00f608bc22c825706422524076803f1a99123633780b30cd2031c0768061101602cc33480c700f608bc22c86630cde07743b3827f007e36cc0fd8c47091a40ba376cb0f188e32146ea8dd7054a1bb201fc007026a006c4098a1704361ffc01f81049017116412b807b03ba1d9c076822f1292372440981f518a501961ef80650bb10c7e210831f03851d9e2ba87ce8ddb071c162899c8cdf1bb40598669018e0774331831508b201ec337828304de0d6463f46ed8dda02cc33480c70ece195c4058e9f148a20644068ea31a0213d455548198cae183432d81dd0d9a18844db8e9d08b21eb43e782571bce15140d5888719b5203632b88291d51202e32b865b1212232484188330e662c3c6ac47cf862a1164645807a8f3b0c5440784588ecf077418a845900f60a0c137835902ce151450346ed81663a8437680b30cd2031c22c807b050608bc12b8315076207741378a4506a60d640af817902d238c43f688631b451bc64a48da28ddb02cc33480c703ba3fac014831508b201ec001828304de0d6454b8a168d5b118c32546698f3a1d9c33486f10da21bb42f686ad0da214361ec850c8f8313d468388d08a1b117432b850c8f3b19a4074897b1ab11bb605986690dd91d9e37880b30cd21d9c412466992f61bc405987c10cd21f3c36881fb0f391f3e05986f112f61f0433480e90f9d1f8630b802e8f9f07ec36885ed1fbe0ec459e8b7321f62652334c0e90f9e1b442f68d9f00fa36ac31089510cd2369a3e0c97b0de202cc3e047cf81d2368a3e0c7c103f61f8412e84630f9e2dca3f0c0e90ec91f0607486d10f811f3e41d87f3217a02940a886e68f8327446d0479d96e6082441d84f5217a13242a286e68ee342a45cb47678da227423b2c6d113a23faa3b1c25d0cae41f22cec76d0b3a1e5a378c0eb18e602cc07586f10e7e1d8c07486630d9a18844db8fe108be097432b913d2002107c4de8b9512fa369444384f512f21fbc594476381d203ac37880b30e7e401403ec65700f91d8632988c880fb242412e845f211e420c46c886700fa29523afc65318a11d36233825d03551bc607586f115e20c92361c26f0d861a5a378c0eb0de22854192474984ba1d1e32b89b08e7f03a47fb470b81da368a378c6f10e0f03ac85146f181d203ac71980e901d602cc75180e901d609fc7fb440f820a1f3c08543f1896244c45b9427f8962195c85d4201873242ac25840b38d7602cc38383f10402103c7be83f51f22198413f90991ee2361c23ec3d9009a2112207c74704031c1c05983f103ba1c2c10043f181661c1c34982018de23baa059c3f101661aec1f88bc904021c1c1f8847d1e36103c6ff86610c22311c79f873f03f6346c41a90d91396287c79d447d87e20804383847d0e923c9a23ec6610a7611f23a4c3f10e8f19842cb440f87e202cc207474581a63692059c577140626fc05986928e7f43d46ba447d81a635d21f8c6bb07e2080438381dd08fa1c2c739447d8e0e08041f881dd0e161cfc330847d06363c6a23ec6610e8a11f479347458cc2014c6ba825d1a5e0a946428f3c8e7f07743858f0c87e31a4c1f8473b854a34ba2b8c235063e287a1f8c20107e21c1c20786bb0cc237fc78d8061188e3cfc4e582c51e7608d488a897f03f635d21f8c69307e2080438386bb0cc211f629d847c881f0804383873a87e31a4c38382010ae219840ee86bb1e4e39cc207866f1e76097417e864f190a3cf41f882a512de3cfa207c40f0cc21aec79384710e7e227c56c473f913e2772207c40f1e4e1c2601487088ae308043838f0d1e12) (q (ReplayFast.packedGroup 6 0x2040c9852f9456197c5e886410a5d0b6605e82d91f62195c2318af115d6389216cc3fd00b20b6404043e99876057a0c9ccd307d2195c015862b03261ef2289c30904490fa6015862b07d10b66289802b0c56195c23191d305b115062318aea810302f47d88f710c5600ac32b85411d6210b409681f52056474c0408e3e8a8302f401584630a2640ac8e988071c7d144e231862b0cbe2f44515852f157a099c06689070312451c3de44b58cae12d223bcb7d22621ab2237c4f5052910be1628ac88797108c06243a78bf229b21cdc42101890e1e18a845900f6198c3ce8c8311da1e2c324434b81da3bf21a1c0ed1f6106de0b481b6865303341338b568607118c3e342d98bfa16240c9c0bd058e39620c8c623173a217208cce851a1e3e4205ec5130326009460580bd08e606443c783cb0c0e0e6c26240bd817a046416c805a817b302c289819313e602f4315830304a6274c23b85410aba072a16cc193004a43dc6058119070e064c01282d90652188c4e88815085e182422a83d301d23ffc7fe8f611b4602bc1a281fb0fbe095c01c8ab1017e16e2194c11901d216647d04119865204640ee83fd181602f41d3811903ba302c05e834b1e0e0e1c7f48553032600942898657218a11541a1434b8232077460588bb017b064c01282d90a26066484d89f313720bb416b837106a60d2c05e85b90b1e11bc07348bb8dc2112a3d9c02521ed112e1fe80588233112c2cc838707fa253408c444b8326112c3d9801721711ece22583870326009416c851311c63ee47db8f9d0c46227c4e9881514f211542ae888d1ded112e0c980250fa6112a14ac9f313720bb414a82d68897064c28983fd070e166401282d91f723edc7ce8623113e205438c84550aba22ea1d3c44b156e0e9a2ccc513032616643d94987800a3d724c1ccc316dd25fe5648dd092d306040b24965801e29da4b0c6571f91255632b8bf6929b195c32a8fce926f193c5b149358b121fe422a83d318191b6638686d9053924c63cd8fce8b47168c358491f8842113248ec24307021f2a31bc6650eae1f141a68ceb0c6d2406327852691cb0c8446ec0e900b5223e0748fa087db11ac1f686da88ff2b248144089854a1de40444193a38600040c986230a26274c40a847f11ca24020c9c6bb0002144c0c98607186e2204262856506aa14f462d88b311ba128c1e54835892624742d941938002144c0c989d3085e20543048471106a15cc44788b2923b095c22a834492032edc2e68afa91eb30dc1cb48f3858a07ca46bc0e91de5234e367860a919f03a46a948cd8ae609ea465c0e91ec1231e8408b7c9177223406345a38d72168a194c657023300a428983290c0e046426442e1855e0b82456c463143922861fe88a090a3118c12e885116f9093e12780409143196461848958ca61964806488f8a820d5219ec421067921ce0098a38872f1b2c55643298bfa463c217881507a611541cb832921891eae00987aa901f1d0414944fd8842203a244c48909f91ffe36387fe87572d9c1d5485d87da27c20ffc43903fd0a0625088f283fb0a040fe484785ee253241acaa7111d0aae31182aa82ff1b3c0bf467b8c0619ea417c02919e107a631181e88b4f188c62743358b4e0cd229cc65d15b10e6e29c839a8a7f178429f482d8b7a2802414c00119e50b6636782d889f7188427d48258cbe33e240cc5731751137e21b84de901f1964532480d850a2b7a002c1bb0009202e33188c68727180c1c947ff8c26297a3e0c65f0a5d1d860748faa8de3178c49b421b979235320fbc657216902b6190805981d2031a002c6f100b200140fb80d3043601ec117845904ae0c840568949195e37523a3c62101490cf645685fc815b03b410d4059800a07dc069821b00f608bc22c8257062a0c8405680590de203b44a48db30cae374c19e891d1bad1bc600281f708b201ec069821b045e095c19080b312921a1a324c35d0ed9086e0fb807b045e116412b8005064202cc069821b12921bc46d285b58cae1174295421b800a07dc069845904ae02cc10d84031b421d1c7f5421b800a07dc069807b045e116412b832101661d8417886f104361d1c6d2421b8cae22fc86c8aaf0b6a367a09fc007043604fa02cc45904d61e2402c879d0562211a056c7d309e228fc05683310c92057a052c65708ba02923b2c64f20c91d864a48da08ddb06644f988ed027617e2371c575199a2e32347c1fb023d1a1e0768dc88cd3108471a45b59a8a12d621084b48a572424862908f096e0ef218ed08321b21cca0fbc0050d5602cc06385b5063a1b440fb866301d23f7c4bd8d9f0cae11742958b0a83ef0c7436885b50166031c002866303ee19a407480d317923514368866f8cae25b2334c6d10cc607dc07480d31b4507de58581f7231e1f0218ec31d0166031c85186630b6a0c7405980c70e7e25ec0748da5161621f41ce4511972a444c288888707a613d484180648c6b17f443e89948b6b19a41c380050cd218d405980c70b6a0c7485186630c46009434380e90cae0bc458582c71c6519a605980c70b6a00143348bcd0da203a432b8bc912da38ba334c31d01660c94063463581a600122ecca3b1c6916d605980c701d202cc18e87651fed12363278dca880b0044347431d81660b0607580c683ef1b8c477403f864236fa002c03f000a) (ReplayFast.packedGroup 6 0x126203cc19921362e0c3cf84a100f211e42b4918885b30ebc052402f805e0b647b7899301490b6601780a5076219940ff82d908f507fe2b98350805f00bc0ff8f6f1ec23e3c7c686ab0fa63a0c013898883ff02941d882d903fe3d747bc8f771cfe03a40688ee5102e3d42017c0a5076216647b78f611f1e3e347c480610f361f4c27388db005e00842e384911f161824027897115821de45b84599814a0ec433282d9043211ee5fc8407802a139c3e984df0b5a11ec2b28a27080d0b663558f5d01d205f477241ff85b207fa290c65f0b310e5e3658397110215642b287a303150a0e64b8316843315cc54e914117fa12042ef858b06fa04660b0817908a5036e5678632814b148406d86cd1ec63a1423382191f0e029407480c7062a116403d8257045e0a0c08c826f06b20d4c0af8c7f10c605a470987ed1b0d04662908817023102967c384671ec616247c8860d10aa188407480c717a21c3c7ab825d014921567ca8f9310ae03440638f57102f2f4438742199ec6086474284671f2a19544bd86351b0d142e285813a8d9b036c40b86cd12e203b47b0884d8cae14aa40bc0db0a4203b46078816846f0f6411b48179cfa119c3ebc5fd10fa2654320474784ae04ea2a8c629004e1f5c0938551102d1c3e515832888df199423746ed899a149a2fac65511ad11be12584411606286415442ed89f22682167c34122562ff4387413b82ea18943328b570bea2b4a06dc13b0a423d8c06d82191f0e0b3c02c866303320c5422c88ed11ce17e42a282cd10aa26a47c842cf9ec6086402c8f630f863d5c7c982191f0e11740cc831508b2057c12b817908de32ea10cc7151759036e09d852104323e1c7b180db00b214847ca865508ba066416788ed0bfa21f454d899509ea361c4dc86ed059a0b4c2dc8229051a0332167c65f12463e4206dc13b0a4208647c3845d1f2a3d8c7c98857018e066406d8f57058a0b3c4768939078613d44dc89f3052a0bb42fc8b0287870f0c54d42cf8cbe24e206dc1991f0e14841d88b6b0f3e128423c85c50b7e26e447382cf05920c240668a2b01b63e446c38711883e26f210cc6651f2a19542fe804d07b2034c6c3413b8a42264407682191ec211743a38a5d0042198c0cc845911da17e416689a902423d9409d841f0e211d1e3318f6108ba0ec47b484f901d6031c18a845906c2239c12b8f4f0ade213449f42199ec2195c3a38f6b0a9a08647b3862110aa2d847b2485588ba211485e885493530e240108459033217e409b8120933b0b3406649918cca1484076869f1e9e02cc607883d8bfa0134405c3d901a6360234fc6650c4a19c22abc611075514862908f5d0a423d8c29085570d3d1e2e2a287ce8aaf1b347b087bb0aae3da2366c71517e51a7e7b186cd12aa3dac7b0854d0d3d1d1e7b58f6901fa3d82366c6cd03be18847a789cb0c22265c484874d0d5639f2366c1df1ed213e47b586ab1e9e1e2c73e432982ea1894194463390161b2469443718c6e0956641825503520dc418b4521933e148441e86ab01da3e1c74281df1eae097430887468a4320f4290899f0d9a19944db4521907a03b47b88f950caa1aac74281df1eae184431081c083ff18cc29081ff15ae12021b6c66506da0de4137891892e311742338e82907b267c4b8899103be01644c880ed1f263d5c7c386ab058a117432b87cf1d0a29542a2883c932302cc38a81df17c11c5638a869292e325c44cf48579f2a3e4c42b8f86931303447aa497181da3e547c981df1eae005484d80d11d09213615d884c92a331dc895856d124124b60108515125a19d249ac3d91267242484783bb1a162a1a47fc8ff05b903465be80d10a511e8e26d87a2922b18944a8404788ba011c6c044119b1a0f6488984211792386a149c29308210f4666684c6819f145406782dd07a21f5a483c8970991206627a8b5e823715cc8e98179138e05842c5811b0ba22062481c4cb0a8a052207cc51501f219d20bec573199a46244e384c3098e05f430486a891ff15143a548fd8cba30121fdc3fb142122ee4818394882f009c16a8417074122a60768f6090bb13e43c5484d8042066465989b890230f640464543a266028a1d7c543002a139c30183af10220eb240ac7f10fde21e444388a8900f11b455c47bd802a2a941f183f309be072c459850f14c11e762738bec8f1f25ec6c6478b88ce09741f2452988ce14a2397c467214d192600a843b02f2312c397839121f212ac3008a7085b310e426f82d88b3316645bc464192f63602313c4dd1165166622081950496163e48a8cec880f31dc64784d912410dd626e850285b30dd43194237809a17f210dc419031d06468588196802310ec00884e7137621320c5c65d08da307c209403588ce00d20a9c0ed01030ff405e819300c200a48e987d31c263dc421080810c4e062c0a98b531265020604081dd017a064c1fe80e9018e00a43e98f7123a6384c2108f93058a24d47c8821b1d0a0a5427a865703223e5411b88fd11fe42f43e68971080d06460cc889f03220c5453c856302cd086e0c980bd00523e4c04087d31ee2474c709842108ed064e50a80810c462c3c32b81930d1e02f432b8db31abe009419e821a8327195c587868f017a36cc01491d304fe3532040ca15017a0b64601862301023ec432b8af1067a3892040c3fd00b2))) (q (ReplayFast.packedGroup 6 0x6dc039411d81d203e619086bb018d02e621082008087017c00f80f912bd007e3e1801e80470b240f5401f8172017c05e80231fea3fcc7af801f0cae0ff4021826907fa031c312855305ea10b2011c023003e0ff408e805f003e0ff42e2402380be02e400f82690c4a008c2e78671222218246d6850d1fd1047623c80c68173017c00f83fd0e21008e31286710c12017c0c8801f07fa09a42e785c50046457405e80b903de069408e857f09910d861ec8a94825b1b2c572401f803e1894096401f8f86007c34f805f017a11fc525908b11924474419874f1ffe3ff4668879b0ea60bf41348361044a18141178b9f03851d3e52588c910660a9413481c7038a08bc0fa82290c0a10b239fc02f1ebd007e00f869f1ff6017c388c0bd00860162341c3d91a0220645c6401f8f86007a23fc02f1ef5007e312847f00be1b2c307860b0d3e09a42e7864d00be02f42e2801f01d23fac49a8da28b8b02f4021447f8c4a1a7c02f8b0d05761aac8138b4708fd156e074801e8a9f40840408fe08707158c1c189688a23195c82e448d8c9e411a23dc6570c9e416a225c6570ec9104632b8bba8787195c246405f8f86017a1bcc0eb1ad90d1e22e806c864b1e2430a86c9199e0e0c5ec417b82f60592160c56b100d099662a8fe680bf017c16083250c560d1c06382d906f209a421681f5134a1cfc0408264873b4184040900686f30b041a3811306490d1e1a383258582017c011869f018e474c16c87d3073a0c94845888906f10e7616c904d20c2397c684903086f303a410e8ff6868f18ac4fa42c18d3e017c16042ff81d60bfa02fc02323a6034c02f42d98cae1954830411382263d8a052c0a51ef9099680390050a9e106a106d031073a37620c8c62504c9039e8538dab132a3f9a05cc5eb131e039c05c418d91c21252089c0811f0d0376012866508e60634416811280f311541e1405f833207ba023c0471f05012e0c88952808f1954521404392be01e40cc879f03de012c06e8607085900de0608036805f0294017804300be195c368820d008e0b647a7801b0a22024c2108e0a85b3083448a8410841b0c84225405f814a0b64021c02f014a010c1a383791ed639f402f8e0b0c82195c22e83d9132a1d3c89d88791eca1064531865f1606092c12b86b50d720dac34c405f8cae11742588421110e44ec4be87ef210623641e983d909ea360402f8f4f115a29540c482bb1709017e2e7820d003a095c0518495017e3da407c805e86f30d1c021802f014a171423d865f1606092c5bc855b0d06286413783790d4f30f45fd46838b8a11ec58182570496197c32b845d145621043d18683139e13441a2841901d20efc778468381d201847798683187911ee2e286570f421a9c23d89231eb203442688f968d4f11744bd8e870e2235522e2c5c50d4e1dc43b4865708ba273c48484d10842236470485291c311da632b845d0ed11dc61fe881700b11da65758de28d4f195c7458e1b084244ec1ec878e8b8b195c22e892315d6385223dc9231f310f0e1a28f68868f010c1a38e7d08ce303c3eb802e868f010c1e183471606095c05283b111063e3c4b884fb068a3e321a3c3c3008600bc052847b12f60d1a2ccc4190902171445f877109850d1e1a385991d063d5406884fb1f19166632a865f0d4e1e8c31a8d7f01a213ec6c5434792f63a2c2338d8d09f6265487d834688f70f0c021802f014a166432a847b12e213ec7c68909068a423c12b89950b9e361223dc02f014a30b432a865f0d4e1e8c45f85fd134242a423d84f50ae645043b484c28f4718d46aa46a788aa119c54e86a68b333e3c7458e1b08ce16646168d8c8b330f644ca80c110ea21e407487db0fe23bcc01c80a3186e2b521e1c97b132e010c01785990f460f0a1b8c36d06e116662cc8e82878702941d8866504322424847899507851e8e22a846712e231dc7438d55083224f442245999f1220446c240b58cca0862021c02f014a010c22e80b51ed610442cc8e0b21322c0c6c08257132a21e453184fb092a3da22ccc65708ba108440591028823248c7b240b581a60084001802f00861e8c2cc8411001a029427d802f014a02d46c58e190fdb0f641f2c421222502d6010845d07fa0ec444680c7052a066427a850f07ca095c4a98abb0169104606984108b331e8c02182691606034c2cc44798aa61d2a06ecb6b03320f442df879f01ba11e23d1c043005e034c5e4865708ba24242fe908f217a26546c4806d1a8116661fe81ef03320162021c02f0086303c2cc46cd87b217d602680ae8b333d84332883c8087166405280d3005e2f242fa89551f1e36140218f550d9a24d4367829500b11b3627a851511de3e3443d82c5158d010e31280428beb197c01780a502fa11ec2fa85fc8b330294017899701a62f242cc8f891b0a38442e3c845231e16122ccc0d30cca05f42fe847b809a0f641e1c0e91ad10d1e7cd8b7d1eb500be052802f06422fe401780a5075e029416cc3210d76232c06341ff8cca07fa017c02f07fa0b647ae8059005e0d1c16c8f79014a195c1e184d11cfd0f0e1a3892d01490d1e017865708ba0b647ae8f791eee223477283471cfe03447a8802723a6383440b892b1ee50d1e22e8f5d1eee2234772819901a62f240f78f51052a0b1427a83c283df00841348b830f3e0d1c25081ef0c0a) (q (ReplayFast.packedGroup 6 0x2ec0c08f9282c702f404f801d01da3e520a1c16902c5040e006829a813f094c08181eb1d3e007404f87a11c5e30b46d08feb1fea2cf41408fef02863f7425890bd04f9050e32c801509ce443c37f409f84a607ac081801d0f4230b46d086651d3e38bc060809f0ae62a748a08bfd083209f43f4848100e6162c0b48160813f30b46d08e9f1c5e03047fa8f09080e3f740678ff30f3602bc3f487f303223fbc09d870f1456095c133824901be027c3c987c502860cb449d429b92ce28d40d7427d815e3fd2129c10303d600747f68ad11d3e3fd41298feb04c32cf44114253804e1f4c7ee8e9f23a630b47178da104a6109c40b8fee84a7030433281750276224c12b8261045e0ca447888ed0fca06244e042518832155a0f5c103003a07ac76180e91cde03b475d802723a637ac5078ec1183230743e98ead0caa02bc3cd918f217a422c88e82511d72108466d896d15d62a541cc85470d96122475f8ac906ce0a6c36b875284a315cc332912b02920d4444084551d7e1394760420b830a15f20f5c97b03d603a40638103003a094412987a10cb209f40ef82b50416205c724420b88c61964575820b20310ad623182811a1e38f2140c06d211a23e213ecd49004e1f4c2a08dae84a736f401387d323a6405472280c1015e1fa40c88817207d094682280270fa6474c80f827f1c9d05263658907029107ae3d081ea840320a42df825083d7040c00e81eb01da03a43128665025a05c4616904d1c8e36fc793904b0182009c09d817504ce098444987930652037c488821f067204cc3cd8a4f0532256a0f5c0ed01d2040c0f58dfb03ce391a0f5c01d020603a407681df03d630b4030862509ae0804030862509ae03b407486cf1b7e405c793813b02ea0e84133826103ea033456e8bd1208d080633286d3040228ac06f813b0e1e099c0fc8bd10f2635c47958f2d01820a943cd895a8417205c78b4201843219547958f2901123c5a0f5cf2f209a079e40b80b4832308d42138074823b1e6c32a86b28207040c015811d03ce040c08e801d1d56064475083c71d3a1964015862b03d5079e8e98de683233aac315802b106a02ec754411d823a0644081802b017a079c7fb8201080a153c23180bb200a343c1a287832001080605e81031fee1964015862b1c660f1c0f5854e83cf04740c8802b03ce474c00e81030402195407580c7041602ec587862b017a3ff471c854d0182108486083d304a61b6c28b8b6908a20a042bc8972841719541cf88bf03ea082c86c81c3045e224c32f82c31c622b747fc4201961e00ac3158da31a8a19640f5c2c7015d079e0c8811d02060f1c0f3411d8322040c015862b017a047441a80bb200904760c881030c5600ac2d98471092609841f68835017603ac08e8f1283cf0b0c7ef4191820600ac00e81e7078e3fa40c8827f1ffd079e315802b0b6611c4249826107da02f480380eb023a3c520c8d1d31c75040e00e8103032203b405e80811d890646015862b017a03b476a883501763b4a0c0c62b005620d2081c153003a040c0c081e7032202f407681eb0176417a0f5c655017a00ac1cf88c903ea082c41980e90386031c8e9822f1ca2224c56e865f20b5079e587815303d5064605e80ed0739060608183c702cb02f4076854e82070074076802b0c56040c41a862b005616cc238849304c20fb405e80e901763cfc08ec89f023a0ca2081c02b017a040c8e98e5e82070594315802b0b6611542498257017a030405180e900c21fc47a081030a4a422a0b2c97b0c5600ac05e8dd9106a02ec6eb411d83960604184856102c9040e249826104ce18ac01585b30ed62f441f7853f019a082c32340b98caa195c6e8405d8872280a01fc5a109e5007601f810303be02e47f68e9f1ebe3f7408e8da1108238bc00e86bb00ba3faa08ec6bb1fd604743d08e2e823b1b4448a8fef04fa1fac47c40b99fba3a7c08e8feb0322079c6d080eb1e122cf405c87ad0b123fba05cc45904ce01ec00e86c91c5e0e1c05c86290996244449441e78d923d7c0758f0900f608bc3d08e2f070e079c18f41919fd63fc426681911b4202e44208e2e832313347f580eb1e1201ec11787a11c5e108443088f0823b1c545684103807e0f1c081811d1d3a198c6428ea71d4200ac31586571d4202f475180eb0bfa21bc06382c71d4a1eb46f3411d820602f408e8ff7017a3f8431584630cae343c80089cf15d6347c20c867b1c65047605d8663190a040c01580eb018e116403d831504ce09840ba889f065228f43a0838306720d740ce81cb0eda180c2d34103805618ac2d984930176040a01fc03f032203b408e8f7c83df03a47734191817a0644076811283d702f4343412d8c4a04b20dbc0ed202d00fe0ef803e817f03a4793403f823a00fc05f41a5856a17da05fc0bf01da00ac8e980810322394205fc0ed0f42391a01fc11d01d203b4030803f0c562c3c5d380bf0323018462f802b0c56124c2d9810384c22b3c44f83291902277418583890c6502fe040802b0c56019c3a181031b923b1482e845900f60c5406082a504ae099c130822f1222071c06f882b1062255c3f787e90146027c038846906320c1a01fcf27202e3aec38a807b004e40f411784210d5a01744428c67007d017609a80070842195c23184b105be22141e987e3215201741cc80bf0996) (ReplayFast.packedGroup 6 0x431443e85870b5616ec106851f091e096c4ca8cdd19c240bc01383450c4a07ac0f8425b88be36cc5e58bc71bae0b7c1a281eb85420a8c12f825b079105ce019806102e602ba09dc0af00c200cc00e813b02e6018407681df03d609e431486c709ae0c6481042798bfa21f42338249204240c4285902e83d737246ec866508ce0f142858dd682e71b2433187a1078a0e1a09dc13b01da14943338655058d04ee03080ed0d921c543d0847b05c60e1a07fc3bb09ea105a06ac7390c1e23f436383bd077213d41e98b250e420a4a019c0d5006604ec057801d01fe07ac15280ff00c205cc45088bf21b2071c117908b14c6222445f885b08ba1d643a58b9509ea151420c881d0992130c30484cb04521b9412b87770cee1adc34e8edb0f363b620f5c3211dbe196401387d323a63ad46848dee81ff357476483291d9a0a9432a88bf21b2071c11783490a92063475740d5803a035401980ff054a018432b874b0eb222fc484854509ea436484784c9098607142dd8607099607d41e98b4b198105ce68084f50eb103fe00e80d5015e00cc09d814101f20ec4027865708be05043a585fd139e15142c3887d217a2a6c2dd84f50b56147c24784c3103a132430383af03d60ce41248ce719d240dc2ee802715f607c43cd881b000609e415180ff02e6278219ccdb7004e12c48e98d50863f276c53040d5803a02bc09d803301aa0a9418f8329054a119c0ef83390caa23242fe883310fa071412481f50742189401388df204d0ce604f808d102e419a194c14101f10c7e1908027141e37446e7862503e103566e6802706421f4c835902508ce10a2019c01d027600cc06a818181da357c01387d31d620f6441b4033815e00740ef80ed063e0604152803305bf117c32b8d09139e22fc2fe841921b221f40e38249045e0efc6a64033854a117c6d98657117e23242fe90d90fea21f431281c50b7607d40198c9315a5060600e831f03be03b409d8181205a117c28882df0f42396a18fc1df01da04ec057801d204237241ec808d102e416a18cc85304910c1e72c80c11ba50bd600a81e78cae32fa09dc0af003a079c09d429b88aa0a6a15ac3d90ae623441ca84cb083232920f3c3b103cd0a0e20c8455134d04ee0ef80af003a04ec0768eb11abe19940a582318d9a3b5209dc2b5054a0a0c0ef80af003a03b409d80ed04620f6404686650d9a0b1e40b9072846319946ec8655119220cc0ba8231038d04ee8188db3004e474c71f84670caa0304464813b0fea324a15ac28303be007407684d3205a41dc33286cc85370ffc4354283815e052e0a58a0d0d25052e3498a03087e26fc2bb866102960c544d58797067d09f65f587b904f5094e22f83d91181058e7fd8ff70f6e3f7a0a8c4390f3902ee7f187b7201102be05d80af018e19940a88163025a3c320b1c0bb015e007473580c70cca05440ef8f071ada0f64013817123a63c4c27c8467011a17d48e48f0f0a66058a0a8c01d017602bc6b680c702a23c341298f070cca1aec3668f1484a7007413e80c682a33c4473581df1e0e0f6459080cf90d6423c12440af815e007405d80cf1d4203ac751815119563a7401391d31bce10843fc844d1d4a24547554151817600740678ea101d60ebc75140cf817600746ac83b10cca03ac75184071d3a1aec3668eaa815f033c00e80bb04a6077c23380af0cae0a0c0a886d10e9617f42a9887d04923fa20a8c467015e195c141850d004e474c0a88e2c8507367c01391d315d63512057cda31fbe0a041ec887510fa009c85491d3072a38c405784271ffe24547fc42819b4609247ef41518bfa03043a587f302a20282129c0bb04a603ac7f08ff7003a3694133c3cf0491094e05d801d01d636947fb845f002a009c5298e3301820a04800861708be195c40a80a102a21d2a0c6c64d0c1224d20a3c2830459033e05d801d04ce063413e86bb028e033c33283b108ce09243668879201a1fc44418e3b192a04ea067c6bb1fd2033c1298fe6828f1aec00e88111fd2194401391d31c5a27342fe80c1046a119c3f187f3028d09f61d88406831b007405d82670762077c13e80eb20023f844418e330182119c0c6427d803a02ec13380eb1fc2009c8e98e33084e119c4de426781d6369435d8dad019e36ac129c4670a15092623389948177009c05d41eba07226546ef41819baa0f6481640bb803a03a406383b10cca02ec35d84070302354c59d82371cd906061d880bb080e474c35d866508ce06040b18655046e033c79081eb025a3c7a0f5c2a50c4a237a0b1ce0702c63c8a0c6c99510f21fc43a380a28303119c6be8625025a35e406782a511be35ea05dd0850fa6119c05d80ed23a63c6c6ff81638276265406082570a8502ee0768d74813f37441ec9028808f117c510401d985a027c05d801d1d02058c7bd8181004e360c7c28f5f08c61f4c7b680ed1efa474c70780c1084212c4443888511161fbc3f189170142028c47880730312095c1178169044a058450782fd0a8a011a0b1c0bb013e058c7be81e70303027c05d8bdd1dcd058e04f88e90177027c05e81631ec600747b581811ec2153473e802b0fa602ec7ae8f69131a343c12b87c11ec90606587809f02c600747b58e7d1b0200ac8e98e0b018218ac24985b304ae115405180bb0fe606347b4416382c602f404f80ed0226))))) (q (q (q (ReplayFast.packedGroup 6 0x2f40894011817a004211cc1bb02a5064e0dd8192842b00344b341df80be3d5a021c0430039007e00f801c835b0854170405f80be0072029c655083500de01b80531d0a02f40178e8080a72c2401bc1df005e014c7be801d1eae00dc0598112806f077c029802f003a3d5c7ca8f7d0caa17f43ef81f305762c3c6c38f63058a3e4c5788a470dd2384c09583d3006d051e2ef86f0810b186c00a8a3f09e20f9c0a3405380a6099a03cc61704f9014e01788e900f2014c5f986c915e20a4c042838680f3014c14188a904ba03b47b580290cca188c0b880790b65051e00e866506da08e44e5843b12a218dc641814680a700bc02988e88303474c0d6844702f2022c12783be80a7014c05988a900a6077c50a8b0f15e203b44cf8bf31b023d9c705807b01821334210822f03010a4e00e807b08b2251c608405380a60a0e16180ed1ed509f622284ef0921082e5c8894f03d21bcc252889880a703b47b0827d01da00bc0ef82830a423d7c7b389970bfa463c3328f5d099a014c8e98399083231dc1a08145105211c4105428384fa03b40178f5f181e0a0c7b388c5113617f48c780eb0c460a8459084cd07a60e6420c83410a8a0a4c58d42a18c463b9414dc029113e1dac2d9429389ea1afa141cf651ece265c7ae86ed1c150a06328852684fb03b450a873e84cf00741da4265816622a212dc45f2189086e10d8c7684a726540608542846300542188437041b22645ef81ca83bf00bc0ef80bd0461077e05e81df049208320efc20d1326077a124c37d080d083605e801d005e08341248f8303fe3b9c07480bd0e7d092605e8f5301663e1447980bd1ebd083605e802f041a08c67af80bd064207ba106c02f017a3dec7b681df09f6343c7bf41df805e02f47bd8f85003a3d4c7c188511ebd060655f8398806713e40c089a11ba1007600e8033005d05d632786551cc905ce36587fc82c7228410641558d9624ca07fd08f0e5d039e22f806c81ab109c0c74033985a00ca067cffb0cb2404205dc45f21162424444908f0d0102be32b82a0812f195c0aa4033815e0ff400e8033012e35641d88a450cae077c31a8e9c815f00cc04b8ea1015e007401980971ab20ec405d857306fa32ac74e8163056a08644358609211e2e6c26440bb803a00cc04b80af1ab23a8c0ef8cab1d3a033c7558655117e242458a87db211e03fc7544097803a025c22f80bb03be00cc05780e701aa03bc065865704fa3fa432b845f03e2273c1b590c5169a242426886090832151427a88d904ca168c26140d5803a02bc01981df0176025c073826701a903be32b863481ab117c06a40e78b6a36945078d9f0b6a369432b845f1b560c846d683451a12095c5818d44812f02bc04b80bb03be007401983b101ce03bc1ec8163167a0924544887d09962e3415085fc82c719740a5c2b505362a72077c01d07623f7c1e0865d153a12042c588ed0e1d039e057801d0762367c6d183c10cba15cc0738a9d0b324502067c9bf0506280a04bc0bb03be00cc057801d0296025c18c8097003a3f8423385fd10fa0ef485384f501de3f9a04bc01d0c9a05cc1ec81630c2a025c1508705106205d420c80cf072905d61d88413082a15b4240849d093e1a6411781c303ea2d7204bc3b1066208c404b416387b2058c23386551512295c808416387b20ec4118899510ea42a445d816282e700741d88fdf0caa220c3498fe8829702bc00e8da31b4a039c23385fd10fa429c1de8dab09ea03be16a8bd10aa1039e1498173029502ee0ef801d006602bc05d80e70cae117c0ba80ef0c6a3f8a077c4af08be05041298cb519720c847f489a1218a02342a3854b0a3e0f6c077882682eb367c4918da681cf195c22f82a301ce213480040e788be094c06ac84d1fc102ee0ef8033003a02bc05d80d501ce1b2c0ba8da3025b2fc461b84d681cf04b435d82c681ab02ec0ef8033003a0b7c233825b01ce096c2fe887d132a0ef41408fe109f2189406a8fe684b7368c6d3825b108a119c314887d01a90b7e0ef8033015e04b400e83b104621c547ef8ff9137a109c3d08e3082ab193c7fc412d8e2a368a05dc1df006602bc00e812d017605540bac0e708ce0ec42fe887d132a02d47ef41558762368c6d38573043218240aa88bc81770b7c05d8fe11022400205dc46705be039c05d85fd1192463c41981630cca0e840ba81f517ca224a073c64d149619547f4847d201902ee05d85fd10fa039a05dc279214e21d4854864f01750b7e6cf8da91b4a369c61a84cd0a4e1e846a2412d825a1aec6d182c78d063f7a096c12d1b3e36a46d28da31b4e1334501864f12e904b60a5812d07b23f7a151c84d1b490a8632a8ffe852719546d64279a0261944805425b9b4a36b41768daa846311544df8b3c8303195c09dc45f0a5504b60a5808d1ff100ce09d812d006600741d28180827700cc09d86cb015e04b400e88cd1aba236c75783d90d0624cc106c6551d9904ee09680af003a077c0768ec50cca1c546af82311d6104b6019801d02760e9409641f188be0c145a6416d8eb205b43a5412d806604ec057801d00c20c8446188cd025a2d1c4d0412da05237440c6812c83d71ce436586f5145a13820b9c6150aee26fc17182ca827700cc057801d0276195c0b980ed03be07ac3638629169a0b5427a912883d7117c2fe8b4d139e) (q (ReplayFast.packedGroup 6 0x89a07bc069166606b433182310d220fcc1e9861f121e06e40668311076200543ec80f681f701a400280370c3e243c0d68663046206e40668311166601b416d817709d613bc3a0824915da0f8423280fb142d0926379844f0f9215ec2528ae9195908c636482ad0bf60cca113c1e303c20aec12b835e841311ec0d0c0ed012d03de07b83e1016e11940fa825706b20d4c0f08af7025103de48781ad03720334188866317de113c3e487730b521dbc303835b0d8a089c32187b121a901b630f890f0cc606b42f38439086e17bc104823b0d7a15ac6048a7480d301a403680f70223187c2a4871a81ef01a4273806d05b62f9c25187bd002a152446d81a101ee04442274201867e194c32c90528343187c1b140f7909203dc25180f717de2982036c0152136068432b806d034301a405e8249006e17b430386111762139c55488db05a2195448483470e9a3a8432a89090e9a0e0c31e8eca80db01a42738bcf154a0fcc00a83e300da143c0e581118b52041c08b87d280db139c0888bce80d3005484d8069037601b430f8015034232f4100905b20e63b3c32c8cbf11a908061008069037601b40768a151fdd080603481a1037601b438b82a10fee0c120dcc23b0422318a0d0c0690bde08ec00a8a390c3e243c0dd806d035a0b1c066808518420a5c042c1a1066901a6355826100d2272c10081b90c3613c487282ad147e0214554841904620f4c00a81dd17be14941b8890904e625420dcc0152136080403489cb04c2199400a861106360eac20c897b0a4a23241ae8dd51bb2374c0dc8d4c846336fc8238ebb0ae2391a100c06904c20054100909b010a25ec51f8419055a0f4c30d84f121ca272c00a81dd17be0dc44a8845504a20ee443e80ed046217f2100c01521360802119c655201908064bd806904c20804119425181da36847f78e2f0ae23a7a119c9cb0cca0054076823111920d746d68da71b52351411a8251031d08c645c8c350c9e07ec4cc900c84130054308823107550806332843b144e10545298649040101a6034823304c208247fb906109e2005428c894f20be40f4068909b1d8908264bd8a15002a426c28c80ed04110e0e6ae80d11b9d0d1e6de83471d7108266d18feb1d423ff40fd84f9041109f6131822880d30984119827d05b201a2181d0b91d4501a651f8419055a0f4c00a909b0606422c4848889211e1ab40348eba860728fc20c819306063a8a13eca3f0832031400a909b147e106415683d3142a195c84589091112423c35680691d8508ce1308015213609f411982d91d8a09744d8877e846709f4130897b002a426c168870b002a426c0fd834702c63a841198ec8868f07ec4cc42d1a0d63ffc7668dd104ba1cea13ec0152136098413e82d912f60d1c1688d5f1b4a064c6df8611197d0b460fd861105a20e1465f88c91da20e0c751438593323aea1a3ced50e92376213ec015213609844bd827d068e153432c8611197e231444d84830eb213d43bd88c9106607ec1f585c1155e41f40e286050c120aec1178257044a0bf44fe87990e561d6a1a3c611002a0d1c0f38d66868f184400a81fb068e193465f88c91dbe3aac1c1c8330d410d1e32b834684fb0054168909b04fa153432c908b11121b9c651436b81da36b21aec8330f9a1cca1a3c01521360d1a1a4c13702150d1e30883eb197e359a19fd03f0ca24112105c01504150ce684d8d66841b0054106432991ba3faa182c0ed20190b1e1188177115e0fcc44c42a181da3fe214bc0ed044303ac7874095880600da036c015012a098484d8667054201b42f7822f0bce1064110818f0507175c768422185063b52036c015213601b47628ed501063a8c30f8015044242f41688ebb01d239cc15183471bd901b60368297002a426c2f280152136187c15186eb0a9a432c61f42c3a19637aa036c61f002a0b4414b806d21360b0a036d09b1d9a3b0c22e8845217a01b41518df0858703ac73d42b581d237ea14bc21707ed0a0e0768eaa84c31aac01b4095812a00dc333801505420a0c1308a15052e179c2f78419045e0ad40c782c3209241d406890028587063c0768ff110ba403a15ac66704c20ad407690790a4a231a15ac0950106193c1614297852e0ce418280ed1ff50a5e83080ed1ffd098633382a10c3e00543298a1504c20ad2141c095006e020c33382a10c3e005431082c70ca20a5c50a832901da0a0c19c85e70bde1064117818f2092375472d874d13150ce6182905c85070254041861f002a0a0a19ac56d061e059a141c0950e36090c332828311b90ca63108701012a020c00a86510c3e0c147fd8ff11b52179c2f786650e9a106421d822f13161a6a182c61f1506266442f81f505db07640eb829f045e0e12170d13512ca090c10881010f690a5e163866705420a5a16fc23b05ab0c3c06642978ca2187c00a8a1504c332fc00a826101da4124328890911b2343442f8221217a187c04a884304ba07cc2c98297070909861fe82611fd90b1e327827d0c42187c0e042c38c3e3ffc6d686650bce17bc38d908b083208bc71d87e711e1020e39b80990106276215ac6530c3e005465f827c8547090c14142a189e20ab41998a3f056e18fc19a8274852703b4826428383ae0844580427d84fa2854826427d81da28547fa40dd817a0372133c6571a11093e1c689828227) (ReplayFast.packedGroup 6 0x243c00981db03b2259403480e505ee0bac0858105081e16942f88b87163205641a040e58026076c122822f03b207d44b2806d084a0c3c0cd88b902ea06a40af825702d2078441d87e900e203b40608c3481ab01b4009817703b60914054815701ca004c0ed824500da02a431086650bfa03543828ad081ab004c0ed8245045e259403681951ac234f419c80d51ac5055e036801302ee076c12280a903b201a40ab836f05f20bdc175810b081e178429887a90e49055e0ab801303b207d40368273884a094e187907d12ee095c15d819b02ce057c56d835e82af004c0ec81f500d2094c17b82eb02160414207907d170e095c0ab81a884a7004c0ec81f5084a0c3c54081a882ef184c0bb825300da03b405742619472292a129c177056e094c072cad101ca04ee09d8b5a84a705dc15982af00da094406682d3041109460098a390476075c0fa8291187a03b4128420983360c3c0b3815f0b3e03cc2bc85bd024905de3098177041107263328013147203b43278da70d9a40320bbc2af0566199400980030be608ec06681c9147201b409881770423084417f42178c9e3772108c651052d082615782b30cca004c00185f3047603340e482b70c4204c40bb819501cb17f48c780ed01c906560e08ad082ef18843df808503360c3c0b3815f0ac203cc09285090e26072c32384a90c8502a615b80130ffd01ae03580a881cb356475387b71d3d032e0348fde81530654448910901522d22036c06d0d76184c03680bd00d228bc06580e51fba3fac717842b04fe3a7a072c0cb00da0c8405e82090cf201b40bb80cb064228bc05e80e504fe0ad20bbc0cb00da0c8405e80690105032e036821104c2032c5178e31017a004c1048a451d4209741298da3042e05da130c21100da1b44034816d1fbd08c627489c8842301b4368816d01c90536060895d06a60532072c8e500d901f605e909b1d7101b630980e50cc201a4036807d1fc2004c1088fed145e28e43d98e3320023a8c2138aef139a000c6d287e3044327b42f9421180d201b403e8fe101ca004c51c90010cc2193c11b867c81cb184c036807d1fee01a47f08013145e38cc072827f060503967fb8a2f1c6610847fb8fed0cae2cb204ac0e51d4901b637080132136184c3318013042208c400185f30476243c5178a3900fa01a40d68b3318121af403681a904ae02543648333056e229c69481f50c6215140f086fb1076132c44e84b901d62b4427c8f12812b198c04a860715a208841308de70e6238e2130c261041e3a9a130c64f038108c61188613041108c6309821100fa004c51c823084a3291412485891d4a0fc471a42499fd63a847188a9f1b4508c60348230812f025c52289cf0b1219a2118ca2f1666025c5228909211e08c42c485d9139d08c67f590a71ff9084603e801300d2084403e80691fba004c51c80691fc62ccc3988fe68423426c74e40e59d4e21bc750406b95e601ac8848b49042211ac072407d8dc201f2107c64f0dd9082e487820f042603320cad10916922d540ca41b7833200840904119a08240fc3768e44817f10845ca40958b3a1dd203ec0131472184c48786630e3606b403481190d92296c1998095047630240fa83a700fa06dc35280be836f03ec20885d51d8239341f890428233184c48786630e3606b40348209037203341888b3300fa082c0d48257036e0464162890b01da123208ccc590231082e30982728233415472690510dda412a07dcead202a406480e8e3d084611da03ec1ad0c26243c0dc80cd16660c44104866300d201f40d4825700da03ec08c80ed058a079441d870512f607a60748d74823325ec08c80ed0461046611b8d7b01d6375a07dc06901f603b4162902b03ca1f342ff40fb80d203ea03ec61316660824034807d023207a4076847a83d30b14076908b119222243e680e903ca095c22c8f3b00b61d7c73941198c26198c38d807d0896422c44480ed1da6417c2588e5c80fb03ec0768eb100fa408207dc0ed205d02561998211042e0adc0d686130d921884494873909da1bdc06687a50b921c8c28d83fa810703a478b406d8cc215dc50189bf17fa12042e685df023101a6034800500da228c30f826080db01b40418069000a0252041c069000a01b40418f7d00d20014474406d80d203ec16385df049201b207dc0152136187c034820b03ba03ec0418015166607a47f68feb01d6198c38d8e2f1e1228e41288fee85431514865420b942a0a820f4c6630c3e1c6c00a81e9172216bc1b9820b0d1617ca150c0690c3e020c00a81ad121e06e410480cd00da0c4415080b708ca07d412b89c503c2106441d90bd01da40f43568eba8543187c139c1dd0cc61c6c07480ed207a391c8238f2704a31e2c86540bf81da02fa041c6ab010509262f082c08463193c8384209921e06b40dc85f9019a0c44536408380d2001401b808301f71b2407d41779026075a041c08300d2001401b861f002a07740d686631666243c22c8a39037209bc3e791650ade1e5c10689e30be20fcc5c48607101d020e0348005006e187c517808281f7187c27882ad06660adc69d40f7849a1ca2041c069000a00dc04181ad0c3e198c487806d046203ec1f980f7115e13bc44c89c5000a00dc30f81b9019a1e9c599869107e60c44331879714ea18b42e186070d8a082432181f52102))) (q (ReplayFast.packedGroup 6 0x1a40678035010503ee0688f20806b01b403480e91e4600d479040f3835a01a403e8033002604ec51c890f016a06e4066830f033603cc0b38eb31bd20a8475740f380d204ec01980131472243c05a806d02ae02f41878131033603ec0b3815f0a8a15a43c8814f08be279420584f5110e420c11381f503b2040407984c5024a18241a98158829f40a406890268217293407240b5817a02d203ec90f035a06e4066810b00fa053c0368013147222e20a7c033017a19e42fe814f0bfa42f4036816f1aa6357410e8d6682df00cc05e891b0c69053e3328705119d01f601980bd002628e409d830f0336059c2a28573029e01f41618ebc829f004c487806d006604c4187819b02ce15a43c885730a8a057c0ab908b223a17f485e890911b223243e68a39044e07d40ec80f3029e35746b386af04e235820a7c30f0336059c0c6893502b213041a98124821701b40198013029e055c0b7810a83473cbc3288f28821700cc05e806d0caa042a0b7c01300da00cc0ab864d019e01b40b780e9166105be0368013147205bc0cac0e9162d05be3268705107603a45be872682af193405e8a39043209820a7c1ad121e06e4066814f02ae05bc01980bd11921f340748b7d1e5905be01980bd02760c3c464819b0f9a059c2b98b7d208609fc726415782ae232448485fd211e1f340ca816f07b203a42dd805a832b1f34332870502df2df40748d7a82af00cc036830f0336059c2a2857304b60c641c18dd0829f00cc27d80bd0c421b3c26b81ad121e06e40668131038203a402d8d0f1e5104c618785150cea0b4c0cd89f7024901ae2748a5b066609ec5f582310d96073419b85bd18fa167c59c806b0afd0466102872a821703a479740e7831a1c12067c6cf026102a636785150e5500ce4bd8613006500fe00982af069100ce01f8bc9007e44d40fa806d006604ec085806900da03b47f489991d3900fe2158069006600fc8528069006600fc0768bd6807f01a4019803f1fc23ac471f80a90dc2405a054c06d00d200cc8188013147240ac3288db3121e02a42fe90bd01ce40843328003019e08bc2f940a980da01a40199031002628e48158651066602a40fa85d5205d033e332806d00d200cc8188013147240ac32880c1205a23240c787f50832104c22a81ad0232028a01fc013147201b40348033007e03b4038cfe90ca23f8a01fc6e100da01a4019803f01da3f7c7f48e9d0fee3f7201fc8c90fd601a448780130cca000c2f9822f047603b46cf8e2d1d3a06b406080cd00e20c3c0cd8cee8067184c01980cf00da00fc009909b0217159c29288c90f9a44d40fa80ff01d2401c4cc8ea281ff2dcc73940cf92f610ac0098a390dc200fc019806d019e03fc07490070ca2400207fcf410ca23cea067c033007e033c08585fd01d242f407f8e7282173fb48008da5124a3fda07fcdff1e763c9c073805a819f19942fe80cf1fda08dc6d240cf83d203a43828f26807f25ec009806901fe090c53e813b02f20efc067810b21aa041429e803e81ff004c8e180fe821718040e882af04f903fe309842b002601b408582610216053c00981d903ea01b407f414f8216243c009803300da0abc46485fd0f9a463c0a78b7314aa07d415d81d70412055a0a7cded1abe3aec1b08ec48217004c51c803300da149400980030cca17cc1178a390066042c1578137029e0412085c013000619942f9823b045e243c51c80330216033410f819b02be053e0b488c90fd6053c0b7807100ee109c183416f9a9a08dc723414f9abe08dc75d413b8486004c1df8c3d16020a443fd81d70c0208a2019c6e10065046612b815881cb004c157884703b103562fc80cd034605d2067c243002605e406c890f149a1c72019c0132136184c0194097a0b21944828409584820c24571403392f6243c036801300d200cc04a896503b6091404b8ad1019e03b444a8b5a819f03b409d85da812f004c69986650272033c63e80970b2a4352067c6650329025e3328c7d21aa219467185e30b7e0c0204ac03301aa01b415b86d3012e033c04a8ad0819f0adc009865f048a02dc381862f0c15025615b806d01da025409d8279186a05bc067409780662b440098a390cca01b40768211046e0de2019c06d002628e404b81d903ea00cc072820101ff094c0d6842481cb004c0ed81d9051601a40ee80e506de0bdc0828665032a09bc07f40e58cca0392019c097006604640d6806d002628e452581d903ea09ca08cc1dd0026076c0ec828b00d20654072836f05ee09bc08280ff82b608b2072c01303b207d4487815901ca2a02019c013012e07640fa81db1472243c036864d0c121994019814f04a62dfa019c6650c9a004c04b8965147203540368032812f004c51c806d056e03fc04b871b01da3fc47178fef1fea13341404097802628e415b80ff121e0abc326866504a20334187819b18fe04640768096806703b401940ff852e1c6c00982b71472035403680ed01fe098401940ff839208dc4848dab01fe356214bc013056e28e406a806d0c9a199407682a30067025404b8ffd063200ca0cad12b06822ff41fc8b1881ab25ec06a4177862e0d3c0bacae10b72128424c40d58026426c06a4159845a0b7c114415784760332085c75705be06a206ac61302ee01b400981db048a0354108806d0026076c12280a904c2) (q (ReplayFast.packedGroup 6 0x25e01a81fb0fe601c606080a30d46252a027c6551cad00ae4a98b3712d5008e439800f8c9a02b4027807103a6053c101800f08b20c542bb89bf14060e8406d400f8046193403881d3009e003c05640238c9a01c40e9804f015a053c10183770d76008c2f585f1030e00ac00982af066627fa015c5f10bc624842aa4023809e02b4326807103a6053c1b7802318ee44ac2af84530c3e148a011c64d00e2074c87b864d00e2074c061861f0046013c056802b012d030e05680710c9a074c02787af029d025e4d682ce8047193403881d3009e02b40a7820304d2008a038c09701da01c43278fa4812f013c03881e90159013e04b8071015a193449b821703a6013c0308322812f03a4027407180d2030c01a80ad0c9a065458580970e0a00cc05980e900e1030e0ab8651006a02b432681951616025c382826d006602cc034810103fe15cc81d8fe90292030c152903882af055c01a80ad0c9a065458580970e0a00cc05981a082af055c01980ad016603a410b4157806a02b432681951616025c382826d10fa00cc05981ff153a15cc22a8149077a13d40ab8071206a0edc819409784da02f40ca8033015a02cc01a864d05360a840d181ff0ae6025c7f7814913f6030a150c26d017a0e2c14dc26d017a00cc05680b30ca20a6c79780e91fe90a6e13680bd032a00cc05680b3006a19340ff8573012e3fd40a480c3054a415a136c033015a02cc29280ed009d085e32a864f1e8d06860348070832b00cc05680b3132d02b605681950542292c32681a108f61b4434640ad832a19340e980ad053602b432681d3032a0a42056c64d03a606540568fa1015a19340e981950ca63e92056c0ad149506565258033000a195c3278f8881cb01a481440b9848a1d5c2c087c4806b02e40728195042e24dc02880e50069085e05c8873032907660348dae817300cc32a80e5017225ec0748dac832b19340e980e50caa082205cc655017219340e980e5041102e60ca80e504da065405c8217055202f407281d9006e193412e897b162e07fc54e88f50ae60f046d68de11bbe1204152819d191a25ba154c0e50b2109b64bd8d66842f25ec072836a83b325ec0728216817325ec05c4195832a034c05c419581a606520e7c02f1f09065607286551b5a065407280ed02fa376205cc0b901cb193407281cf03a709b400e400f829e080c121800f03a5073e47180e4829f073c154887e81cb039415b814f12f6076216dcfbf046a3882169cfa5046a3872168c6bb04910b0e4bd8d42858325ec6cb42b7806602ca0a7c0e5029e1aec1fa86930491053e07282450d7601ec12440e5856e053c15b864d039e0394154868881cb0adc02883c3048a159c30c807b01c90aa61858c06829f00cc150814f05510ade32682b70cae0b0413680f88583195c00e80f99f42223c07680f91f8d09b6136801e856f00141518b0f0f290ad67cf82b381da3ef2154c6571b290a8e0178c6a8543193c4b0429b8ca622da14bc62111a509361268098852309447e3428b8d7601747d8428181d23e9213ec0e91f3d054e0198153000a00cc07680e901f2029213cc0691d6d09ce034903084e33c0477f818f1e0909860768faa84a7087c111880d115509460768fa0849322d4074834a8467117486741bd89d2183c0de81ea844f140c1ba84e3044e072a118c415169e104a113c8b30eb908762db84148423197c5bc824b0702258c353420992f63672102c2a511b63f2a100c3af1f39035e33280b7033211544cd817481572c0c2209109055211bc06b80aa83d31aec3278fd083b719547ea41d98c9e36620ebc6551e09075632a8e2a83a325ec6d041cd80663d7a0e4c033005d070663b83410ab211b20dfc659037d06e61628a4082df0c5447387ce82cf1994309871a82bf241426141578ae629820a7c009147105367ee8b0f1b3d04ee30486030e3504c63bc8651064d046600b89588217145459a40fb8c460a6a073c0e70bf902de32e80b70825037e8cc8584819f012c2538196816f10cc025406d8c3a01b2041cb27165631da03ec179123900ce4bd803280db243c0ea84e109d20adc713406b87b206345e28394806710ac01940358c9e19546ee40338c2600cc0368035002628e4027c64f046500ce0198035017a004c034804f1ab23a7474f818d0bfa1c6c8c78de70b0a28e4752404f80d601b4019807d006a02f4034804f1fba3fa47ef8f0708be28a2027c03500fa01b401981b901be02f40098069009e02dc0fa87630491013e05e804f06523c247fa87811fdd013e2fe918f009e117c6d18ff90b0a38c2027c04f139e18d42c48d0480d701b403e8665006a01a438d8033017a004c0358a39019e0b3c48485fd2116151446c911d01f6020c7f485291fcd03ee7f88ff51fde3fcc079c77913f1020e3828dad0a5236aa03ec035006601b403481ad002628e405e890f02ae02d40dc8a45019a0c3c0cd81670a8a4314027cfdf1fd618d46d1403581e6042c01a80f300fa01a467f403581e600d403e81b900d200cc05e808300da00cc02780df8026090c38d82e10f6a182426384c50b3e1df2027c033017a013c48780cd00d201b406f8119029e117c07d8dbb2076390c162814c81f703a407d41198066188406786cf0a2a19d416e82d3023100d6079807d0069040679186511e3900d63328033017a) (ReplayFast.packedGroup 6 0xc2408140d59146030e0308fa08173119c2318fba816f00bc7a940af80022942056c00112ed02ae000907c813b000448540278c3e009a04bc0010bf901c6000919a80a30004484400f801e174a013c01705d90076013801d0066005c8e08e98804f009c75f80bd0505009e1418eb5003a00cc74c8027141e447c0008edd0bfa21f42578c33185e358c1ec863511de2a1c8cd85b1090e13dc2c684d4803b3a9c000801d1d3200dc4bd868f1ac5003e3c3800f025a003c05e80510c120862028c001001e02f4748865d1d1a03a47348573153a100422a8e8f0c6a0142007c0bd1d223a4c00783af1d1d003e0008e93017a3a442fe918f001e379454a83d900a325ec6ab400f8002025c3018609017a3a4402880710bfa21f43c28e691d2622946ab892507b223bc74b919b150e13d400681790832132c261800f011612b434a4097800202f474889351aae22940008e9312da3792038c0011d2602f474886cb012e2fac27a894512da355c4528de480a301c400e8c15017a0144756807100a202f404e89151d79027600080bd0d76014475c86d117550146368816d0d7601c43688001003a01442f68d5d126a3aba04bce93017a3a440b58e8e80e300d405e8e910da205b435d8e92806b00cc0028036804702f47d14001806a01c400280010cae02bc000802311b901c601180010cae016c01a8033119500d601a8001012d013e4c38fe8806b009c32687ab03a5003e00683908003003c4e5804f016e008c05c807101d22ffc0008023009e00d400780b7015628e405c909b00e203a407c864d013a07ec0618705015a2a7c71640c3809e02e4011807101d2030a05cc0012385027601a864d013901c605b80350c9a075c038809d80662c2c07c4001801e013c05b8023006a193405c89cb0002037404e80f9161601c407480c30e0a19547f440c38caa3fd2038c655006a193479187051e5d000602780b700460274011804f001e02e401b80d5016e18dc117836d00e2000401a864d1616052c061887d0576095c0d48317069e04a427a8c7118ee11541de825d0caa3b0a06ac023009e02dc31b822f017200dc01a80bd049207ec55780c31056420c06a80e901da03fa06ac25d0159030e4a480348173000487b40b7801e193405c81d280e317842f88001009e008c326813900e20d5428385050902249a038c023009e04e400985e10be217a4000800f00e215f41cb850506ea137409387bf090901c6011804f0272003c05585e9000200d4016864d22562ac40ba8121024609ac038409d83ae03a45ff4071912e142416b837705d22002027c2b700460b44011800f0c9a074c013814f048a0b2450d822904d212f2011c02301b61c5405b804f01b6040403880c3027a0354007823f17a208bc0e1882b2106078412b81a9061e03340a582bb1062463c3268137020a17c42f0823109021064895839902ba056c265809d02410416007804f047e2f4406d80c3027a08bc08081c31056420c0f0825703520c3c066813701aa0e340a582bb160a01c4326816300020414092819d121a14e2082c00f0c9a31c4354914102b6041c08282b109e5058e0938121121a1aa205bc00f009e08fc5e880db018604f41178101038620ac84181e104ae06a418780cd02960aec0148137016d035632a813d00e209e402780c3027a08bc08080d5038504f6027822f0202030c0e18831001e092c03880db0046010c09e41579d1e030470f413d83aa195401a87e90c9a3a6c478841922823f540768bfe8187003c01a810101b6008c02181fb01f619540618bfe81ab20ac8418b72816f049c2838c7a80e3036c0be8199020200d401680230086013c117800f0c9a2f44125823f160a03540ba80b708da095c09e8071036e0aec0a5865501ad052e38f80348203036c01a802d0046013c00780370e2a092c05b847301f319540e7402b80560a344b540db801e013c11f80db006a03e40fd822f155e20ac84181e104ae00b4125802b000a2dcc0b140f9801e013c11f824b17a200d406d802d0046010c117864d006e03540158955054605bc12b821f1352044c2a285630d5620fc15d82cd064a05a40f28295107613d428387e9113a1c6425c8197158a2f6a06dc0230086025e4a680230086195c07c404f8c9a01ec114822b061e025c02740c3801e00d43268fc513963ee40a580d6812f0dfc12b864d0046074c0078035005a09bc010819900e2195432b8097160a02ac0be80b708da1154239813d024606dc27a82bb0186035e0768fd4818724fc149409783320084326802303a600d44aa894d161621f403481372052048c27a88ef208a03b405e82d880e30664010864d0046074c0078035005a02bc5ff8c0f160a02ac05b81fb08da115423981e1027a20e409181b714c613d428482bb1a063fcc06b8ff4809f1934115830f0452095c03d802303a6003c5e880350bf2033401b828505120a1c02780ab012e2ffc58581fb0fe602b432a80711c7502b632a8eaa812f003c326802303a62f44114807b04ae17e401b822b061e03341428289050e013c055803501862c2c05680970caa09e438280fb1d85030e326807b001e2f4403080ed0d2e1a6437c88f503b5025e01a864d012e2c2a056c00f0cce193426786970d321be447a865501da397a027c00f006a19344a681631616195c04b8211009d)))) (q (q (ReplayFast.packedGroup 6 0x9c08d805d1c3e03b471286d11a0213d40eb806b001e034c6a1412d804e046c09680ed1c4a1b8c36881d5001d04b601380ed025a04e401b412d80ba04b4022814519523ec2096c2a50259051619884cb02361084404839882731b8c0ef412d944a036a08dc11b01f6046c2978027047203b443981128237043c03d8061048a040a08ac8e30205043e07683211f79017602e8617197a040c4a0810f00d2009c08a811b0c2e32f40818069021e28547cf411b84720aca08ac069021e185c65e8103006e100c7a9410f80d2043a088c2bb036d043e30b8cbd0206017401386ab05ea003a081c2e3003d03de186831301ed04060b68026802f005c05d40d989f607aa045c65f0f1a118203fc1fb023d01f601e8248808319942cb403d81be05e403e80d9020600f4277804118fe058418a830f0af2178c08880d9007a13c406f804118fe0c540bc81610a8a0bf4265800d02060604034807d00be00dc013804500fe106408088851116216c48b808b054a03b43728fd10ef23f52045cfa50fa23eaa03fc1790082058403e80d9007a13bc06f8c7f062a15e42f18103001a25ec1c8404181b200f4529810f0976067444c8cc70486110c00681790116040c11e804114e201a48e08037045e0604030807f1f4904463e5861f19aa082c5e1407f853e207a01ec0d914a608540878215035e0bcc00680d902060604529806900fa31fc184830f019a081c11e8419088630f401e8bc30ff6045411181ed15e20ae4013800f055a118c1e9812d00fe3efa081c82101b3003408191c101b1040e08888a500fa037c0bc800d042a12ec081823d048e092c06682e9056206dc497894309e5040e25d8215114a01f461e83bf020616842248b030cbe1fec131802105d22a3a06cc11100fa05e4006813702360c5418480cd040e08f408180d9042211242cd821723a5046e63f810f23a50446187876680fb05e40068665179201f40b0912b17fa17348e1848080fb2f248e9866500fa05743e28b3f046d01f62b68561179219948e980df02f2003447691c112f6051432485d1218e281409c8231024a0ba403e82b881bf046c5e4897b01be137427184e7001a05e408881470396040c12180df001a139c0bc8111028e137427181cb020600340018237846e12ec14f8037045e036a11bc137021e31fc195823d05a904461258c3d077e1fec5814103987a129c1df40df801a000c0888bc901be040a088c17904861f2c09d8567077e04446628868846701a44e58026846306bc62b84ba842f043c0b0420d8ef2052a103c179001a022c14683be840b1ddc07f42038112011201ecc3d007a024a0ffc27d1df1040e0068103035e085409a8684811313340984001800202220f8c00104b5039e00080e683d3000419e41e18002424a05dc0010175076e000823683af00045a641d5800207c20e7c001150906ae0008932834700043a641a180022a1a0cac0010355047e000811e830f00042e041758002081a0b7c00118dd05ae00089b08093000402441638002336a0adc001162905560008500829f000439a414b800219aa09ec001091504c60008a36825b000489d412980022322093c0011189048e00088be82330004845410580021ad2080c001081103fe000875481f300043a940d580021d42061c0010d6501b600086b0808b3e9c022806d1f81011602280271f4e030c7da80ed075e3f4a061c045004e030c007846312f6015c6cd40c3800203547148045004e1aac7da842101863f0411980d31b35035641080011f6a030c7e08045004e42646cd845d0c69030e7d3806d817a01b2022cc271fa601144bd8d9a808b000405e8fc10cca011411b8fb480db03b47e94057800218d2022c37d1e0203a47d3402792f600041288fc7017a3eec02b86cf1f9a01147d786d11f4218240138f55040a2324845883314c6071c1178229002a426c12b89312126003a02bc2511f8e015c0618fae80af094407c8fc6804f0a4402b8faf002e009c51c8fc880af015c7e5806d017a3eec08c8faf1a4e035202bc1bb04a23f1c05e8fbb12f6015a07cc0bd1f7625ec02240db800246c2022c0db099609447e38045001a3e84074805b00062f240d782150d0a045c5f58fcb020606ec02b40df97d6045c10a40db8002288c6ca40458002388c6ca83d9008a015c0aa8fca808b365402286cb00d7000449a4045800236541ec8fcb0bfa21f48c781b3126a232454380df0776181c41984cb1f9213d47d084c3054a03a40e3805b17a208bc022806a81ab365400086c91269015e06a80010daa36541ec8f551f9e004c5288a872336015c27a84cb08323f24261833b1525035600086d1126a3652061c0270fc23f2202bc0010186009c7d78057150d030e0138faf017a3eec1ec8d9500ae04c414f8c6d1eaa19b47d04057804e3ebc05e8fbb0996015c1ec897b1b29015e00080271f5e17f48c7866700ae34841ca40578002009c7d788c9106617f48c780571eaa0e5420c888f00b606bc43b83be80af184c00080671212423c05e8fbb077613d4262860915f9009e00080d51f9e199c05e8fbb0186223c02d80db002e04647e585fd118a21f442f80272136139c5f383ad08320f4c2518057031e0eec11784f5187a1574379820c81b700047aa888f00b623244198fa1040a071c273854911b608bc11a822b1c46) (q (ReplayFast.packedGroup 6 0x2f404683410aca156463b807d048e08f4117803d0106120424e81291066071c0e1829f014e011415280b1100212fc05e8a731f3e01ac7ce40b183ea0bec1b440a799c62fac08b8800811f010404683410a8a31dc35d808500be01f412384e1045e059c8e9800b017a19940e088b1016202dc11381a905fa04a426e800d1066071c14f891304ea01144eb80e6811b010402f807d087e10d420c822f0d7600f40428665011a1b2c022800b031e0a04138408d900622cc436407d807a474c35d8665045201f44b1863880fb029c3fd8cf48083010402f808d00fa3892046c04100be02147e8808d0832109c63b83411f6216fc60d837a811b010402f82c10082017c047800f011a077c0428c751fa1023e020805f010a3f4433280d31b2e426c2cb80151f7a171c7d8408d8082017c0428fd10376004c0478fb1011a096485c8d970b8e043a046c04100be003c7d186650082017c87b808d019a018411082c0819b1f9c08c408f8082017c30f85ef121e08ec7d180e91dfa06b40a282c6811b010402f80851fa2106421385e71f610216020805f010a3e8c020805f010a308c020805f010a023407d8fbc811b0104042805f0cca0ff4160823303b63ec2042c0bd00be021404786bb00163e7c5f5839709ea2684007408580be0544046808511ea3362046c6bb0cca025c8c780cd045e023411586cb11ea18e419781f90df9033605e80cd00be1aec0058127122e199406d8093053e01140a481730c2a15142b280d7183e22cc63b849f0532081473a40d78d96136c37d853509890336439805f016d024e15280da811f18343328297011a017c35d800b008a0214094883310e6023c0e180db054e014446c8127122e1fac2908667012631dc89584190a8a01c409886dd01fe0bf40668e1d03fa01d2049c6bb0c1a023402f800b010a04a44198873011e070c0fa805111b2035c35c80930682151406682fd01cf293c7d440cd80be1aec00581a904ae0332049c08d00be1aec005808501b6049c48b866508321a2c098822b05fa024a06bc6bb01ae10642068071110242ca06bc6650d2a0d02061c4330d821a545fe408f817a02da046c085045e023420c84330262132c04784c5098e14144ef408f845e0234219805f0d76002c04284190262132c281843d0cca08a411582570c1a014446c808f0d2e1ae406680e9020a030c22a879b153a3c0a066c11d1f51024e02282a50dba3ea43cd80f8811b0d04332858f0455021602f804502a221cc7a886bb0cca04a44198f9d054a03a40e38ef7045e01848a08bd1045208ac37c834d02fa1b0a02fc66511c6074a020c041095e238c02f4041811a02141da80ed095e1994124803d12f638746c7812303b61f8c7cf8041001e03040c880fb1f4902360768f9d0126011407689cb1f4a02141da84af142a3e7c0468fa909f2025c43e8249077a1c5401e845500160b4c10d408d802a024c02280ed13963e9404283b5095e092438a803d2136002c169800f0ef2023445e813d07a613d425984b708320e4c538409381da272c7d2801521360ab450a800f07a602347cf408581da02147ce80931f3e19940ed83651b1d021625785ef0476090416381ad019a02141244093837604e200dc03d1c49002e0058fb901ce050c05e8fc501ae009c00d809304ce38aa049c09301cd002e0738143017a3f1406b802702ba002c84b800e81cf050c06b8027017a3f146ce8179075e3ee206bc14301ae3ee43b0837d1e09035e06b80e70411056600a87d309be16b42a484e706fa159464784d912420ea420940d781ae3f12025c197019e012c25583cc816702cc0ac419b817a08620c4c033136502e605c8fd68303008c608401f803e0a520bcc3d9074611741f28419083e26547158fd910f22c0c125865f14c6183412b86990d7204120aec143028f005405d4145810a03320a1c2611fa9035e7d580bd01ad04e609c87b3076904e6370803682370d145518a4e822b199429d410f9efa00cc7de410385ca048a06fc033018d02ce1208512814b02f44f54099817a02047d14077807a07fa01ac1df017a3d4a011c02301da183408a803480bb38dc7fd8da90fda3f9201ac023006a183402e865b1f3a01dc2bb89bf1406311c20c808905963e9a03bc05d006a3e7401e8e1d0046009c21082030662132c01a803d1c3a01747ce8027084204c2011cc69006a18340818023013201dc35d89bf0516115402b82c0813318340818023006a01747d18f9d0d76009c06f82671c39008e01a80990236008a01ac033000a02cc0878113006a1b8c052412d9b022c3c7af410f80660014087805d11d5043e0198005016622a401a80050066054c3d6802f1c163d7c311802503d103de25a8e0a8133043c7cf4077807a04e40968027028a003c03b81890236117c02e80f7068610840b788870fde028407680c11b2e066c0d6824c80ef009c0a2800f027204b404c811b01ee03b403b40f78236340427a81d680ef004c30c805d1f6210840b788850fc606b403b80f7028502660138145001e046c22f85451626221c847857500ba03b47d883bd057a13d44bc8d9680ef01dc039822f018202646cb4145827204b401380ed00ba05143718fb0828b046c2108145172a22143f181470746365a0a3c0130c32084c04c824d01ee08bc0cf83e8828b2e3426581308273) (ReplayFast.packedGroup 6 0x13a403bc07500f2000c002802700ee236c365860f01b240a4262902709ea002c057407780ea000c0028127122e01a4812902900ee1de430484c70cea15144fc902680f3000c065805100f2182430086050006009c0358da30346020a03cc003019601d40038ff900f21b2c7fd80091c62229400d8da280f3009c035897b1b45001e0018075000a009c32f807911b61b2c03e8fff1fbe014403588d91b4605c40038ffc8107034c750407d80f201f40138b47015d01f61e980790cbe000c03a800502e201445f5908309ea01fc001807b12f6373a03dc2c51a361f544bf40798cbe000c03a802700f201ec03e83d307b2020c1528093023e08bc0fa82290456095c17e896f09f602161ef8dce8107009c03e80750006001403d906b09f6002c834407d804e01d403c807b00a2423c04b84af0366068403880af0772132c28e858d083213d42d88487098601f46898d1109a901f632f8003000a00cc04980e9045e031c34e8bd1019101ee01380750006001403c8fff024e245c094883300a2236433389e709f63ff403e8071083201ec4bd822f155e368a03ecffd00060f646d18007800e425c2948ea080f7197c34e87770f362c1c07c4079800601d432f806900ef006c5054075804e0724001407387be372a036d025007f01a40014027804e02f401f897b1b7900fe05e80271fd6000c019807f1ef5009e05e8665007e009c022c97b1b42006e00d8002804f000c0348027007e19940208045228215cc20c8097231e019c1cc84cb0986271c6384045807e010405e897b0089019e05e897b1b5d00fe0018033017a00fa013c003006602f4013803f806e3d7c0be81ee804f00fc4bd8665004e066c05e80410089009e0018665056e034c5e480bd0006010402888f71b8202f46e3806900ce2fac0dc8026808301fc001403f807e034c5e48040807f000c05e82b71fea00fc4cc81fb03a1019e6d78dc71a9200046e1404581d235c2021c8a500f9010600180bd1fde36840ba8e2e807f02f474f4035800605ac6cf401d83460072013c1711b89008e24a84550e11006e091831d00a1005e3328003056e00cc12a8638802b000c15b803303ba0dc2009c66500060adc36580d7038210645608c650731004612b809c801f19940018097009a046488e811b13f211541d98c7715920d9c20c82bf10b204c2005c3d300a2420c09388fb0232298c3cd82c506ae2b2435c83b300d9002609190d9046a109c48081c70dba04f2001c0090026470400140098086000e00482490012002c00780030022009c00d801504ce3ec2007c00b0012005c7d880030022009c84d800f1836079a00bc00b0012000c00880270492099c00d400b80060044013884d0022009c22e8003802e00a400880350006031c075803e800700fc00b8139002e000c01f8011004e2c3c011801523a602941278041008a01ec00580ed037e363c7d282d300e5011600880270046005c8e98003002a0294127803f008205540228b0f045e019c00580ed037e363c7d280739c3a221452c87e321b22e2c03a4067802e198c6424041807e00d400880270a8a1534005807b062a05ec0c040238006008c0058011004e00fc2a68017002a474c0528097047242f40b18e1c807f00d400b80110132009a01ac6e1002f0ad4004c0bd0012020c033801711b6011400480bd095e3e7c03080e91df20c844bd84e7002a1f4c84d800b1b2612441d6800f01821064251803f006a0a940208fbf00f201cc26c8117063d01ce00a84e7020e05a40668072808308d4106403f802e139c2488015075a128c84d897b01c20c8400587d30a92236c0228009017a004404a8cbd007e17cc2708fbf17de02cc35e87791302094c0994017817a00247d68011004e0104710801704fe003a020c009017a01da00bc0bd00123eb40088085002e02345e4800b004e02f47df82db008219cc022408d801202f42158f52802f002405e8016810b02f400480170cbe02f400484af1f3e021417e822b104a08bc01a829901b5021605e8009001613ec7cf8fc30f36004401380e9149e2d9408c81271df2426c0cc8545109e447447d816104f603e4078804502221b62041c0771c41010620f80bd0ef228240a54017864207fa004c011004e00241d280448013004400480170082017e01e80c6808325ec008802708ba03a46c780ef0401005e0048011004e049c3ac874b02da217c27a85450da21b3c261800b0996154c36f80c7003e003c0a3809710fa42f400780170e96154c66f8c9b1c3e055c0418fb6802f12c415e82c2801310ac004805f0da2002c09d86cf00820044013800f002e0044013800f08ba327464d8d911f3a3edc70f8157111a020e22e8759012e0d140f887c70b5613dc3f9825f0a8e107441390e30141002602f813b008202f400880270012096405c80831c3e1f1c2118a391f65020e12c800f0012004405d802680bf004408040418022009c0b68011004e04ec04b90bd017e0044013845d00ae0b0a008c041010a00440be80b480230104008815900be33dc04b897b0022010405e808500be199404180e91df21c146b540839c3a3e947cf85c71b1d00464bd803d0082474c03e823d048e023463b8829011e004436785150cea03d404181250f7e2672041c3410aca2dec296401180be021402086bb0022059c047803723a6))) (q (q (ReplayFast.packedGroup 6 0xc01980430332007c476802111ce130401340218006001c0028bc901a600ac10f8257004218e42fc8199026e048415d809c8063003c5e4897b000200544928013004e1b2c1338d5080232f2400780010cea132c16e854503ee25ec00a8013000213a46a889250021003e00980070006003c32f806901a62f24018867509d240cc6db81751c8100c600b800f0c122f24001801500020ff401980e9018e007c1c783d0801f008400b8003000e001401886cb01a613a45f5827b179200ac021819911da17e4158813702122a3c15d82ef001e1bea021c00300020ff40198058805708a41168919005605da018c03f000e005c00980d3008236da00bc0d3000601a4009801500020ff45e483a500b9004e0188007012e42f4028908f000600cc00083fd0026031c00b8015000a01a44bd804308f23aac15e8dac8087000c019800107fa004c0638017002a001c0028fe9008e3a72018c001000600cc1fe8013018e005c0038015000a01a44bd8bc90062006c304816c8063367c6d6891f1a89004e4bd803d000e00c40a08017002a000c0028001095e025c8c790bd07ae004c5da8dad1772351457c8163100a116c22b85470bb900c600b8007000601a401e897b1c5a367c0ba801b0cbe3f8a00bc007002a00041fe800300660a9409190d9002e00c436781d501d2031c4bd8007038a000c034892d031100c600382a50086005c0018069024643644bd80311b71010e09190d9024e212c00182c5038e027414e822f04ae0bf41124017802e1824013c00102da005200bc007012608bc001812321b20a94018801500020ff404b918f07ae00cc114822b01d2095c17e80c712de0c2447f8003002a0144841825703ca0aec01e8001095e005c35785f9026e06da00bc097217a01443f7908f08be07c443385bb02de028c57c85ab07aa161c0d88c0109fd00560018069002a000c003812321b2005c152803100ce02f400a8003000e001404b90bd231e00041fe8033095e25ec5df8bc11b8e03a4063803d1a9219bc57c8a9502c61b3c2a38dc5091210ba00bc0bd002e0f7400a800300fe001a00bc0150006001c03f84e9002a000c00b82c5004d005e2748017004f02f433a897b1b89005e5f584f5039e000c0038005017a25ec3cd8dc6802b001c05e80150c12011200ac015017a3fcc0018007000a3fd4000801711b63f743378b651c5e1f344528da103f6006c5a2865f04ae3fbc02989030cfd005e00a80bd1fe6001c00b8fef0cbe011200bc007017a3fc40938917000600147fa80010ef2005c26584c70a8a27e200bc67f00d23f7200ac003000e001405e84fb0c42005415d8ff51fde0b7405485450f3205fc7f88779024e245c06a40158006001c0c380bd03a1004e0c6801a802313ec730400f80061804008822c800f000c019802f000600cc01b8bc9017a000c0198e0f1ebe00040a98f8507fa01a47b68097217a001c27e80c6800f00042108003006600dc3f490bd02c6192c2a284552312065c0b48cca8003000c0198027005e000c00080070cca0adc4bd800f06a2145433a854500362fac2658dad1b520a5c27d83931b4d003e001800100d2001c4bd8665056e009c2578051012e006c84788d91b56367c6d6804d001e14a46558545068244ac02a89c708ea126a003c00300d2004c00380010cca000c013897b00a2006c6ad80e91ade018461b81a2802703a400080070cca006c069800300d205f46b740078002199400182b7004e045400380d3012e010c02680e91afa002c03082971af5001e00180270002001c00986650086047c0fa806101d2045400b8097009a0f4c094884f00a223dc15b82970092181c4408065002a131406186268093191c322872d05f6038c0318d791af60a9402482c5034e1c32032c0010aca009c00386650086025c02683d300a2423c27a83bd14d6000c15b81dd023e07d431b8015051e307c29a836880ab0004013815f2255010e028908f153a45042b9845508320ef44388130802f000c15b80e9196d004e0008665029215cc2b285590d96001c0138051012e423c8c78beb09d213d41de845518ee010c02a801703f2183c009405580060adc0c5861501160152021c003056e077431b801500de307c30a8054800f00043328007029215cc2b28003056e009c5f5800d09ea014484783bd08aa31dc21a85d10a6e28140d2863a800f00040038093045e010a003c03d0002000c0138115114a03a46bc400180ea01b4001806b00a2420c03c8007004e01c41e983d9000201dc33a8515099601946e5866d1b9900060289083000600140198d1b03ea0004074805e80030f641e9838d07be01cc6e6809f0002352a03bc003000a41a4832906d1b9e00044528e5480e301b40018051211e01e401384af035602bc0d0807107721b3c2d8851d090e163403b82c51a2e346427f4077800601d40c3806d000601d4002806b0342132c01380af09ea130c2a281ab0d9e049c48b800712f6372c6e68dd101e6373a035c00300f201dc16286cb004e01d403681ab07a604a4419806b000e001408590651b9e229472a89a303ea021203bc6cb004e01d4036800303560f4c028908300d601e40038005015a07d45f581bd09ea0f7c03d8dce80db001c001806d00d2408a036c079000601d40028077099601f4093885f00da03941528a8c80fb) (ReplayFast.packedGroup 5 0x8bc31c4019800200f43328183030a18e4043821c80172294004c00100060014019809700a203b44bd8d4d1bb200646e48665004201341e9800b0dde375c049800901d2188408f8061045e374c6ba81a303ea1d5c0da8bd11abe1cf42fc40218002000c0198d4d0032372433281290f9a0014003801f1abe03a45be8d750dde03ec0048dd2803302041338006802b03a400a4017804200640038017096a2bc40018025000a00a401080411c760b9c71a4029804a009e32f801a804b00840768019000e000c019803700420bc407b4017802e000c0fd8021024602ac86c8257038608bc3ab801b0cbe2d6c0768ff9007a05d471840178042000c01982650032001c0018033006e0094016802701ba474c00b4027800600cc4548021804e199400d8020804f0004001802103f6001400c8007004e3fdc0c38103054a0b1482e82ab20bd009e00080190042009c00380290326006c30281e9007a38ca013c0010032001c001802103f6001401980c7004e064c80385cb0002000c055891f1566095c7198b032001009e0008003004207ec08f8ff68043006400380030066044c00c8007000600cc01b82f1005a0adc00fc01701b900660018033005e015c02883d90006006400f8021072a07ec84787dd21060eec04d803b0072078c27a851d0b6204ac15d80270b06125c097402780023b1c6124021a31e025a00fc3d9034100661ec81a107b212cc057401788e6012c85c4015807a016a003c00300d2000400f801501d603b40034015802a00640108e2f0032005c3328045039a000a00bc019000600cc7af80190006001408c88891fd6005c7fa40218002007e7f6801981da000400181dd021e010461540178a9a058a00ac001130a405a009c001002a004c6d28fed1fee426487a8e3304ce3f8200ac013002e00546d190f51fbd005600b80150066006407e801d21ea013a00ec0331b0200146d64019802e006487a814c8033076400bc013002e00cc075805e802f004c00a80171b4600646a4801d084203146e3401980663604002801e802f004c00a80170f76006200fc277096a38ea00cc019003b00cc002812c80333fd41cd8e2e802f3fac27c801903ba025c0ad887d07a60ef422a80eb00b604d44a9813f142e0b5c0db4015802636ac87a8fe721323ff425a8e388027004c0698daa8027004c0698da0802700043a284f901a6025c43e80eb077a115463b8bc9019e35b2008c0d31b3d003e1968638800f00f47844001802a00040098003004e181c30186cb003a0142000c003002a001c0028001002e003c0088bc90062007c304865f035619bc732800b1cc5007e00b80111792)) (q (ReplayFast.packedGroup 4 0x40048fe901fa3f82007c0090cca006c008400d801600340698001000601a4004800f03f6270a007c003058a02b2006c003001201a4019800d000e2c3c007803d02ca0004001800901da38fc6d980fb02ea40aa007c0010012000c0348bd4801b002c0008003001201a400280ed04e60344758400b800200240018069182e40ba004c001002e000c004897b003a36940058da30736351401e83788017000c4bd811914c6025c3f9801d001a001c0058d5903e6097415d80230e1236ac22a8b29105d002e0068007000625ec00580050032007a006c00112f6000c00580050032351433280511b4a0ec40068d59002600ac310817104ae36a4044820f0832369c63b860d08aa0652006c0010232298c04b887d00a2369400e872f134207cc12e81e11b5613d415d87990c421cac30181a28017000c01986408013005c0018033001200dc0698001000600cc00b89b5001300240068003001200140058019012e42f4019803d001e008400a814f01bd008600080c71bb211346e4400f801200f400180050016006420c8025001e092c0768020801f003c0484025807a000c01986050ab5003e007822a804300046e9841f1b910066000812321b2000c0028665007a003400c8021021a132c432813108320872010c6650006001414f81f9038e) (ReplayFast.packedGroup 3 0xc034800100121c1c000803f001200147f0800d008231e2002c0ed007e003400480071fc6001400a8fde800b00fc001800d000a00247f48f070a9a00f48658e2c800f183432f800b0c4200fc0048003001a014400d8d9f00222c3c74e81a3000d003600180690019002e0008009000600cc034800b133d00360008009000600cc4cf400b8012000c034800b001a3c1c01e800f1d3a004c00ac01512f6367a00ac6650035004e00080091c5a000c0028fe91fc23f7c1e58b1f1fc6009c0a6400f8002000c034803d001238b40028fe91fc2003c7ef83cb1fc6197c0098007161e00ac12b80348027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43549 : (runProg 6 (evenMask 217) (s43549,get4 s43549 0) p43549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h57 h69 h74 h75 h85 h89 h97 h116 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s43549 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R Z7713 u89 89),(R u65 Z19 65)⟩,⟨Z1016,Z5242,Z1016,Z1016⟩,⟨Z1874,Z6095,Z1874,Z1874⟩,⟨(R u113 Z2507 113),Z6941,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z288,Z3656,Z288,Z288⟩,⟨(R u32 Z1221 32),Z5525,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2028 u119 119),Z6366,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2768,Z7086,Z2768,Z2768⟩⟩,⟨⟨(R u74 Z504 74),Z3858,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1479,Z5723,Z1479,Z1479⟩,⟨Z2217,Z6584,Z2217,Z2217⟩,⟨Z2999,Z7420,Z2999,Z2999⟩⟩,⟨⟨Z707,Z4896,Z707,Z707⟩,⟨(R u96 Z1653 96),Z5856,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2346,(R Z6795 u89 89),Z2346,Z2346⟩,⟨Z3176,Z7536,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3463,Z7741,(R u75 (R u65 Z125 65) 75)⟩,⟨(R u85 Z1077 85),Z5288,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1931,Z6140,Z1931,Z1931⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6962,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3710,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1309,Z5565,Z1309,Z1309⟩,⟨(R u112 Z2065 112),Z6414,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u55 Z2789 55),(R Z7120 u89 89),(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3876,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1532 32),Z5757,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2248 48),Z6636,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3046,Z7451,Z3046,Z3046⟩⟩,⟨⟨Z766,Z5001,Z766,Z766⟩,⟨Z1753,Z5895,Z1753,Z1753⟩,⟨(R u112 Z2385 112),(R Z6830 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u55 Z3228 55),(R Z7580 u89 89),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩⟩,⟨⟨⟨Z174,Z3512,Z7773,Z174⟩,⟨(R u85 Z1126 85),Z5368,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1960,Z6297,Z1960,Z1960⟩,⟨(R u116 Z2675 116),Z6998,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z354,Z3767,Z354,Z354⟩,⟨Z1371,Z5621,Z1371,Z1371⟩,⟨Z2121,(R Z6502 u89 89),Z2121,Z2121⟩,⟨(R u116 Z2878 116),Z7143,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z618,Z4776,Z618,Z618⟩,⟨(R u32 Z1576 32),Z5806,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2286 112),Z6717,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3101,Z7473,Z3101,Z3101⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5068,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1797,Z5995,Z1797,Z1797⟩,⟨(R u112 Z2430 112),Z6851,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7602,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z191,Z3617,Z7802,Z191⟩,⟨(R u85 Z1175 85),Z5464,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u55 Z1991 55),Z6323,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u113 Z2724 113),Z7028,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z401,Z3824,Z401,Z401⟩,⟨(R u32 Z1426 32),Z5679,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2168,Z6543,Z2168,Z2168⟩,⟨(R (R Z2968 u50 50) u57 57),Z7398,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4849,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1627 32),Z5828,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2330,Z6743,Z2330,Z2330⟩,⟨Z3139,(R Z7514 u89 89),Z3139,Z3139⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5171,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1843 u52 52),Z6044,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2473 112),Z6883,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3359,(R Z7690 u89 89),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3433,(R Z7724 u89 89),(R u65 Z64 65)⟩,⟨(R u116 Z1022 116),Z5256,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6114,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2515 113),Z6946,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z294 u69 69),Z3665,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1236 96),Z5531,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z6375,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2775,Z7092,Z2775,Z2775⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3862,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u85 Z1500 85),Z5731,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u75 Z2225 75),Z6598,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3018,(R Z7435 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z724,Z4903,Z724,Z724⟩,⟨(R u96 Z1657 96),Z5861,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2351 48),Z6801,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3189,Z7541,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3488,Z7747,(R u75 (R u65 Z129 65) 75)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5297,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1944,Z6149,Z1944,Z1944⟩,⟨(R u113 Z2616 113),Z6968,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z333,Z3724,Z333,Z333⟩,⟨Z1329,Z5574,Z1329,Z1329⟩,⟨(R u112 Z2073 112),Z6422,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u55 Z2797 55),(R Z7126 u89 89),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3880,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1546 96),Z5785,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2255 48),Z6648,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3050,Z7456,Z3050,Z3050⟩⟩,⟨⟨Z777,Z5016,Z777,Z777⟩,⟨(R Z1760 u97 97),Z5954,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2389 112),(R Z6836 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R Z3258 u119 119),(R Z7586 u89 89),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨Z178,Z3555,Z7779,Z178⟩,⟨(R u85 Z1130 85),Z5389,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1971,(R Z6305 u89 89),Z1971,Z1971⟩,⟨(R u116 Z2679 116),Z7004,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z360,Z3774,Z360,Z360⟩,⟨(R u75 Z1394 75),Z5633,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6514 u89 89),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2924 113),Z7149,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u9 Z624 9),Z4789,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1582 32),Z5811,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2307,Z6722,Z2307,Z2307⟩,⟨Z3114,Z7486,Z3114,Z3114⟩⟩,⟨⟨Z920,Z5083,Z920,Z920⟩,⟨Z1801,Z6002,Z1801,Z1801⟩,⟨(R u112 Z2434 112),Z6856,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3322,Z7607,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z261,Z3632,Z7815,Z261⟩,⟨(R u85 Z1186 85),Z5478,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u55 Z1997 55),Z6338,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z2736,Z7069,Z2736,Z2736⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3829,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1440 96),Z5686,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2172 74),Z6559,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2984,Z7403,Z2984,Z2984⟩⟩,⟨⟨Z671,Z4858,Z671,Z671⟩,⟨(R u32 Z1636 32),Z5833,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2334,Z6779,Z2334,Z2334⟩,⟨Z3150,(R Z7520 u89 89),Z3150,Z3150⟩⟩,⟨⟨Z968,Z5185,Z968,Z968⟩,⟨(R u116 Z1847 116),Z6052,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2477 112),Z6891,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3378,(R Z7696 u89 89),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3451,(R Z7731 u89 89),(R u65 Z68 65)⟩,⟨(R u116 Z1028 116),Z5266,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6126 u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6951,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3672,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1244 96),Z5556,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z6396,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2779,Z7098,Z2779,Z2779⟩⟩,⟨⟨(R u75 Z544 75),Z3867,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u85 Z1507 85),Z5741,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2229,Z6617,Z2229,Z2229⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7441 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z746 u11 11),Z4920,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5867,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2361 48),Z6808,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3206,Z7547,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z159,Z3495,Z7753,Z159⟩,⟨Z1111,Z5305,Z1111,Z1111⟩,⟨Z1951,Z6158,Z1951,Z1951⟩,⟨(R u116 Z2663 116),(R Z6984 u89 89),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z345,Z3758,Z345,Z345⟩,⟨(R u74 Z1349 74),Z5585,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2084,Z6444,Z2084,Z2084⟩,⟨(R u55 (R Z2808 u51 51) 55),Z7130,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨(R Z590 u11 11),Z4743,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1556 96),Z5791,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),Z6684,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3074 u52 52),Z7461,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5028,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z5976,Z1765,Z1765⟩,⟨(R u48 Z2406 48),Z6840,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R Z3262 u119 119),Z7590,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z182,Z3564,Z7789,Z182⟩,⟨Z1139,Z5417,Z1139,Z1139⟩,⟨Z1975,Z6310,Z1975,Z1975⟩,⟨(R u49 Z2686 49),Z7009,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z377,Z3814,Z377,Z377⟩,⟨Z1404,Z5649,Z1404,Z1404⟩,⟨Z2153,(R Z6526 u89 89),Z2153,Z2153⟩,⟨(R u113 Z2936 113),Z7155,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u9 Z631 9),Z4816,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1602 96),Z5815,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2314,Z6728,Z2314,Z2314⟩,⟨(R Z3126 u57 57),Z7491,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z927,Z5139,Z927,Z927⟩,⟨(R Z1817 u97 97),Z6020,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u48 Z2456 48),Z6862,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3333,Z7613,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3639,Z7825,(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1203 32),Z5487,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2014,Z6346,Z2014,Z2014⟩,⟨Z2748,Z7074,Z2748,Z2748⟩⟩,⟨⟨(R u74 Z496 74),Z3847,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1450 96),Z5697,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2182 74),Z6566,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2991,Z7409,Z2991,Z2991⟩⟩,⟨⟨(R Z693 u10 10),Z4868,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1645 96),Z5837,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2338,Z6784,Z2338,Z2338⟩,⟨Z3155,Z7524,Z3155,Z3155⟩⟩,⟨⟨(R Z986 u81 81),Z5192,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u116 Z1854 116),Z6064,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2481 112),Z6900,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3385,(R Z7702 u89 89),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3456,Z7736,(R u65 Z115 65)⟩,⟨(R u116 Z1034 116),Z5280,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1924,Z6133,Z1924,Z1924⟩,⟨(R u113 Z2555 113),Z6957,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z309,Z3701,Z309,Z309⟩,⟨(R u9 Z1260 9),Z5561,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2050 48),(R Z6408 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2783,Z7104,Z2783,Z2783⟩⟩,⟨⟨(R u75 Z548 75),Z3871,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1522 32),Z5745,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2235 75),Z6623,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3035,Z7445,Z3035,Z3035⟩⟩,⟨⟨(R u75 Z761 75),Z4942,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5871,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z6813,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3211,Z7560,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3501,Z7767,(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1119 u21 21),Z5310,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1956,Z6166,Z1956,Z1956⟩,⟨(R u116 Z2671 116),(R Z6990 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3762,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1355 u89 89),Z5603,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6495 u89 89),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2840,Z7137,Z2840,Z2840⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4760,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1560 96),Z5798,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),Z6710,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u116 Z3080 116),Z7467,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5056,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5987 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2410 48),Z6846,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7596,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3613,Z7796,Z187⟩,⟨(R u55 Z1155 55),Z5452,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u55 Z1980 55),Z6318,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u49 Z2698 49),Z7017,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z382,Z3820,Z382,Z382⟩,⟨(R u32 Z1419 32),Z5658,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2164,Z6536,Z2164,Z2164⟩,⟨Z2959,Z7165,Z2959,Z2959⟩⟩,⟨⟨Z648,Z4828,Z648,Z648⟩,⟨(R u96 Z1606 96),Z5824,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2326,(R Z6737 u89 89),Z2326,Z2326⟩,⟨Z3132,Z7496,Z3132,Z3132⟩⟩,⟨⟨(R Z933 u81 81),Z5160,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1822,Z6028,Z1822,Z1822⟩,⟨(R u48 Z2465 48),Z6868,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3341,Z7626,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z284,Z3645,Z7832,Z284⟩,⟨(R u32 Z1215 32),Z5507,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2024 u119 119),(R Z6358 u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2755 u50 50),Z7080,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R u74 Z500 74),Z3854,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1457 96),Z5706,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2203,Z6573,Z2203,Z2203⟩,⟨Z2995,Z7414,Z2995,Z2995⟩⟩,⟨⟨(R u74 Z702 74),Z4878,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1649 96),Z5849,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2342,Z6790,Z2342,Z2342⟩,⟨Z3163,Z7530,Z3163,Z3163⟩⟩,⟨⟨Z991,Z5217,Z991,Z991⟩,⟨(R u116 Z1863 116),Z6074,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2485 112),Z6936,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3393,(R Z7707 u89 89),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3401,(R Z7715 u89 89),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨Z1017,Z5248,Z1017,Z1017⟩,⟨(R Z1892 u33 33),Z6096,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2508 113),Z6943,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z289,Z3660,Z289,Z289⟩,⟨(R u96 Z1229 96),Z5526,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2029 u119 119),Z6372,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2770,Z7087,Z2770,Z2770⟩⟩,⟨⟨(R u74 Z505 74),Z3859,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1482,Z5724,Z1482,Z1482⟩,⟨Z2218,Z6592,Z2218,Z2218⟩,⟨Z3005,Z7421,Z3005,Z3005⟩⟩,⟨⟨(R u74 Z714 74),Z4897,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1654 96),Z5857,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2347,Z6797,Z2347,Z2347⟩,⟨Z3181,Z7537,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,Z7743,(R u65 Z126 65)⟩,⟨(R u85 Z1083 85),Z5289,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1934,Z6142,Z1934,Z1934⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6963,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3715,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1312,Z5568,Z1312,Z1312⟩,⟨(R u112 Z2067 112),Z6416,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u55 Z2790 55),(R Z7121 u89 89),(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3877,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1533 32),Z5759,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2249 48),Z6642,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3047,Z7452,Z3047,Z3047⟩⟩,⟨⟨(R u75 Z767 75),Z5002,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1755,Z5926,Z1755,Z1755⟩,⟨(R u112 Z2386 112),(R Z6831 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3234,(R Z7581 u89 89),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z175,Z3515,Z7774,Z175⟩,⟨(R u85 Z1127 85),Z5381,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1963,Z6298,Z1963,Z1963⟩,⟨(R u116 Z2676 116),Z7000,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z356,Z3769,Z356,Z356⟩,⟨Z1373,Z5623,Z1373,Z1373⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6504 u89 89),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u116 Z2879 116),Z7144,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R u9 Z619 9),Z4779,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1577 32),Z5807,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2287 112),Z6718,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3105,Z7480,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5071,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1798,Z5996,Z1798,Z1798⟩,⟨(R u112 Z2431 112),Z6853,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7603,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z192,Z3618,Z7809,Z192⟩,⟨(R u85 Z1177 85),Z5473,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u55 Z1993 55),Z6324,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7029,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z403,Z3826,Z403,Z403⟩,⟨(R u32 Z1430 32),Z5681,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2169 74),Z6544,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7400 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z667 u73 73),Z4850,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1628 32),Z5830,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2331,Z6745,Z2331,Z2331⟩,⟨Z3141,(R Z7515 u89 89),Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5177,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1844 u52 52),Z6046,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2474 112),Z6887,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3372,(R Z7692 u89 89),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3434,(R Z7725 u89 89),(R u65 Z65 65)⟩,⟨(R u116 Z1024 116),Z5257,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6116,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6948 u89 89),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3666,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1238 96),Z5543,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z6376,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2776,Z7094,Z2776,Z2776⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3863,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u85 Z1501 85),Z5733,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2226,Z6600,Z2226,Z2226⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7436 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z738,Z4911,Z738,Z738⟩,⟨(R u96 Z1658 96),Z5862,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2352 48),Z6804,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3191,Z7543,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,Z7749,(R u65 Z130 65)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5298,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1946,Z6150,Z1946,Z1946⟩,⟨(R u113 Z2617 113),Z6970,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z336,Z3733,Z336,Z336⟩,⟨(R Z1330 u10 10),Z5576,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2074 112),Z6424,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u55 Z2802 55),(R Z7127 u89 89),(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,⟨(R u96 Z1547 96),Z5787,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2259 48),Z6650,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3051,Z7458,Z3051,Z3051⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5020,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1761 u97 97),Z5956,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2402 48),(R Z6837 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3259 u119 119),(R Z7587 u89 89),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨Z179,Z3559,Z7780,Z179⟩,⟨(R u85 Z1131 85),Z5399,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1972,(R Z6306 u89 89),Z1972,Z1972⟩,⟨(R u116 Z2680 116),Z7006,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z365,Z3810,Z365,Z365⟩,⟨Z1395,Z5637,Z1395,Z1395⟩,⟨Z2136,(R Z6516 u89 89),Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z7150,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u9 Z625 9),Z4795,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1599 96),Z5812,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2309,Z6723,Z2309,Z2309⟩,⟨Z3115,Z7487,Z3115,Z3115⟩⟩,⟨⟨Z921,Z5092,Z921,Z921⟩,⟨(R Z1813 u97 97),Z6003,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2435 112),Z6858,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3326,Z7609,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z262,Z3633,Z7816,Z262⟩,⟨(R u85 Z1188 85),Z5479,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2004,Z6340,Z2004,Z2004⟩,⟨Z2742,(R Z7071 u89 89),Z2742,Z2742⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3830,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1444 96),Z5689,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2177 74),Z6560,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2985,Z7404,Z2985,Z2985⟩⟩,⟨⟨Z679,Z4860,Z679,Z679⟩,⟨(R u32 Z1642 32),Z5834,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2335,Z6780,Z2335,Z2335⟩,⟨Z3152,(R Z7521 u89 89),Z3152,Z3152⟩⟩,⟨⟨(R Z983 u81 81),Z5186,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1848,(R Z6058 u89 89),Z1848,Z1848⟩,⟨(R u112 Z2478 112),Z6892,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3380,(R Z7697 u89 89),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3452,(R Z7732 u89 89),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1029,Z5267,Z1029,Z1029⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6128 u89 89),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6952,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z299,Z3675,Z299,Z299⟩,⟨(R u96 Z1245 96),Z5557,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z6398,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2780,Z7099,Z2780,Z2780⟩⟩,⟨⟨(R u75 Z545 75),Z3868,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1508,Z5742,Z1508,Z1508⟩,⟨(R u75 Z2230 75),Z6619,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3028,(R Z7442 u89 89),Z3028,Z3028⟩⟩,⟨⟨(R Z747 u11 11),Z4927,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5868,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2362 48),Z6809,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3207,Z7550,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z160,Z3496,Z7760,Z160⟩,⟨Z1113,Z5306,Z1113,Z1113⟩,⟨Z1953,Z6159,Z1953,Z1953⟩,⟨(R u116 Z2664 116),(R Z6985 u89 89),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z346,Z3759,Z346,Z346⟩,⟨(R u74 Z1350 74),Z5586,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u9 Z2087 9),Z6448,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z7132,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨(R Z591 u10 10),Z4750,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1557 96),Z5792,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),Z6688,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3075,Z7463,Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5041,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,Z5978,Z1770,Z1770⟩,⟨(R u48 Z2407 48),Z6841,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3264,Z7592,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z183,Z3566,Z7790,Z183⟩,⟨Z1140,Z5434,Z1140,Z1140⟩,⟨Z1976,Z6312,Z1976,Z1976⟩,⟨(R u49 Z2687 49),Z7013,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z378,Z3816,Z378,Z378⟩,⟨(R u75 Z1405 75),Z5651,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2158 u10 10),(R Z6528 u89 89),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z2942 u89 89),Z7156,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z634,Z4817,Z634,Z634⟩,⟨(R u96 Z1603 96),Z5816,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2315,Z6733,Z2315,Z2315⟩,⟨(R Z3127 u57 57),Z7492,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z930 u81 81),Z5143,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1818,Z6022,Z1818,Z1818⟩,⟨(R u48 Z2457 48),Z6864,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3335,Z7615,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3641,Z7826,(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z5499,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,Z6348,Z2016,Z2016⟩,⟨Z2749,Z7075,Z2749,Z2749⟩⟩,⟨⟨(R u74 Z497 74),Z3848,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1451 96),Z5701,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,Z6568,Z2183,Z2183⟩,⟨Z2992,Z7410,Z2992,Z2992⟩⟩,⟨⟨(R Z694 u10 10),Z4871,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1646 96),Z5842,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2339,Z6785,Z2339,Z2339⟩,⟨Z3156,Z7526,Z3156,Z3156⟩⟩,⟨⟨(R Z988 u81 81),Z5198,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u116 Z1856 116),Z6066,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2482 112),Z6932,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3388,(R Z7703 u89 89),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3458,Z7738,(R u75 (R u65 Z116 65) 75)⟩,⟨(R u116 Z1035 116),Z5283,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1925,Z6134,Z1925,Z1925⟩,⟨(R u113 Z2556 113),Z6958,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z310,Z3703,Z310,Z310⟩,⟨(R u9 Z1266 9),Z5562,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u112 Z2058 112),Z6409,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2784,Z7106,Z2784,Z2784⟩⟩,⟨⟨(R u75 Z556 75),Z3873,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u32 Z1523 32),Z5746,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2236,Z6624,Z2236,Z2236⟩,⟨Z3041,Z7446,Z3041,Z3041⟩⟩,⟨⟨(R u75 Z762 75),Z4969,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1749,Z5872,Z1749,Z1749⟩,⟨(R u112 Z2376 112),Z6815,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u55 Z3222 55),Z7566,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3505,Z7768,(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1122 85),Z5311,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1957,Z6168,Z1957,Z1957⟩,⟨(R u116 Z2672 116),(R Z6991 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3763,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1360,Z5608,Z1360,Z1360⟩,⟨Z2110,(R Z6496 u89 89),Z2110,Z2110⟩,⟨(R u55 Z2843 55),Z7138,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨(R u75 Z599 75),Z4767,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1561 96),Z5801,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),Z6712,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u116 Z3086 116),Z7469,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z883,Z5058,Z883,Z883⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5988 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2411 48),Z6847,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7597,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z188,Z3614,Z7798,Z188⟩,⟨(R u55 Z1158 55),Z5453,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨Z1988,Z6320,Z1988,Z1988⟩,⟨(R u113 Z2712 113),Z7019,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z385,Z3821,Z385,Z385⟩,⟨(R u32 Z1420 32),Z5670,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2165,Z6540,Z2165,Z2165⟩,⟨Z2962,Z7166,Z2962,Z2962⟩⟩,⟨⟨Z654,Z4837,Z654,Z654⟩,⟨(R u96 Z1607 96),Z5825,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2327,Z6738,Z2327,Z2327⟩,⟨Z3133,Z7500,Z3133,Z3133⟩⟩,⟨⟨(R Z934 u81 81),Z5163,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1825,Z6030,Z1825,Z1825⟩,⟨(R u48 Z2469 48),Z6875,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3351,Z7631,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z285,Z3647,Z7847,Z285⟩,⟨(R u32 Z1216 32),Z5508,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,(R Z6360 u89 89),Z2025,Z2025⟩,⟨(R Z2756 u50 50),Z7081,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R u74 Z501 74),Z3855,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1458 96),Z5707,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2206,Z6574,Z2206,Z2206⟩,⟨Z2996,Z7415,Z2996,Z2996⟩⟩,⟨⟨(R u74 Z703 74),Z4880,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1650 96),Z5851,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2343,Z6791,Z2343,Z2343⟩,⟨Z3164,Z7531,Z3164,Z3164⟩⟩,⟨⟨Z992,Z5225,Z992,Z992⟩,⟨Z1866,Z6076,Z1866,Z1866⟩,⟨(R u112 Z2487 112),Z6937,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3394,(R Z7709 u89 89),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3410,(R Z7716 u89 89),(R u65 Z62 65)⟩,⟨Z1018,Z5249,Z1018,Z1018⟩,⟨(R (R Z1893 u5 5) u33 33),Z6100,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2511 113),Z6944,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3661,Z292,Z292⟩,⟨(R u96 Z1232 96),Z5529,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,Z6373,Z2030,Z2030⟩,⟨Z2771,Z7088,Z2771,Z2771⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3860,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1485,Z5727,Z1485,Z1485⟩,⟨(R u75 Z2219 75),Z6594,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3006,Z7422,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z715 74),Z4900,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1655 96),Z5858,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2349 48),Z6798,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3182,Z7538,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z7745,(R u65 Z127 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5291,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1941,Z6143,Z1941,Z1941⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6964,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3716,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1316,Z5570,Z1316,Z1316⟩,⟨(R u112 Z2070 112),Z6418,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u55 Z2795 55),(R Z7123 u89 89),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3878,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1534 32),Z5760,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2253 48),Z6644,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3048,Z7453,Z3048,Z3048⟩⟩,⟨⟨(R u75 Z768 75),Z5003,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1756,Z5934,Z1756,Z1756⟩,⟨(R u112 Z2387 112),(R Z6832 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3250,(R Z7583 u89 89),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z176,Z3528,Z7775,Z176⟩,⟨(R u85 Z1128 85),Z5386,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1967,Z6299,Z1967,Z1967⟩,⟨(R u116 Z2677 116),Z7001,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z357,Z3771,Z357,Z357⟩,⟨Z1375,Z5624,Z1375,Z1375⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6506 u89 89),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z2890 u119 119),Z7145,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z621,Z4780,Z621,Z621⟩,⟨(R u32 Z1578 32),Z5809,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,(R Z6720 u89 89),Z2295,Z2295⟩,⟨Z3108,Z7481,Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5072,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1799,Z6000,Z1799,Z1799⟩,⟨(R u112 Z2432 112),Z6854,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3318,Z7604,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z193,Z3619,Z7810,Z193⟩,⟨Z1180,Z5476,Z1180,Z1180⟩,⟨(R u55 Z1994 55),Z6330,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7030,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z404,Z3827,Z404,Z404⟩,⟨(R u32 Z1431 32),Z5683,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2170,Z6552,Z2170,Z2170⟩,⟨(R (R Z2971 u50 50) u57 57),Z7401,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4854,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1629 32),Z5831,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2332,Z6746,Z2332,Z2332⟩,⟨Z3145,(R Z7517 u89 89),Z3145,Z3145⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5183,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1845,Z6048,Z1845,Z1845⟩,⟨(R u112 Z2475 112),Z6888,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3373,(R Z7694 u89 89),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3436,(R Z7726 u89 89),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u116 Z1025 116),Z5263,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1899,Z6120,Z1899,Z1899⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6949,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3668,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1241 96),Z5551,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z6384,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2777,(R Z7096 u89 89),Z2777,Z2777⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3864,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1502,Z5737,Z1502,Z1502⟩,⟨Z2227,Z6604,Z2227,Z2227⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7437 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z739,Z4912,Z739,Z739⟩,⟨Z1712,Z5864,Z1712,Z1712⟩,⟨(R u48 Z2359 48),Z6805,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3202,Z7544,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z141,Z3491,Z7751,Z141⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5303,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1948,Z6152,Z1948,Z1948⟩,⟨(R u116 Z2659 116),(R Z6982 u89 89),(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z343,Z3741,Z343,Z343⟩,⟨(R Z1333 u10 10),Z5582,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2076 112),Z6432,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u55 Z2803 55),Z7128,(R u55 Z2803 55),(R u55 Z2803 55)⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z3886,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1548 96),Z5788,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2260 48),Z6652,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3052,Z7459,Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5024,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1762 u97 97),Z5960,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2403 48),(R Z6838 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3260,Z7588,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z180,Z3560,Z7781,Z180⟩,⟨Z1134,Z5413,Z1134,Z1134⟩,⟨Z1973,(R Z6307 u89 89),Z1973,Z1973⟩,⟨Z2681,Z7007,Z2681,Z2681⟩⟩,⟨⟨Z372,Z3811,Z372,Z372⟩,⟨(R u75 Z1396 75),Z5642,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2144,(R Z6522 u89 89),Z2144,Z2144⟩,⟨(R u113 Z2930 113),Z7151,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z628,Z4803,Z628,Z628⟩,⟨(R u96 Z1600 96),Z5813,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2312,Z6724,Z2312,Z2312⟩,⟨Z3120,Z7488,Z3120,Z3120⟩⟩,⟨⟨Z922,Z5105,Z922,Z922⟩,⟨(R Z1814 u97 97),Z6004,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2436 112),Z6860,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3328,Z7610,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z263,Z3635,Z7817,Z263⟩,⟨Z1191,Z5480,Z1191,Z1191⟩,⟨Z2007,Z6342,Z2007,Z2007⟩,⟨Z2743,Z7072,Z2743,Z2743⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z3832,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1445 96),Z5692,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2178 74),Z6562,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2988,Z7406,Z2988,Z2988⟩⟩,⟨⟨Z680,Z4861,Z680,Z680⟩,⟨(R u96 Z1643 96),Z5835,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2336,(R Z6782 u89 89),Z2336,Z2336⟩,⟨Z3153,Z7522,Z3153,Z3153⟩⟩,⟨⟨(R Z984 u81 81),Z5189,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u116 Z1850 116),(R Z6060 u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2479 112),Z6894,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3382,(R Z7698 u89 89),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3454,Z7733,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 Z1030 116),Z5269,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6130,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2553 113),Z6954,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3697,Z300,Z300⟩,⟨(R u96 Z1247 96),Z5559,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),Z6400,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2781,Z7100,Z2781,Z2781⟩⟩,⟨⟨(R u75 Z546 75),Z3869,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u85 Z1512 85),Z5743,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u75 Z2231 75),Z6620,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3031,(R Z7443 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z748,Z4932,Z748,Z748⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5869,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z6810,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3208,Z7551,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z161,Z3498,Z7761,Z161⟩,⟨Z1114,Z5308,Z1114,Z1114⟩,⟨Z1954,Z6160,Z1954,Z1954⟩,⟨(R u116 Z2669 116),(R Z6987 u89 89),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R Z347 u69 69),Z3760,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u74 Z1352 74),Z5597,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u9 Z2090 9),(R Z6493 u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z7134,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4758,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1558 96),Z5793,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),Z6704,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3077 u52 52),Z7465,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5053,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5985 u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2408 48),Z6843,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7594,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3589,Z7794,Z185⟩,⟨Z1147,Z5439,Z1147,Z1147⟩,⟨Z1977,Z6314,Z1977,Z1977⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7014,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z379,Z3817,Z379,Z379⟩,⟨(R u75 Z1406 75),Z5652,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2159 u10 10),(R Z6530 u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2946,Z7157,Z2946,Z2946⟩⟩,⟨⟨(R u9 Z637 9),Z4818,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1604 96),Z5819,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2317,Z6734,Z2317,Z2317⟩,⟨(R Z3130 u57 57),Z7493,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z931 u81 81),Z5146,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1819,Z6024,Z1819,Z1819⟩,⟨(R u48 Z2458 48),Z6866,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3337,Z7617,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3642,Z7830,(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z5501,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,Z6350,Z2018,Z2018⟩,⟨Z2750,Z7077,Z2750,Z2750⟩⟩,⟨⟨(R u74 Z498 74),Z3849,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1452 96),Z5702,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,Z6570,Z2189,Z2189⟩,⟨Z2993,(R Z7412 u89 89),Z2993,Z2993⟩⟩,⟨⟨Z695,Z4874,Z695,Z695⟩,⟨(R u96 Z1647 96),Z5846,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2340,Z6786,Z2340,Z2340⟩,⟨Z3157,Z7528,Z3157,Z3157⟩⟩,⟨⟨Z989,Z5203,Z989,Z989⟩,⟨(R u116 Z1858 116),Z6068,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2483 112),Z6933,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3390,(R Z7704 u89 89),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3460,Z7739,(R u65 Z117 65)⟩,⟨Z1036,Z5284,Z1036,Z1036⟩,⟨Z1928,Z6135,Z1928,Z1928⟩,⟨(R u113 Z2557 113),(R Z6960 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z320,Z3704,Z320,Z320⟩,⟨(R (R Z1276 u17 17) u57 57),Z5563,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z6411,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2785,(R Z7118 u89 89),Z2785,Z2785⟩⟩,⟨⟨(R u75 Z557 75),Z3874,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1530 32),Z5751,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),Z6628,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3043,Z7448,Z3043,Z3043⟩⟩,⟨⟨(R u75 Z763 75),Z4992,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1750,Z5879,Z1750,Z1750⟩,⟨(R u112 Z2377 112),Z6817,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u55 Z3225 55),(R Z7578 u89 89),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩⟩,⟨⟨⟨Z172,Z3506,Z7769,Z172⟩,⟨(R u85 Z1124 85),Z5312,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1958,Z6294,Z1958,Z1958⟩,⟨(R u116 Z2673 116),Z6992,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z352 u69 69),Z3764,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1364,Z5617,Z1364,Z1364⟩,⟨Z2112,(R Z6498 u89 89),Z2112,Z2112⟩,⟨(R u55 Z2844 55),Z7140,(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨(R u75 Z601 75),Z4774,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1573 32),Z5803,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),Z6713,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u116 Z3087 116),Z7471,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z894,Z5062,Z894,Z894⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5992,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z6848,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7598,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z189,Z3615,Z7800,Z189⟩,⟨(R u55 Z1167 55),Z5455,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 Z1989 55),Z6321,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u113 Z2713 113),Z7020,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z386,Z3822,Z386,Z386⟩,⟨(R u32 Z1424 32),Z5671,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2166 74),Z6541,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2965,Z7170,Z2965,Z2965⟩⟩,⟨⟨Z660,Z4841,Z660,Z660⟩,⟨(R u96 Z1608 96),Z5826,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2328,Z6740,Z2328,Z2328⟩,⟨Z3137,(R Z7512 u89 89),Z3137,Z3137⟩⟩,⟨⟨Z936,Z5164,Z936,Z936⟩,⟨Z1831,Z6032,Z1831,Z1831⟩,⟨(R u48 Z2471 48),Z6877,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3352,(R Z7688 u89 89),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z286,Z3649,Z286,Z286⟩,⟨(R u32 Z1218 32),Z5520,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2026 u119 119),Z6362,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z2759 u50 50),(R Z7084 u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R u74 Z502 74),Z3856,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1466,Z5712,Z1466,Z1466⟩,⟨(R Z2211 u11 11),Z6575,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z2997,Z7416,Z2997,Z2997⟩⟩,⟨⟨(R u74 Z704 74),Z4882,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1651 96),Z5852,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2344,Z6792,Z2344,Z2344⟩,⟨Z3165,Z7532,Z3165,Z3165⟩⟩,⟨⟨(R Z1014 u52 52),Z5227,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1871,Z6084,Z1871,Z1871⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6938,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3395,(R Z7710 u89 89),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3432,(R Z7717 u89 89),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u116 Z1019 116),Z5253,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6110,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2512 113),Z6945,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z293,Z3663,Z293,Z293⟩,⟨(R u96 Z1235 96),Z5530,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),Z6374,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2774,Z7090,Z2774,Z2774⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3861,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R Z1490 u21 21),Z5730,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u75 Z2224 75),Z6596,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3009,(R Z7434 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z721,Z4902,Z721,Z721⟩,⟨(R u96 Z1656 96),Z5859,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2350 48),Z6799,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3184,Z7539,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3467,Z7746,(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5293,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1943,Z6144,Z1943,Z1943⟩,⟨(R u113 Z2615 113),Z6966,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z332,Z3719,Z332,Z332⟩,⟨Z1322,Z5571,Z1322,Z1322⟩,⟨(R u112 Z2071 112),Z6420,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u55 Z2796 55),(R Z7125 u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3879,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1535 32),Z5768,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2254 48),Z6646,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3049,Z7454,Z3049,Z3049⟩⟩,⟨⟨Z774,Z5007,Z774,Z774⟩,⟨(R Z1759 u97 97),Z5942,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2388 112),(R Z6834 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3253,(R Z7585 u89 89),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z177,Z3553,Z7777,Z177⟩,⟨(R u85 Z1129 85),Z5388,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1969,Z6300,Z1969,Z1969⟩,⟨(R u116 Z2678 116),Z7002,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z359,Z3773,Z359,Z359⟩,⟨Z1378,Z5631,Z1378,Z1378⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6508 u89 89),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2921 113),Z7147,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z622,Z4782,Z622,Z622⟩,⟨(R u32 Z1579 32),Z5810,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2303,Z6721,Z2303,Z2303⟩,⟨Z3109,Z7482,Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5078,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1800,Z6001,Z1800,Z1800⟩,⟨(R u112 Z2433 112),Z6855,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3320,Z7605,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z247,Z3620,Z7811,Z247⟩,⟨(R u85 Z1185 85),Z5477,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u55 Z1996 55),Z6332,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2734,Z7068,Z2734,Z2734⟩⟩,⟨⟨Z405,Z3828,Z405,Z405⟩,⟨(R u32 Z1432 32),Z5684,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2171 74),Z6557,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2982,Z7402,Z2982,Z2982⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4857,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1632 32),Z5832,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2333,Z6747,Z2333,Z2333⟩,⟨Z3147,(R Z7519 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z967,Z5184,Z967,Z967⟩,⟨Z1846,Z6050,Z1846,Z1846⟩,⟨(R u112 Z2476 112),(R Z6890 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3375,(R Z7695 u89 89),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3437,(R Z7730 u89 89),(R u65 Z67 65)⟩,⟨Z1027,Z5264,Z1027,Z1027⟩,⟨(R Z1918 u97 97),(R Z6125 u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6950,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3670,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1242 96),Z5554,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z6392,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2778,Z7097,Z2778,Z2778⟩⟩,⟨⟨(R u75 Z543 75),Z3866,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u85 Z1506 85),Z5738,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u75 Z2228 75),Z6612,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7439 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z740,Z4916,Z740,Z740⟩,⟨Z1723,Z5865,Z1723,Z1723⟩,⟨(R u48 Z2360 48),(R Z6807 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3205,Z7545,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z158,Z3493,Z7752,Z158⟩,⟨Z1095,Z5304,Z1095,Z1095⟩,⟨Z1950,Z6157,Z1950,Z1950⟩,⟨(R u116 Z2661 116),(R Z6983 u89 89),(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨Z344,Z3756,Z344,Z344⟩,⟨(R u74 Z1347 74),Z5583,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨(R u55 Z2807 55),Z7129,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4741,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1549 96),Z5789,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2261 48),Z6680,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3068,Z7460,Z3068,Z3068⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5027,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1763 u97 97),Z5970,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2405 48),Z6839,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R Z3261 u119 119),Z7589,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z181,Z3561,Z7788,Z181⟩,⟨Z1137,Z5414,Z1137,Z1137⟩,⟨Z1974,(R Z6308 u89 89),Z1974,Z1974⟩,⟨(R u55 (R u49 Z2682 49) 55),Z7008,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩⟩,⟨⟨Z374,Z3813,Z374,Z374⟩,⟨(R u75 Z1403 75),Z5648,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2150,(R Z6524 u89 89),Z2150,Z2150⟩,⟨(R u113 Z2933 113),Z7153,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u9 Z630 9),Z4804,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1601 96),Z5814,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2313,Z6726,Z2313,Z2313⟩,⟨Z3121,(R Z7490 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z923,Z5137,Z923,Z923⟩,⟨(R Z1815 u97 97),Z6012,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2437 112),Z6861,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3331,Z7611,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z267,Z3637,Z7824,Z267⟩,⟨(R Z1199 u119 119),Z5483,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2010,Z6344,Z2010,Z2010⟩,⟨Z2744,Z7073,Z2744,Z2744⟩⟩,⟨⟨(R (R (R u9 Z429 9) u10 10) u11 11),Z3842,(R (R (R u9 Z429 9) u10 10) u11 11),(R (R (R u9 Z429 9) u10 10) u11 11)⟩,⟨(R u96 Z1446 96),Z5694,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2180 74),Z6564,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2990,Z7408,Z2990,Z2990⟩⟩,⟨⟨(R Z692 u10 10),Z4863,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1644 96),Z5836,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2337,Z6783,Z2337,Z2337⟩,⟨Z3154,Z7523,Z3154,Z3154⟩⟩,⟨⟨(R Z985 u81 81),Z5191,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u116 Z1852 116),Z6062,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2480 112),Z6898,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3384,(R Z7700 u89 89),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3455,Z7734,(R u65 Z71 65)⟩,⟨(R u116 Z1031 116),Z5272,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6132,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2554 113),Z6956,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z3699,Z308,Z308⟩,⟨(R u9 Z1257 9),Z5560,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2048 48),(R Z6406 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2782,Z7102,Z2782,Z2782⟩⟩,⟨⟨(R u75 Z547 75),Z3870,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R Z1515 u89 89),Z5744,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u75 Z2233 75),Z6621,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3032,Z7444,Z3032,Z3032⟩⟩,⟨⟨(R Z749 u11 11),Z4935,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5870,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z6811,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3210,Z7559,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3500,Z7766,(R (R Z163 u2 2) u3 3)⟩,⟨Z1115,Z5309,Z1115,Z1115⟩,⟨Z1955,Z6164,Z1955,Z1955⟩,⟨(R u116 Z2670 116),(R Z6989 u89 89),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3761,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u74 Z1353 74),Z5600,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u9 Z2096 9),(R Z6494 u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7136,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4759,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1559 96),Z5794,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),Z6708,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3078 u52 52),Z7466,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5055,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z5986 u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2409 48),Z6845,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7595,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3595,Z7795,Z186⟩,⟨Z1148,Z5441,Z1148,Z1148⟩,⟨Z1978,Z6316,Z1978,Z1978⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7015,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z380,Z3818,Z380,Z380⟩,⟨(R Z1408 u89 89),Z5654,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2162 u10 10),(R Z6532 u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2958,Z7164,Z2958,Z2958⟩⟩,⟨⟨Z647,Z4827,Z647,Z647⟩,⟨(R u96 Z1605 96),Z5823,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2318,Z6735,Z2318,Z2318⟩,⟨(R Z3131 u57 57),Z7494,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z932 u81 81),Z5147,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1820,Z6026,Z1820,Z1820⟩,⟨(R u48 Z2461 48),Z6867,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3339,Z7624,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3644,Z7831,(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1212 32),Z5505,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2021,Z6352,Z2021,Z2021⟩,⟨Z2754,Z7079,Z2754,Z2754⟩⟩,⟨⟨(R u74 Z499 74),Z3852,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1456 96),Z5704,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2197,Z6572,Z2197,Z2197⟩,⟨Z2994,Z7413,Z2994,Z2994⟩⟩,⟨⟨(R Z697 u10 10),Z4875,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1648 96),Z5848,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2341,Z6788,Z2341,Z2341⟩,⟨Z3158,Z7529,Z3158,Z3158⟩⟩,⟨⟨Z990,Z5211,Z990,Z990⟩,⟨(R u116 Z1860 116),Z6072,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2484 112),(R Z6935 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3392,(R Z7705 u89 89),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3462,Z7740,(R u65 Z118 65)⟩,⟨(R u85 Z1070 85),Z5287,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1930,Z6136,Z1930,Z1930⟩,⟨(R u113 Z2558 113),Z6961,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3708,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1307,Z5564,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z6412,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2786,(R Z7119 u89 89),Z2786,Z2786⟩⟩,⟨⟨(R u75 Z558 75),Z3875,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1531 32),Z5752,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2247 48),Z6634,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3045,Z7450,Z3045,Z3045⟩⟩,⟨⟨Z764,Z4993,Z764,Z764⟩,⟨Z1751,Z5882,Z1751,Z1751⟩,⟨(R u112 Z2378 112),(R Z6829 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u55 Z3226 55),(R Z7579 u89 89),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩⟩,⟨⟨⟨Z173,Z3510,Z7771,Z173⟩,⟨(R u85 Z1125 85),Z5362,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1959,Z6296,Z1959,Z1959⟩,⟨(R u116 Z2674 116),Z6994,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z353,Z3765,Z353,Z353⟩,⟨Z1369,Z5618,Z1369,Z1369⟩,⟨Z2115,(R Z6500 u89 89),Z2115,Z2115⟩,⟨(R Z2866 u52 52),Z7142,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u74 Z605 74),Z4775,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1575 32),Z5805,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2285 112),Z6716,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u116 Z3092 116),Z7472,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5063,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1796,Z5993,Z1796,Z1796⟩,⟨(R u112 Z2429 112),Z6849,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7600,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z190,Z3616,Z7801,Z190⟩,⟨(R u55 Z1168 55),Z5459,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z1990,Z6322,Z1990,Z1990⟩,⟨(R u113 (R u85 Z2714 85) 113),Z7021,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z400,Z3823,Z400,Z400⟩,⟨(R u32 Z1425 32),Z5678,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,Z6542,Z2167,Z2167⟩,⟨(R (R Z2967 u50 50) u57 57),Z7171,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4848,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1624,Z5827,Z1624,Z1624⟩,⟨Z2329,Z6741,Z2329,Z2329⟩,⟨Z3138,(R Z7513 u89 89),Z3138,Z3138⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5167,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1833,Z6042,Z1833,Z1833⟩,⟨(R u112 Z2472 112),Z6882,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3357,(R Z7689 u89 89),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z287,Z3651,Z287,Z287⟩,⟨(R u32 Z1219 32),Z5524,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2027 u119 119),Z6364,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2764,Z7085,Z2764,Z2764⟩⟩,⟨⟨(R u74 Z503 74),Z3857,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1473,Z5720,Z1473,Z1473⟩,⟨(R Z2212 u11 11),Z6576,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z2998,Z7418,Z2998,Z2998⟩⟩,⟨⟨Z705,Z4888,Z705,Z705⟩,⟨(R u96 Z1652 96),Z5855,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2345,Z6793,Z2345,Z2345⟩,⟨Z3175,Z7534,Z3175,Z3175⟩⟩,⟨⟨(R Z1015 u52 52),Z5231,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1873,Z6092,Z1873,Z1873⟩,⟨(R u113 Z2506 113),Z6939,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3397,(R Z7711 u89 89),Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43549 ok43549)
